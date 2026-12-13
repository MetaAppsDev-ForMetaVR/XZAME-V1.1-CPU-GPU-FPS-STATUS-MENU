"""XZAME V1.1 - tiny always-on-top neon overlay: CPU %, GPU % and FPS.

Run:  python gamer_hud.py          (pure standard library - nothing to install)
Controls: drag to move | right-click for the menu | Esc or the X to close

Where the numbers come from (all built into your OS / graphics driver)
  CPU  Windows: GetSystemTimes | Linux: /proc/stat | macOS: host_statistics
  GPU  NVIDIA: the driver's NVML library (or nvidia-smi) - Windows and Linux
       Any GPU on Windows 10/11: built-in performance counters (same source as Task Manager)
       AMD on Linux: amdgpu sysfs | macOS: ioreg
       If your system exposes no GPU counter, the GPU meter says so instead of guessing.
  FPS  = how many frames per second this HUD actually draws on your screen, shown next to
       your display's real refresh rate. Reading ANOTHER program's frame rate needs a tracing
       tool (e.g. PresentMon, RTSS or the Windows Game Bar) - plain Python can't see it.
"""
import atexit
import colorsys
import csv
import ctypes
import glob
import math
import os
import re
import shutil
import subprocess
import sys
import threading
import time
import traceback
from collections import deque

try:
    import tkinter as tk
except ImportError:
    sys.exit("This app needs tkinter, which isn't installed.\n"
             "  Ubuntu/Debian: sudo apt install python3-tk\n"
             "  Fedora:        sudo dnf install python3-tkinter\n"
             "  macOS (brew):  brew install python-tk\n"
             "  Windows:       re-run the Python installer and tick 'tcl/tk and IDLE'")

# ---------- look ----------
TITLE = "XZAME V1.1"
W, H = 330, 256
BG, DIM, TEXT, MUTED = "#0a0a12", "#1d1d30", "#eaeaff", "#6f6f95"
CYAN, MAGENTA, GREEN, YELLOW, RED = "#00f0ff", "#ff2bd6", "#39ff14", "#ffe600", "#ff2a4d"
FONT = "Consolas" if sys.platform == "win32" else "Courier"
RATES = [("1 ms (max)", 1), ("4 ms", 4), ("8 ms", 8), ("16 ms (~60 Hz)", 16),
         ("33 ms (~30 Hz)", 33), ("100 ms", 100)]
ALPHAS = [("100%", 100), ("90%", 90), ("75%", 75), ("50%", 50)]
NO_FLASH = getattr(subprocess, "CREATE_NO_WINDOW", 0)       # 0 on non-Windows


def load_color(pct):                      # CPU / GPU: low is good
    return GREEN if pct < 60 else YELLOW if pct < 85 else RED


def fps_color(fps):                       # FPS: high is good
    return RED if fps < 30 else YELLOW if fps < 60 else GREEN if fps < 144 else CYAN


def load_segment(f):
    return GREEN if f <= 0.60 else YELLOW if f <= 0.85 else RED


def fps_segment(f):
    return RED if f <= 0.125 else YELLOW if f <= 0.25 else GREEN if f <= 0.60 else CYAN


# ---------- helpers ----------
def num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def run(cmd, timeout=3):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                          creationflags=NO_FLASH).stdout


def empty_gpu(name="GPU"):
    return {"util": None, "temp": None, "used": None, "total": None, "name": name}


def engine_util(pairs):
    """pairs = (counter instance name, percent). Sum each GPU engine over all processes and
    report the busiest engine - the same definition Task Manager uses."""
    sums = {}
    for name, val in pairs:
        key = re.sub(r"^pid_\d+_", "", name)
        sums[key] = sums.get(key, 0.0) + val
    return min(100.0, max(sums.values())) if sums else None


def parse_nvidia_smi(text):
    """'35, 56, 1234, 8192, NVIDIA GeForce RTX 3070' -> dict (memory in GB)."""
    line = text.strip().splitlines()[0]
    util, temp, used, total, name = [p.strip() for p in line.split(",", 4)]
    used, total = num(used), num(total)
    return {"util": num(util), "temp": num(temp), "name": name,
            "used": used / 1024 if used is not None else None,
            "total": total / 1024 if total is not None else None}


def parse_ioreg(text):
    m = re.search(r'"Device Utilization %"\s*=\s*(\d+)', text)
    return float(m.group(1)) if m else None


# ---------- CPU ----------
class FILETIME(ctypes.Structure):
    _fields_ = [("lo", ctypes.c_uint32), ("hi", ctypes.c_uint32)]


class CpuReader:
    """percent() returns total CPU use since the previous call (0-100), or None."""

    def __init__(self):
        self.prev = self.last = self.direct = None
        p = sys.platform
        if p == "win32":
            self.sample = self._win
        elif p == "darwin":
            self.sample = self._mac
            try:
                lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
                lib.mach_host_self.restype = ctypes.c_uint
                lib.host_statistics.argtypes = [ctypes.c_uint, ctypes.c_int,
                                                ctypes.POINTER(ctypes.c_uint),
                                                ctypes.POINTER(ctypes.c_uint)]
                self.lib = lib
                self._mac()                                  # make sure it works
            except Exception:
                self.direct = self._mac_ps
        else:
            self.sample = self._linux

    def _win(self):
        idle, kern, user = FILETIME(), FILETIME(), FILETIME()
        ctypes.windll.kernel32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kern),
                                              ctypes.byref(user))
        f = lambda t: (t.hi << 32) | t.lo
        return f(idle), f(kern) + f(user)                    # kernel time includes idle time

    def _linux(self):
        with open("/proc/stat") as fh:
            v = [int(x) for x in fh.readline().split()[1:9]]
        return v[3] + v[4], sum(v)                           # idle + iowait, total

    def _mac(self):
        buf, cnt = (ctypes.c_uint * 4)(), ctypes.c_uint(4)
        if self.lib.host_statistics(self.lib.mach_host_self(), 3, buf, ctypes.byref(cnt)) != 0:
            raise OSError("host_statistics failed")
        user, system, idle, nice = buf
        return idle, user + system + idle + nice

    def _mac_ps(self):
        rows = run(["ps", "-A", "-o", "%cpu"]).split()[1:]
        return min(100.0, sum(num(r) or 0.0 for r in rows) / (os.cpu_count() or 1))

    def percent(self):
        try:
            if self.direct:
                return self.direct()
            cur = self.sample()
        except Exception:
            return self.last
        prev, self.prev = self.prev, cur
        if prev is None:
            return self.last
        d_idle, d_total = cur[0] - prev[0], cur[1] - prev[1]
        if d_total <= 0 or d_idle < 0:
            return self.last
        self.last = max(0.0, min(100.0, 100.0 * (1 - d_idle / d_total)))
        return self.last


def cpu_ghz():
    try:                                                      # Linux exposes this without tools
        with open("/sys/devices/system/cpu/cpu0/cpufreq/scaling_cur_freq") as fh:
            return int(fh.read()) / 1e6
    except Exception:
        return None


# ---------- GPU backends (each: .name, .interval, .read() -> dict) ----------
class _NvmlUtil(ctypes.Structure):
    _fields_ = [("gpu", ctypes.c_uint), ("memory", ctypes.c_uint)]


class _NvmlMem(ctypes.Structure):
    _fields_ = [("total", ctypes.c_ulonglong), ("free", ctypes.c_ulonglong),
                ("used", ctypes.c_ulonglong)]


class Nvml:
    """NVIDIA's own management library, shipped with the graphics driver."""
    interval = 0.25

    def __init__(self):
        names = ([r"nvml.dll", r"C:\Windows\System32\nvml.dll",
                  r"C:\Program Files\NVIDIA Corporation\NVSMI\nvml.dll"]
                 if sys.platform == "win32" else ["libnvidia-ml.so.1", "libnvidia-ml.so"])
        self.lib = None
        for n in names:
            try:
                self.lib = ctypes.CDLL(n)
                break
            except OSError:
                continue
        if self.lib is None:
            raise OSError("NVML not found")
        L, V = self.lib, ctypes.c_void_p
        L.nvmlDeviceGetHandleByIndex_v2.argtypes = [ctypes.c_uint, ctypes.POINTER(V)]
        L.nvmlDeviceGetName.argtypes = [V, ctypes.c_char_p, ctypes.c_uint]
        L.nvmlDeviceGetUtilizationRates.argtypes = [V, ctypes.POINTER(_NvmlUtil)]
        L.nvmlDeviceGetTemperature.argtypes = [V, ctypes.c_int, ctypes.POINTER(ctypes.c_uint)]
        L.nvmlDeviceGetMemoryInfo.argtypes = [V, ctypes.POINTER(_NvmlMem)]
        if L.nvmlInit_v2() != 0:
            raise OSError("nvmlInit failed")
        self.h = V()
        if L.nvmlDeviceGetHandleByIndex_v2(0, ctypes.byref(self.h)) != 0:
            raise OSError("no NVIDIA GPU")
        buf = ctypes.create_string_buffer(96)
        L.nvmlDeviceGetName(self.h, buf, 96)
        self.name = buf.value.decode(errors="replace")

    def read(self):
        L, u, t, m = self.lib, _NvmlUtil(), ctypes.c_uint(), _NvmlMem()
        out = empty_gpu(self.name)
        if L.nvmlDeviceGetUtilizationRates(self.h, ctypes.byref(u)) == 0:
            out["util"] = float(u.gpu)
        if L.nvmlDeviceGetTemperature(self.h, 0, ctypes.byref(t)) == 0:
            out["temp"] = float(t.value)
        if L.nvmlDeviceGetMemoryInfo(self.h, ctypes.byref(m)) == 0:
            out["used"], out["total"] = m.used / 2**30, m.total / 2**30
        return out


class NvSmi:
    """nvidia-smi also ships with the NVIDIA driver (used if NVML can't be loaded)."""
    interval = 0.5
    CMD = ["--query-gpu=utilization.gpu,temperature.gpu,memory.used,memory.total,name",
           "--format=csv,noheader,nounits"]

    def __init__(self):
        exe = shutil.which("nvidia-smi")
        if not exe and sys.platform == "win32":
            alt = r"C:\Program Files\NVIDIA Corporation\NVSMI\nvidia-smi.exe"
            exe = alt if os.path.exists(alt) else None
        if not exe:
            raise OSError("nvidia-smi not found")
        self.exe, self.name = exe, "NVIDIA"
        self.read()                                           # raises if it doesn't work

    def read(self):
        return parse_nvidia_smi(run([self.exe] + self.CMD))


class _PdhValue(ctypes.Structure):
    _fields_ = [("status", ctypes.c_uint32), ("value", ctypes.c_double)]


class _PdhItem(ctypes.Structure):
    _fields_ = [("name", ctypes.c_wchar_p), ("fmt", _PdhValue)]


class WinPdh:
    """Windows performance counters ('GPU Engine') - works for NVIDIA, AMD and Intel."""
    interval = 0.25
    name = "GPU"
    PATH = r"\GPU Engine(*)\Utilization Percentage"

    def __init__(self):
        p = self.pdh = ctypes.windll.pdh
        V, U = ctypes.c_void_p, ctypes.c_uint32
        p.PdhOpenQueryW.argtypes = [ctypes.c_wchar_p, ctypes.c_size_t, ctypes.POINTER(V)]
        p.PdhAddEnglishCounterW.argtypes = [V, ctypes.c_wchar_p, ctypes.c_size_t, ctypes.POINTER(V)]
        p.PdhCollectQueryData.argtypes = [V]
        p.PdhGetFormattedCounterArrayW.argtypes = [V, U, ctypes.POINTER(U), ctypes.POINTER(U), V]
        for fn in (p.PdhOpenQueryW, p.PdhAddEnglishCounterW, p.PdhCollectQueryData,
                   p.PdhGetFormattedCounterArrayW):
            fn.restype = U
        self.q, self.c = V(), V()
        if p.PdhOpenQueryW(None, 0, ctypes.byref(self.q)) != 0:
            raise OSError("PdhOpenQuery failed")
        if p.PdhAddEnglishCounterW(self.q, self.PATH, 0, ctypes.byref(self.c)) != 0:
            raise OSError("no GPU Engine counters on this PC")
        p.PdhCollectQueryData(self.q)
        time.sleep(0.2)
        if self.read()["util"] is None:
            raise OSError("GPU counters returned no data")

    def read(self):
        p = self.pdh
        p.PdhCollectQueryData(self.q)
        size, count = ctypes.c_uint32(0), ctypes.c_uint32(0)
        status = p.PdhGetFormattedCounterArrayW(self.c, 0x200, ctypes.byref(size),   # 0x200 = double
                                                ctypes.byref(count), None)
        util = None
        if status == 0x800007D2 and size.value:                                       # MORE_DATA
            buf = ctypes.create_string_buffer(size.value)
            if p.PdhGetFormattedCounterArrayW(self.c, 0x200, ctypes.byref(size),
                                              ctypes.byref(count), buf) == 0:
                items = ctypes.cast(buf, ctypes.POINTER(_PdhItem))
                pairs = [(items[i].name, items[i].fmt.value) for i in range(count.value)
                         if items[i].fmt.status in (0, 1)]
                util = engine_util(pairs)
        return dict(empty_gpu(self.name), util=util)


class WinTypeperf:
    """Fallback: Windows' built-in typeperf tool streams the same counters once a second."""
    interval = 0.25
    name = "GPU"

    def __init__(self):
        self.latest = None
        self.proc = subprocess.Popen(["typeperf", WinPdh.PATH, "-si", "1"], stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, text=True, creationflags=NO_FLASH)
        atexit.register(self.proc.terminate)
        threading.Thread(target=self.pump, args=(self.proc.stdout,), daemon=True).start()
        for _ in range(40):                                   # wait up to ~4 s for first sample
            if self.latest is not None:
                return
            time.sleep(0.1)
        self.proc.terminate()
        raise OSError("typeperf produced no GPU data")

    @staticmethod
    def instance(col):
        m = re.search(r"\(([^)]*)\)\\", col)
        return m.group(1) if m else col

    def pump(self, lines):
        names = None
        for line in lines:
            row = next(csv.reader([line.strip()]), [])
            if not row:
                continue
            if row[0].startswith("(PDH-CSV"):
                names = [self.instance(c) for c in row[1:]]
            elif names and len(row) == len(names) + 1:
                pairs = [(n, v) for n, c in zip(names, row[1:]) for v in [num(c)] if v is not None]
                self.latest = engine_util(pairs)

    def read(self):
        return dict(empty_gpu(self.name), util=self.latest)


class AmdSysfs:
    """Linux amdgpu driver exposes load, temperature and VRAM as plain files."""
    interval = 0.25
    name = "AMD GPU"

    def __init__(self):
        files = glob.glob("/sys/class/drm/card*/device/gpu_busy_percent")
        if not files:
            raise OSError("no amdgpu sysfs files")
        self.busy = files[0]
        self.dev = os.path.dirname(files[0])

    def _int(self, rel):
        try:
            with open(os.path.join(self.dev, rel)) as fh:
                return int(fh.read().strip())
        except Exception:
            return None

    def read(self):
        out = empty_gpu(self.name)
        out["util"] = float(self._int("gpu_busy_percent"))
        temp = glob.glob(self.dev + "/hwmon/hwmon*/temp1_input")
        if temp:
            try:
                with open(temp[0]) as fh:
                    out["temp"] = int(fh.read()) / 1000
            except Exception:
                pass
        used, total = self._int("mem_info_vram_used"), self._int("mem_info_vram_total")
        if used is not None and total:
            out["used"], out["total"] = used / 2**30, total / 2**30
        return out


class MacIoreg:
    interval = 0.5
    name = "GPU"
    CMD = ["ioreg", "-r", "-d", "1", "-w", "0", "-c", "IOAccelerator"]

    def __init__(self):
        if sys.platform != "darwin" or parse_ioreg(run(self.CMD)) is None:
            raise OSError("ioreg reports no GPU utilisation")

    def read(self):
        return dict(empty_gpu(self.name), util=parse_ioreg(run(self.CMD)))


def pick_gpu_backend():
    order = [Nvml, NvSmi]
    if sys.platform == "win32":
        order += [WinPdh, WinTypeperf]
    elif sys.platform == "darwin":
        order += [MacIoreg]
    else:
        order += [AmdSysfs]
    for cls in order:
        try:
            return cls()
        except Exception:
            continue
    return None


def display_hz():
    """The refresh rate your screen is really running at, or None if the OS won't say."""
    try:
        if sys.platform == "win32":
            user, gdi = ctypes.windll.user32, ctypes.windll.gdi32
            dc = user.GetDC(0)
            hz = gdi.GetDeviceCaps(dc, 116)                   # VREFRESH
            user.ReleaseDC(0, dc)
            return float(hz) if hz and hz > 1 else None
        if sys.platform == "darwin":
            m = re.search(r"@\s*([\d.]+)\s*Hz", run(["system_profiler", "SPDisplaysDataType"], 20))
        else:
            m = re.search(r"(\d+(?:\.\d+)?)\*", run(["xrandr", "--current"]))
        return float(m.group(1)) if m else None
    except Exception:
        return None


class Sensors:
    def __init__(self):
        self.running = True
        self.cpu = self.ghz = self.hz = None
        self.gpu_state = "detecting"                          # detecting | ok | none
        self.gpu = empty_gpu()
        for fn in (self._cpu_loop, self._gpu_loop, self._display_probe):
            threading.Thread(target=fn, daemon=True).start()

    def _cpu_loop(self):
        reader, n = CpuReader(), 0
        while self.running:
            time.sleep(0.1)
            v = reader.percent()
            if v is not None:
                self.cpu = v
            if n % 10 == 0:
                self.ghz = cpu_ghz()
            n += 1

    def _gpu_loop(self):
        backend = pick_gpu_backend()
        if backend is None:
            self.gpu_state = "none"
            return
        self.gpu_state = "ok"
        while self.running:
            t0 = time.time()
            try:
                self.gpu = backend.read()
            except Exception:
                self.gpu = dict(self.gpu, util=None)
            time.sleep(max(0.0, backend.interval - (time.time() - t0)))

    def _display_probe(self):
        self.hz = display_hz()


# ---------- UI ----------
class Meter:
    """One row: label, big number, segmented bar and sparkline."""
    N = 26

    def __init__(self, hud, y, label, seg_color):
        c, self.hud = hud.c, hud
        self.c = c
        c.create_text(14, y, anchor="nw", text=label, fill=MAGENTA, font=(FONT, 10, "bold"))
        self.info = c.create_text(W - 14, y, anchor="ne", text="", fill=MUTED, font=(FONT, 8))
        self.big = c.create_text(12, y + 14, anchor="nw", text="--", fill=TEXT, font=(FONT, 26, "bold"))
        self.segs = [c.create_rectangle(112 + i * 8, y + 20, 118 + i * 8, y + 34, fill=DIM, outline="")
                     for i in range(self.N)]
        self.colors = [seg_color((i + 1) / self.N) for i in range(self.N)]
        self.base = y + 56
        self.spark = c.create_line(112, self.base, 318, self.base, 112, self.base,
                                   fill=CYAN, width=2)

    def update(self, frac, big, big_color, info):
        lit = int(round(max(0.0, min(1.0, frac)) * self.N))
        for i, seg in enumerate(self.segs):
            self.hud.upd(seg, fill=self.colors[i] if i < lit else DIM)
        self.hud.upd(self.big, text=big, fill=big_color)
        self.hud.upd(self.info, text=info)

    def draw_spark(self, history, vmax, color):
        n = len(history)
        if n < 2:
            return
        pts = []
        for i, v in enumerate(history):
            pts += [112 + 206 * i / (n - 1), self.base - 16 * max(0.0, min(1.0, v / vmax))]
        self.c.coords(self.spark, *pts)
        self.c.itemconfigure(self.spark, fill=color)


class HUD(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(TITLE)
        self.overrideredirect(True)
        for opt, val in (("-topmost", True), ("-alpha", 0.92)):
            try:
                self.attributes(opt, val)
            except tk.TclError:
                pass
        self.geometry(f"{W}x{H}+40+40")
        self.configure(bg=BG)
        self.c = tk.Canvas(self, width=W, height=H, bg=BG, highlightthickness=0)
        self.c.pack()
        self.cache, self.alive, self.err_shown = {}, True, False
        self.delay = 1
        self.sensors = Sensors()

        c = self.c
        self.border = c.create_rectangle(2, 2, W - 2, H - 2, outline=CYAN, width=2)
        c.create_text(14, 8, anchor="nw", text=TITLE, fill=CYAN, font=(FONT, 13, "bold"))
        c.create_text(W - 16, 10, anchor="ne", text="X", fill=MUTED, font=(FONT, 11, "bold"), tags="close")
        c.create_line(10, 30, W - 10, 30, fill=DIM)
        self.cpu_m = Meter(self, 38, "CPU", load_segment)
        self.gpu_m = Meter(self, 106, "GPU", load_segment)
        self.fps_m = Meter(self, 174, "FPS", fps_segment)
        self.foot = c.create_text(W // 2, H - 10, text="", fill=MUTED, font=(FONT, 8))

        self.v_ms, self.v_alpha = tk.IntVar(value=1), tk.IntVar(value=92)
        self.v_rgb, self.v_top = tk.BooleanVar(value=True), tk.BooleanVar(value=True)
        self.build_menu()
        c.bind("<ButtonPress-1>", self.press)
        c.bind("<B1-Motion>", self.drag)
        for seq in ("<Button-3>", "<Button-2>"):
            c.bind(seq, lambda e: self.menu.tk_popup(e.x_root, e.y_root))
        c.tag_bind("close", "<Button-1>", lambda e: self.close())
        self.bind("<Escape>", lambda e: self.close())
        self.set_rate()

        now = time.perf_counter()
        self.last = self.fps_t0 = self.hist_t = self.rgb_t = now
        self.frames, self.fps = 0, 0.0
        self.d_cpu = self.d_gpu = self.d_fps = 0.0
        self.h_cpu, self.h_gpu, self.h_fps = (deque(maxlen=60) for _ in range(3))
        self.after(1, self.tick)

    # -- menu / window --
    def build_menu(self):
        m = self.menu = tk.Menu(self, tearoff=0)
        speed, alpha = tk.Menu(m, tearoff=0), tk.Menu(m, tearoff=0)
        for label, ms in RATES:
            speed.add_radiobutton(label=label, value=ms, variable=self.v_ms, command=self.set_rate)
        speed.add_separator()
        speed.add_command(label="Match my display's refresh rate", command=self.match_display)
        for label, pct in ALPHAS:
            alpha.add_radiobutton(label=label, value=pct, variable=self.v_alpha,
                                  command=lambda: self.safe_attr("-alpha", self.v_alpha.get() / 100))
        m.add_cascade(label="Update speed", menu=speed)
        m.add_cascade(label="Opacity", menu=alpha)
        m.add_checkbutton(label="Rainbow border", variable=self.v_rgb)
        m.add_checkbutton(label="Always on top", variable=self.v_top,
                          command=lambda: self.safe_attr("-topmost", self.v_top.get()))
        m.add_separator()
        m.add_command(label="Quit", command=self.close)

    def safe_attr(self, name, value):
        try:
            self.attributes(name, value)
        except tk.TclError:
            pass

    def set_rate(self):
        self.delay = max(1, self.v_ms.get())
        self.upd(self.foot, text=f"UI loop {self.delay} ms  |  right-click: menu")

    def match_display(self):
        hz = self.sensors.hz
        if hz:
            self.v_ms.set(max(1, int(round(1000 / hz))))
            self.set_rate()

    def press(self, e):
        self.dx, self.dy = e.x_root - self.winfo_x(), e.y_root - self.winfo_y()
        self.focus_force()

    def drag(self, e):
        self.geometry(f"+{e.x_root - self.dx}+{e.y_root - self.dy}")

    def close(self):
        self.alive = False
        self.sensors.running = False
        self.destroy()

    def upd(self, item, **kw):
        """itemconfigure, but only for options that actually changed (keeps 1 ms loops cheap)."""
        changed = {k: v for k, v in kw.items() if self.cache.get((item, k)) != v}
        if changed:
            for k, v in changed.items():
                self.cache[(item, k)] = v
            self.c.itemconfigure(item, **changed)

    # -- main loop --
    def tick(self):
        if not self.alive:
            return
        try:
            self.step()
        except Exception:
            if not self.err_shown:
                self.err_shown = True
                traceback.print_exc()
        finally:
            if self.alive:
                self.after(self.delay, self.tick)

    def info_texts(self):
        s, g = self.sensors, self.sensors.gpu
        n = os.cpu_count() or 1
        info_cpu = f"{n} thread{'s' if n != 1 else ''}" + (f" | {s.ghz:.1f} GHz" if s.ghz else "")
        if s.cpu is None:
            info_cpu = "reading..."
        if s.gpu_state == "detecting":
            info_gpu = "detecting..."
        elif s.gpu_state == "none":
            info_gpu = "no GPU counter on this OS"
        else:
            name = str(g.get("name", "GPU")).replace("NVIDIA GeForce ", "")[:16]
            extra = f" | {g['temp']:.0f}C" if g.get("temp") is not None else ""
            vram = f" | {g['used']:.1f}/{g['total']:.0f}GB" if g.get("used") is not None else ""
            info_gpu = name + extra + vram
        ms = f"{1000 / self.fps:.1f} ms" if self.fps else "measuring"
        info_fps = f"{ms} | display {s.hz:.0f}Hz" if s.hz else f"{ms} per frame"
        return info_cpu, info_gpu, info_fps

    def step(self):
        now = time.perf_counter()
        dt = max(now - self.last, 1e-6)
        self.last = now
        self.frames += 1
        if now - self.fps_t0 >= 0.25:                 # frames this HUD really drew per second
            self.fps = self.frames / (now - self.fps_t0)
            self.frames, self.fps_t0 = 0, now

        s = self.sensors
        cpu, gpu = s.cpu, s.gpu["util"]
        a = 1 - math.exp(-dt / 0.10)                  # time-based smoothing
        self.d_cpu += ((cpu or 0.0) - self.d_cpu) * a
        self.d_gpu += ((gpu or 0.0) - self.d_gpu) * a
        self.d_fps += (self.fps - self.d_fps) * a
        info_cpu, info_gpu, info_fps = self.info_texts()
        fps = min(self.d_fps, 9999)

        self.cpu_m.update(self.d_cpu / 100, f"{self.d_cpu:.0f}%" if cpu is not None else "--",
                          load_color(self.d_cpu) if cpu is not None else MUTED, info_cpu)
        self.gpu_m.update(self.d_gpu / 100, f"{self.d_gpu:.0f}%" if gpu is not None else "N/A",
                          load_color(self.d_gpu) if gpu is not None else MUTED, info_gpu)
        self.fps_m.update(fps / (s.hz or 240.0), f"{fps:.0f}", fps_color(fps), info_fps)

        if now - self.hist_t >= 0.1:                  # sparklines tick at 10 Hz
            self.hist_t = now
            self.h_cpu.append(cpu or 0.0)
            self.h_gpu.append(gpu or 0.0)
            self.h_fps.append(self.fps)
            self.cpu_m.draw_spark(self.h_cpu, 100, load_color(self.d_cpu))
            self.gpu_m.draw_spark(self.h_gpu, 100, load_color(self.d_gpu))
            self.fps_m.draw_spark(self.h_fps, max(60.0, max(self.h_fps) * 1.1), fps_color(self.d_fps))

        if now - self.rgb_t >= 0.04:                  # animated RGB border
            self.rgb_t = now
            if self.v_rgb.get():
                r, gr, b = colorsys.hsv_to_rgb((now * 0.15) % 1.0, 1.0, 1.0)
                self.upd(self.border, outline="#%02x%02x%02x" % (int(r * 255), int(gr * 255), int(b * 255)))
            else:
                self.upd(self.border, outline=CYAN)


if __name__ == "__main__":
    try:
        hud = HUD()
    except tk.TclError as e:
        sys.exit(f"Could not open a window: {e}\n"
                 "Run this on a computer with a desktop, not a headless server or online notebook.")
    hud.mainloop()
