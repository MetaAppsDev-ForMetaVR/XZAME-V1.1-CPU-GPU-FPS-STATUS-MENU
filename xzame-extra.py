"""XZAME V1.1 - tiny always-on-top neon overlay: CPU %, GPU % and FPS.

Run:  python gamer_hud.py          (pure standard library - nothing to install)
Controls: drag to move | right-click or the = icon for options | Esc or the X to close
Options: 3 sizes (Micro / Tiny / Full) and 384 RGB light modes (24 styles x 16 palettes)
         with speed, brightness, auto-shuffle. Your choices are saved next to this script.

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
import json
import math
import os
import random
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
BG, PANEL, DIM, TEXT, MUTED = "#0a0a12", "#14142a", "#1d1d30", "#eaeaff", "#6f6f95"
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


# ---------- RGB engine: 24 animation styles x 16 palettes = 384 modes ----------
TAU = math.tau


def frac(x):
    return x - math.floor(x)


def rnd(a, b=0.0):                                       # deterministic pseudo-random 0..1
    return frac(math.sin(a * 12.9898 + b * 78.233) * 43758.5453)


def _heartbeat(u, i, t):
    ph = frac(t * 0.9)
    return t * 0.03, 0.06 + math.exp(-((ph - 0.08) * 18) ** 2) + 0.65 * math.exp(-((ph - 0.28) * 18) ** 2)


def _chase(u, i, t):
    h = frac(t * 0.3)
    d = frac(h - u)
    return h + d * 0.3, math.exp(-d * 9)


def _dual(u, i, t):
    h = frac(t * 0.3)
    d1, d2 = frac(h - u), frac(h + 0.5 - u)
    return h + (0.5 if d2 < d1 else 0.0), max(math.exp(-d1 * 9), math.exp(-d2 * 9))


def _meteor(u, i, t):
    return u + t * 0.05, math.exp(-min(frac(t * 0.22 + k / 3 - u) for k in range(3)) * 14)


def _scanner(u, i, t):
    h = abs(frac(t * 0.2) * 2 - 1)
    return h, math.exp(-abs(u - h) * 14)


def _fire(u, i, t):
    n = 0.5 + 0.5 * math.sin(t * 7 + i * 1.9) * math.sin(t * 3.1 + i * 0.77)
    return n * 0.6, 0.25 + 0.75 * n


def _lightning(u, i, t):
    k = math.floor(t * 3)
    return rnd(k, 2.0), 1.0 if (rnd(k) > 0.6 and frac(t * 3) < 0.3) else 0.05


def _aurora(u, i, t):
    return (0.5 + 0.5 * math.sin(u * 5 + t * 0.7) * math.sin(t * 0.3 + u * 2),
            0.55 + 0.45 * math.sin(u * TAU * 2 - t * 0.9))


def _glitch(u, i, t):
    return (u + 0.5, 1.0) if rnd(i, math.floor(t * 12)) > 0.92 else (u, 0.35)


EFFECTS = [                                             # (name, fn(u, i, t) -> (palette pos, brightness))
    ("Solid", lambda u, i, t: (0.0, 1.0)),
    ("Gradient", lambda u, i, t: (u, 1.0)),
    ("Color Cycle", lambda u, i, t: (t * 0.15, 1.0)),
    ("Flow", lambda u, i, t: (u + t * 0.2, 1.0)),
    ("Reverse Flow", lambda u, i, t: (u - t * 0.2, 1.0)),
    ("Breathing", lambda u, i, t: (t * 0.05, 0.5 + 0.5 * math.sin(t * 2.2 - 1.57))),
    ("Pulse", lambda u, i, t: (0.0, max(0.0, math.sin(t * 3.0)) ** 3)),
    ("Heartbeat", _heartbeat),
    ("Strobe", lambda u, i, t: ((int(t * 3) % 8) / 8, 1.0 if int(t * 7) % 2 == 0 else 0.08)),
    ("Chase", _chase),
    ("Dual Chase", _dual),
    ("Meteor Rain", _meteor),
    ("Scanner", _scanner),
    ("Wave", lambda u, i, t: (u + t * 0.05, 0.5 + 0.5 * math.sin(TAU * (u * 3 - t * 0.4)))),
    ("Twinkle", lambda u, i, t: (rnd(i, 3.0), 0.04 + max(0.0, math.sin(t * 2.5 + rnd(i) * TAU)) ** 6)),
    ("Sparkle", lambda u, i, t: (u + t * 0.05, 1.0 if rnd(i, math.floor(t * 10)) > 0.93 else 0.28)),
    ("Fire", _fire),
    ("Lightning", _lightning),
    ("Aurora", _aurora),
    ("Theater Chase", lambda u, i, t: (u + t * 0.05, 1.0 if (i + int(t * 6)) % 3 == 0 else 0.07)),
    ("Spin", lambda u, i, t: (u, 1.0 if frac(u - t * 0.25) < 0.5 else 0.08)),
    ("Color Wipe", lambda u, i, t: (int(t * 0.18) * 0.27 + u * 0.2, 1.0 if u < frac(t * 0.18) else 0.05)),
    ("Quarters", lambda u, i, t: (((int(u * 4) + int(t * 1.5)) % 4) / 4, 1.0)),
    ("Glitch", _glitch),
]

PALETTES = [
    ("Rainbow", ["#ff0000", "#ffff00", "#00ff00", "#00ffff", "#0000ff", "#ff00ff"]),
    ("Neon", ["#00f0ff", "#ff2bd6", "#39ff14"]),
    ("Fire", ["#ff7a00", "#ff0000", "#ffd000"]),
    ("Ice", ["#00b7ff", "#7df9ff", "#ffffff", "#4169ff"]),
    ("Toxic", ["#39ff14", "#b6ff00", "#00ff9c"]),
    ("Sunset", ["#ff5f6d", "#ffc371", "#ff2e63", "#7b2ff7"]),
    ("Vaporwave", ["#ff71ce", "#01cdfe", "#05ffa1", "#b967ff"]),
    ("Ocean", ["#0077ff", "#00c6ff", "#00ffd5", "#004e92"]),
    ("Galaxy", ["#7b2ff7", "#2d1b69", "#ff2bd6", "#00d4ff"]),
    ("Matrix", ["#00ff41", "#003b00", "#8fff8f"]),
    ("Lava", ["#ff3b00", "#a00000", "#ff4500", "#ffae00"]),
    ("Candy", ["#ff9ecd", "#9ee7ff", "#fff59e", "#c79eff"]),
    ("Gold", ["#ffd700", "#ffb000", "#fff3a0"]),
    ("Crimson", ["#ff0033", "#8b0000", "#ff6680"]),
    ("Police", ["#0000ff", "#ff0000"]),
    ("Mono", ["#ffffff", "#9aa0b4"]),
]
PAL_RGB = [[tuple(int(h[k:k + 2], 16) for k in (1, 3, 5)) for h in cols] for _, cols in PALETTES]
MODES = [(f"{en} - {pn}", ei, pi) for ei, (en, _) in enumerate(EFFECTS)
         for pi, (pn, _) in enumerate(PALETTES)]
DEFAULT_MODE = next(i for i, m in enumerate(MODES) if m[0] == "Flow - Rainbow")


def pal_at(pal, x):
    p = frac(x) * len(pal)
    i = int(p)
    f = p - i
    a, b = pal[i % len(pal)], pal[(i + 1) % len(pal)]
    return [a[k] + (b[k] - a[k]) * f for k in range(3)]


def rgb_hex(c, v):
    v = max(0.0, min(1.0, v))
    return "#%02x%02x%02x" % tuple(int(max(0.0, min(255.0, ch * v))) for ch in c)


def led_color(mode, i, n, t, bright):
    _, ei, pi = MODES[mode]
    x, v = EFFECTS[ei][1](i / n, i, t)
    return rgb_hex(pal_at(PAL_RGB[pi], x), v * bright)


def perimeter_points(w, h, step, inset=3):
    x0, y0, x1, y1 = inset, inset, w - inset, h - inset
    top, side = x1 - x0, y1 - y0
    per = 2 * (top + side)
    n = max(8, int(per / step))
    pts = []
    for k in range(n):
        s = (k + 0.5) * per / n
        if s < top:
            pts.append((x0 + s, y0))
        elif s < top + side:
            pts.append((x1, y0 + s - top))
        elif s < 2 * top + side:
            pts.append((x1 - (s - top - side), y1))
        else:
            pts.append((x0, y1 - (s - 2 * top - side)))
    return pts


# ---------- settings (saved next to the script) ----------
def _base_dir():
    try:
        return os.path.dirname(os.path.abspath(__file__))
    except NameError:                                     # notebooks / exec(): no __file__
        return os.getcwd()


SETTINGS_FILE = os.path.join(_base_dir(), "xzame_settings.json")
LAYOUTS = {"micro": {"w": 282, "h": 26, "step": 6},
           "tiny": {"w": 240, "h": 58, "step": 6},
           "full": {"w": 330, "h": 256, "step": 9}}


def load_settings():
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as fh:
            d = json.load(fh)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def setting(st, key, default, lo=None, hi=None):
    try:
        v = type(default)(st.get(key, default))
    except (TypeError, ValueError):
        return default
    return v if lo is None else max(lo, min(hi, v))


# ---------- UI ----------
class Meter:
    """Full layout row: label, big number, segmented bar and sparkline."""
    N = 26

    def __init__(self, hud, y, label, seg_color):
        c, self.hud = hud.c, hud
        self.c = c
        c.create_text(14, y, anchor="nw", text=label, fill=MAGENTA, font=(FONT, 10, "bold"))
        self.info = c.create_text(hud.w - 14, y, anchor="ne", text="", fill=MUTED, font=(FONT, 8))
        self.big = c.create_text(12, y + 14, anchor="nw", text="--", fill=TEXT, font=(FONT, 26, "bold"))
        self.segs = [c.create_rectangle(112 + i * 8, y + 20, 118 + i * 8, y + 34, fill=DIM, outline="")
                     for i in range(self.N)]
        self.colors = [seg_color((i + 1) / self.N) for i in range(self.N)]
        self.base = list(self.colors)
        self.floor = y + 56
        self.spark = c.create_line(112, self.floor, 318, self.floor, 112, self.floor, fill=CYAN, width=2)

    def update(self, frac_, big, big_color, info):
        lit = int(round(max(0.0, min(1.0, frac_)) * self.N))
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
            pts += [112 + 206 * i / (n - 1), self.floor - 16 * max(0.0, min(1.0, v / vmax))]
        self.c.coords(self.spark, *pts)
        self.c.itemconfigure(self.spark, fill=color)


class TinyMeter:
    """Tiny layout column: label, number and a 10-segment bar."""
    N = 10

    def __init__(self, hud, x, y, label, seg_color, width=66):
        c, self.hud = hud.c, hud
        c.create_text(x, y, anchor="nw", text=label, fill=MAGENTA, font=(FONT, 7, "bold"))
        self.big = c.create_text(x, y + 8, anchor="nw", text="--", fill=TEXT, font=(FONT, 13, "bold"))
        seg = width / self.N
        self.segs = [c.create_rectangle(x + i * seg, y + 27, x + (i + 1) * seg - 1.5, y + 32,
                                        fill=DIM, outline="") for i in range(self.N)]
        self.colors = [seg_color((i + 1) / self.N) for i in range(self.N)]
        self.base = list(self.colors)

    def update(self, frac_, big, big_color, info):
        lit = int(round(max(0.0, min(1.0, frac_)) * self.N))
        for i, seg in enumerate(self.segs):
            self.hud.upd(seg, fill=self.colors[i] if i < lit else DIM)
        self.hud.upd(self.big, text=big, fill=big_color)

    def draw_spark(self, *a):
        pass


class MicroMeter:
    """Micro layout: just 'CPU 37%' in one coloured label."""
    colors = base = None

    def __init__(self, hud, x, y, label):
        self.hud, self.label = hud, label
        self.txt = hud.c.create_text(x, y, anchor="nw", text=f"{label} --", fill=TEXT,
                                     font=(FONT, 10, "bold"))

    def update(self, frac_, big, big_color, info):
        self.hud.upd(self.txt, text=f"{self.label} {big}", fill=big_color)

    def draw_spark(self, *a):
        pass


class Options(tk.Toplevel):
    """Settings window: RGB mode browser + sliders. Changes apply instantly."""

    def __init__(self, hud):
        super().__init__(hud)
        self.hud, self.shown, self.pleds = hud, [], []
        self.title(f"{TITLE} - Options")
        self.configure(bg=BG)
        self.resizable(False, False)
        try:
            self.attributes("-topmost", True)
        except tk.TclError:
            pass
        self.protocol("WM_DELETE_WINDOW", self.close)

        left = tk.Frame(self, bg=BG)
        left.grid(row=0, column=0, padx=(12, 6), pady=12, sticky="ns")
        tk.Label(left, text=f"RGB MODES  ({len(MODES)})", fg=MAGENTA, bg=BG,
                 font=(FONT, 11, "bold")).pack(anchor="w")
        self.q = tk.StringVar()
        self.q.trace_add("write", lambda *_: self.fill())
        tk.Entry(left, textvariable=self.q, bg=PANEL, fg=TEXT, insertbackground=TEXT,
                 relief="flat", font=(FONT, 10)).pack(fill="x", pady=5)
        box = tk.Frame(left, bg=BG)
        box.pack(fill="both", expand=True)
        self.lb = tk.Listbox(box, width=32, height=20, bg=PANEL, fg=TEXT, selectbackground=MAGENTA,
                             selectforeground=BG, relief="flat", exportselection=False,
                             activestyle="none", font=(FONT, 9))
        sb = tk.Scrollbar(box, command=self.lb.yview)
        self.lb.configure(yscrollcommand=sb.set)
        self.lb.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.lb.bind("<<ListboxSelect>>", self.pick)

        right = tk.Frame(self, bg=BG)
        right.grid(row=0, column=1, padx=(6, 12), pady=12, sticky="n")
        self.now = tk.Label(right, text="", fg=CYAN, bg=BG, font=(FONT, 11, "bold"))
        self.now.pack(anchor="w")
        self.prev = tk.Canvas(right, width=260, height=20, bg=BG, highlightthickness=0)
        self.prev.pack(anchor="w", pady=(4, 8))
        self.pleds = [self.prev.create_rectangle(2 + k * 6.5, 4, 2 + k * 6.5 + 5, 16, fill=DIM, outline="")
                      for k in range(40)]
        btns = tk.Frame(right, bg=BG)
        btns.pack(anchor="w", pady=(0, 6))
        for text, cmd in (("< Prev", lambda: hud.step_mode(-1)), ("Next >", lambda: hud.step_mode(1)),
                          ("Random", hud.random_mode)):
            self.button(btns, text, cmd).pack(side="left", padx=(0, 4))
        self.scale(right, "Speed", hud.v_speed, 0.2, 4.0, 0.1)
        self.scale(right, "Brightness %", hud.v_bright, 10, 100, 1)
        self.check(right, "RGB lighting on", hud.v_rgb)
        self.check(right, "Light the border LEDs", hud.v_t_border)
        self.check(right, "Light the title", hud.v_t_title)
        self.check(right, "Light the meter bars (replaces load colours)", hud.v_t_bars)
        auto = tk.Frame(right, bg=BG)
        auto.pack(anchor="w")
        self.check(auto, "Auto-shuffle every", hud.v_auto, side="left")
        tk.Spinbox(auto, from_=3, to=120, width=4, textvariable=hud.v_auto_s, bg=PANEL, fg=TEXT,
                   relief="flat", buttonbackground=PANEL, font=(FONT, 9)).pack(side="left")
        tk.Label(auto, text=" s", fg=TEXT, bg=BG, font=(FONT, 9)).pack(side="left")
        tk.Label(right, text="SIZE", fg=MUTED, bg=BG, font=(FONT, 9)).pack(anchor="w", pady=(8, 0))
        sizes = tk.Frame(right, bg=BG)
        sizes.pack(anchor="w")
        for name in LAYOUTS:
            tk.Radiobutton(sizes, text=name.title(), value=name, variable=hud.v_layout,
                           command=hud.apply_layout, indicatoron=False, fg=TEXT, bg=PANEL,
                           selectcolor=MAGENTA, activebackground=PANEL, relief="flat", width=7,
                           font=(FONT, 9)).pack(side="left", padx=(0, 4))
        self.scale(right, "Opacity %", hud.v_alpha, 30, 100, 1, hud.apply_alpha)
        self.scale(right, "UI loop (ms)", hud.v_ms, 1, 100, 1, hud.set_rate)
        self.check(right, "Always on top", hud.v_top, hud.apply_top)
        self.button(right, "Match display refresh", hud.match_display).pack(anchor="w", pady=(6, 0))
        self.button(right, "Close", self.close).pack(anchor="e", pady=(10, 0))
        self.fill()

    def button(self, parent, text, cmd):
        return tk.Button(parent, text=text, command=cmd, fg=TEXT, bg=PANEL, activebackground=MAGENTA,
                         activeforeground=BG, relief="flat", font=(FONT, 9), padx=6)

    def scale(self, parent, text, var, lo, hi, res, cmd=None):
        tk.Label(parent, text=text, fg=MUTED, bg=BG, font=(FONT, 9)).pack(anchor="w", pady=(6, 0))
        tk.Scale(parent, variable=var, from_=lo, to=hi, resolution=res, orient="horizontal",
                 length=260, bg=BG, fg=TEXT, troughcolor=PANEL, highlightthickness=0, bd=0,
                 activebackground=MAGENTA, command=(lambda v: cmd()) if cmd else None).pack(anchor="w")

    def check(self, parent, text, var, cmd=None, side=None):
        w = tk.Checkbutton(parent, text=text, variable=var, command=cmd, fg=TEXT, bg=BG,
                           selectcolor=PANEL, activebackground=BG, activeforeground=CYAN,
                           font=(FONT, 9))
        w.pack(anchor="w", **({"side": side} if side else {}))
        return w

    def fill(self):
        q = self.q.get().strip().lower()
        self.shown = [i for i, m in enumerate(MODES) if q in m[0].lower()]
        self.lb.delete(0, "end")
        for i in self.shown:
            self.lb.insert("end", f"{i + 1:>3}  {MODES[i][0]}")
        self.sync()

    def sync(self):
        h = self.hud
        self.now.config(text=f"{h.mode + 1}/{len(MODES)}  {MODES[h.mode][0]}"[:42])
        if h.mode in self.shown:
            k = self.shown.index(h.mode)
            self.lb.selection_clear(0, "end")
            self.lb.selection_set(k)
            self.lb.see(k)

    def pick(self, _e=None):
        sel = self.lb.curselection()
        if sel:
            self.hud.set_mode(self.shown[sel[0]], from_list=True)
            self.now.config(text=f"{self.hud.mode + 1}/{len(MODES)}  {MODES[self.hud.mode][0]}"[:42])

    def draw_preview(self, clock, bright):
        n = len(self.pleds)
        for k, item in enumerate(self.pleds):
            self.prev.itemconfigure(item, fill=led_color(self.hud.mode, k, n, clock, bright))

    def close(self):
        self.hud.opts = None
        self.destroy()


class HUD(tk.Tk):
    def __init__(self):
        super().__init__()
        st = load_settings()
        self.title(TITLE)
        self.overrideredirect(True)
        self.configure(bg=BG)
        self.c = tk.Canvas(self, bg=BG, highlightthickness=0)
        self.c.pack()
        self.cache, self.alive, self.err_shown, self.opts = {}, True, False, None
        self.sensors = Sensors()
        self.mode = setting(st, "mode", DEFAULT_MODE, 0, len(MODES) - 1)
        self.v_speed = tk.DoubleVar(value=setting(st, "speed", 1.0, 0.2, 4.0))
        self.v_bright = tk.IntVar(value=setting(st, "bright", 100, 10, 100))
        self.v_rgb = tk.BooleanVar(value=setting(st, "rgb", True))
        self.v_t_border = tk.BooleanVar(value=setting(st, "border", True))
        self.v_t_title = tk.BooleanVar(value=setting(st, "title", True))
        self.v_t_bars = tk.BooleanVar(value=setting(st, "bars", False))
        self.v_auto = tk.BooleanVar(value=setting(st, "auto", False))
        self.v_auto_s = tk.IntVar(value=setting(st, "auto_s", 15, 3, 120))
        layout = st.get("layout") if st.get("layout") in LAYOUTS else "tiny"
        self.v_layout = tk.StringVar(value=layout)
        self.v_alpha = tk.IntVar(value=setting(st, "alpha", 92, 30, 100))
        self.v_ms = tk.IntVar(value=setting(st, "ms", 1, 1, 100))
        self.v_top = tk.BooleanVar(value=setting(st, "top", True))
        self.build_menu()
        self.build_layout(layout)
        sw, sh = self.winfo_screenwidth(), self.winfo_screenheight()
        x = setting(st, "x", sw - self.w - 16, 0, max(0, sw - self.w))
        y = setting(st, "y", sh - self.h - 70, 0, max(0, sh - self.h))
        self.geometry(f"+{x}+{y}")
        self.apply_alpha()
        self.apply_top()
        self.set_rate()
        c = self.c
        c.bind("<ButtonPress-1>", self.press)
        c.bind("<B1-Motion>", self.drag)
        c.bind("<Double-Button-1>", lambda e: self.open_options())
        for seq in ("<Button-3>", "<Button-2>"):
            c.bind(seq, lambda e: self.menu.tk_popup(e.x_root, e.y_root))
        self.bind("<Escape>", lambda e: self.close())
        self.bind("<Left>", lambda e: self.step_mode(-1))
        self.bind("<Right>", lambda e: self.step_mode(1))

        now = time.perf_counter()
        self.last = self.fps_t0 = self.hist_t = self.rgb_t = self.auto_t = now
        self.clock, self.frames, self.fps = 0.0, 0, 0.0
        self.d_cpu = self.d_gpu = self.d_fps = 0.0
        self.h_cpu, self.h_gpu, self.h_fps = (deque(maxlen=60) for _ in range(3))
        self.after(1, self.tick)

    # -- layouts --
    def build_layout(self, name):
        L = LAYOUTS[name]
        self.layout, self.w, self.h = name, L["w"], L["h"]
        c = self.c
        c.delete("all")
        self.cache.clear()
        c.configure(width=self.w, height=self.h)
        self.geometry(f"{self.w}x{self.h}")
        w, h = self.w, self.h
        self.leds = [c.create_rectangle(x - 2, y - 2, x + 2, y + 2, fill=DIM, outline="")
                     for x, y in perimeter_points(w, h, L["step"])]
        self.title_item = self.foot = None
        if name == "full":
            self.title_item = c.create_text(16, 11, anchor="nw", text=TITLE, fill=CYAN, font=(FONT, 13, "bold"))
            c.create_line(10, 32, w - 10, 32, fill=DIM)
            self.cpu_m = Meter(self, 38, "CPU", load_segment)
            self.gpu_m = Meter(self, 106, "GPU", load_segment)
            self.fps_m = Meter(self, 174, "FPS", fps_segment)
            self.foot = c.create_text(w // 2, h - 12, text="", fill=MUTED, font=(FONT, 8))
            icons = (w - 56, 19, w - 24, 19)
        elif name == "tiny":
            self.title_item = c.create_text(10, 6, anchor="nw", text=TITLE, fill=CYAN, font=(FONT, 8, "bold"))
            self.cpu_m = TinyMeter(self, 10, 17, "CPU", load_segment)
            self.gpu_m = TinyMeter(self, 86, 17, "GPU", load_segment)
            self.fps_m = TinyMeter(self, 162, 17, "FPS", fps_segment)
            icons = (w - 38, 11, w - 16, 10)
        else:
            self.cpu_m = MicroMeter(self, 10, 6, "CPU")
            self.gpu_m = MicroMeter(self, 94, 6, "GPU")
            self.fps_m = MicroMeter(self, 178, 6, "FPS")
            icons = (w - 38, 13, w - 16, 6)
        ix, iy, xs, ys = icons
        c.create_rectangle(ix - 4, iy - 6, ix + 14, iy + 8, fill=BG, outline="", tags="opts")
        for k in (-3, 0, 3):
            c.create_line(ix, iy + k, ix + 10, iy + k, fill=MUTED, width=1, tags="opts")
        c.create_text(xs, ys, anchor="nw", text="X", fill=MUTED, font=(FONT, 9, "bold"), tags="close")
        c.tag_bind("close", "<Button-1>", lambda e: self.close())
        c.tag_bind("opts", "<Button-1>", lambda e: self.open_options())
        self.set_rate()

    def apply_layout(self):
        if self.v_layout.get() != self.layout:
            self.build_layout(self.v_layout.get())

    # -- menu / window --
    def build_menu(self):
        m = self.menu = tk.Menu(self, tearoff=0)
        size, speed, alpha = (tk.Menu(m, tearoff=0) for _ in range(3))
        for name in LAYOUTS:
            size.add_radiobutton(label=name.title(), value=name, variable=self.v_layout,
                                 command=self.apply_layout)
        for label, ms in RATES:
            speed.add_radiobutton(label=label, value=ms, variable=self.v_ms, command=self.set_rate)
        speed.add_separator()
        speed.add_command(label="Match my display's refresh rate", command=self.match_display)
        for label, pct in ALPHAS:
            alpha.add_radiobutton(label=label, value=pct, variable=self.v_alpha, command=self.apply_alpha)
        m.add_command(label="Options...", command=self.open_options)
        m.add_separator()
        m.add_command(label="Next RGB mode", command=lambda: self.step_mode(1))
        m.add_command(label="Previous RGB mode", command=lambda: self.step_mode(-1))
        m.add_command(label="Random RGB mode", command=self.random_mode)
        m.add_checkbutton(label="RGB lighting", variable=self.v_rgb)
        m.add_separator()
        m.add_cascade(label="Size", menu=size)
        m.add_cascade(label="Update speed", menu=speed)
        m.add_cascade(label="Opacity", menu=alpha)
        m.add_checkbutton(label="Always on top", variable=self.v_top, command=self.apply_top)
        m.add_separator()
        m.add_command(label="Quit", command=self.close)

    def open_options(self):
        if self.opts is not None:
            try:
                self.opts.lift()
                return
            except tk.TclError:
                self.opts = None
        self.opts = Options(self)

    def set_mode(self, idx, from_list=False):
        self.mode = idx % len(MODES)
        self.auto_t = time.perf_counter()
        if self.opts is not None and not from_list:
            self.opts.sync()

    def step_mode(self, d):
        self.set_mode(self.mode + d)

    def random_mode(self):
        self.set_mode(random.randrange(len(MODES)))

    def safe_attr(self, name, value):
        try:
            self.attributes(name, value)
        except tk.TclError:
            pass

    def apply_alpha(self):
        self.safe_attr("-alpha", self.v_alpha.get() / 100)

    def apply_top(self):
        self.safe_attr("-topmost", self.v_top.get())

    def set_rate(self):
        self.delay = max(1, int(self.v_ms.get()))
        if self.foot is not None:
            self.upd(self.foot, text=f"UI loop {self.delay} ms  |  double-click: options")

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

    def save_settings(self):
        d = {"mode": self.mode, "speed": self.v_speed.get(), "bright": self.v_bright.get(),
             "rgb": self.v_rgb.get(), "border": self.v_t_border.get(), "title": self.v_t_title.get(),
             "bars": self.v_t_bars.get(), "auto": self.v_auto.get(), "auto_s": self.v_auto_s.get(),
             "layout": self.layout, "alpha": self.v_alpha.get(), "ms": self.v_ms.get(),
             "top": self.v_top.get(), "x": self.winfo_x(), "y": self.winfo_y()}
        try:
            with open(SETTINGS_FILE, "w", encoding="utf-8") as fh:
                json.dump(d, fh, indent=1)
        except Exception:
            pass

    def close(self):
        if not self.alive:
            return
        self.alive = False
        self.sensors.running = False
        self.save_settings()
        self.destroy()

    def upd(self, item, **kw):
        """itemconfigure, but only for options that actually changed (keeps 1 ms loops cheap)."""
        changed = {k: v for k, v in kw.items() if self.cache.get((item, k)) != v}
        if changed:
            for k, v in changed.items():
                self.cache[(item, k)] = v
            self.c.itemconfigure(item, **changed)

    # -- RGB lighting --
    def rgb_tick(self, now):
        dt, self.rgb_t = now - self.rgb_t, now
        self.clock += dt * self.v_speed.get()
        bright = self.v_bright.get() / 100
        n = len(self.leds)
        if self.v_auto.get() and now - self.auto_t > self.v_auto_s.get():
            self.random_mode()
        _, ei, pi = MODES[self.mode]
        pal = PAL_RGB[pi]
        on = self.v_rgb.get()
        for i, led in enumerate(self.leds):
            if on and self.v_t_border.get():
                col = led_color(self.mode, i, n, self.clock, bright)
            else:
                col = "#006e78" if not on else DIM
            self.upd(led, fill=col)
        if self.title_item is not None:
            lit = on and self.v_t_title.get()
            self.upd(self.title_item, fill=rgb_hex(pal_at(pal, self.clock * 0.1), bright) if lit else CYAN)
        for m in (self.cpu_m, self.gpu_m, self.fps_m):
            if m.colors is None:
                continue
            if on and self.v_t_bars.get():
                m.colors = [rgb_hex(pal_at(pal, k / m.N + self.clock * 0.1), bright) for k in range(m.N)]
            else:
                m.colors = list(m.base)
        if self.opts is not None:
            self.opts.draw_preview(self.clock, bright)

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

        if now - self.hist_t >= 0.1:                  # sparklines (full layout only) tick at 10 Hz
            self.hist_t = now
            self.h_cpu.append(cpu or 0.0)
            self.h_gpu.append(gpu or 0.0)
            self.h_fps.append(self.fps)
            if self.layout == "full":
                self.cpu_m.draw_spark(self.h_cpu, 100, load_color(self.d_cpu))
                self.gpu_m.draw_spark(self.h_gpu, 100, load_color(self.d_gpu))
                self.fps_m.draw_spark(self.h_fps, max(60.0, max(self.h_fps) * 1.1), fps_color(self.d_fps))

        if now - self.rgb_t >= 0.033:                 # RGB lights refresh at ~30 Hz
            self.rgb_tick(now)


if __name__ == "__main__":
    try:
        hud = HUD()
    except tk.TclError as e:
        sys.exit(f"Could not open a window: {e}\n"
                 "Run this on a computer with a desktop, not a headless server or online notebook.")
    hud.mainloop()
