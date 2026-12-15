"""XZAME V1.1 - tiny always-on-top neon overlay: CPU %, GPU % and FPS.

Run:  python gamer_hud.py          (pure standard library - nothing to install)
Controls: drag to move | right-click or the = icon for options | Esc or the X to close
XZAME Menu (double-click): Home, Lights (384 RGB modes), Wallpaper (16 built-in + your PNG/GIF),
         Themes (VRChat / Fortnite / Geometry Dash look-alikes) and Tools (stats, alerts, break
         reminder, CSV recorder, profiles). Your choices are saved next to this script.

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
import getpass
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
    from tkinter import filedialog, messagebox
    from tkinter import font as tkfont
except ImportError:
    sys.exit("This app needs tkinter, which isn't installed.\n"
             "  Ubuntu/Debian: sudo apt install python3-tk\n"
             "  Fedora:        sudo dnf install python3-tkinter\n"
             "  macOS (brew):  brew install python-tk\n"
             "  Windows:       re-run the Python installer and tick 'tcl/tk and IDLE'")

# ---------- look ----------
TITLE = "XZAME V1.2"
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
        self.button(right, "Open XZAME Menu...", hud.open_menu).pack(anchor="w", pady=(4, 0))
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


# ---------- themes: look-alikes of the VRChat / Fortnite / Geometry Dash menus ----------
# (The games' real fonts and artwork are proprietary, so these use matching colours, shapes and
#  button styles. If you already have their fonts installed they are picked up automatically.)
THEMES = {
    "VRChat": dict(
        fonts=["Noto Sans", "Open Sans", "Segoe UI", "SF Pro Text", "Lato", "Helvetica Neue", "DejaVu Sans",
               "Helvetica"],
        shape="round", tabs="bottom", frame="vrchat", radius=8, bold=False, italic=False, upper=False,
        outline=False,
        bg="#101a22", panel="#1b262c", panel2="#20303a", btn="#1c3b44", btn_hi="#25505b",
        btn_edge="#2f7f8c", btn_edge_hi="#52c0cc",
        accent="#38aab2", on_accent="#08262b", text="#e4eef0", muted="#7fa6ae", edge="#2b3b43",
        header="#242f35", body="#171f24", tile="#1c3b44", tile_hi="#25505b", tile_edge="#2f7f8c",
        tile_edge_hi="#52c0cc", card="#212c32", card_edge="#33444c", nav="#0f2026", nav_hi="#173039",
        nav_active="#2f9ea5", heading="#44a5b0", title_text="#c9d1d5", dot_blue="#3db5f5",
        dot_orange="#f5863a",
        hud_bg="#172025", hud_dim="#26363d", hud_text="#e4eef0", hud_muted="#7fa6ae",
        hud_title="#4db3bd", hud_label="#79cdd5", wall="Jellyfish",
        blurb="Dark glass panels, teal-bordered tiles, a bottom icon bar and an ocean backdrop."),
    "Fortnite": dict(
        fonts=["Burbank Big Condensed", "Burbank Big Regular", "Impact", "Haettenschweiler",
               "Arial Narrow", "Helvetica Neue", "Helvetica"],
        shape="slant", tabs="top", bold=True, italic=True, upper=True, outline=False,
        bg="#0a2a9a", panel="#0b1f66", panel2="#12308f", btn="#1b46c4", btn_hi="#2f66ff",
        accent="#ffe600", on_accent="#101010", text="#ffffff", muted="#a9c0ff", edge="#4a86ff",
        hud_bg="#07124a", hud_dim="#13287a", hud_text="#ffffff", hud_muted="#a9c0ff",
        hud_title="#ffe600", hud_label="#00b7ff", wall="Sunburst",
        blurb="Bold slanted buttons, a blue lobby background and yellow highlights."),
    "Geometry Dash": dict(
        fonts=["Pusab", "Arial Rounded MT Bold", "Trebuchet MS", "Verdana", "Helvetica"],
        shape="chunky", tabs="top", bold=True, italic=False, upper=False, outline=True,
        bg="#0b5fe0", panel="#0a3f9e", panel2="#1058c8", btn="#2a7be8", btn_hi="#4a96ff",
        accent="#46e046", on_accent="#ffffff", text="#ffffff", muted="#cfe2ff", edge="#000000",
        hud_bg="#0a3f9e", hud_dim="#0a2f75", hud_text="#ffffff", hud_muted="#cfe2ff",
        hud_title="#ffd23f", hud_label="#46e046", wall="Checker",
        blurb="Chunky black-outlined buttons and big outlined text on bright blue tiles."),
}
THEME_ORDER = list(THEMES)


def pick_font(root, candidates):
    try:
        have = {f.lower() for f in tkfont.families(root)}
    except Exception:
        have = set()
    for f in candidates:
        if f.lower() in have:
            return f
    return candidates[-1]


def hx(col):
    return tuple(int(col[k:k + 2], 16) for k in (1, 3, 5))


def mix(a, b, t):
    ra, rb = hx(a), hx(b)
    return "#%02x%02x%02x" % tuple(int(ra[i] + (rb[i] - ra[i]) * t) for i in range(3))


def shade(col, d):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(v * d))) for v in hx(col))


class Skin:
    """Draws buttons, panels, toggles, sliders and text in one theme's style on a canvas."""

    def __init__(self, name, family):
        self.name, self.t, self.family = name, THEMES[name], family
        self.shape = self.t["shape"]

    def font(self, size, bold=None):
        b = self.t["bold"] if bold is None else bold
        style = " ".join(s for s, on in (("bold", b), ("italic", self.t["italic"])) if on)
        return (self.family, size, style) if style else (self.family, size)

    def text(self, c, x, y, s, size=11, color=None, anchor="w", bold=None, tags="ui", upper=True, width=0):
        t = self.t
        s = s.upper() if (t["upper"] and upper) else s
        f, kw = self.font(size, bold), ({"width": width} if width else {})
        if t["outline"]:                                    # Geometry Dash: thick black outline
            o = max(1, size // 8 + 1)
            for dx, dy in ((-o, 0), (o, 0), (0, -o), (0, o), (-o, -o), (o, o), (-o, o), (o, -o)):
                c.create_text(x + dx, y + dy, text=s, fill="#000000", font=f, anchor=anchor, tags=tags, **kw)
        return c.create_text(x, y, text=s, fill=color or t["text"], font=f, anchor=anchor, tags=tags, **kw)

    def poly(self, c, box, fill, outline="", width=1, cut=False, r=None, tags="ui"):
        x0, y0, x1, y1 = box
        if self.shape == "slant" and not cut:
            k = (y1 - y0) * 0.28
            pts, smooth = [x0 + k, y0, x1, y0, x1 - k, y1, x0, y1], False
        elif self.shape == "slant":
            k = 14
            pts, smooth = [x0 + k, y0, x1, y0, x1, y1 - k, x1 - k, y1, x0, y1, x0, y0 + k], False
        else:
            r = min(r if r is not None else self.t.get("radius", 14 if self.shape == "round" else 9),
                    (x1 - x0) / 2, (y1 - y0) / 2)
            pts = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1, x1 - r, y1,
                   x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
            smooth = True
        return c.create_polygon(pts, fill=fill, outline=outline, width=width, smooth=smooth, tags=tags)

    def panel(self, c, box, strong=False):
        t = self.t
        fill = t["panel2"] if strong else t["panel"]
        self.poly(c, box, fill, outline=t["edge"], width=3 if self.shape == "chunky" else 1,
                  cut=True, r=self.t.get("radius", 16))

    def button(self, c, box, label, state="normal", kind="normal", size=None):
        t, (x0, y0, x1, y1) = self.t, box
        size = size or max(9, int((y1 - y0) * 0.36))
        on = state == "active" or kind == "primary"
        hot = state == "hover"
        base = t["accent"] if on else (t["btn_hi"] if hot else t["btn"])
        txt = t["on_accent"] if on else t["text"]
        if self.shape == "round":
            edge = t.get("btn_edge")
            if edge and not on:
                self.poly(c, box, base, outline=t["btn_edge_hi"] if hot else edge, width=2)
            else:
                self.poly(c, box, base)
        elif self.shape == "slant":
            self.poly(c, (x0 + 3, y0 + 3, x1 + 3, y1 + 3), "#050f3a")           # drop shadow
            self.poly(c, box, base, outline="#ffffff" if hot else t["edge"], width=2 if hot else 1)
            self.poly(c, (x0 + 6, y0 + 2, x1 - 4, y0 + (y1 - y0) * 0.42), mix(base, "#ffffff", 0.18))
        else:
            self.poly(c, box, shade(base, 0.7), outline="#000000", width=3)
            self.poly(c, (x0 + 3, y0 + 3, x1 - 3, y0 + (y1 - y0) * 0.55), mix(base, "#ffffff", 0.3))
        self.text(c, (x0 + x1) / 2, (y0 + y1) / 2, label, size, txt, "center")

    def tab(self, c, box, label, active, hot):
        t, (x0, y0, x1, y1) = self.t, box
        if self.shape == "chunky":
            return self.button(c, box, label, "active" if active else ("hover" if hot else "normal"))
        if active:
            self.poly(c, box, t["accent"])
            self.text(c, (x0 + x1) / 2, (y0 + y1) / 2, label, 12, t["on_accent"], "center")
        else:
            if hot:
                self.poly(c, box, t["panel2"])
            self.text(c, (x0 + x1) / 2, (y0 + y1) / 2, label, 12, t["text"] if hot else t["muted"], "center")

    def toggle(self, c, x, y, on):
        t = self.t
        box = (x, y - 13, x + 48, y + 13)
        if self.shape == "round":
            self.poly(c, box, t["accent"] if on else t["btn"], r=13)
            kx = x + 36 if on else x + 12
            c.create_oval(kx - 9, y - 9, kx + 9, y + 9, fill="#ffffff", outline="", tags="ui")
        else:
            self.poly(c, box, t["accent"] if on else t["panel2"], outline="#000000" if self.shape == "chunky" else t["edge"],
                      width=3 if self.shape == "chunky" else 1, r=7)
            if on:
                c.create_line(x + 12, y, x + 21, y + 8, x + 37, y - 8, fill=t["on_accent"],
                              width=4, tags="ui")
        return box

    def slider(self, c, x0, x1, y, frac):
        t = self.t
        frac = max(0.0, min(1.0, frac))
        kx = x0 + (x1 - x0) * frac
        self.poly(c, (x0, y - 4, x1, y + 4), t["btn"], r=4, tags="ui") if self.shape != "slant" else \
            c.create_rectangle(x0, y - 3, x1, y + 3, fill=t["btn"], outline="", tags="ui")
        if kx > x0 + 2:
            c.create_rectangle(x0, y - 3, kx, y + 3, fill=t["accent"], outline="", tags="ui")
        if self.shape == "round":
            c.create_oval(kx - 9, y - 9, kx + 9, y + 9, fill="#ffffff", outline="", tags="ui")
        elif self.shape == "slant":
            c.create_polygon(kx - 5, y - 11, kx + 9, y - 11, kx + 5, y + 11, kx - 9, y + 11,
                             fill=t["accent"], outline="#ffffff", tags="ui")
        else:
            self.poly(c, (kx - 9, y - 10, kx + 9, y + 10), t["accent"], outline="#000000", width=3, r=5)
        return (x0 - 10, y - 14, x1 + 10, y + 14)

    def bar(self, c, box, frac, color):
        t, (x0, y0, x1, y1) = self.t, box
        self.poly(c, box, shade(t["panel"], 0.6) if self.shape != "round" else t["btn"],
                  outline="#000000" if self.shape == "chunky" else "", width=2, r=(y1 - y0) / 2)
        frac = max(0.0, min(1.0, frac))
        if frac > 0.02:
            self.poly(c, (x0, y0, x0 + (x1 - x0) * frac, y1), color, r=(y1 - y0) / 2)


# ---------- wallpapers: 16 procedural ones (no files needed) + your own PNG/GIF ----------
def vgrad(c, w, h, stops, dim, steps=40, tag="wall"):
    for k in range(steps):
        seg = k / (steps - 1) * (len(stops) - 1)
        i = min(int(seg), len(stops) - 2)
        col = shade(mix(stops[i], stops[i + 1], seg - i), dim)
        c.create_rectangle(0, int(h * k / steps), w, int(h * (k + 1) / steps) + 1, fill=col, outline="", tags=tag)


def _wave(w, y, amp, freq, phase, step=24):
    return [(x, y + amp * math.sin(x / freq + phase)) for x in range(0, w + step, step)]


def wp_aurora(c, w, h, d):
    vgrad(c, w, h, ["#050b1a", "#0b2a3a", "#0e3b4a"], d)
    for k, col in enumerate(["#1fd3a8", "#35d0d8", "#7b5cff", "#2fa3ff"]):
        top = _wave(w, h * (0.22 + 0.1 * k), 38, 110, k * 1.7)
        bot = [(x, y + 70) for x, y in reversed(top)]
        pts = [v for p in top + bot for v in p]
        c.create_polygon(pts, fill=shade(mix("#0b2a3a", col, 0.55), d), outline="", smooth=True, tags="wall")


def wp_synthwave(c, w, h, d):
    vgrad(c, w, int(h * 0.62), ["#1a0b3a", "#7a1fa2", "#ff4f9a", "#ffb15c"], d)
    c.create_rectangle(0, int(h * 0.62), w, h, fill=shade("#14052e", d), outline="", tags="wall")
    cx, cy = w / 2, h * 0.5
    c.create_oval(cx - 100, cy - 100, cx + 100, cy + 100, fill=shade("#ffd34d", d), outline="", tags="wall")
    for k in range(5):
        y = cy + 10 + k * 18
        c.create_rectangle(cx - 100, y, cx + 100, y + 3 + k * 2, fill=shade("#7a1fa2", d), outline="", tags="wall")
    hz = h * 0.62
    for i in range(-14, 15):
        c.create_line(cx + i * 18, hz, cx + i * 130, h, fill=shade("#ff4f9a", d * 0.8), tags="wall")
    for k in range(1, 9):
        y = hz + (h - hz) * (k / 8) ** 2
        c.create_line(0, y, w, y, fill=shade("#ff4f9a", d * 0.8), tags="wall")


def wp_stars(c, w, h, d):
    vgrad(c, w, h, ["#02030a", "#0a0f2a"], d)
    rng = random.Random(7)
    for _ in range(190):
        x, y, r = rng.randrange(w), rng.randrange(h), rng.choice((1, 1, 1, 2, 2, 3))
        c.create_oval(x, y, x + r, y + r, fill=shade(rng.choice(("#ffffff", "#bcd2ff", "#ffe9b0")), d),
                      outline="", tags="wall")


def wp_sunset(c, w, h, d):
    vgrad(c, w, h, ["#2b1055", "#d53369", "#ff9a3c"], d)
    for k, col in enumerate(["#5b2a86", "#3a1c5e", "#21103d"]):
        top = _wave(w, h * (0.62 + 0.1 * k), 26 + 8 * k, 140 - 20 * k, k * 2.3)
        pts = [v for p in top for v in p] + [w, h, 0, h]
        c.create_polygon(pts, fill=shade(col, d), outline="", smooth=False, tags="wall")


def wp_ocean(c, w, h, d):
    vgrad(c, w, h, ["#021a3a", "#04408a", "#0a86c8", "#2fd0e8"], d)
    for k in range(9):
        pts = [v for p in _wave(w, h * (0.15 + k * 0.1), 14, 70 + k * 6, k) for v in p]
        c.create_line(pts, fill=shade("#9be8ff", d * 0.55), smooth=True, width=2, tags="wall")
    rng = random.Random(3)
    for _ in range(26):
        x, y, r = rng.randrange(w), rng.randrange(h), rng.randrange(3, 11)
        c.create_oval(x, y, x + r, y + r, outline=shade("#bff3ff", d * 0.7), tags="wall")


def wp_matrix(c, w, h, d):
    c.create_rectangle(0, 0, w, h, fill="#020a04", outline="", tags="wall")
    rng = random.Random(11)
    for col in range(0, w, 22):
        for k in range(10):
            fade = (k + 1) / 10
            c.create_text(col + 8, 12 + (rng.randrange(0, h // 16) + k) * 16 % h, text=rng.choice("01{}<>/+=#"),
                          fill=shade("#27ff6a", fade * d * 0.9), font=("Courier", 11, "bold"), tags="wall")


def wp_hex(c, w, h, d):
    c.create_rectangle(0, 0, w, h, fill=shade("#0d1420", d), outline="", tags="wall")
    rng, s = random.Random(5), 36
    for row in range(-1, int(h / (s * 0.87)) + 2):
        for col in range(-1, int(w / (s * 1.5)) + 2):
            cx = col * s * 1.5
            cy = row * s * 1.74 + (s * 0.87 if col % 2 else 0)
            pts = [(cx + s * math.cos(math.pi / 3 * k), cy + s * math.sin(math.pi / 3 * k)) for k in range(6)]
            fill = shade("#1f6f8f", d * 0.7) if rng.random() < 0.1 else shade("#101a2a", d)
            c.create_polygon([v for p in pts for v in p], fill=fill, outline=shade("#1d3552", d), tags="wall")


def wp_checker(c, w, h, d):
    for r in range(0, h, 48):
        for k in range(0, w, 48):
            col = "#1568f0" if (r // 48 + k // 48) % 2 else "#0f58d4"
            c.create_rectangle(k, r, k + 48, r + 48, fill=shade(col, d), outline=shade("#0a46aa", d), tags="wall")


def wp_stripes(c, w, h, d):
    c.create_rectangle(0, 0, w, h, fill=shade("#1b1f3b", d), outline="", tags="wall")
    for k in range(-h, w, 70):
        c.create_polygon(k, h, k + 36, h, k + 36 + h, 0, k + h, 0, fill=shade("#272d5c", d), outline="", tags="wall")


def wp_circuit(c, w, h, d):
    c.create_rectangle(0, 0, w, h, fill=shade("#06130f", d), outline="", tags="wall")
    rng = random.Random(21)
    for _ in range(46):
        x, y = rng.randrange(0, w, 20), rng.randrange(0, h, 20)
        pts = [x, y]
        for _ in range(rng.randrange(2, 5)):
            x += rng.choice((-1, 1)) * rng.randrange(40, 140) * rng.choice((1, 0))
            y += rng.choice((-1, 1)) * rng.randrange(40, 140) * (1 if x == pts[-2] else rng.choice((1, 0)))
            pts += [x, y]
        c.create_line(pts, fill=shade("#0f6b4a", d), width=2, tags="wall")
        c.create_oval(x - 4, y - 4, x + 4, y + 4, fill=shade("#2cff9a", d), outline="", tags="wall")


def wp_nebula(c, w, h, d):
    c.create_rectangle(0, 0, w, h, fill=shade("#05030f", d), outline="", tags="wall")
    rng = random.Random(9)
    for col in ("#7b2ff7", "#ff2bd6", "#00d4ff", "#3a1c8e"):
        cx, cy = rng.randrange(w), rng.randrange(h)
        for k in range(12, 0, -1):
            r = k * 22
            c.create_oval(cx - r, cy - r, cx + r, cy + r, fill=shade(mix("#05030f", col, 0.5 * (1 - k / 12) + 0.04), d),
                          outline="", tags="wall")


def wp_waves(c, w, h, d):
    vgrad(c, w, h, ["#0b1f44", "#12386e"], d)
    for k, col in enumerate(["#1c5aa6", "#2478c8", "#2f9be0", "#59c2f0", "#9be4fa"]):
        top = _wave(w, h * (0.42 + 0.11 * k), 22, 90 - k * 6, k * 1.3)
        c.create_polygon([v for p in top for v in p] + [w, h, 0, h], fill=shade(col, d), outline="",
                         smooth=True, tags="wall")


def wp_confetti(c, w, h, d):
    c.create_rectangle(0, 0, w, h, fill=shade("#1a1038", d), outline="", tags="wall")
    rng = random.Random(13)
    for _ in range(230):
        x, y, s = rng.randrange(w), rng.randrange(h), rng.randrange(4, 12)
        col = shade(rng.choice(["#ff4f9a", "#ffd34d", "#35d0d8", "#7b5cff", "#46e046", "#ff8a1f"]), d)
        (c.create_oval if rng.random() < 0.4 else c.create_rectangle)(x, y, x + s, y + s, fill=col, outline="", tags="wall")


def wp_grid(c, w, h, d):
    c.create_rectangle(0, 0, w, h, fill=shade("#05050f", d), outline="", tags="wall")
    for k, x in enumerate(range(0, w + 1, 40)):
        c.create_line(x, 0, x, h, fill=shade("#00e5ff" if k % 4 == 0 else "#123a58", d * 0.8), tags="wall")
    for k, y in enumerate(range(0, h + 1, 40)):
        c.create_line(0, y, w, y, fill=shade("#00e5ff" if k % 4 == 0 else "#123a58", d * 0.8), tags="wall")


def wp_sunburst(c, w, h, d):
    vgrad(c, w, h, ["#0b3fd1", "#5b1fbf"], d)
    cx, cy, n = w / 2, h * 0.55, 28
    for k in range(0, n, 2):
        a0, a1 = TAU * k / n, TAU * (k + 1) / n
        c.create_polygon(cx, cy, cx + 1200 * math.cos(a0), cy + 1200 * math.sin(a0),
                         cx + 1200 * math.cos(a1), cy + 1200 * math.sin(a1),
                         fill=shade("#2a6cff", d * 0.9), outline="", tags="wall")
    c.create_oval(cx - 90, cy - 90, cx + 90, cy + 90, fill=shade("#7fb2ff", d), outline="", tags="wall")


def wp_plasma(c, w, h, d):
    cols, rows = 30, 20
    cw, ch = w / cols + 1, h / rows + 1
    for r in range(rows):
        for k in range(cols):
            v = math.sin(k / 3.0) + math.sin(r / 2.5) + math.sin((k + r) / 4.0) + math.sin(math.hypot(k - 15, r - 10) / 2.0)
            t = (v + 4) / 8
            col = mix(mix("#2a0a6a", "#ff2bd6", t), "#35d0d8", max(0.0, t - 0.5) * 2)
            c.create_rectangle(k * cw - 1, r * ch - 1, (k + 1) * cw, (r + 1) * ch, fill=shade(col, d), outline="", tags="wall")


def wp_jellyfish(c, w, h, d):
    vgrad(c, w, h, ["#52b8e8", "#2a86d0", "#0d4a9a", "#06275f"], d)
    rng = random.Random(17)
    for k in range(16):
        x, y, r = rng.randrange(40, w - 40), rng.randrange(int(h * 0.08), int(h * 0.78)), rng.randrange(16, 42)
        dome = shade(mix("#2a86d0", "#d9c4ff", rng.random() * 0.5), d)
        glow = shade(mix("#0d4a9a", "#ffb0e0", rng.random() * 0.4), d)
        for t_ in range(6):
            tx = x - r * 0.7 + t_ * r * 0.28
            pts = []
            for sgm in range(7):
                pts += [tx + 5 * math.sin(sgm * 0.9 + k + t_), y + r * 0.4 + sgm * r * 0.35]
            c.create_line(pts, fill=glow, width=2, smooth=True, tags="wall")
        c.create_oval(x - r, y - r * 0.8, x + r, y + r * 0.5, fill=dome, outline="", tags="wall")
        c.create_oval(x - r * 0.6, y - r * 0.6, x + r * 0.6, y + r * 0.2, fill=shade(mix(dome, "#ffffff", 0.25), d),
                      outline="", tags="wall")


WALLPAPERS = [
    ("Aurora", wp_aurora, ("#050b1a", "#1fd3a8", "#7b5cff")),
    ("Synthwave", wp_synthwave, ("#7a1fa2", "#ff4f9a", "#ffb15c")),
    ("Starfield", wp_stars, ("#02030a", "#0a0f2a", "#ffffff")),
    ("Sunset Hills", wp_sunset, ("#2b1055", "#d53369", "#ff9a3c")),
    ("Deep Ocean", wp_ocean, ("#021a3a", "#0a86c8", "#2fd0e8")),
    ("Matrix", wp_matrix, ("#020a04", "#0b5a24", "#27ff6a")),
    ("Hex Grid", wp_hex, ("#0d1420", "#1d3552", "#1f6f8f")),
    ("Checker", wp_checker, ("#0f58d4", "#1568f0", "#0a46aa")),
    ("Stripes", wp_stripes, ("#1b1f3b", "#272d5c", "#1b1f3b")),
    ("Circuit", wp_circuit, ("#06130f", "#0f6b4a", "#2cff9a")),
    ("Nebula", wp_nebula, ("#05030f", "#7b2ff7", "#ff2bd6")),
    ("Waves", wp_waves, ("#12386e", "#2f9be0", "#9be4fa")),
    ("Confetti", wp_confetti, ("#1a1038", "#ff4f9a", "#ffd34d")),
    ("Neon Grid", wp_grid, ("#05050f", "#123a58", "#00e5ff")),
    ("Sunburst", wp_sunburst, ("#0b3fd1", "#2a6cff", "#5b1fbf")),
    ("Plasma", wp_plasma, ("#2a0a6a", "#ff2bd6", "#35d0d8")),
    ("Jellyfish", wp_jellyfish, ("#52b8e8", "#0d4a9a", "#06275f")),
]
WALL_INDEX = {name: i for i, (name, _, _) in enumerate(WALLPAPERS)}


def fit_factors(iw, ih, w, h):
    """Integer (zoom, subsample) pair whose ratio just covers w x h (Tk can't resize smoothly)."""
    s = max(w / max(1, iw), h / max(1, ih))
    best = None
    for a in range(1, 5):
        for b in range(1, 9):
            r = a / b
            if r >= s * 0.99 and (best is None or r < best[0] - 1e-9):
                best = (r, a, b)
    return (best[1], best[2]) if best else (4, 1)


# ---------- extra features: stats, alerts, break reminder, recorder, timer ----------
def fmt_dur(sec):
    sec = int(sec)
    h, rem = divmod(sec, 3600)
    m, s = divmod(rem, 60)
    return f"{h}h {m:02d}m {s:02d}s" if h else f"{m}m {s:02d}s"


class Session:
    def __init__(self, hud):
        self.hud = hud
        self.timer_acc, self.timer_t0 = 0.0, None
        self.alert_on, self.bell_t, self.break_t = False, 0.0, time.time()
        self.rec = self.rec_w = None
        self.rec_rows, self.rec_path, self.rec_t, self.rec_t0 = 0, "", 0.0, 0.0
        self.reset_stats()

    def reset_stats(self):
        self.t0 = time.time()
        self.cn = self.gn = self.fn = 0
        self.cpu_sum = self.gpu_sum = self.fps_sum = 0.0
        self.cpu_max = self.gpu_max = 0.0
        self.fps_min = None

    def sample(self, cpu, gpu, fps):
        h, now = self.hud, time.time()
        if cpu is not None:
            self.cn += 1
            self.cpu_sum += cpu
            self.cpu_max = max(self.cpu_max, cpu)
        if gpu is not None:
            self.gn += 1
            self.gpu_sum += gpu
            self.gpu_max = max(self.gpu_max, gpu)
        if fps > 0:
            self.fn += 1
            self.fps_sum += fps
            self.fps_min = fps if self.fps_min is None else min(self.fps_min, fps)
        hot = h.v_alert.get() and ((cpu is not None and cpu >= h.v_cpu_thr.get()) or
                                   (gpu is not None and gpu >= h.v_gpu_thr.get()))
        self.alert_on = bool(hot)
        if hot and h.v_sound.get() and now - self.bell_t > 5:
            self.bell_t = now
            h.bell()
        if not h.v_break.get():
            self.break_t = now
        elif now - self.break_t >= h.v_break_min.get() * 60:
            self.break_t = now
            h.toast(f"Take a break!  {h.v_break_min.get()} min of play.")
            if h.v_sound.get():
                h.bell()
        if self.rec_w and now - self.rec_t >= 1.0:
            self.rec_t = now
            self.rec_w.writerow([f"{now - self.rec_t0:.1f}", "" if cpu is None else f"{cpu:.1f}",
                                 "" if gpu is None else f"{gpu:.1f}", f"{fps:.1f}"])
            self.rec_rows += 1
            if self.rec_rows % 5 == 0:
                self.rec.flush()

    def lines(self):
        pct = lambda s, n, mx: f"{s / n:.0f}% / {mx:.0f}%" if n else "--"
        fps = f"{self.fps_sum / self.fn:.0f} / {self.fps_min:.0f}" if self.fn else "--"
        return [("Uptime", fmt_dur(time.time() - self.t0)),
                ("CPU avg / peak", pct(self.cpu_sum, self.cn, self.cpu_max)),
                ("GPU avg / peak", pct(self.gpu_sum, self.gn, self.gpu_max)),
                ("HUD FPS avg / min", fps)]

    def timer_elapsed(self):
        return self.timer_acc + (time.time() - self.timer_t0 if self.timer_t0 else 0.0)

    def timer_toggle(self):
        if self.timer_t0:
            self.timer_acc += time.time() - self.timer_t0
            self.timer_t0 = None
        else:
            self.timer_t0 = time.time()

    def timer_reset(self):
        self.timer_acc, self.timer_t0 = 0.0, None

    def toggle_rec(self):
        if self.rec:
            return self.stop_rec()
        path = os.path.join(_base_dir(), time.strftime("xzame_session_%Y%m%d_%H%M%S.csv"))
        try:
            self.rec = open(path, "w", newline="", encoding="utf-8")
        except OSError as e:
            messagebox.showwarning("Can't record", f"Could not create the file:\n{e}")
            return
        self.rec_w = csv.writer(self.rec)
        self.rec_w.writerow(["seconds", "cpu_percent", "gpu_percent", "hud_fps"])
        self.rec_path, self.rec_rows, self.rec_t, self.rec_t0 = path, 0, 0.0, time.time()

    def stop_rec(self):
        if self.rec:
            self.rec.close()
        self.rec = self.rec_w = None


# ---------- the second menu: a themed window drawn entirely on one canvas ----------
def _user_name():
    try:
        return (getpass.getuser() or "Player").replace("_", " ").replace(".", " ").title()
    except Exception:
        return "Player"


SIZES = {"VRChat": (920, 640)}                 # the VRChat-style menu is bigger, like the real one
ICONS = ("rocket", "bulb", "picture", "planet", "gear")


class MenuWindow(tk.Toplevel):
    W, H = 780, 540
    TABS = ["Home", "Lights", "Wallpaper", "Themes", "Tools"]
    HINTS = (
        ("tab:Home", "Live CPU, GPU and FPS, recent wallpapers and game presets"),
        ("tab:Lights", "Pick from 384 RGB light modes"), ("tab:Wallpaper", "Change the menu wallpaper"),
        ("tab:Themes", "Switch between the VRChat, Fortnite and Geometry Dash looks"),
        ("tab:Tools", "Stats, alerts, break reminder, CSV recorder and profiles"),
        ("tile:", "Open the session stats"), ("banner", "Open the Lights page"),
        ("wall:more", "See every wallpaper"), ("preset:more", "Open profiles and tools"),
        ("wall:load", "Load your own PNG or GIF as the wallpaper"),
        ("size:", "Change the size of the HUD window"), ("tg:rgb", "Turn the RGB lights on or off"),
        ("tg:top", "Keep the HUD above other windows"), ("mode:", "Change the RGB light mode"),
        ("style:", "Change the animation style"), ("pal:", "Change the colour palette"),
        ("sl:speed", "How fast the lights animate"), ("sl:bright", "How bright the lights are"),
        ("sl:dim", "Dim or brighten the built-in wallpapers"), ("timer", "Session timer"),
        ("stats", "Reset the session statistics"), ("rec", "Record CPU, GPU and FPS to a CSV file"),
        ("slot:save", "Save your current settings to this slot"),
        ("slot:load", "Load the settings saved in this slot"), ("reset", "Put every setting back to default"),
        ("tg:alert", "Flash the HUD red when CPU or GPU gets too busy"),
        ("tg:break", "Pop up a reminder to take a break"), ("tg:beep", "Play a beep with alerts and reminders"),
        ("tg:slide", "Automatically change the wallpaper"), ("cpu", "CPU load that triggers the alert"),
        ("gpu", "GPU load that triggers the alert"), ("brk", "Minutes between break reminders"),
        ("slide", "Seconds between wallpaper changes"), ("shuf", "Seconds between random RGB modes"),
        ("tg:", "Switch this on or off"),
    )

    def __init__(self, hud):
        super().__init__(hud)
        self.hud, self.alive = hud, True
        self.W, self.H = SIZES.get(hud.theme, (780, 540))
        self.user, self.hint = _user_name(), ""
        self.tab, self.hits, self.hover, self.drag = 0, [], None, None
        self.last_drag, self.dirty_wall, self.slide_t, self.ticks = 0.0, False, time.time(), 0
        self.wall_img = self.wall_img_path = None
        self.preview, self.skins = [], {}
        self.title(f"{TITLE} - Menu")
        self.resizable(False, False)
        self.configure(bg="#000000")
        self.protocol("WM_DELETE_WINDOW", self.close)
        self.c = tk.Canvas(self, width=self.W, height=self.H, highlightthickness=0, bg="#000000")
        self.c.pack()
        self.c.bind("<Button-1>", self.on_press)
        self.c.bind("<B1-Motion>", self.on_drag)
        self.c.bind("<ButtonRelease-1>", self.on_release)
        self.c.bind("<Motion>", self.on_move)
        self.c.bind("<Leave>", lambda e: self.set_hover(None))
        self.restyle()
        self.after(100, self.live)

    # -- skins / wallpaper --
    def skin_for(self, name):
        if name not in self.skins:
            self.skins[name] = Skin(name, pick_font(self, THEMES[name]["fonts"]))
        return self.skins[name]

    @property
    def skin(self):
        return self.skin_for(self.hud.theme)

    def restyle(self):
        self.W, self.H = SIZES.get(self.hud.theme, (780, 540))
        self.c.configure(width=self.W, height=self.H)
        self.geometry(f"{self.W}x{self.H}")
        self.hint = ""
        self.paint_wall()
        self.render()

    def paint_wall(self):
        c, h, ok = self.c, self.hud, True
        c.delete("wall")
        if h.wall == -1:
            try:
                if self.wall_img_path != h.wall_path:
                    img = tk.PhotoImage(file=h.wall_path)
                    a, b = fit_factors(img.width(), img.height(), self.W, self.H)
                    if b > 1:
                        img = img.subsample(b, b)
                    if a > 1:
                        img = img.zoom(a, a)
                    self.wall_img, self.wall_img_path = img, h.wall_path
                c.create_image(self.W / 2, self.H / 2, image=self.wall_img, tags="wall")
            except (tk.TclError, OSError):
                ok = False
                h.wall = WALL_INDEX[THEMES[h.theme]["wall"]]
        if h.wall != -1:
            WALLPAPERS[h.wall % len(WALLPAPERS)][1](c, self.W, self.H, h.v_dim.get())
        c.tag_lower("wall")
        return ok

    # -- hit testing --
    def hint_for(self, key):
        tail = key.split(":", 1)[1] if ":" in key else ""
        if key.startswith(("wcard:", "wall:")) and tail.isdigit():
            k = int(tail)
            return f"Use the {WALLPAPERS[k][0] if k < len(WALLPAPERS) else 'your own image'} wallpaper"
        if key.startswith(("preset:", "pcard:")) and tail != "more":
            return f"Apply the {tail} preset"
        if key.startswith("theme:"):
            return f"Switch to the {tail} look"
        for prefix, text in self.HINTS:
            if key.startswith(prefix):
                return text
        return ""

    def hit(self, box, cb, key, kind="btn", extra=None):
        self.hits.append((box, cb, kind, key, extra, self.hint_for(key)))

    def find(self, x, y):
        for hit in reversed(self.hits):
            b = hit[0]
            if b[0] <= x <= b[2] and b[1] <= y <= b[3]:
                return hit
        return None

    def set_hover(self, key, hint=""):
        if key != self.hover:
            self.hover, self.hint = key, hint
            self.render()

    def on_move(self, e):
        if self.drag is None:
            hit = self.find(e.x, e.y)
            self.set_hover(hit[3] if hit else None, hit[5] if hit else "")

    def slider_value(self, hit, x):
        x0, x1 = hit[4]
        return max(0.0, min(1.0, (x - x0) / (x1 - x0)))

    def on_press(self, e):
        hit = self.find(e.x, e.y)
        if not hit:
            return
        if hit[2] == "slider":
            self.drag = hit
            hit[1](self.slider_value(hit, e.x))
        else:
            hit[1]()
        self.render()

    def on_drag(self, e):
        if self.drag is None or time.time() - self.last_drag < 0.03:
            return
        self.last_drag = time.time()
        self.drag[1](self.slider_value(self.drag, e.x))
        self.render()

    def on_release(self, e):
        self.drag = None
        if self.dirty_wall:
            self.dirty_wall = False
            self.paint_wall()
        self.render()

    # -- widgets built on the skin --
    def button(self, box, label, cb, key=None, kind="normal", active=False, size=None):
        key = key or label
        state = "active" if active else ("hover" if self.hover == key else "normal")
        self.skin.button(self.c, box, label, state, kind, size)
        self.hit(box, cb, key)

    def toggle_row(self, x0, x1, y, label, var, key, cb=None):
        sk = self.skin
        sk.text(self.c, x0, y, label, 11)
        sk.toggle(self.c, x1 - 48, y, bool(var.get()))
        self.hit((x0 - 6, y - 16, x1 + 6, y + 16),
                 lambda: (var.set(not var.get()), cb() if cb else None), key)

    def stepper(self, x0, x1, y, label, value, prev_cb, next_cb, key):
        sk = self.skin
        sk.text(self.c, x0, y - 24, label, 9, sk.t["muted"])
        self.button((x0, y - 17, x0 + 34, y + 17), "<", prev_cb, key=key + ":prev", size=14)
        self.button((x1 - 34, y - 17, x1, y + 17), ">", next_cb, key=key + ":next", size=14)
        sk.text(self.c, (x0 + x1) / 2, y, value, 11, anchor="center", upper=False)

    def slider_row(self, x0, x1, y, label, frac, value_text, setter, key):
        sk = self.skin
        sk.text(self.c, x0, y - 22, label, 9, sk.t["muted"])
        sk.text(self.c, x1, y - 22, value_text, 9, sk.t["text"], "e", upper=False)
        box = sk.slider(self.c, x0, x1, y, frac)
        self.hit(box, setter, key, kind="slider", extra=(x0, x1))

    def nudge(self, var, d, lo, hi):
        var.set(max(lo, min(hi, var.get() + d)))

    # -- frame --
    def boxes(self):
        if self.skin.t["tabs"] == "top":
            return (24, 66, self.W - 24, 108), (24, 124, self.W - 24, self.H - 24)
        return (24, self.H - 62, self.W - 24, self.H - 18), (24, 70, self.W - 24, self.H - 84)

    def set_tab(self, i):
        self.tab = i

    def render(self):
        if not self.alive:
            return
        c, sk = self.c, self.skin
        t = sk.t
        c.delete("ui")
        self.hits, self.preview = [], []
        if t.get("frame") == "vrchat":
            self.render_vrchat()
            c.tag_raise("ui")
            return
        sk.text(c, 28, 34, TITLE, 22, t["accent"], bold=True, upper=False)
        sk.text(c, self.W - 92, 34, self.hud.theme, 10, t["muted"], "e", upper=False)
        self.button((self.W - 80, 16, self.W - 28, 52), "X", self.close, key="close", size=14)
        tabs, content = self.boxes()
        if t["tabs"] == "bottom":
            sk.panel(c, (tabs[0] - 6, tabs[1] - 6, tabs[2] + 6, tabs[3] + 6))
        tw = (tabs[2] - tabs[0]) / len(self.TABS)
        for i, name in enumerate(self.TABS):
            box = (tabs[0] + i * tw + 3, tabs[1], tabs[0] + (i + 1) * tw - 3, tabs[3])
            key = f"tab:{name}"
            sk.tab(c, box, name, i == self.tab, self.hover == key)
            self.hit(box, lambda i=i: self.set_tab(i), key)
        getattr(self, "draw_" + self.TABS[self.tab].lower())(content)
        c.tag_raise("ui")

    # -- VRChat-style frame (layout modelled on the real quick menu) --
    def vr_poly(self, box, fill, outline="", width=1, r=8):
        return self.skin.poly(self.c, box, fill, outline=outline, width=width, r=r)

    def icon(self, kind, cx, cy, s, col, bg):
        c = self.c
        poly = lambda pts, **kw: c.create_polygon(pts, tags="ui", outline="", **kw)
        oval = lambda x0, y0, x1, y1, **kw: c.create_oval(cx + x0 * s, cy + y0 * s, cx + x1 * s, cy + y1 * s, tags="ui", **kw)
        line = lambda *p, **kw: c.create_line(*[cx + v * s if i % 2 == 0 else cy + v * s for i, v in enumerate(p)], tags="ui", **kw)
        P = lambda *p: [cx + v * s if i % 2 == 0 else cy + v * s for i, v in enumerate(p)]
        if kind == "rocket":
            poly(P(0, -1, .5, -.2, .5, .5, -.5, .5, -.5, -.2), fill=col, smooth=True)
            poly(P(-.5, .1, -.95, .7, -.5, .5), fill=col)
            poly(P(.5, .1, .95, .7, .5, .5), fill=col)
            oval(-.2, -.25, .2, .15, fill=bg, outline="")
            poly(P(-.22, .55, .22, .55, 0, 1.0), fill=col)
        elif kind == "bulb":
            oval(-.6, -.9, .6, .3, fill=col, outline="")
            c.create_rectangle(cx - .3 * s, cy + .3 * s, cx + .3 * s, cy + .75 * s, fill=col, outline="", tags="ui")
            line(-.22, .95, .22, .95, fill=col, width=2)
        elif kind == "picture":
            self.vr_poly((cx - .9 * s, cy - .7 * s, cx + .9 * s, cy + .7 * s), "", outline=col, width=2, r=4)
            poly(P(-.7, .5, -.2, -.1, .1, .3, .35, 0, .7, .5), fill=col)
            oval(.3, -.5, .55, -.25, fill=col, outline="")
        elif kind == "planet":
            oval(-.55, -.55, .55, .55, fill=col, outline="")
            oval(-1.0, -.28, 1.0, .28, fill="", outline=col, width=2)
        elif kind == "gear":
            pts = []
            for k in range(32):
                a = math.tau * k / 32
                r = .95 if k % 4 in (0, 1) else .72
                pts += [cx + r * s * math.cos(a), cy + r * s * math.sin(a)]
            poly(pts, fill=col)
            oval(-.3, -.3, .3, .3, fill=bg, outline="")
        elif kind == "chip":
            c.create_rectangle(cx - .5 * s, cy - .5 * s, cx + .5 * s, cy + .5 * s, outline=col, width=2, tags="ui")
            c.create_rectangle(cx - .22 * s, cy - .22 * s, cx + .22 * s, cy + .22 * s, fill=col, outline="", tags="ui")
            for k in (-.25, .25):
                line(k, -.85, k, -.5, fill=col, width=2)
                line(k, .5, k, .85, fill=col, width=2)
                line(-.85, k, -.5, k, fill=col, width=2)
                line(.5, k, .85, k, fill=col, width=2)
        elif kind == "card":
            c.create_rectangle(cx - .9 * s, cy - .5 * s, cx + .9 * s, cy + .5 * s, outline=col, width=2, tags="ui")
            oval(-.4, -.3, .4, .3, fill="", outline=col, width=2)
            line(-.9, .8, .9, .8, fill=col, width=2)
        elif kind == "gauge":
            c.create_arc(cx - .9 * s, cy - .9 * s, cx + .9 * s, cy + .9 * s, start=20, extent=140, style="arc",
                         outline=col, width=3, tags="ui")
            line(0, .3, .5, -.4, fill=col, width=2)

    def wing(self, cx, cy, s, col):
        for k in range(3):
            x0 = cx - s * 0.9 + k * s * 0.5
            self.c.create_polygon(x0, cy + s * 0.4, x0 + s * 0.6, cy - s * 0.5 + k * s * 0.25, x0 + s * 0.5,
                                  cy + s * 0.1, fill=col, outline="", tags="ui")

    def render_vrchat(self):
        c, sk, h = self.c, self.skin, self.hud
        t, W, H = sk.t, self.W, self.H
        px0, py0, px1, py1 = 60, 28, W - 60, H - 120
        for sx in (24, W - 100):                                  # side panels peeking out behind
            self.vr_poly((sx, 78, sx + 76, py1 - 40), t["panel"], outline=t["edge"])
            self.wing(sx + 38, 112, 16, t["heading"])
        self.vr_poly((px0, py0, px1, py1), t["body"], outline=t["edge"])
        self.vr_poly((px0, py0, px1, py0 + 48), t["header"])
        c.create_rectangle(px0 + 1, py0 + 30, px1 - 1, py0 + 48, fill=t["header"], outline="", tags="ui")
        title = f"Hi, {self.user}" if self.tab == 0 else self.TABS[self.tab]
        sk.text(c, W / 2, py0 + 24, title, 18, t["title_text"], "center", bold=True, upper=False)
        sx0, sx1 = px1 - 34, px1 - 22                              # scrollbar (decoration)
        self.vr_poly((sx0, py0 + 60, sx1, py1 - 14), t["panel"], r=6)
        self.vr_poly((sx0, py0 + 60, sx1, py0 + 190), t["tile_edge"], r=6)
        for k in (-8, 0, 8):
            c.create_oval(px1 - 14, py0 + 250 + k - 2, px1 - 10, py0 + 250 + k + 2, fill=t["muted"], outline="", tags="ui")
        content = (px0 + 40, py0 + 62, px1 - 56, py1 - 12)
        getattr(self, "draw_" + self.TABS[self.tab].lower())(content)
        n, tw = len(self.TABS), 84                                 # bottom icon bar
        nx0 = (W - n * tw) / 2
        for i, name in enumerate(self.TABS):
            bx = nx0 + i * tw
            box = (bx + 1, py1 + 3, bx + tw - 1, py1 + 59)
            key, active = f"tab:{name}", i == self.tab
            fill = t["nav_active"] if active else (t["nav_hi"] if self.hover == key else t["nav"])
            self.vr_poly(box, fill)
            self.icon(ICONS[i], (box[0] + box[2]) / 2, (box[1] + box[3]) / 2, 13,
                      "#e9fbfc" if active else t["heading"], fill)
            self.hit(box, lambda i=i: self.set_tab(i), key)
        self.vr_poly((px0, H - 50, px1, H - 12), "#10181c")        # hint bar
        sk.text(c, px0 + 14, H - 31, self.hint or "Hover over something to see what it does", 11,
                t["title_text"], upper=False)

    def vr_tile(self, box, key, cb):
        t = self.skin.t
        hot = self.hover == key
        self.vr_poly(box, t["tile_hi"] if hot else t["tile"], outline=t["tile_edge_hi"] if hot else t["tile_edge"], width=2)
        self.hit(box, cb, key)

    def vr_card(self, box, key, cb, swatch, name, dot, status):
        t, c, sk = self.skin.t, self.c, self.skin
        x0, y0, x1, y1 = box
        hot = self.hover == key
        self.vr_poly(box, t["card"], outline=t["tile_edge_hi"] if hot else t["card_edge"], width=2)
        for s_ in range(6):
            tt = s_ / 5
            col = mix(swatch[0], swatch[1], tt * 2) if tt < 0.5 else mix(swatch[1], swatch[2], (tt - 0.5) * 2)
            c.create_rectangle(x0 + 4 + s_ * (x1 - x0 - 8) / 6, y0 + 4, x0 + 4 + (s_ + 1) * (x1 - x0 - 8) / 6 + 1,
                               y0 + 58, fill=col, outline="", tags="ui")
        sk.text(c, x0 + 8, y0 + 72, name, 10, t["text"], bold=True, upper=False)
        c.create_oval(x0 + 8, y0 + 85, x0 + 17, y0 + 94, fill=dot, outline="", tags="ui")
        sk.text(c, x0 + 22, y0 + 90, status, 9, t["heading"], upper=False)
        self.hit(box, cb, key)

    def draw_home_vrchat(self, box):
        sk, h, c = self.skin, self.hud, self.c
        t = sk.t
        x0, y0, x1, y1 = box
        bw = int((x1 - x0) * 0.60)
        hot = self.hover == "banner"                               # banner: current RGB mode
        self.vr_poly((x0, y0, x0 + bw, y0 + 116), "#1b32a0" if hot else "#14257f",
                     outline=t["tile_edge_hi"] if hot else "", width=2)
        cx, cy = x0 + bw * 0.80, y0 + 56
        for r_ in (68, 48, 28):
            c.create_oval(cx - r_, cy - r_, cx + r_, cy + r_, outline="#2e47c4", width=2, tags="ui")
        sk.text(c, x0 + 26, y0 + 38, MODES[h.mode][0], 20, "#04103a", bold=True, upper=False)
        sk.text(c, x0 + 24, y0 + 36, MODES[h.mode][0], 20, "#6dff9f", bold=True, upper=False)
        sk.text(c, x0 + 24, y0 + 62, "Click to open the Lights page", 10, "#ffffff", upper=False)
        n, step = 34, (bw - 48) / 34
        for k in range(n):
            px = x0 + 24 + step * (k + .5)
            self.preview.append(c.create_oval(px - 4, y0 + 92, px + 4, y0 + 100, fill=DIM, outline="", tags="ui"))
        self.update_preview()
        self.hit((x0, y0, x0 + bw, y0 + 116), lambda: self.set_tab(1), "banner")
        tw = (x1 - x0 - bw - 12 - 24) / 3                          # three stat tiles
        for i, (name, val, frac, info, col) in enumerate(h.live_values()):
            tx = x0 + bw + 12 + i * (tw + 12)
            self.vr_tile((tx, y0, tx + tw, y0 + 116), f"tile:{name}", lambda: self.set_tab(4))
            self.icon(("chip", "card", "gauge")[i], tx + 20, y0 + 36, 10, t["heading"], t["tile"])
            sk.text(c, tx + 36, y0 + 36, val, 15, t["text"], bold=True, upper=False)
            sk.text(c, tx + tw / 2, y0 + 68, name, 10, t["heading"], "center", upper=False)
            sk.bar(c, (tx + 10, y0 + 90, tx + tw - 10, y0 + 100), frac, col)
        cw = (x1 - x0 - 4 * 12) / 5
        y = y0 + 134
        sk.text(c, x0, y, "Recent wallpapers", 13, t["heading"], bold=True, upper=False)
        cur = h.wall if h.wall >= 0 else 0
        for k in range(4):
            wi = (cur + k) % len(WALLPAPERS)
            name, _, sw = WALLPAPERS[wi]
            use = k == 0 and h.wall >= 0
            bx = x0 + k * (cw + 12)
            self.vr_card((bx, y + 18, bx + cw, y + 122), f"wcard:{wi}", lambda wi=wi: self.pick_wall(wi), sw, name,
                         t["dot_blue"] if use else t["dot_orange"], "In use" if use else "Tap to apply")
        mx = x0 + 4 * (cw + 12)
        self.vr_tile((mx, y + 18, mx + cw, y + 122), "wall:more", lambda: self.set_tab(2))
        sk.text(c, mx + cw / 2, y + 70, f"+{len(WALLPAPERS) - 4}", 20, t["text"], "center", bold=True, upper=False)
        y += 138
        sk.text(c, x0, y, "Game presets", 13, t["heading"], bold=True, upper=False)
        for k, (pn, p) in enumerate(PRESETS.items()):
            th = THEMES[p["theme"]]
            now = h.theme == p["theme"] and h.layout == p["layout"]
            bx = x0 + k * (cw + 12)
            self.vr_card((bx, y + 18, bx + cw, y + 122), f"pcard:{pn}", lambda pn=pn: h.apply_preset(pn),
                         (th["bg"], th["panel2"], th["accent"]), pn, t["dot_blue"] if now else t["dot_orange"],
                         f"{p['layout'].title()} size")
        self.vr_tile((mx, y + 18, mx + cw, y + 122), "preset:more", lambda: self.set_tab(4))
        sk.text(c, mx + cw / 2, y + 62, "+3", 20, t["text"], "center", bold=True, upper=False)
        sk.text(c, mx + cw / 2, y + 88, "profiles", 9, t["heading"], "center", upper=False)

    # -- tabs --
    def draw_home(self, box):
        if self.skin.t.get("frame") == "vrchat":
            return self.draw_home_vrchat(box)
        sk, h, c = self.skin, self.hud, self.c
        t = sk.t
        x0, y0, x1, y1 = box
        tw = (x1 - x0 - 28) / 3
        for i, (name, val, frac, info, col) in enumerate(h.live_values()):
            bx = x0 + i * (tw + 14)
            sk.panel(c, (bx, y0, bx + tw, y0 + 146), strong=True)
            sk.text(c, bx + 16, y0 + 22, name, 11, t["muted"])
            sk.text(c, bx + 16, y0 + 62, val, 30, col, upper=False, bold=True)
            sk.bar(c, (bx + 16, y0 + 96, bx + tw - 16, y0 + 110), frac, col)
            sk.text(c, bx + 16, y0 + 128, info, 9, t["muted"], upper=False)
        y2 = y0 + 160
        sk.panel(c, (x0, y2, x0 + 360, y2 + 96))
        sk.text(c, x0 + 16, y2 + 20, "Window size", 10, t["muted"])
        for i, name in enumerate(LAYOUTS):
            self.button((x0 + 16 + i * 112, y2 + 38, x0 + 16 + i * 112 + 104, y2 + 78), name.title(),
                        lambda n=name: (h.v_layout.set(n), h.apply_layout()), key=f"size:{name}",
                        active=h.layout == name)
        sk.panel(c, (x0 + 374, y2, x1, y2 + 96))
        self.toggle_row(x0 + 392, x1 - 18, y2 + 30, "RGB lights", h.v_rgb, "tg:rgb")
        self.toggle_row(x0 + 392, x1 - 18, y2 + 66, "Always on top", h.v_top, "tg:top", h.apply_top)
        y3 = y0 + 270
        sk.panel(c, (x0, y3, x1, y3 + 96))
        sk.text(c, x0 + 16, y3 + 20, "Game presets", 10, t["muted"])
        bw = (x1 - x0 - 32 - 30) / 4
        for i, name in enumerate(PRESETS):
            bx = x0 + 16 + i * (bw + 10)
            self.button((bx, y3 + 38, bx + bw, y3 + 80), name, lambda n=name: h.apply_preset(n),
                        key=f"preset:{name}", size=11)

    def update_preview(self):
        h, n = self.hud, len(self.preview)
        bright = h.v_bright.get() / 100
        for k, item in enumerate(self.preview):
            col = led_color(h.mode, k, n, h.clock, bright) if h.v_rgb.get() else DIM
            self.c.itemconfigure(item, fill=col)

    def draw_lights(self, box):
        sk, h, c = self.skin, self.hud, self.c
        t, P = sk.t, len(PALETTES)
        x0, y0, x1, y1 = box
        ei, pi = divmod(h.mode, P)
        sk.panel(c, (x0, y0, x1, y0 + 130), strong=True)
        sk.text(c, x0 + 20, y0 + 28, MODES[h.mode][0], 17, t["accent"], upper=False, bold=True)
        sk.text(c, x1 - 20, y0 + 28, f"{h.mode + 1} / {len(MODES)}", 11, t["muted"], "e", upper=False)
        n, step = 40, (x1 - x0 - 40) / 40
        for k in range(n):
            cx = x0 + 20 + step * (k + 0.5)
            self.preview.append(c.create_oval(cx - 5, y0 + 60, cx + 5, y0 + 70, fill=DIM, outline="", tags="ui"))
        self.update_preview()
        for i, (label, cb) in enumerate((("Prev", lambda: h.step_mode(-1)), ("Next", lambda: h.step_mode(1)),
                                         ("Random", h.random_mode))):
            self.button((x0 + 20 + i * 122, y0 + 84, x0 + 20 + i * 122 + 112, y0 + 118), label, cb,
                        key=f"mode:{label}", size=11)
        py = y0 + 142
        sk.panel(c, (x0, py, x0 + 360, y1))
        sk.panel(c, (x0 + 374, py, x1, y1))
        a0, a1 = x0 + 20, x0 + 340
        self.stepper(a0, a1, py + 46, "Animation style", EFFECTS[ei][0],
                     lambda: h.set_mode(((ei - 1) % len(EFFECTS)) * P + pi),
                     lambda: h.set_mode(((ei + 1) % len(EFFECTS)) * P + pi), "style")
        self.stepper(a0, a1, py + 112, "Color palette", PALETTES[pi][0],
                     lambda: h.set_mode(ei * P + (pi - 1) % P), lambda: h.set_mode(ei * P + (pi + 1) % P), "pal")
        self.slider_row(a0, a1, py + 172, "Speed", (h.v_speed.get() - 0.2) / 3.8, f"{h.v_speed.get():.1f}x",
                        lambda f: h.v_speed.set(round(0.2 + f * 3.8, 1)), "sl:speed")
        self.slider_row(a0, a1, py + 224, "Brightness", (h.v_bright.get() - 10) / 90, f"{h.v_bright.get()}%",
                        lambda f: h.v_bright.set(int(10 + f * 90)), "sl:bright")
        b0, b1 = x0 + 394, x1 - 20
        for i, (label, var) in enumerate((("RGB lights", h.v_rgb), ("Border LEDs", h.v_t_border),
                                          ("Title", h.v_t_title), ("Meter bars", h.v_t_bars),
                                          ("Auto-shuffle", h.v_auto))):
            self.toggle_row(b0, b1, py + 28 + i * 34, label, var, f"tg:{label}")
        self.stepper(b0, b1, py + 224, "Shuffle every", f"{h.v_auto_s.get()} s",
                     lambda: self.nudge(h.v_auto_s, -5, 3, 120), lambda: self.nudge(h.v_auto_s, 5, 3, 120), "shuf")

    def pick_wall(self, k):
        h = self.hud
        if k == len(WALLPAPERS):
            if not (h.wall_path and os.path.exists(h.wall_path)):
                return self.choose_image()
            h.wall = -1
        else:
            h.wall = k
        self.paint_wall()

    def choose_image(self):
        h = self.hud
        path = filedialog.askopenfilename(parent=self, title="Choose a PNG or GIF wallpaper",
                                          filetypes=[("PNG / GIF images", "*.png *.gif"), ("All files", "*.*")])
        if not path:
            return
        old = (h.wall, h.wall_path)
        h.wall_path, h.wall = path, -1
        self.wall_img_path = None
        if not self.paint_wall():
            h.wall, h.wall_path = old
            messagebox.showwarning("Can't use that image", "Tk can only open PNG or GIF files.\n"
                                   "Convert JPG images to PNG first.", parent=self)
            self.wall_img_path = None
            self.paint_wall()

    def draw_wallpaper(self, box):
        sk, h, c = self.skin, self.hud, self.c
        t = sk.t
        x0, y0, x1, y1 = box
        cols, gap, th = 6, 12, 66
        tw = (x1 - x0 - gap * (cols - 1)) / cols
        for k, (name, _, sw) in enumerate([(n, f, s) for n, f, s in WALLPAPERS] + [("Your image", None, None)]):
            r, cc = divmod(k, cols)
            bx, by = x0 + cc * (tw + gap), y0 + r * (th + gap)
            sel = (h.wall == k) if k < len(WALLPAPERS) else (h.wall == -1)
            hot = self.hover == f"wall:{k}"
            if sw:
                for s in range(6):
                    tt = s / 5
                    col = mix(sw[0], sw[1], tt * 2) if tt < 0.5 else mix(sw[1], sw[2], (tt - 0.5) * 2)
                    c.create_rectangle(bx + s * tw / 6, by, bx + (s + 1) * tw / 6 + 1, by + th, fill=col,
                                       outline="", tags="ui")
            else:
                c.create_rectangle(bx, by, bx + tw, by + th, fill=t["panel2"], outline="", tags="ui")
                sk.text(c, bx + tw / 2, by + 24, "PNG / GIF", 10, t["muted"], "center")
            c.create_rectangle(bx, by + th - 20, bx + tw, by + th, fill="#000000", outline="", tags="ui")
            sk.text(c, bx + tw / 2, by + th - 10, name, 9, "#ffffff", "center", bold=False, upper=False)
            c.create_rectangle(bx, by, bx + tw, by + th, fill="", width=4 if sel else (2 if hot else 1),
                               outline=t["accent"] if sel else (t["text"] if hot else t["edge"]), tags="ui")
            self.hit((bx, by, bx + tw, by + th), lambda k=k: self.pick_wall(k), f"wall:{k}")
        py = y0 + 3 * th + 2 * gap + 16
        sk.panel(c, (x0, py, x1, y1))
        cur = "Your image" if h.wall == -1 else WALLPAPERS[h.wall % len(WALLPAPERS)][0]
        sk.text(c, x0 + 20, py + 26, f"Wallpaper: {cur}", 12, t["accent"], upper=False, bold=True)

        def set_dim(f):
            h.v_dim.set(round(0.3 + f * 0.7, 2))
            self.dirty_wall = True
        self.slider_row(x0 + 20, x0 + 340, py + 78, "Wallpaper brightness (built-in ones)",
                        (h.v_dim.get() - 0.3) / 0.7, f"{int(h.v_dim.get() * 100)}%", set_dim, "sl:dim")
        self.toggle_row(x0 + 394, x1 - 20, py + 30, "Slideshow", h.v_slide, "tg:slide")
        self.stepper(x0 + 394, x1 - 20, py + 78, "Change every", f"{h.v_slide_s.get()} s",
                     lambda: self.nudge(h.v_slide_s, -5, 5, 300), lambda: self.nudge(h.v_slide_s, 5, 5, 300), "slide")
        self.button((x0 + 394, py + 100, x1 - 20, py + 138), "Load image (PNG / GIF)...", self.choose_image,
                    key="wall:load", size=11)

    def draw_themes(self, box):
        sk, h, c = self.skin, self.hud, self.c
        t = sk.t
        x0, y0, x1, y1 = box
        cw, ch = (x1 - x0 - 32) / 3, 304
        for i, name in enumerate(THEME_ORDER):
            s2 = self.skin_for(name)
            bx = x0 + i * (cw + 16)
            active = h.theme == name
            sk.panel(c, (bx, y0, bx + cw, y0 + ch), strong=active)
            if active:
                sk.poly(c, (bx, y0, bx + cw, y0 + ch), "", outline=t["accent"], width=3, cut=True, r=16)
            s2.text(c, bx + 16, y0 + 28, name, 16, s2.t["accent"], bold=True, upper=False)
            c.create_rectangle(bx + 16, y0 + 50, bx + cw - 16, y0 + 190, fill=s2.t["bg"],
                               outline=s2.t["edge"], tags="ui")
            s2.button(c, (bx + 30, y0 + 62, bx + cw - 30, y0 + 94), "Button", "normal")
            s2.button(c, (bx + 30, y0 + 102, bx + cw - 30, y0 + 134), "Selected", "active")
            s2.toggle(c, bx + 30, y0 + 164, True)
            s2.slider(c, bx + 96, bx + cw - 32, y0 + 164, 0.6)
            sk.text(c, bx + 16, y0 + 204, s2.t["blurb"], 9, t["muted"], "nw", upper=False, width=cw - 32)
            sk.text(c, bx + 16, y0 + 256, "Font: " + s2.family, 9, t["muted"], upper=False)
            self.button((bx + 16, y0 + 266, bx + cw - 16, y0 + 296), "Active" if active else "Use this style",
                        lambda n=name: h.apply_theme(n, set_wall=True), key=f"theme:{name}",
                        active=active, size=11)
        sk.text(c, x0, y0 + ch + 22, "The games' own fonts and artwork are proprietary, so these are look-alikes. "
                "If you have Burbank or Pusab installed they are used automatically.", 9, t["muted"],
                "nw", upper=False, width=x1 - x0)

    def draw_tools(self, box):
        sk, h, c, ses = self.skin, self.hud, self.c, self.hud.session
        t = sk.t
        x0, y0, x1, y1 = box
        cw = (x1 - x0 - 28) / 3
        cols = [x0 + i * (cw + 14) for i in range(3)]
        for bx in cols:
            sk.panel(c, (bx, y0, bx + cw, y1))
        # column 1: session stats + timer
        bx = cols[0]
        sk.text(c, bx + 16, y0 + 24, "Session", 13, t["accent"], bold=True)
        for i, (k, v) in enumerate(ses.lines()):
            sk.text(c, bx + 16, y0 + 62 + i * 30, k, 9, t["muted"], upper=False)
            sk.text(c, bx + cw - 16, y0 + 62 + i * 30, v, 10, t["text"], "e", upper=False)
        sk.text(c, bx + 16, y0 + 192, "Timer", 9, t["muted"])
        sk.text(c, bx + 16, y0 + 222, fmt_dur(ses.timer_elapsed()), 22, t["text"], upper=False, bold=True)
        bw = (cw - 32 - 10) / 2
        self.button((bx + 16, y0 + 248, bx + 16 + bw, y0 + 284), "Pause" if ses.timer_t0 else "Start",
                    ses.timer_toggle, key="timer:go", size=11, active=bool(ses.timer_t0))
        self.button((bx + 26 + bw, y0 + 248, bx + cw - 16, y0 + 284), "Reset", ses.timer_reset,
                    key="timer:reset", size=11)
        self.button((bx + 16, y0 + 304, bx + cw - 16, y0 + 340), "Reset stats", ses.reset_stats,
                    key="stats:reset", size=11)
        # column 2: alerts and reminders
        bx = cols[1]
        a0, a1 = bx + 16, bx + cw - 16
        sk.text(c, bx + 16, y0 + 24, "Alerts", 13, t["accent"], bold=True)
        self.toggle_row(a0, a1, y0 + 62, "Load alert", h.v_alert, "tg:alert")
        self.stepper(a0, a1, y0 + 120, "CPU limit", f"{h.v_cpu_thr.get()}%",
                     lambda: self.nudge(h.v_cpu_thr, -5, 50, 100), lambda: self.nudge(h.v_cpu_thr, 5, 50, 100), "cpu")
        self.stepper(a0, a1, y0 + 182, "GPU limit", f"{h.v_gpu_thr.get()}%",
                     lambda: self.nudge(h.v_gpu_thr, -5, 50, 100), lambda: self.nudge(h.v_gpu_thr, 5, 50, 100), "gpu")
        self.toggle_row(a0, a1, y0 + 226, "Beep", h.v_sound, "tg:beep")
        self.toggle_row(a0, a1, y0 + 264, "Break reminder", h.v_break, "tg:break")
        self.stepper(a0, a1, y0 + 326, "Remind every", f"{h.v_break_min.get()} min",
                     lambda: self.nudge(h.v_break_min, -5, 5, 240), lambda: self.nudge(h.v_break_min, 5, 5, 240), "brk")
        # column 3: recording + profiles
        bx = cols[2]
        sk.text(c, bx + 16, y0 + 24, "Record & profiles", 13, t["accent"], bold=True)
        self.button((bx + 16, y0 + 44, bx + cw - 16, y0 + 80), "Stop recording" if ses.rec else "Record to CSV",
                    ses.toggle_rec, key="rec", size=11, active=bool(ses.rec))
        status = (f"{ses.rec_rows} rows -> {os.path.basename(ses.rec_path)}" if ses.rec else
                  "Saves CPU / GPU / FPS once a second next to the script.")
        sk.text(c, bx + 16, y0 + 92, status, 9, t["muted"], "nw", upper=False, width=cw - 32)
        sk.text(c, bx + 16, y0 + 140, "Profiles", 9, t["muted"])
        sw = (cw - 32 - 10) / 2
        for k in (1, 2, 3):
            yy = y0 + 160 + (k - 1) * 46
            full = str(k) in h.slots
            self.button((bx + 16, yy, bx + 16 + sw, yy + 36), f"Save {k}", lambda k=k: h.save_slot(k),
                        key=f"slot:save{k}", size=11)
            self.button((bx + 26 + sw, yy, bx + cw - 16, yy + 36), f"Load {k}" if full else "Empty",
                        lambda k=k: h.load_slot(k), key=f"slot:load{k}", size=11, active=False)
        self.button((bx + 16, y0 + 310, bx + cw - 16, y0 + 346), "Reset all settings", h.reset_all,
                    key="reset", size=11)

    # -- periodic refresh --
    def live(self):
        if not self.alive:
            return
        try:
            self.ticks += 1
            h = self.hud
            if self.tab in (0, 1) and self.drag is None and self.preview:
                self.update_preview()
            if self.tab in (0, 4) and self.ticks % 3 == 0 and self.drag is None:
                self.render()
            now = time.time()
            if h.v_slide.get() and now - self.slide_t >= h.v_slide_s.get():
                self.slide_t = now
                h.next_wall(1)
        finally:
            if self.alive:
                self.after(100, self.live)

    def close(self):
        if not self.alive:
            return
        self.alive = False
        self.hud.menu_win = None
        self.destroy()


# ---------- settings table + game presets ----------
VAR_SPECS = [  # (attribute, json key, default, min, max)
    ("v_speed", "speed", 1.0, 0.2, 4.0), ("v_bright", "bright", 100, 10, 100),
    ("v_rgb", "rgb", True, None, None), ("v_t_border", "border", True, None, None),
    ("v_t_title", "title", True, None, None), ("v_t_bars", "bars", False, None, None),
    ("v_auto", "auto", False, None, None), ("v_auto_s", "auto_s", 15, 3, 120),
    ("v_alpha", "alpha", 92, 30, 100), ("v_ms", "ms", 1, 1, 100), ("v_top", "top", True, None, None),
    ("v_slide", "slide", False, None, None), ("v_slide_s", "slide_s", 20, 5, 300),
    ("v_dim", "dim", 0.8, 0.3, 1.0), ("v_alert", "alert", False, None, None),
    ("v_cpu_thr", "cpu_thr", 90, 50, 100), ("v_gpu_thr", "gpu_thr", 95, 50, 100),
    ("v_sound", "sound", False, None, None), ("v_break", "brk", False, None, None),
    ("v_break_min", "brk_min", 45, 5, 240),
]
MODE_INDEX = {m[0]: i for i, m in enumerate(MODES)}
PRESETS = {
    "Roblox": dict(theme="VRChat", layout="tiny", mode="Flow - Rainbow", ms=16, rgb=True),
    "Fortnite": dict(theme="Fortnite", layout="tiny", mode="Chase - Fire", ms=16, rgb=True),
    "VRChat": dict(theme="VRChat", layout="micro", mode="Breathing - Ice", ms=16, rgb=True),
    "Geometry Dash": dict(theme="Geometry Dash", layout="tiny", mode="Pulse - Toxic", ms=8, rgb=True),
}


class HUD(tk.Tk):
    def __init__(self):
        super().__init__()
        st = load_settings()
        self.title(TITLE)
        self.overrideredirect(True)
        self.theme = st.get("theme") if st.get("theme") in THEMES else "VRChat"
        self.set_theme_globals()
        self.configure(bg=BG)
        self.c = tk.Canvas(self, bg=BG, highlightthickness=0)
        self.c.pack()
        self.cache, self.alive, self.err_shown = {}, True, False
        self.opts = self.menu_win = None
        self.sensors = Sensors()
        self.mode = setting(st, "mode", DEFAULT_MODE, 0, len(MODES) - 1)
        for attr, key, default, lo, hi in VAR_SPECS:
            cls = tk.BooleanVar if isinstance(default, bool) else tk.IntVar if isinstance(default, int) else tk.DoubleVar
            setattr(self, attr, cls(value=setting(st, key, default, lo, hi)))
        self.wall = setting(st, "wall", WALL_INDEX[THEMES[self.theme]["wall"]], -1, len(WALLPAPERS) - 1)
        self.wall_path = st.get("wall_path") if isinstance(st.get("wall_path"), str) else ""
        self.slots = st.get("slots") if isinstance(st.get("slots"), dict) else {}
        layout = st.get("layout") if st.get("layout") in LAYOUTS else "tiny"
        self.v_layout = tk.StringVar(value=layout)
        self.session = Session(self)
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
        c.bind("<Double-Button-1>", lambda e: self.open_menu())
        for seq in ("<Button-3>", "<Button-2>"):
            c.bind(seq, lambda e: self.menu.tk_popup(e.x_root, e.y_root))
        self.bind("<Escape>", lambda e: self.close())
        self.bind("<Left>", lambda e: self.step_mode(-1))
        self.bind("<Right>", lambda e: self.step_mode(1))

        now = time.perf_counter()
        self.last = self.fps_t0 = self.hist_t = self.rgb_t = self.auto_t = self.samp_t = now
        self.clock, self.frames, self.fps = 0.0, 0, 0.0
        self.d_cpu = self.d_gpu = self.d_fps = 0.0
        self.h_cpu, self.h_gpu, self.h_fps = (deque(maxlen=60) for _ in range(3))
        self.after(1, self.tick)

    # -- theme --
    def set_theme_globals(self):
        global BG, PANEL, DIM, TEXT, MUTED, CYAN, MAGENTA, FONT
        t = THEMES[self.theme]
        BG, PANEL, DIM, TEXT, MUTED = t["hud_bg"], t["panel"], t["hud_dim"], t["hud_text"], t["hud_muted"]
        CYAN, MAGENTA = t["hud_title"], t["hud_label"]
        FONT = pick_font(self, t["fonts"])

    def apply_theme(self, name, set_wall=False):
        if name not in THEMES:
            return
        self.theme = name
        self.set_theme_globals()
        self.configure(bg=BG)
        self.c.configure(bg=BG)
        if set_wall:
            self.wall = WALL_INDEX[THEMES[name]["wall"]]
        self.build_layout(self.layout)
        if self.menu_win is not None:
            self.menu_win.restyle()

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
        c.tag_bind("opts", "<Button-1>", lambda e: self.open_menu())
        self.set_rate()

    def apply_layout(self):
        if self.v_layout.get() != self.layout:
            self.build_layout(self.v_layout.get())

    # -- menus / windows --
    def build_menu(self):
        m = self.menu = tk.Menu(self, tearoff=0)
        size, speed, alpha, themes = (tk.Menu(m, tearoff=0) for _ in range(4))
        for name in LAYOUTS:
            size.add_radiobutton(label=name.title(), value=name, variable=self.v_layout, command=self.apply_layout)
        for label, ms in RATES:
            speed.add_radiobutton(label=label, value=ms, variable=self.v_ms, command=self.set_rate)
        speed.add_separator()
        speed.add_command(label="Match my display's refresh rate", command=self.match_display)
        for label, pct in ALPHAS:
            alpha.add_radiobutton(label=label, value=pct, variable=self.v_alpha, command=self.apply_alpha)
        for name in THEME_ORDER:
            themes.add_command(label=name, command=lambda n=name: self.apply_theme(n, set_wall=True))
        m.add_command(label="XZAME Menu...", command=self.open_menu)
        m.add_command(label="RGB options...", command=self.open_options)
        m.add_separator()
        m.add_command(label="Next RGB mode", command=lambda: self.step_mode(1))
        m.add_command(label="Previous RGB mode", command=lambda: self.step_mode(-1))
        m.add_command(label="Random RGB mode", command=self.random_mode)
        m.add_checkbutton(label="RGB lighting", variable=self.v_rgb)
        m.add_separator()
        m.add_cascade(label="Style", menu=themes)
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

    def open_menu(self):
        if self.menu_win is not None:
            try:
                self.menu_win.lift()
                return
            except tk.TclError:
                self.menu_win = None
        self.menu_win = MenuWindow(self)

    def toast(self, text, secs=6):
        try:
            t = tk.Toplevel(self)
            t.overrideredirect(True)
            try:
                t.attributes("-topmost", True)
            except tk.TclError:
                pass
            th = THEMES[self.theme]
            tk.Label(t, text=text, bg=th["accent"], fg=th["on_accent"], font=(FONT, 11, "bold"),
                     padx=16, pady=10).pack()
            t.geometry(f"+{max(0, self.winfo_x())}+{max(0, self.winfo_y() - 60)}")
            t.after(int(secs * 1000), t.destroy)
        except tk.TclError:
            pass

    def set_mode(self, idx, from_list=False):
        self.mode = idx % len(MODES)
        self.auto_t = time.perf_counter()
        if self.opts is not None and not from_list:
            self.opts.sync()

    def step_mode(self, d):
        self.set_mode(self.mode + d)

    def random_mode(self):
        self.set_mode(random.randrange(len(MODES)))

    def next_wall(self, d):
        self.wall = (self.wall + d) % len(WALLPAPERS) if self.wall >= 0 else 0
        if self.menu_win is not None:
            self.menu_win.paint_wall()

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
            self.upd(self.foot, text=f"UI loop {self.delay} ms  |  double-click: menu")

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

    # -- settings / profiles --
    def settings_dict(self, with_pos=True):
        d = {key: getattr(self, attr).get() for attr, key, *_ in VAR_SPECS}
        d.update(mode=self.mode, layout=self.layout, theme=self.theme, wall=self.wall, wall_path=self.wall_path)
        if with_pos:
            d.update(x=self.winfo_x(), y=self.winfo_y(), slots=self.slots)
        return d

    def apply_profile(self, d):
        for attr, key, default, lo, hi in VAR_SPECS:
            if key in d:
                getattr(self, attr).set(setting(d, key, default, lo, hi))
        if "mode" in d:
            self.mode = setting(d, "mode", self.mode, 0, len(MODES) - 1)
        if "wall" in d:
            self.wall = setting(d, "wall", self.wall, -1, len(WALLPAPERS) - 1)
        if isinstance(d.get("wall_path"), str):
            self.wall_path = d["wall_path"]
        if d.get("theme") in THEMES and d["theme"] != self.theme:
            self.apply_theme(d["theme"])
        if d.get("layout") in LAYOUTS:
            self.v_layout.set(d["layout"])
            self.apply_layout()
        self.apply_alpha()
        self.apply_top()
        self.set_rate()
        if self.menu_win is not None:
            self.menu_win.restyle()

    def apply_preset(self, name):
        p = dict(PRESETS[name])
        p["mode"] = MODE_INDEX[p["mode"]]
        p["wall"] = WALL_INDEX[THEMES[p["theme"]]["wall"]]
        self.apply_profile(p)

    def save_slot(self, n):
        self.slots[str(n)] = self.settings_dict(with_pos=False)
        if self.menu_win is not None:
            self.menu_win.render()

    def load_slot(self, n):
        if str(n) in self.slots:
            self.apply_profile(self.slots[str(n)])

    def reset_all(self):
        d = {key: default for _, key, default, _, _ in VAR_SPECS}
        d.update(mode=DEFAULT_MODE, layout="tiny", theme="VRChat", wall=WALL_INDEX[THEMES["VRChat"]["wall"]])
        self.apply_profile(d)

    def save_settings(self):
        try:
            with open(SETTINGS_FILE, "w", encoding="utf-8") as fh:
                json.dump(self.settings_dict(), fh, indent=1)
        except Exception:
            pass

    def close(self):
        if not self.alive:
            return
        self.alive = False
        self.sensors.running = False
        self.session.stop_rec()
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
        pal = PAL_RGB[MODES[self.mode][2]]
        on, alert = self.v_rgb.get(), self.session.alert_on
        blink = int(now * 5) % 2 == 0
        for i, led in enumerate(self.leds):
            if alert:
                col = "#ff1f3d" if blink else DIM
            elif on and self.v_t_border.get():
                col = led_color(self.mode, i, n, self.clock, bright)
            else:
                col = DIM if on else mix(CYAN, BG, 0.45)
            self.upd(led, fill=col)
        if self.title_item is not None:
            if alert:
                self.upd(self.title_item, text="! HIGH LOAD !", fill="#ff1f3d")
            else:
                lit = on and self.v_t_title.get()
                self.upd(self.title_item, text=TITLE,
                         fill=rgb_hex(pal_at(pal, self.clock * 0.1), bright) if lit else CYAN)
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

    def live_values(self):
        """(label, text, 0-1 fill, info, colour) for CPU / GPU / FPS - shared by HUD and menu."""
        s = self.sensors
        cpu, gpu = s.cpu, s.gpu["util"]
        fps = min(self.d_fps, 9999)
        ic, ig, i_f = self.info_texts()
        return [("CPU", f"{self.d_cpu:.0f}%" if cpu is not None else "--", self.d_cpu / 100, ic,
                 load_color(self.d_cpu) if cpu is not None else MUTED),
                ("GPU", f"{self.d_gpu:.0f}%" if gpu is not None else "N/A", self.d_gpu / 100, ig,
                 load_color(self.d_gpu) if gpu is not None else MUTED),
                ("FPS", f"{fps:.0f}", fps / (s.hz or 240.0), i_f, fps_color(fps))]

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
        for m, (_, text, frac, info, col) in zip((self.cpu_m, self.gpu_m, self.fps_m), self.live_values()):
            m.update(frac, text, col, info)

        if now - self.hist_t >= 0.1:                  # sparklines (full layout only) tick at 10 Hz
            self.hist_t = now
            self.h_cpu.append(cpu or 0.0)
            self.h_gpu.append(gpu or 0.0)
            self.h_fps.append(self.fps)
            if self.layout == "full":
                self.cpu_m.draw_spark(self.h_cpu, 100, load_color(self.d_cpu))
                self.gpu_m.draw_spark(self.h_gpu, 100, load_color(self.d_gpu))
                self.fps_m.draw_spark(self.h_fps, max(60.0, max(self.h_fps) * 1.1), fps_color(self.d_fps))

        if now - self.samp_t >= 0.25:                 # stats / alerts / recorder at 4 Hz
            self.samp_t = now
            self.session.sample(cpu, gpu, self.fps)

        if now - self.rgb_t >= 0.033:                 # RGB lights refresh at ~30 Hz
            self.rgb_tick(now)


if __name__ == "__main__":
    try:
        hud = HUD()
    except tk.TclError as e:
        sys.exit(f"Could not open a window: {e}\n"
                 "Run this on a computer with a desktop, not a headless server or online notebook.")
    hud.mainloop()
