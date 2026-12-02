"""Erdos 585, triple family T(m): finite check of ONSAV.md (konsey/e585_tum_m), m = 21, 24, ..., M0 (default 156).
Two independent solvers run as two parallel processes (HiGHS via scipy, CP-SAT via ortools), plain question
(mode tam), valid cuts C1-C5 (kesme 2). One line per (m, solver) in cikti/denetim_<solver>.log and JSON in
cikti/kontrol_<solver>.jsonl; restartable from the checkpoint (also mirrored to Drive if mounted).
ONERI [Claude Opus 5.5, 2026-12-01]."""
import os, pathlib, shutil, subprocess, sys, time
IS = pathlib.Path(__file__).resolve().parent
CIKTI = IS / "cikti"; CIKTI.mkdir(exist_ok=True)
M0 = int(os.environ.get("M0", "156")); MMIN = int(os.environ.get("MMIN", "21"))
SURE = os.environ.get("SURE", "20000"); KESME = os.environ.get("KESME", "2"); KIP = os.environ.get("KIP", "tam")
drv = pathlib.Path(f"/content/drive/MyDrive/alplab_e585_tm_{KIP}_k{KESME}")
if pathlib.Path("/content/drive/MyDrive").exists():
    drv.mkdir(exist_ok=True)
    for f in drv.glob("kontrol_*.jsonl"):          # resume from a previous session
        if not (CIKTI / f.name).exists(): shutil.copy(f, CIKTI / f.name)
else:
    drv = None
subprocess.run([sys.executable, "-m", "pip", "install", "-q", "ortools>=9.10", "scipy>=1.11"], check=True)
ms = ",".join(str(m) for m in range(MMIN, M0 + 1) if m % 3 == 0)
nc = os.cpu_count() or 2
print(f"cpu={nc} m={ms}", flush=True)
procs = {}
for cz, isci in (("highs", 1), ("cpsat", max(1, nc - 1))):
    cmd = [sys.executable, str(IS / "kaynak" / "denetim.py"), "--m", ms, "--cozucu", cz, "--kip", KIP, "--kesme", KESME,
           "--sure", SURE, "--isci", str(isci), "--kayit", str(CIKTI / f"kontrol_{cz}.jsonl"),
           "--log", str(CIKTI / f"denetim_{cz}.log")]
    procs[cz] = subprocess.Popen(cmd, cwd=CIKTI)
while any(p.poll() is None for p in procs.values()):
    time.sleep(60)
    if drv:
        for f in CIKTI.glob("kontrol_*.jsonl"): shutil.copy(f, drv / f.name)
        for f in CIKTI.glob("bulgu_*.txt"): shutil.copy(f, drv / f.name)
    for f in CIKTI.glob("denetim_*.log"):
        t = f.read_text().splitlines()
        if t: print("DENETIM_ILERLEME", f.name, t[-1], flush=True)
if drv:
    for f in CIKTI.glob("kontrol_*.jsonl"): shutil.copy(f, drv / f.name)
print("BITTI", {k: p.returncode for k, p in procs.items()}, flush=True)
