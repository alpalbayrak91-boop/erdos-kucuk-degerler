# SPDX-License-Identifier: MIT
"""Erdos 585 a(14) sertifikali merdiven (28 Kas). CPU calisma zamani."""
import os
import pathlib
import shutil
import subprocess
import time

IS = pathlib.Path(__file__).resolve().parent
K = IS / "kaynak"
CIKTI = IS / "cikti"
CIKTI.mkdir(exist_ok=True)


def kos_argv(argv: list[str], **kw: object) -> subprocess.CompletedProcess:
    print("CMD:", " ".join(argv), flush=True)
    return subprocess.run(argv, shell=False, check=True, **kw)


if shutil.which("apt-get") and shutil.which("geng") is None and shutil.which("nauty-geng") is None:
    kos_argv(["apt-get", "-qq", "update"], stdout=subprocess.DEVNULL)
    kos_argv(["apt-get", "-qq", "install", "-y", "nauty"], stdout=subprocess.DEVNULL)
kos_argv(["gcc", "-O3", "-march=native", "-o", str(K / "e585"), str(K / "e585.c")])
for f in (IS / "devam").glob("*"):
    shutil.copy(f, CIKTI / f.name)
esik = "1:0 2:1 3:2 4:4 5:6 6:9 7:12 8:15 9:19 10:23 11:28 12:33 13:38 14:44"
t0 = time.time()
env = dict(os.environ, PARCA=str(os.cpu_count() or 2))
r = subprocess.run([str(K / "yontem_c_colab.sh"), str(CIKTI), esik], env=env, check=False)
(CIKTI / "BITTI.txt").write_text(
    f"cikis={r.returncode} sure_sn={int(time.time()-t0)} cekirdek={os.cpu_count()}" + chr(10),
    encoding="utf-8",
)
print((CIKTI / "yontem_c.log").read_text(encoding="utf-8"))
