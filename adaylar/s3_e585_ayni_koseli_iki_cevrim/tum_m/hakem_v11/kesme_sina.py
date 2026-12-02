#!/usr/bin/env python3
"""Hakem v1.1, gorev 3: C1-C5 kesmeleri BUYUK 4-duzenli tanigi olan 'kotu' varyantta tanigi dislıyor mu?
Varyant: onsav_sina.py gercek'in rng(1201) dizisinin it=15 uyesi (gunlukte m=27, k=8, s=17).
rng'yi cozucu kosmadan yeniden oynatirim (four_reg her cagrida me+n tane uniform tuketir).
denetim.py'nin kendi cuts/solve_* fonksiyonlari kullanilir (sinanan kod o).
usage: kesme_sina.py IT SURE"""
import os
import random
import sys
import time

TUM = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # repo copy: tum_m/ (was an absolute local path)
sys.path.insert(0, TUM)
import denetim  # noqa: E402
import onsav_sina as O  # noqa: E402

IT = int(sys.argv[1]) if len(sys.argv) > 1 else 15
SURE = float(sys.argv[2]) if len(sys.argv) > 2 else 150

rng = random.Random(1201)
for it in range(IT + 1):
    base = O.random_base(rng)
    m = rng.choice([24, 27, 30])
    fam = O.Fam(m, base)
    me, n = len(fam.edges()), len(fam.V)
    if it < IT:
        for _ in range(me + n):
            rng.uniform(-1, 1)
print(f"it={IT}: m={m} base={base}")

idx = {v: k for k, v in enumerate(fam.V)}
E = sorted(fam.edges())
n = len(fam.V)
av = [idx[a] for a in fam.A]
bidx = {idx[b]: b[2] for b in fam.B}
assert av == list(range(3, 3 + len(fam.A)))
print(f"n={n} e={len(E)} |A|={len(av)} |B|={len(bidx)}")
# B kubik, |N(a)| = 3
assert all(len(fam.triple(a)) == 3 for a in fam.A)
Eset = set(E)


def rot(v, c):
    if v[0] == 'a':
        return ('a', v[1], (v[2] + c) % (m // 3))
    if v[0] == 'b':
        return ('b', v[1], (v[2] + 3 * c) % m)
    return v


rho_ok = all(tuple(sorted((idx[rot(fam.V[i], 1)], idx[rot(fam.V[j], 1)]))) in Eset for i, j in E)
print("rho (indeks +3, a_{t,j} -> a_{t,j+1}) bu varyantin otomorfizmi:", rho_ok)
cover = {}
for a in fam.A:
    for b in fam.triple(a):
        cover[b] = cover.get(b, 0) + 1
print("B-kose ucluye girme sayilari (K3 bu varyantta gerekmez):", sorted(set(cover.get(b, 0) for b in fam.B)))
BE = denetim.bedges(E, bidx)


def stats(xs):
    ok, S, used = denetim.verify(n, E, xs)
    Sset = set(S)
    k = sum(1 for v in S if v in set(av))
    sB = [v for v in S if v in bidx]
    bd = sum(1 for (b, c) in BE if (b in Sset) != (c in Sset))
    return ok, S, k, len(sB), bd


def check_cuts_after_rotation(S):
    """S: tanigin kose numaralari. Rotasyonla C1'i sagla, sonra C1-C5'i dogrudan degerlendir."""
    Sv = [fam.V[v] for v in S]
    i = min(v[2] for v in Sv if v[0] == 'b')
    c = -(i // 3)
    R = {idx[rot(v, c)] for v in Sv}
    k = sum(1 for v in R if v in set(av)); s = sum(1 for v in R if v in bidx)
    bd = sum(1 for (b, cc) in BE if (b in R) != (cc in R))
    C1 = sum(1 for v in R if v in bidx and bidx[v] < 3) >= 1
    return dict(C1=C1, C2=k <= 12, C3=s <= 36, C4=s <= 2 * k + 12, C5=s + bd <= 2 * k + 12, k=k, s=s, sinir=bd)


def run(cz, kesme, extra=None):
    C = denetim.cuts(m, av, bidx, "tam", kesme)
    if extra:
        C = C + extra
    c5 = (BE, sorted(bidx), av) if kesme >= 2 else None
    t0 = time.time(); c0 = time.process_time()
    if cz == "highs":
        r, xs = denetim.solve_highs(n, E, C, SURE, c5)
    else:
        r, xs = denetim.solve_cpsat(n, E, C, SURE, 1, c5)
    dt, dc = time.time() - t0, time.process_time() - c0
    msg = f"cozucu={cz} kesme={kesme} ek={'k>=%d' % extra[0][1] if extra else '-'} sonuc={r} sure={dt:.1f}s cpu={dc:.1f}s"
    if xs is not None:
        ok, S, k, s, bd = stats(xs)
        msg += f" | dogrulandi={ok} k={k} s={s} sinir={bd}"
        if ok:
            msg += f" | rotasyon sonrasi kesmeler: {check_cuts_after_rotation(S)}"
    print(msg, flush=True)
    return r, xs


kbig = [({a: 1 for a in av}, 8, None)]
for cz in ("highs", "cpsat"):
    run(cz, 0)            # yalniz C1
    run(cz, 2)            # C1-C5 (makaledeki kosu)
    run(cz, 0, kbig)      # C1 + k >= 8, kesmesiz: buyuk tanik
    run(cz, 2, kbig)      # C1-C5 + k >= 8: kesmeler buyuk tanigi dislamamali
