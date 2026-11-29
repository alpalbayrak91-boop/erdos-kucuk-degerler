"""Bagimsiz capraz denetim (ayri kod, ayri cozucu): ayni 'en yuksek dereceli kose' ayrisimi, OR-Tools CP-SAT ile.
Model dogrudan tanimdan kurulur: n koseli TAM uclu kumesi, 0'in bagi L'ye sabitlenir (x_{0ab} = [ab in L]),
her 6'li S icin bolunme degiskenleri y = x_A AND x_B, sum y <= 1; sum x >= T; her i icin deg(i) <= d.
(dal643.py'deki 5'li/R indirgemesi KULLANILMAZ; yani o indirgemenin dogrulugu da sinanmis olur.)
Kullanim: capraz_cpsat.py n T [--gn1 G] [--kip maks|min]
--kip min: 0 en DUSUK dereceli kose; d = deg(0) in [T - g(n-1), taban(3T/n)], her kosenin derecesi >= d."""
import sys, itertools, subprocess, time, argparse
from math import comb
from ortools.sat.python import cp_model

ap = argparse.ArgumentParser(); ap.add_argument("n", type=int); ap.add_argument("T", type=int)
ap.add_argument("--gn1", type=int, default=None)
ap.add_argument("--kip", default="maks", choices=["maks", "min"]); a = ap.parse_args()
n, T = a.n, a.T
TR = list(itertools.combinations(range(n), 3))
SPL = []
for S in itertools.combinations(range(n), 6):
    SPL.append([(A, tuple(x for x in S if x not in A)) for A in itertools.combinations(S, 3) if S[0] in A])

def g6(s):
    N = ord(s[0]) - 63
    bits = [(ord(c) - 63) >> (5 - k) & 1 for c in s[1:] for k in range(6)]
    pr = [(i, j) for j in range(1, N) for i in range(j)]
    return {(i + 1, j + 1) for (i, j), b in zip(pr, bits) if b}

def coz(L, d):
    m = cp_model.CpModel(); x = {t: m.NewBoolVar("") for t in TR}
    for t in TR:
        if t[0] == 0: m.Add(x[t] == (1 if (t[1], t[2]) in L else 0))
    for bol in SPL:
        ys = []
        for A, B in bol:
            y = m.NewBoolVar(""); m.AddMultiplicationEquality(y, [x[A], x[B]]); ys.append(y)
        m.Add(sum(ys) <= 1)
    m.Add(sum(x.values()) >= T)
    for i in range(n):
        di = sum(x[t] for t in TR if i in t)
        if a.kip == "maks":
            m.Add(di <= d)
            if a.gn1 is not None: m.Add(di >= T - a.gn1)
        else:
            m.Add(di >= d)  # 0 en dusuk dereceli kose
    s = cp_model.CpSolver(); s.parameters.num_search_workers = 1; s.parameters.max_time_in_seconds = 600
    r = s.Solve(m)
    if r == cp_model.FEASIBLE or r == cp_model.OPTIMAL: return [t for t in TR if s.Value(x[t])]
    if r == cp_model.INFEASIBLE: return False
    raise RuntimeError("cozulemedi")

if a.kip == "maks":
    dmin, dmax = -(-3 * T // n), comb(n - 1, 2)
else:
    dmin, dmax = 0, 3 * T // n
if a.gn1 is not None: dmin = max(dmin, T - a.gn1)
t0 = time.time(); top = 0
for d in range(dmin, dmax + 1):
    out = subprocess.run(["nauty-geng", "-q", str(n - 1), f"{d}:{d}"], capture_output=True, text=True).stdout.split()
    for s in out:
        top += 1
        r = coz(g6(s), d)
        if r:
            print("OLURLU", d, r); sys.exit()
    print(f"d={d} cizge={len(out)} sure={time.time()-t0:.0f}s", flush=True)
print(f"n={n} T={T} kip={a.kip} gn1={a.gn1} toplam={top} sonuc=OLURSUZ sure={time.time()-t0:.0f}s")
