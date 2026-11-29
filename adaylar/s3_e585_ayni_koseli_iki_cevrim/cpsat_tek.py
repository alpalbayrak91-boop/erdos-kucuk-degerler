#!/usr/bin/env python3
"""CP-SAT ile 4-duzenli alt cizge sinamasi (dort_duzenli.py'den bagimsiz cozucu; ayni 0/1 modeli, tek is parcacigi).
kullanim: cpsat_tek.py SANIYE < cizgeler.g6    cikti: n, kenar, YOK / VAR / BILINMIYOR, sure"""
import sys, time
from ortools.sat.python import cp_model
def dec(s):
    if ord(s[0]) == 126:
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63); s = s[3:]
    else: n = ord(s[0]) - 63
    bits = [(ord(c) - 63) >> (5 - k) & 1 for c in s[1:] for k in range(6)]
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    return n, [p for p, b in zip(pairs, bits) if b]
sn = float(sys.argv[1])
for line in sys.stdin:
    g = line.strip()
    if not g or g.startswith("#"): continue
    n, E = dec(g); t0 = time.time()
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{k}") for k in range(len(E))]; y = [m.NewBoolVar(f"y{v}") for v in range(n)]
    inc = [[] for _ in range(n)]
    for k, (i, j) in enumerate(E): inc[i].append(x[k]); inc[j].append(x[k])
    for v in range(n): m.Add(sum(inc[v]) == 4 * y[v])
    m.Add(sum(y) >= 1)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = sn; s.parameters.num_search_workers = 1
    r = s.Solve(m)
    sonuc = {cp_model.INFEASIBLE: "YOK", cp_model.OPTIMAL: "VAR", cp_model.FEASIBLE: "VAR"}.get(r, "BILINMIYOR")
    print(f"n={n} kenar={len(E)} cpsat={sonuc} ({time.time()-t0:.1f} s)", flush=True)
