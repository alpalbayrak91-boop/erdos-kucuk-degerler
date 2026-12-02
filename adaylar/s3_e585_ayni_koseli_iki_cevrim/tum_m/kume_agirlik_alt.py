#!/usr/bin/python3
"""kume_agirlik.py'nin tamamlayicisi: W(L) >= L + 8 alt sinirini (L = 19..28) ve dairesel durumu
OLURSUZLUK kanitiyla denetler. ONERI [Claude Fable, 2026-12-02]. Yazan: Claude. TASLAK."""
import sys
from ortools.sat.python import cp_model
sys.path.insert(0, ".")
from kume_agirlik import komsular, OMEGA, BUTCE

def olur_mu(n, dairesel, ust, sure):
    mdl = cp_model.CpModel()
    sec = {(t, i): mdl.NewBoolVar(f"{t}{i}") for t in "xy" for i in range(n)}
    kul = [mdl.NewBoolVar(f"k{i}") for i in range(n)]
    for i in range(n):
        mdl.AddMaxEquality(kul[i], [sec[("x", i)], sec[("y", i)]])
    if dairesel:
        for i in range(n):
            mdl.AddBoolOr([kul[i], kul[(i + 1) % n]])
    else:
        mdl.Add(kul[0] == 1); mdl.Add(kul[n - 1] == 1)
        for i in range(n - 1):
            mdl.AddBoolOr([kul[i], kul[i + 1]])
    ws = []
    for (t, i), v in sec.items():
        ks = komsular(t, i, n, dairesel)
        d = mdl.NewIntVar(0, 3, f"d{t}{i}")
        mdl.Add(d == sum(sec[k] for k in ks)).OnlyEnforceIf(v)
        mdl.Add(d == 0).OnlyEnforceIf(v.Not())
        w = mdl.NewIntVar(0, 8, f"w{t}{i}")
        mdl.AddElement(d, OMEGA, w)
        ww = mdl.NewIntVar(0, 8, f"ww{t}{i}")
        mdl.Add(ww == w).OnlyEnforceIf(v)
        mdl.Add(ww == 0).OnlyEnforceIf(v.Not())
        ws.append(ww)
    mdl.Add(sum(ws) <= ust)
    coz = cp_model.CpSolver()
    coz.parameters.max_time_in_seconds = sure
    coz.parameters.num_workers = 1
    return coz.StatusName(coz.Solve(mdl))

sure = float(sys.argv[1]) if len(sys.argv) > 1 else 900.0
print("# dogrusal alt sinir: aciklik L, agirlik <= L + 7 olan kume var mi (INFEASIBLE = W(L) >= L + 8)", flush=True)
for L in range(19, 29):
    print(f"L={L} ust={L+7} {olur_mu(L + 1, False, L + 7, sure)}", flush=True)
print("# dairesel: butun bosluklar <= 2, agirlik <= 36 olan kume var mi", flush=True)
for m in range(5, 2 * BUTCE + 2):
    print(f"m={m} {olur_mu(m, True, BUTCE, sure)}", flush=True)
