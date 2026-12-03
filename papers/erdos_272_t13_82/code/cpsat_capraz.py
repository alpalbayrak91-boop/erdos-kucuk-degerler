#!/usr/bin/python3
"""CP-SAT capraz denetimi (ortools yalniz /usr/bin/python3'te). C cozucuden tamamen bagimsiz model:
degiskenler = {1..N}'nin TUM bos olmayan altkumeleri (tekiller dahil, |A|>=2 indirgemesi YOK),
catisma = kesisimi bos ya da AP olmayan cift -> en cok biri secilir; yildizsiz kipte her e icin e'siz bir uye.
Kullanim: /usr/bin/python3 cpsat_capraz.py ns|all N T [sure_sn]   -> SAT (tanikla) / UNSAT / BILINMIYOR"""
import sys, time
from ortools.sat.python import cp_model


def ap(m, N):
    el = [i for i in range(N) if m >> i & 1]
    if not el:
        return False
    return len(el) <= 2 or all(el[k + 1] - el[k] == el[1] - el[0] for k in range(len(el) - 1))


def coz(kip, N, T, sure=600):
    V = list(range(1, 1 << N))
    md = cp_model.CpModel()
    x = {m: md.NewBoolVar(f"x{m}") for m in V}
    for i, a in enumerate(V):
        for b in V[i + 1:]:
            if not ap(a & b, N):
                md.AddBoolOr([x[a].Not(), x[b].Not()])
    md.Add(sum(x.values()) >= T)
    if kip == "ns":
        for e in range(N):
            md.AddBoolOr([x[m] for m in V if not (m >> e & 1)])
    # yansima simetrisi KULLANILMIYOR (bagimsizlik)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = sure
    s.parameters.num_workers = 2
    t0 = time.time()
    st = s.Solve(md)
    dt = time.time() - t0
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        tan = [m for m in V if s.Value(x[m])]
        return "SAT", tan, dt
    if st == cp_model.INFEASIBLE:
        return "UNSAT", None, dt
    return "BILINMIYOR", None, dt


if __name__ == "__main__":
    kip, N, T = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    sure = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    r, tan, dt = coz(kip, N, T, sure)
    print(f"CPSAT kip={kip} N={N} T={T} sonuc={r} sure={dt:.1f}s" + (f" tanik={','.join(map(str, tan))}" if tan else ""))
