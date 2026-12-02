#!/usr/bin/env python3
"""Finite check for the theorem in ONSAV.md (Erdos 585, triple family T(m)).

For each m (3 | m) decide whether T(m) has a nonempty 4-regular subgraph, with two independent solvers:
HiGHS (scipy.optimize.milp) and CP-SAT (ortools).  Same 0/1 model as dort_duzenli.py / cpsat_tek.py:
x_e in {0,1} per edge, y_v in {0,1} per vertex, sum_{e at v} x_e = 4 y_v,
plus the following VALID cuts (each is satisfied by some 4-regular subgraph whenever one exists; proofs in ONSAV.md,
section "Valid cuts"):
  (C1) sum_{b in B, index(b) in {0,1,2}} y_b >= 1      (replaces sum y >= 1: H meets B, rotate by a multiple of 3)
  (C2) sum_{a in A} y_a <= 12                          (locality lemma, k <= 12)
  (C3) sum_{b in B} y_b <= 36                          (locality lemma, s <= 36)
  (C4) sum_{b in B} y_b <= 2 sum_{a in A} y_a + 12     (locality lemma, s <= 2k + 12)
  (C5, only with --kesme 2) sum_b y_b + sum_{bc in E(B)} z_bc <= 2 sum_a y_a + 12, with 0/1 variables
       z_bc >= y_b - y_c, z_bc >= y_c - y_b   (Lemma S(a): s + boundary <= 2k + 12)
--kesme 0 drops C2-C5 (C1 stays).
Mode "pencere" (window) additionally imposes
  (W)  for every i: sum_{b: index(b) in {i, ..., i+12} mod m} y_b >= 1     (every cyclic gap of S is <= 13)
which is NOT valid for arbitrary 4-regular subgraphs; it is the restricted problem of Theorem part (ii) in
ONSAV.md (for m >= 24 a subgraph with a gap >= 14 is handled by the compression lemma).  The default mode "tam"
decides the plain question with C1 and, depending on --kesme, C2-C4 (--kesme 1, the default) or C2-C5 (--kesme 2;
the run reported in the note, 1-2 December 2026, used --kip tam --kesme 2).  [Docstring corrected in the repository
copy, 2 Dec 2026; the code is unchanged from the version that ran.]

usage: denetim.py --m 21,24,...  |  --aralik 21 156     [--cozucu highs,cpsat] [--kip tam|pencere]
                  [--sure SANIYE] [--isci N] [--kayit kontrol.jsonl] [--log denetim.log] [--kesme 0|1]
Each result is one line in the log and one JSON line in the checkpoint; (m, solver, mode) already in the
checkpoint with a definite answer are skipped (restartable).
Output fields: m, n (vertices), kenar (edges), cozucu, kip, sonuc = YOK (no 4-regular subgraph) | VAR (found,
verified, written to bulgu_m<m>.txt) | BILINMIYOR (time limit), sure (wall s), cpu (process CPU s).
"""
import argparse
import json
import os
import sys
import time

BASE = [[(0, 1), (0, 11), (1, 6)], [(0, 8), (1, 2), (1, 5)],
        [(0, 7), (1, 1), (1, 10)], [(0, 0), (0, 3), (1, 9)]]   # = hiper_aile.py BASE["tam"]


def tm(m):
    """T(m) with the vertex numbering of hiper_aile.py: u1=0, u2=1, w=2, a's (base-major), x_0.., y_0..
    Returns n, edges, list of a-vertices, dict B-vertex -> index."""
    assert m % 3 == 0 and m >= 15
    tri = [sorted(((i + 3 * j) % m) + (m if t else 0) for t, i in base) for base in BASE for j in range(m // 3)]
    na = len(tri)
    n = 3 + na + 2 * m
    av = list(range(3, 3 + na))
    bv = lambda v: 3 + na + v           # v in 0..2m-1: x_v (v < m), y_{v-m}
    E = {(0, v) for v in range(1, n)} | {(1, v) for v in range(3, n)} | {(2, a) for a in av}
    for i in range(m):
        for p, q in ((i, (i + 1) % m), (i, m + i), (m + i, m + (i + 2) % m)):
            E.add(tuple(sorted((bv(p), bv(q)))))
    for a, t in zip(av, tri):
        E |= {(a, bv(v)) for v in t}
    E = sorted(E)
    assert len(E) == 15 * m + 2, (m, len(E))
    bidx = {bv(v): v % m for v in range(2 * m)}
    return n, E, av, bidx


def bedges(E, bidx):
    return [(i, j) for i, j in E if i in bidx and j in bidx]


def cuts(m, av, bidx, kip, kesme):
    """list of (coef dict, lo, hi) over the y-variables (vertex numbers); C5 (kesme >= 2) is added by the solvers"""
    C = [({b: 1 for b, i in bidx.items() if i < 3}, 1, None)]
    if kesme:
        C.append(({a: 1 for a in av}, None, 12))
        C.append(({b: 1 for b in bidx}, None, 36))
        d = {b: 1 for b in bidx}
        d.update({a: -2 for a in av})
        C.append((d, None, 12))
    if kip == "pencere":
        for i in range(m):
            W = {(i + r) % m for r in range(13)}
            C.append(({b: 1 for b, j in bidx.items() if j in W}, 1, None))
    return C


def verify(n, E, xs):
    used = [E[k] for k in range(len(E)) if xs[k]]
    deg = [0] * n
    for i, j in used:
        deg[i] += 1; deg[j] += 1
    S = [v for v in range(n) if deg[v]]
    return bool(S) and all(deg[v] == 4 for v in S), S, used


def solve_highs(n, E, C, sure, c5=None):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    me = len(E)
    BE, bset, av = c5 if c5 else ([], [], [])
    nz = len(BE)
    rows = n + len(C) + 2 * nz + (1 if c5 else 0)
    A = lil_matrix((rows, me + n + nz))
    lo = np.zeros(rows); hi = np.zeros(rows)
    for k, (i, j) in enumerate(E):
        A[i, k] = 1; A[j, k] = 1
    for v in range(n):
        A[v, me + v] = -4
    for r, (coef, l, h) in enumerate(C):
        for v, c in coef.items():
            A[n + r, me + v] = c
        lo[n + r] = -np.inf if l is None else l
        hi[n + r] = np.inf if h is None else h
    r0 = n + len(C)
    for k, (b, c) in enumerate(BE):          # z_k - y_b + y_c >= 0, z_k + y_b - y_c >= 0
        z = me + n + k
        A[r0 + 2 * k, z] = 1; A[r0 + 2 * k, me + b] = -1; A[r0 + 2 * k, me + c] = 1
        A[r0 + 2 * k + 1, z] = 1; A[r0 + 2 * k + 1, me + b] = 1; A[r0 + 2 * k + 1, me + c] = -1
        lo[r0 + 2 * k] = lo[r0 + 2 * k + 1] = 0; hi[r0 + 2 * k] = hi[r0 + 2 * k + 1] = np.inf
    if c5:                                    # sum_b y_b + sum z - 2 sum_a y_a <= 12
        rr = rows - 1
        for b in bset: A[rr, me + b] = 1
        for a in av: A[rr, me + a] = -2
        for k in range(nz): A[rr, me + n + k] = 1
        lo[rr] = -np.inf; hi[rr] = 12
    res = milp(c=np.zeros(me + n + nz), constraints=LinearConstraint(A.tocsr(), lo, hi),
               integrality=np.ones(me + n + nz), bounds=Bounds(0, 1), options={"time_limit": sure})
    if res.status == 2:
        return "YOK", None
    if res.x is not None and res.status == 0:
        return "VAR", [int(round(v)) for v in res.x[:me]]
    return "BILINMIYOR", None


def solve_cpsat(n, E, C, sure, isci, c5=None):
    from ortools.sat.python import cp_model
    md = cp_model.CpModel()
    x = [md.NewBoolVar(f"x{k}") for k in range(len(E))]
    y = [md.NewBoolVar(f"y{v}") for v in range(n)]
    inc = [[] for _ in range(n)]
    for k, (i, j) in enumerate(E):
        inc[i].append(x[k]); inc[j].append(x[k])
    for v in range(n):
        md.Add(sum(inc[v]) == 4 * y[v])
    for coef, l, h in C:
        expr = sum(c * y[v] for v, c in coef.items())
        if l is not None:
            md.Add(expr >= l)
        if h is not None:
            md.Add(expr <= h)
    if c5:
        BE, bset, av = c5
        z = [md.NewBoolVar(f"z{k}") for k in range(len(BE))]
        for k, (b, c) in enumerate(BE):
            md.Add(z[k] >= y[b] - y[c]); md.Add(z[k] >= y[c] - y[b])
        md.Add(sum(y[b] for b in bset) + sum(z) - 2 * sum(y[a] for a in av) <= 12)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = sure
    s.parameters.num_search_workers = isci
    r = s.Solve(md)
    if r == cp_model.INFEASIBLE:
        return "YOK", None
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return "VAR", [s.Value(v) for v in x]
    return "BILINMIYOR", None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--m")
    ap.add_argument("--aralik", nargs=2, type=int)
    ap.add_argument("--cozucu", default="highs,cpsat")
    ap.add_argument("--kip", default="tam", choices=["tam", "pencere"])
    ap.add_argument("--sure", type=float, default=3600)
    ap.add_argument("--isci", type=int, default=1)
    ap.add_argument("--kesme", type=int, default=1)
    ap.add_argument("--kayit", default="kontrol.jsonl")
    ap.add_argument("--log", default="denetim.log")
    g = ap.parse_args()
    if g.m:
        ms = [int(v) for v in g.m.split(",")]
    else:
        ms = [m for m in range(g.aralik[0], g.aralik[1] + 1) if m % 3 == 0]
    done = set()
    if os.path.exists(g.kayit):
        for line in open(g.kayit):
            r = json.loads(line)
            if r["sonuc"] in ("YOK", "VAR"):
                done.add((r["m"], r["cozucu"], r["kip"], r.get("kesme", 1)))
    for m in ms:
        n, E, av, bidx = tm(m)
        C = cuts(m, av, bidx, g.kip, g.kesme)
        c5 = (bedges(E, bidx), sorted(bidx), av) if g.kesme >= 2 else None
        for cz in g.cozucu.split(","):
            if (m, cz, g.kip, g.kesme) in done:
                continue
            t0 = time.time(); c0 = time.process_time()
            if cz == "highs":
                sonuc, xs = solve_highs(n, E, C, g.sure, c5)
            else:
                sonuc, xs = solve_cpsat(n, E, C, g.sure, g.isci, c5)
            dt = time.time() - t0; dc = time.process_time() - c0
            if sonuc == "VAR":
                ok, S, used = verify(n, E, xs)
                if not ok:
                    sonuc = "VAR_DOGRULANAMADI"
                with open(f"bulgu_m{m}_{cz}.txt", "w") as f:
                    f.write(f"m={m} dogrulandi={ok} S={S}\nedges={used}\n")
            rec = {"m": m, "n": n, "kenar": len(E), "cozucu": cz, "kip": g.kip, "kesme": g.kesme,
                   "sonuc": sonuc, "sure": round(dt, 1), "cpu": round(dc, 1), "isci": g.isci if cz == "cpsat" else 1}
            line = (f"m={m} n={n} kenar={len(E)} cozucu={cz} kip={g.kip} kesme={g.kesme} "
                    f"sonuc={sonuc} sure={dt:.1f}s cpu={dc:.1f}s")
            print(line, flush=True)
            with open(g.log, "a") as f:
                f.write(time.strftime("%Y-%m-%dT%H:%M:%S ") + line + "\n")
            with open(g.kayit, "a") as f:
                f.write(json.dumps(rec) + "\n")
            if sonuc.startswith("VAR"):
                print(f"!!! m={m}: 4-REGULAR SUBGRAPH FOUND by {cz} (see bulgu_m{m}_{cz}.txt)", flush=True)


if __name__ == "__main__":
    main()
