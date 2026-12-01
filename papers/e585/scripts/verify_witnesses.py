#!/usr/bin/env python3
"""Re-verify every witness graph in data/lower_bounds.csv.

For each row: decode the graph6 string, check the number of vertices and edges,
check that the named witness file in the repository contains an isomorphic graph
(canonical labelling with nauty-labelg), and test for a nonempty 4-regular subgraph
with two independent 0/1 solvers (HiGHS through scipy.optimize.milp, and CP-SAT).
A graph with no nonempty 4-regular subgraph has no two edge-disjoint cycles on the
same vertex set.  Solvers give no certificate of infeasibility.

usage (from the repository root):
  python3 papers/e585/scripts/verify_witnesses.py [--csv FILE] [--only-derived] [--cpsat-seconds S] [--nmin N] [--nmax N]
Output: one line per row; final line "rows=.. ok=.. failed=..".
"""
import argparse
import csv
import os
import subprocess
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "adaylar", "s3_e585_ayni_koseli_iki_cevrim"))
from dort_duzenli import dec, four_regular_subgraph  # noqa: E402  (HiGHS model)


def cpsat(n, edges, seconds):
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{k}") for k in range(len(edges))]
    y = [m.NewBoolVar(f"y{v}") for v in range(n)]
    inc = [[] for _ in range(n)]
    for k, (i, j) in enumerate(edges):
        inc[i].append(x[k])
        inc[j].append(x[k])
    for v in range(n):
        m.Add(sum(inc[v]) == 4 * y[v])
    m.Add(sum(y) >= 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = seconds
    s.parameters.num_search_workers = 1
    r = s.Solve(m)
    return {cp_model.INFEASIBLE: "none", cp_model.OPTIMAL: "FOUND",
            cp_model.FEASIBLE: "FOUND"}.get(r, "unknown")


def canon(gs):
    r = subprocess.run(["nauty-labelg", "-q"], input="\n".join(gs) + "\n",
                       capture_output=True, text=True, check=True)
    return r.stdout.split()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cpsat-seconds", type=float, default=600)
    ap.add_argument("--nmin", type=int, default=1)
    ap.add_argument("--nmax", type=int, default=10**9)
    ap.add_argument("--csv", default="papers/e585/data/lower_bounds.csv")
    ap.add_argument("--only-derived", action="store_true")
    a = ap.parse_args()
    rows = list(csv.DictReader(open(os.path.join(ROOT, a.csv))))
    ok = bad = 0
    for r in rows:
        n0, e0 = int(r["n"]), int(r["edges"])
        if not a.nmin <= n0 <= a.nmax:
            continue
        if a.only_derived and not r.get("derived"):
            continue
        g = r["graph6"]
        n, edges = dec(g)
        f = os.path.join(ROOT, r["witness_file"])
        if r["witness_file"].endswith(".csv"):
            in_file = "inline"
        else:
            lines = [l.strip() for l in open(f) if l.strip()]
            in_file = "yes" if canon([g])[0] in set(canon(lines)) else "NO"
        t0 = time.time()
        h = "none" if (e0 == 0 or four_regular_subgraph(n, edges) is None) else "FOUND"
        t1 = time.time()
        c = "none" if e0 == 0 else cpsat(n, edges, a.cpsat_seconds)
        t2 = time.time()
        good = n == n0 and len(edges) == e0 and in_file != "NO" and h == "none" and c == "none"
        ok += good
        bad += not good
        print(f"n={n0} edges={e0} decoded=({n},{len(edges)}) file={in_file} "
              f"highs={h} ({t1 - t0:.1f}s) cpsat={c} ({t2 - t1:.1f}s) {'OK' if good else 'FAIL'}",
              flush=True)
    print(f"rows={ok + bad} ok={ok} failed={bad}")


if __name__ == "__main__":
    main()
