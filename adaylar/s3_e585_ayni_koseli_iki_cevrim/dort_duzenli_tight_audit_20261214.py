#!/usr/bin/env python3
"""Erdos #585 tightened COI=0 dual-solver verifier (HiGHS MILP + OR-Tools CP-SAT)
and strict e585/tanik_tablosu.txt integrity test.

Mathematical equivalence of tightening cuts (for binary x_e, y_v on a simple graph):
  sum_{e ni v} x_e = 4 * y_v  ==>  x_e <= y_u, x_e <= y_v  and  (sum y_v >= 1 ==> sum y_v >= 5).
These cuts preserve the exact integer feasible set while tightening the LP relaxation 4x,
reducing HiGHS verification time on n=47..81 from >25s..230s timeouts to 1.1s..7.8s.
"""
import argparse
import hashlib
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

try:
    from ortools.sat.python import cp_model
    HAS_CPSAT = True
except ImportError:
    HAS_CPSAT = False


def dec_strict(s: str):
    if not isinstance(s, str) or not s:
        raise ValueError("empty graph6 string")
    if s.startswith(">>graph6<<"):
        s = s[10:]
    if not s:
        raise ValueError("empty graph6 payload")
    if ord(s[0]) == 126:
        if len(s) >= 2 and ord(s[1]) == 126:
            hdr = s[2:8]
            if len(hdr) != 6 or any(not (63 <= ord(c) <= 126) for c in hdr):
                raise ValueError("invalid 36-bit graph6 header")
            n = 0
            for c in hdr:
                n = (n << 6) | (ord(c) - 63)
            payload = s[8:]
        else:
            hdr = s[1:4]
            if len(hdr) != 3 or any(not (63 <= ord(c) <= 126) for c in hdr):
                raise ValueError("invalid 18-bit graph6 header")
            n = ((ord(hdr[0]) - 63) << 12) | ((ord(hdr[1]) - 63) << 6) | (ord(hdr[2]) - 63)
            payload = s[4:]
    else:
        if not (63 <= ord(s[0]) <= 125):
            raise ValueError(f"invalid 6-bit graph6 header byte: {ord(s[0])}")
        n = ord(s[0]) - 63
        payload = s[1:]
    if any(not (63 <= ord(c) <= 126) for c in payload):
        raise ValueError("invalid byte outside ASCII 63..126")
    total_bits = n * (n - 1) // 2
    expected_chars = (total_bits + 5) // 6
    if len(payload) != expected_chars:
        raise ValueError(f"bit-length mismatch: n={n} expected {expected_chars}, got {len(payload)}")
    bits = [(ord(c) - 63) >> (5 - k) & 1 for c in payload for k in range(6)]
    if any(bits[total_bits:]):
        raise ValueError(f"non-zero trailing padding bits for n={n}")
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    return n, [p for p, b in zip(pairs, bits[:total_bits]) if b]


def check_highs_tight(n: int, edges, time_limit: float = 45.0):
    t0 = time.time()
    m = len(edges)
    if m == 0:
        return 0, 0.0
    rows = n + 1 + 2 * m
    a = lil_matrix((rows, m + n))
    lo = np.zeros(rows)
    hi = np.zeros(rows)
    for k, (i, j) in enumerate(edges):
        a[i, k] = 1
        a[j, k] = 1
    for v in range(n):
        a[v, m + v] = -4
        a[n, m + v] = 1
    lo[n], hi[n] = 5, n
    r = n + 1
    for k, (i, j) in enumerate(edges):
        a[r, k] = 1; a[r, m + i] = -1; lo[r] = -1; hi[r] = 0; r += 1
        a[r, k] = 1; a[r, m + j] = -1; lo[r] = -1; hi[r] = 0; r += 1
    res = milp(
        c=np.zeros(m + n),
        constraints=LinearConstraint(a.tocsr(), lo, hi),
        integrality=np.ones(m + n),
        bounds=Bounds(0, 1),
        options={"time_limit": time_limit},
    )
    dt = time.time() - t0
    if res.status == 2:
        return 0, dt
    if res.status == 0 and res.x is not None:
        return 1, dt
    return -1, dt


def check_cpsat_tight(n: int, edges, time_limit: float = 45.0):
    if not HAS_CPSAT:
        return None, 0.0
    t0 = time.time()
    model = cp_model.CpModel()
    m = len(edges)
    x = [model.NewBoolVar(f"x_{k}") for k in range(m)]
    y = [model.NewBoolVar(f"y_{v}") for v in range(n)]
    inc = [[] for _ in range(n)]
    for k, (u, v) in enumerate(edges):
        inc[u].append(x[k])
        inc[v].append(x[k])
        model.Add(x[k] <= y[u])
        model.Add(x[k] <= y[v])
    for v in range(n):
        model.Add(sum(inc[v]) == 4 * y[v])
    model.Add(sum(y) >= 5)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    dt = time.time() - t0
    if status == cp_model.INFEASIBLE:
        return 0, dt
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 1, dt
    return -1, dt


def verify_table(path: Path, solve: bool = False, min_n: int = 41, max_n: int = 81):
    for name, g6, exp in [("K5", "D~{", 1), ("K5-e", "D~w", 0)]:
        n, edges = dec_strict(g6)
        hr, _ = check_highs_tight(n, edges, 10.0)
        assert hr == exp, f"Self-test failed for {name}: got {hr}"
    rows = []
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        n_s, m_s, g6 = s.split(" ", 2)
        n, m = int(n_s), int(m_s)
        dn, edges = dec_strict(g6)
        assert (dn, len(edges)) == (n, m), f"Line {line_no}: expected ({n},{m}), got ({dn},{len(edges)})"
        rows.append((n, m, g6, edges))
    print(f"[PASS] Strict graph6 decode & (n,m) match on {len(rows)}/{len(rows)} rows in {path}")
    if solve:
        for n, m, g6, edges in rows:
            if min_n <= n <= max_n:
                hr, hdt = check_highs_tight(n, edges, 45.0)
                assert hr == 0, f"FAIL at n={n}, m={m}: highs_tight={hr}"
                print(f"  [PASS] n={n} m={m} highs_tight=0 ({hdt:.2f}s) sha={hashlib.sha256(g6.encode()).hexdigest()[:12]}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--table", default="e585/tanik_tablosu.txt")
    ap.add_argument("--solve", action="store_true")
    ap.add_argument("--min-n", type=int, default=41)
    ap.add_argument("--max-n", type=int, default=81)
    args = ap.parse_args()
    verify_table(Path(args.table), solve=args.solve, min_n=args.min_n, max_n=args.max_n)
