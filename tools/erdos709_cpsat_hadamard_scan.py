#!/usr/bin/env python3
"""
Erdos Problem #709: CP-SAT Scan of Finite 3-Block Difference Systems under Hadamard Bound (n = 12..16, threshold n* = 17).

Cost: 0.0000 USD.
"""

from __future__ import annotations

import json
import math
import platform
import sys
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

try:
    import ortools
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except ImportError:
    ortools = None
    cp_model = None
    HAS_ORTOOLS = False


def hadamard_bound(m: int) -> int:
    """Hadamard coordinate bound floor(6^((m - 2) / 2)) for 3-block 3-AP systems of size m."""
    if m < 2:
        raise ValueError("m must be >= 2")
    return int(math.floor(6 ** ((m - 2) / 2.0)))


def candidate_splits(m: int) -> List[Tuple[int, int, int]]:
    """Return all symmetry-reduced (a <= c) partitions (a, b, c) of m with min(ab, bc, ac) > m."""
    out: List[Tuple[int, int, int]] = []
    for a in range(1, m - 1):
        for b in range(1, m - a):
            c = m - a - b
            if a <= c and a * b > m and b * c > m and a * c > m:
                out.append((a, b, c))
    return out


def total_positive_splits(m: int) -> int:
    """Total ordered positive integer 3-compositions a + b + c = m: C(m - 1, 2)."""
    return (m - 1) * (m - 2) // 2


def distinct_3ap_slopes(X: List[int], Y: List[int], Z: List[int]) -> List[int]:
    """Return sorted distinct 3-AP slopes y - x where x in X, y in Y, 2*y - x in Z."""
    zset = set(Z)
    slopes = {y - x for x in X for y in Y if (2 * y - x) in zset}
    return sorted(slopes)


def verify_n17_m337_erdos709_witness() -> Dict[str, Any]:
    """Verify concrete Erdos #709 counterexample at n=17, k=3 (M=337, window 3*M=1011, 16 multiples)."""
    set_a = [257 + 5 * k for k in range(17)]
    assert set_a[-1] == 337 and len(set_a) == 17
    start_val = 717579670743292075107236244933646157
    max_m = 337
    win_len = 3 * max_m
    offsets = set()
    for a in set_a:
        q = start_val // a
        assert a * q <= start_val
        assert a * (q + 4) > start_val + win_len
        for mult_idx in (1, 2, 3):
            val = a * (q + mult_idx)
            assert start_val + 1 <= val <= start_val + win_len
            offsets.add(val - start_val)
    sorted_offsets = sorted(offsets)
    return {
        "n": len(set_a),
        "k": 3,
        "M": max_m,
        "window_len": win_len,
        "A": set_a,
        "start_val": str(start_val),
        "target_multiples_count": len(sorted_offsets),
        "offsets": sorted_offsets,
        "hall_violated": len(sorted_offsets) < len(set_a),
    }


@dataclass
class SplitScanResult:
    n: int
    m: int
    split: List[int]
    target: int
    hadamard_H: int
    mode: str
    status: str
    wall_time_s: float
    branches: int
    conflicts: int
    booleans: int
    witness: Optional[Dict[str, Any]] = None


def solve_split_cpsat(
    a: int,
    b: int,
    c: int,
    target: int,
    H: int,
    *,
    include_coords: bool = True,
    enforce_coord_alldiff: bool = False,
    minimize_span: bool = False,
    time_limit: float = 30.0,
    num_workers: int = 2,
) -> Tuple[SplitScanResult, str]:
    """Solve one 3-block split (a, b, c) with OR-Tools CP-SAT and return (result, solver_log)."""
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is not installed in this Python environment")

    m = a + b + c
    n = m + 1
    t0 = time.perf_counter()
    model = cp_model.CpModel()

    e: Dict[Tuple[int, int, int], Any] = {}
    act: Dict[Tuple[int, int], Any] = {}
    sel: Dict[Tuple[int, int], Any] = {}
    for i in range(a):
        for r in range(c):
            rv = [model.NewBoolVar(f"e_{i}_{j}_{r}") for j in range(b)]
            for j, v in enumerate(rv):
                e[(i, j, r)] = v
            model.AddAtMostOne(rv)
            av = model.NewBoolVar(f"act_{i}_{r}")
            model.Add(av == sum(rv))
            act[(i, r)] = av
            sv = model.NewBoolVar(f"sel_{i}_{r}")
            model.AddImplication(sv, av)
            sel[(i, r)] = sv

    for i in range(a):
        for j in range(b):
            model.AddAtMostOne([e[(i, j, r)] for r in range(c)])
    for r in range(c):
        for j in range(b):
            model.AddAtMostOne([e[(i, j, r)] for i in range(a)])

    lo = {(i, r): model.NewIntVar(0, b, f"lo_{i}_{r}") for i in range(a) for r in range(c)}
    hi = {(i, r): model.NewIntVar(-1, b - 1, f"hi_{i}_{r}") for i in range(a) for r in range(c)}
    for i in range(a):
        for r in range(c):
            for j in range(b):
                model.Add(lo[(i, r)] <= j).OnlyEnforceIf(e[(i, j, r)])
                model.Add(hi[(i, r)] >= j).OnlyEnforceIf(e[(i, j, r)])
                if i + 1 < a:
                    model.Add(lo[(i + 1, r)] >= j + 1).OnlyEnforceIf(e[(i, j, r)])
                if r + 1 < c:
                    model.Add(lo[(i, r + 1)] >= j + 1).OnlyEnforceIf(e[(i, j, r)])
                if i > 0:
                    model.Add(hi[(i - 1, r)] <= j - 1).OnlyEnforceIf(e[(i, j, r)])
                if r > 0:
                    model.Add(hi[(i, r - 1)] <= j - 1).OnlyEnforceIf(e[(i, j, r)])
            if i + 1 < a:
                model.Add(lo[(i + 1, r)] >= lo[(i, r)])
                model.Add(hi[(i, r)] <= hi[(i + 1, r)])
            if r + 1 < c:
                model.Add(lo[(i, r + 1)] >= lo[(i, r)])
                model.Add(hi[(i, r)] <= hi[(i, r + 1)])

    n_cells = a * c
    cls = {(i, r): model.NewIntVar(0, n_cells - 1, f"cls_{i}_{r}") for i in range(a) for r in range(c)}
    for i1 in range(a):
        for i2 in range(i1 + 1, a):
            for r1 in range(c):
                for r2 in range(r1 + 1, c):
                    for j in range(b):
                        model.Add(cls[(i1, r1)] == cls[(i2, r2)]).OnlyEnforceIf(
                            [e[(i1, j, r2)], e[(i2, j, r1)]]
                        )

    cls_eff = []
    for i in range(a):
        for r in range(c):
            cv = model.NewIntVar(0, 2 * n_cells - 1, f"ceff_{i}_{r}")
            model.Add(cv == cls[(i, r)]).OnlyEnforceIf(sel[(i, r)])
            model.Add(cv == n_cells + i * c + r).OnlyEnforceIf(sel[(i, r)].Not())
            cls_eff.append(cv)
    model.AddAllDifferent(cls_eff)

    x_vars = y_vars = z_vars = None
    if include_coords:
        x_vars = [model.NewIntVar(0, 0 if i == 0 else H, f"x_{i}") for i in range(a)]
        z_vars = [model.NewIntVar(0, 0 if r == 0 else H, f"z_{r}") for r in range(c)]
        y_vars = [model.NewIntVar(0, H, f"y_{j}") for j in range(b)]
        for i in range(1, a):
            model.Add(x_vars[i] >= x_vars[i - 1] + 1)
        for r in range(1, c):
            model.Add(z_vars[r] >= z_vars[r - 1] + 1)
        for j in range(1, b):
            model.Add(y_vars[j] >= y_vars[j - 1] + 1)
        for i in range(a):
            for r in range(c):
                for j in range(b):
                    model.Add(x_vars[i] + z_vars[r] == 2 * y_vars[j]).OnlyEnforceIf(e[(i, j, r)])
        if enforce_coord_alldiff:
            d_eff = []
            for i in range(a):
                for r in range(c):
                    dummy = 2 * H + 1 + i * c + r
                    dv = model.NewIntVar(-H, dummy, f"deff_{i}_{r}")
                    model.Add(dv == z_vars[r] - x_vars[i]).OnlyEnforceIf(sel[(i, r)])
                    model.Add(dv == dummy).OnlyEnforceIf(sel[(i, r)].Not())
                    d_eff.append(dv)
            model.AddAllDifferent(d_eff)
        if minimize_span:
            model.Minimize(x_vars[a - 1] + z_vars[c - 1])

    model.Add(sum(sel.values()) >= target)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    solver.parameters.random_seed = 42
    status = solver.Solve(model)
    dt = time.perf_counter() - t0
    status_name = solver.StatusName(status)

    witness: Optional[Dict[str, Any]] = None
    if include_coords and status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        X = [int(solver.Value(v)) for v in x_vars]
        Y = [int(solver.Value(v)) for v in y_vars]
        Z = [int(solver.Value(v)) for v in z_vars]
        slopes = distinct_3ap_slopes(X, Y, Z)
        witness = {
            "X": X,
            "Y": Y,
            "Z": Z,
            "distinct_slopes_count": len(slopes),
            "slopes": slopes,
        }

    mode_str = "hadamard_coords+alldiff" if (include_coords and enforce_coord_alldiff) else (
        "hadamard_coords" if include_coords else "unbounded_combinatorial"
    )
    res = SplitScanResult(
        n=n,
        m=m,
        split=[a, b, c],
        target=target,
        hadamard_H=H,
        mode=mode_str,
        status=status_name,
        wall_time_s=round(dt, 4),
        branches=int(solver.NumBranches()),
        conflicts=int(solver.NumConflicts()),
        booleans=int(solver.NumBooleans()),
        witness=witness,
    )
    log_line = (
        f"n={n} m={m} split=({a},{b},{c}) target={target} H={H} mode={mode_str} "
        f"status={status_name} time_s={res.wall_time_s:.4f} branches={res.branches} "
        f"conflicts={res.conflicts} booleans={res.booleans}"
    )
    return res, log_line


if __name__ == "__main__":
    print("Run via tests or import solve_split_cpsat; ortools available:", HAS_ORTOOLS)
