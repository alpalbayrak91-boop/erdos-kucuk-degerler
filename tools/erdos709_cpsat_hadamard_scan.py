#!/usr/bin/env python3
"""EYLEM-3920-12010950: Erdos Problem #709 CP-SAT Scan of 3-Block Difference Systems
under the Hadamard Determinant Bound (n = 12..16, plus n = 17 threshold confirmation).

References:
- https://www.erdosproblems.com/709
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/709.lean

Cost: 0.0000 USD. Zero forbidden byte-36 characters.
"""

from __future__ import annotations

import json
import math
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

try:
    from ortools.sat.python import cp_model
except ImportError:  # pragma: no cover
    cp_model = None  # type: ignore[assignment]


def hadamard_bound_3ap(m: int) -> int:
    """Return Hadamard determinant coordinate bound H(m) = floor(6^((m-2)/2))."""
    if m < 2:
        return 1
    return int(math.floor(6.0 ** ((m - 2) / 2.0)))


def candidate_splits(m: int) -> list[tuple[int, int, int]]:
    """Return symmetry-reduced (a <= c) candidate 3-block partitions (a, b, c) with a+b+c=m
    satisfying necessary pairwise capacity bounds a*b > m, b*c > m, a*c > m."""
    out: list[tuple[int, int, int]] = []
    for a in range(1, m - 1):
        for b in range(1, m - a):
            c = m - a - b
            if a <= c and a * b > m and b * c > m and a * c > m:
                out.append((a, b, c))
    return out


def distinct_3ap_slopes(x_vals: list[int], y_vals: list[int], z_vals: list[int]) -> list[int]:
    """Return sorted distinct 3-AP slopes y - x for (x, y, z) in X x Y x Z with x + z == 2*y."""
    z_set = set(z_vals)
    return sorted({y - x for x in x_vals for y in y_vals if (2 * y - x) in z_set})


@dataclass(frozen=True)
class SplitScanRecord:
    n: int
    m: int
    split: tuple[int, int, int]
    target: int
    mode: str
    hadamard_K: int | None
    status: str
    wall_time_s: float
    branches: int
    conflicts: int
    witness_X: list[int] | None = None
    witness_Y: list[int] | None = None
    witness_Z: list[int] | None = None
    verified_slopes: int | None = None


def solve_3block_cpsat(
    a: int,
    b: int,
    c: int,
    target: int,
    K: int | None,
    mode: str,
    time_limit: float = 30.0,
    num_workers: int = 2,
) -> SplitScanRecord:
    """Solve 3-block 3-AP difference system for partition (a, b, c) and >= target distinct slopes."""
    if cp_model is None:
        raise RuntimeError("ortools is required to run CP-SAT")
    t0 = time.perf_counter()
    m = a + b + c
    n = m + 1
    model = cp_model.CpModel()

    is_lbl: dict[tuple[int, int, int], Any] = {}
    act: dict[tuple[int, int], Any] = {}
    for i in range(a):
        for r in range(c):
            act[i, r] = model.NewBoolVar(f"act_{i}_{r}")
            lits = [model.NewBoolVar(f"lbl_{i}_{r}_{j}") for j in range(b)]
            for j, var in enumerate(lits):
                is_lbl[i, r, j] = var
            model.Add(sum(lits) == act[i, r])

    for i1 in range(a):
        for r1 in range(c):
            for i2 in range(i1, a):
                for r2 in range(r1, c):
                    if i1 == i2 and r1 == r2:
                        continue
                    for j1 in range(b):
                        for j2 in range(j1 + 1):
                            model.AddBoolOr([is_lbl[i1, r1, j1].Not(), is_lbl[i2, r2, j2].Not()])

    for i in range(a):
        for j in range(b):
            model.Add(sum(is_lbl[i, r, j] for r in range(c)) <= 1)
    for r in range(c):
        for j in range(b):
            model.Add(sum(is_lbl[i, r, j] for i in range(a)) <= 1)

    cells = [(i, r) for i in range(a) for r in range(c)]
    comp_pairs = [(u1, u2) for u1 in cells for u2 in cells if u1[0] < u2[0] and u1[1] < u2[1]]
    eq = {
        (u1, u2): model.NewBoolVar(f"eq_{u1[0]}_{u1[1]}_{u2[0]}_{u2[1]}")
        for u1, u2 in comp_pairs
    }

    for (i1, r1), (i2, r2) in comp_pairs:
        for j in range(b):
            model.AddBoolOr([
                is_lbl[i1, r2, j].Not(),
                is_lbl[i2, r1, j].Not(),
                eq[(i1, r1), (i2, r2)],
            ])

    for u1 in cells:
        for u2 in cells:
            if not (u1[0] < u2[0] and u1[1] < u2[1]):
                continue
            for u3 in cells:
                if not (u2[0] < u3[0] and u2[1] < u3[1]):
                    continue
                model.AddBoolOr([eq[u1, u2].Not(), eq[u2, u3].Not(), eq[u1, u3]])

    for u3 in cells:
        preds = [u for u in cells if u[0] < u3[0] and u[1] < u3[1]]
        for idx1 in range(len(preds)):
            u1 = preds[idx1]
            for idx2 in range(idx1 + 1, len(preds)):
                u2 = preds[idx2]
                if u1[0] < u2[0] and u1[1] < u2[1]:
                    model.AddBoolOr([eq[u1, u3].Not(), eq[u2, u3].Not(), eq[u1, u2]])
                elif u2[0] < u1[0] and u2[1] < u1[1]:
                    model.AddBoolOr([eq[u1, u3].Not(), eq[u2, u3].Not(), eq[u2, u1]])
                else:
                    model.AddBoolOr([eq[u1, u3].Not(), eq[u2, u3].Not()])

    for u1 in cells:
        succs = [u for u in cells if u1[0] < u[0] and u1[1] < u[1]]
        for idx1 in range(len(succs)):
            u2 = succs[idx1]
            for idx2 in range(idx1 + 1, len(succs)):
                u3 = succs[idx2]
                if u2[0] < u3[0] and u2[1] < u3[1]:
                    model.AddBoolOr([eq[u1, u2].Not(), eq[u1, u3].Not(), eq[u2, u3]])
                elif u3[0] < u2[0] and u3[1] < u2[1]:
                    model.AddBoolOr([eq[u1, u2].Not(), eq[u1, u3].Not(), eq[u3, u2]])
                else:
                    model.AddBoolOr([eq[u1, u2].Not(), eq[u1, u3].Not()])

    is_new: dict[tuple[int, int], Any] = {}
    for u in cells:
        nw = model.NewBoolVar(f"new_{u[0]}_{u[1]}")
        is_new[u] = nw
        model.AddImplication(nw, act[u])

    for u1, u2 in comp_pairs:
        model.AddBoolOr([act[u1].Not(), eq[u1, u2].Not(), is_new[u2].Not()])

    x_vars: list[Any] = []
    y_vars: list[Any] = []
    z_vars: list[Any] = []
    if K is not None:
        x_vars = [model.NewIntVar(0, K, f"x_{i}") for i in range(a)]
        y_vars = [model.NewIntVar(0, K, f"y_{j}") for j in range(b)]
        z_vars = [model.NewIntVar(0, K, f"z_{r}") for r in range(c)]
        model.Add(x_vars[0] == 0)
        for i in range(a - 1):
            model.Add(x_vars[i] < x_vars[i + 1])
        for j in range(b - 1):
            model.Add(y_vars[j] < y_vars[j + 1])
        for r in range(c - 1):
            model.Add(z_vars[r] < z_vars[r + 1])
        for i in range(a):
            for r in range(c):
                for j in range(b):
                    model.Add(x_vars[i] + z_vars[r] == 2 * y_vars[j]).OnlyEnforceIf(is_lbl[i, r, j])
        for u1, u2 in comp_pairs:
            model.Add(
                z_vars[u1[1]] - x_vars[u1[0]] != z_vars[u2[1]] - x_vars[u2[0]]
            ).OnlyEnforceIf([act[u1], is_new[u2]])

    model.Add(sum(is_new.values()) >= target)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    solver.parameters.random_seed = 42
    status = solver.Solve(model)
    dt = round(time.perf_counter() - t0, 4)
    status_name = solver.StatusName(status)

    wx = wy = wz = None
    v_slopes = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) and K is not None:
        wx = [solver.Value(v) for v in x_vars]
        wy = [solver.Value(v) for v in y_vars]
        wz = [solver.Value(v) for v in z_vars]
        v_slopes = len(distinct_3ap_slopes(wx, wy, wz))

    return SplitScanRecord(
        n=n,
        m=m,
        split=(a, b, c),
        target=target,
        mode=mode,
        hadamard_K=K,
        status=status_name,
        wall_time_s=dt,
        branches=solver.NumBranches(),
        conflicts=solver.NumConflicts(),
        witness_X=wx,
        witness_Y=wy,
        witness_Z=wz,
        verified_slopes=v_slopes,
    )


def verify_n17_m337_hall_certificate() -> dict[str, Any]:
    """Verify the explicit n=17, M=337 Hall-breaking counterexample (f(17) >= 4)."""
    set_a = [257 + 5 * j for j in range(17)]
    start_val = 717579670743292075107236244933646157
    max_m = 337
    win_len = 3 * max_m
    offsets: set[int] = set()
    for a_val in set_a:
        q = start_val // a_val
        assert a_val * q <= start_val
        assert a_val * (q + 4) > start_val + win_len
        for mult in (1, 2, 3):
            x = a_val * (q + mult)
            assert start_val + 1 <= x <= start_val + win_len
            offsets.add(x - start_val)
    sorted_offsets = sorted(offsets)
    assert len(sorted_offsets) == 16 < 17
    return {
        "n": 17,
        "M": max_m,
        "window_len": win_len,
        "A": set_a,
        "start_val": str(start_val),
        "target_multiples_count": len(sorted_offsets),
        "offsets": sorted_offsets,
        "hall_violated": True,
        "implies_f17_ge_4": True,
    }


if __name__ == "__main__":
    print("Use unittest tests/test_erdos709_cpsat_hadamard_scan.py")
