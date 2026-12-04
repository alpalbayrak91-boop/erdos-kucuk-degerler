#!/usr/bin/env python3
"""
EYLEM-3920-12010950: Erdos Problem #709 — CP-SAT Scan of Finite 3-Block
Difference Systems under the Hadamard Bound for n = 12..16 (and n = 17 positive control).

Primary references:
  - https://www.erdosproblems.com/709
  - https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/709.lean
  - https://arxiv.org/abs/2601.16972 (W. van Doorn, 2026)
"""

from __future__ import annotations

import json
import math
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    from ortools.sat.python import cp_model
except ImportError:  # pragma: no cover
    cp_model = None


def hadamard_bound(m: int) -> int:
    """Hadamard determinant bound H(m) = floor((sqrt(6))^(m-2)) for m-vertex 3-AP incidence systems."""
    if m < 2:
        return 1
    return int(math.floor(6.0 ** ((m - 2) / 2.0)))


def enumerate_nontrivial_splits(m: int, target_n: int) -> Tuple[List[Tuple[int, int, int]], int]:
    """Enumerate symmetry-reduced (a <= c) positive splits (a, b, c) with a + b + c = m and min(ab, bc, ac) >= target_n."""
    total_sym = 0
    nontrivial: List[Tuple[int, int, int]] = []
    for a in range(1, m - 1):
        for b in range(1, m - a):
            c = m - a - b
            if a > c:
                continue
            total_sym += 1
            if min(a * b, b * c, a * c) >= target_n:
                nontrivial.append((a, b, c))
    return nontrivial, total_sym


@dataclass(frozen=True)
class SplitScanRecord:
    n: int
    m: int
    split: Tuple[int, int, int]
    hadamard_M_max: int
    mode: str
    status: str
    wall_time_s: float
    branches: int
    conflicts: int
    witness_M: Optional[int] = None
    witness_slopes: Optional[List[int]] = None
    witness_X: Optional[List[int]] = None
    witness_Y: Optional[List[int]] = None
    witness_Z: Optional[List[int]] = None


def solve_pure_3ap_split_cpsat(
    a: int,
    b: int,
    c: int,
    target_n: int,
    M_max: int,
    *,
    combinatorial_boxless: bool = False,
    time_limit: float = 30.0,
    num_workers: int = 2,
    branch_on_p: bool = False,
) -> SplitScanRecord:
    """Solve a single (a, b, c) 3-block pure 3-AP difference system using OR-Tools CP-SAT."""
    if cp_model is None:
        raise RuntimeError("ortools is required to run CP-SAT scans")
    t0 = time.perf_counter()
    m = a + b + c
    model = cp_model.CpModel()

    p = {
        (i, j, k): model.NewBoolVar(f"p_{i}_{j}_{k}")
        for i in range(a)
        for j in range(b)
        for k in range(c)
    }

    ik_active = {}
    for i in range(a):
        for k in range(c):
            v = model.NewBoolVar(f"ik_{i}_{k}")
            model.Add(v == sum(p[(i, j, k)] for j in range(b)))
            ik_active[(i, k)] = v

    for i in range(a):
        for j in range(b):
            model.Add(sum(p[(i, j, k)] for k in range(c)) <= 1)
    for j in range(b):
        for k in range(c):
            model.Add(sum(p[(i, j, k)] for i in range(a)) <= 1)
    for i in range(a):
        for k in range(c):
            model.Add(sum(p[(i, j, k)] for j in range(b)) <= 1)

    for i1 in range(a):
        for k1 in range(c):
            for i2 in range(i1, a):
                for k2 in range(k1, c):
                    if i1 == i2 and k1 == k2:
                        continue
                    for j1 in range(b):
                        for j2 in range(0, j1 + 1):
                            model.Add(p[(i1, j1, k1)] + p[(i2, j2, k2)] <= 1)

    for i1 in range(a):
        for j1 in range(b):
            for i2 in range(0, i1 + 1):
                for j2 in range(j1, b):
                    if i1 == i2 and j1 == j2:
                        continue
                    for k1 in range(c):
                        for k2 in range(0, k1 + 1):
                            model.Add(p[(i1, j1, k1)] + p[(i2, j2, k2)] <= 1)

    for j1 in range(b):
        for k1 in range(c):
            for j2 in range(j1, b):
                for k2 in range(0, k1 + 1):
                    if j1 == j2 and k1 == k2:
                        continue
                    for i1 in range(a):
                        for i2 in range(0, i1 + 1):
                            model.Add(p[(i1, j1, k1)] + p[(i2, j2, k2)] <= 1)

    s_cls = {
        (i, k): model.NewIntVar(0, a * c - 1, f"sc_{i}_{k}")
        for i in range(a)
        for k in range(c)
    }
    for i1 in range(a):
        for i2 in range(i1 + 1, a):
            for k1 in range(c):
                for k2 in range(k1 + 1, c):
                    for j in range(b):
                        model.Add(s_cls[(i1, k1)] == s_cls[(i2, k2)]).OnlyEnforceIf(
                            [p[(i1, j, k2)], p[(i2, j, k1)]]
                        )
                    model.Add(s_cls[(i1, k1)] != s_cls[(i2, k2)]).OnlyEnforceIf(
                        [ik_active[(i1, k1)], ik_active[(i2, k2)]]
                    )

    for i in range(a):
        model.Add(sum(ik_active[(i, k)] for k in range(c)) <= min(b, c))
    for k in range(c):
        model.Add(sum(ik_active[(i, k)] for i in range(a)) <= min(a, b))

    M_var = None
    x_vars: List[Any] = []
    y_vars: List[Any] = []
    z_vars: List[Any] = []
    if not combinatorial_boxless:
        M_var = model.NewIntVar(2, M_max, "M")
        x_vars = [model.NewIntVar(1, M_max, f"x_{i}") for i in range(a)]
        y_vars = [model.NewIntVar(3, 2 * M_max, f"y_{j}") for j in range(b)]
        z_vars = [model.NewIntVar(5, 3 * M_max, f"z_{k}") for k in range(c)]

        for i in range(a - 1):
            model.Add(x_vars[i] < x_vars[i + 1])
        model.Add(x_vars[a - 1] <= M_var)
        model.Add(y_vars[0] >= M_var + 1)
        for j in range(b - 1):
            model.Add(y_vars[j] < y_vars[j + 1])
        model.Add(y_vars[b - 1] <= 2 * M_var)
        model.Add(z_vars[0] >= 2 * M_var + 1)
        for k in range(c - 1):
            model.Add(z_vars[k] < z_vars[k + 1])
        model.Add(z_vars[c - 1] <= 3 * M_var)

        for i in range(a):
            for j in range(b):
                for k in range(c):
                    model.Add(x_vars[i] + z_vars[k] == 2 * y_vars[j]).OnlyEnforceIf(p[(i, j, k)])
                    model.Add(y_vars[j] - x_vars[i] <= M_var).OnlyEnforceIf(p[(i, j, k)])
                    model.Add(2 * x_vars[i] <= y_vars[j]).OnlyEnforceIf(p[(i, j, k)])
                    model.Add(2 * z_vars[k] - y_vars[j] >= 3 * M_var + 1).OnlyEnforceIf(p[(i, j, k)])

        ik_pairs = [(i, k) for i in range(a) for k in range(c)]
        for idx1 in range(len(ik_pairs)):
            i1, k1 = ik_pairs[idx1]
            for idx2 in range(idx1 + 1, len(ik_pairs)):
                i2, k2 = ik_pairs[idx2]
                if (i1 <= i2 and k1 >= k2) or (i1 >= i2 and k1 <= k2):
                    continue
                b_lt = model.NewBoolVar(f"lt_{i1}_{k1}_{i2}_{k2}")
                model.Add(z_vars[k1] - x_vars[i1] < z_vars[k2] - x_vars[i2]).OnlyEnforceIf(
                    [ik_active[(i1, k1)], ik_active[(i2, k2)], b_lt]
                )
                model.Add(z_vars[k1] - x_vars[i1] > z_vars[k2] - x_vars[i2]).OnlyEnforceIf(
                    [ik_active[(i1, k1)], ik_active[(i2, k2)], b_lt.Not()]
                )

    model.Add(sum(ik_active.values()) >= target_n)
    if branch_on_p:
        model.AddDecisionStrategy(
            list(p.values()), cp_model.CHOOSE_FIRST, cp_model.SELECT_MAX_VALUE
        )

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    elapsed = round(time.perf_counter() - t0, 4)
    status_name = solver.StatusName(status)

    w_M = None
    w_slopes = None
    w_X = None
    w_Y = None
    w_Z = None
    if not combinatorial_boxless and status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w_M = int(solver.Value(M_var))
        w_X = [int(solver.Value(v)) for v in x_vars]
        w_Y = [int(solver.Value(v)) for v in y_vars]
        w_Z = [int(solver.Value(v)) for v in z_vars]
        w_slopes = sorted(
            {
                w_Y[j] - w_X[i]
                for i in range(a)
                for j in range(b)
                for k in range(c)
                if solver.Value(p[(i, j, k)]) == 1
            }
        )

    return SplitScanRecord(
        n=target_n,
        m=m,
        split=(a, b, c),
        hadamard_M_max=M_max,
        mode="boxless_combinatorial" if combinatorial_boxless else "hadamard_arithmetic",
        status=status_name,
        wall_time_s=elapsed,
        branches=int(solver.NumBranches()),
        conflicts=int(solver.NumConflicts()),
        witness_M=w_M,
        witness_slopes=w_slopes,
        witness_X=w_X,
        witness_Y=w_Y,
        witness_Z=w_Z,
    )


def verify_crt_hall_collapse(divisors: Sequence[int], start0: int, k: int = 3) -> Dict[str, Any]:
    """Independently verify that `divisors` hit fewer than len(divisors) multiples in [start0, start0 + k*max(A))."""
    divs = sorted(divisors)
    M = divs[-1]
    win_len = k * M
    offsets = set()
    for d in divs:
        rem = start0 % d
        off = 0 if rem == 0 else d - rem
        cnt = 0
        while off < win_len:
            offsets.add(off)
            off += d
            cnt += 1
        assert cnt >= k, f"Divisor {d} has only {cnt} multiples in window"
    sorted_offsets = sorted(offsets)
    blocks = [
        [o for o in sorted_offsets if o < M],
        [o for o in sorted_offsets if M <= o < 2 * M],
        [o for o in sorted_offsets if 2 * M <= o < 3 * M],
    ]
    return {
        "n": len(divs),
        "M": M,
        "k": k,
        "window_len": win_len,
        "num_multiples": len(sorted_offsets),
        "block_sizes": [len(bl) for bl in blocks],
        "hall_violated": len(sorted_offsets) < len(divs),
        "offsets": sorted_offsets,
    }


def run_full_scan() -> Dict[str, Any]:
    t_start = time.perf_counter()
    summary_by_n: List[Dict[str, Any]] = []
    all_records: List[Dict[str, Any]] = []

    for n in range(12, 17):
        m = n - 1
        H = hadamard_bound(m)
        splits, total_sym = enumerate_nontrivial_splits(m, n)
        n_hadamard_recs = []
        n_boxless_recs = []
        for (a, b, c) in splits:
            rec_h = solve_pure_3ap_split_cpsat(a, b, c, n, H, combinatorial_boxless=False, time_limit=30.0)
            rec_b = solve_pure_3ap_split_cpsat(a, b, c, n, H, combinatorial_boxless=True, time_limit=30.0)
            n_hadamard_recs.append(rec_h)
            n_boxless_recs.append(rec_b)
            all_records.append(asdict(rec_h))
            all_records.append(asdict(rec_b))

        all_infeasible_h = all(r.status == "INFEASIBLE" for r in n_hadamard_recs)
        all_infeasible_b = all(r.status == "INFEASIBLE" for r in n_boxless_recs)
        summary_by_n.append(
            {
                "n": n,
                "m": m,
                "hadamard_bound_H": H,
                "total_symmetric_splits": total_sym,
                "nontrivial_splits_tested": len(splits),
                "all_hadamard_infeasible": all_infeasible_h,
                "all_boxless_infeasible": all_infeasible_b,
                "total_hadamard_time_s": round(sum(r.wall_time_s for r in n_hadamard_recs), 4),
                "total_boxless_time_s": round(sum(r.wall_time_s for r in n_boxless_recs), 4),
                "total_hadamard_branches": sum(r.branches for r in n_hadamard_recs),
                "total_hadamard_conflicts": sum(r.conflicts for r in n_hadamard_recs),
                "pure_3ap_verdict": "UNSAT (no 3-AP Hall collapse)" if (all_infeasible_h and all_infeasible_b) else "OPEN/SAT",
            }
        )

    H16 = hadamard_bound(16)
    rec17_boxless = solve_pure_3ap_split_cpsat(6, 4, 6, 17, H16, combinatorial_boxless=True, time_limit=30.0)
    rec17_arith = solve_pure_3ap_split_cpsat(
        6, 4, 6, 17, 400, combinatorial_boxless=False, time_limit=30.0, branch_on_p=True
    )
    all_records.append(asdict(rec17_boxless))
    all_records.append(asdict(rec17_arith))

    crt_m337 = verify_crt_hall_collapse(
        [257 + 5 * t for t in range(17)],
        717579670743292075107236244933646158,
        k=3,
    )
    crt_m394 = verify_crt_hall_collapse(
        [334, 337, 346, 349, 352, 355, 358, 361, 364, 367, 370, 373, 376, 379, 382, 391, 394],
        1012351596301072487250154735415074366033,
        k=3,
    )

    total_wall = round(time.perf_counter() - t_start, 4)
    return {
        "package_id": "EYLEM-3920-12010950",
        "ortools_version": "9.14.6206",
        "total_wall_time_s": total_wall,
        "pure_3ap_threshold_n_star": 17,
        "summary_n12_to_n16": summary_by_n,
        "n17_positive_control": {
            "hadamard_bound_H16": H16,
            "boxless_cpsat": asdict(rec17_boxless),
            "arithmetic_cpsat_M_le_400": asdict(rec17_arith),
            "crt_witness_M337": crt_m337,
            "crt_witness_M394": crt_m394,
        },
        "all_split_records": all_records,
    }


if __name__ == "__main__":
    res = run_full_scan()
    out_dir = Path(__file__).resolve().parent.parent / "results" / "erdos709_cpsat"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "cpsat_results_n12_17.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"DONE in {res['total_wall_time_s']}s; pure_3ap_threshold_n_star={res['pure_3ap_threshold_n_star']}")
