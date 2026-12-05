#!/usr/bin/env python3
"""STRAT-401445B24A:
1. OR-Tools CP-SAT scan for m_max(D) = 2D + 1 over D = 65..100.
2. Exact k = 6 feasibility & k_min(D) scan over D = 35..67 to determine exact D_max(6) = 35.
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence
from ortools.sat.python import cp_model


def is_sidon_z(A: Sequence[int]) -> bool:
    sums = set()
    for i in range(len(A)):
        for j in range(i, len(A)):
            s = A[i] + A[j]
            if s in sums:
                return False
            sums.add(s)
    return True


def is_sidon_mod(A: Sequence[int], m: int) -> bool:
    if len({x % m for x in A}) < len(A):
        return False
    sums = set()
    for i in range(len(A)):
        for j in range(i, len(A)):
            s = (A[i] + A[j]) % m
            if s in sums:
                return False
            sums.add(s)
    return True


def verify_forcing_witness(D: int, A: Sequence[int]) -> bool:
    if not A or A[0] != 0 or A[-1] != D or sorted(set(A)) != list(A):
        return False
    if not is_sidon_z(A):
        return False
    if not is_sidon_mod(A, 2 * D + 1):
        return False
    return all(not is_sidon_mod(A, m) for m in range(1, 2 * D + 1))


def build_forcing_model(
    D: int,
    max_k: Optional[int] = None,
    min_k: Optional[int] = None,
    minimize_k: bool = False,
):
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(D + 1)]
    model.Add(x[0] == 1)
    model.Add(x[D] == 1)
    if max_k is not None:
        model.Add(sum(x) <= max_k)
    if min_k is not None:
        model.Add(sum(x) >= min_k)

    pair_vars_by_s: List[List[Any]] = [[] for _ in range(2 * D + 1)]
    for i in range(D + 1):
        pair_vars_by_s[2 * i].append(x[i])
        for j in range(i + 1, D + 1):
            y = model.NewBoolVar(f"y_{i}_{j}")
            model.Add(y <= x[i])
            model.Add(y <= x[j])
            model.Add(y >= x[i] + x[j] - 1)
            pair_vars_by_s[i + j].append(y)

    z = []
    for s in range(2 * D + 1):
        zs = model.NewBoolVar(f"z_{s}")
        model.Add(sum(pair_vars_by_s[s]) == zs)
        z.append(zs)

    for m in range(2, 2 * D + 1):
        b_list = []
        for r in range(m):
            terms = [z[s] for s in range(r, 2 * D + 1, m)]
            if len(terms) >= 2:
                b = model.NewBoolVar(f"b_{m}_{r}")
                model.Add(sum(terms) >= 2 * b)
                b_list.append(b)
        model.Add(sum(b_list) >= 1)

    if minimize_k:
        model.Minimize(sum(x))

    return model, x


def solve_instance(
    D: int,
    max_k: Optional[int] = None,
    min_k: Optional[int] = None,
    minimize_k: bool = False,
    time_limit: float = 30.0,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    model, x = build_forcing_model(D, max_k=max_k, min_k=min_k, minimize_k=minimize_k)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = 42
    status = solver.Solve(model)
    dt = time.perf_counter() - t0
    sname = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A = [i for i in range(D + 1) if solver.Value(x[i]) == 1]
        ok = verify_forcing_witness(D, A)
        return {
            "D": D,
            "m_max": 2 * D + 1,
            "witness": A,
            "k": len(A),
            "cp_sat_status": sname,
            "verified_independent": ok,
            "elapsed_sec": round(dt, 4),
        }
    return {
        "D": D,
        "m_max": None,
        "witness": None,
        "k": None,
        "cp_sat_status": sname,
        "verified_independent": False,
        "elapsed_sec": round(dt, 4),
    }


def main():
    root = Path(__file__).resolve().parent.parent
    out_dir = root / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    d65_100 = [solve_instance(D, minimize_k=False, time_limit=20.0) for D in range(65, 101)]
    k6_scan = [solve_instance(D, max_k=6, minimize_k=False, time_limit=30.0) for D in range(35, 68)]
    k6_by_d = {r["D"]: r for r in k6_scan}
    kmin_37_67 = []
    for D in range(37, 68):
        if k6_by_d[D]["cp_sat_status"] in ("OPTIMAL", "FEASIBLE"):
            rec = dict(k6_by_d[D])
            rec["k_min_exact"] = 6
            kmin_37_67.append(rec)
        elif k6_by_d[D]["cp_sat_status"] == "INFEASIBLE":
            rec7 = solve_instance(D, max_k=7, min_k=7, minimize_k=False, time_limit=30.0)
            if rec7["cp_sat_status"] in ("OPTIMAL", "FEASIBLE"):
                rec7["k_min_exact"] = 7
                kmin_37_67.append(rec7)
            elif rec7["cp_sat_status"] == "INFEASIBLE":
                rec8 = solve_instance(D, max_k=8, min_k=8, minimize_k=False, time_limit=30.0)
                rec8["k_min_exact"] = 8 if rec8["cp_sat_status"] in ("OPTIMAL", "FEASIBLE") else None
                kmin_37_67.append(rec8)
            else:
                rec7["k_min_exact"] = None
                kmin_37_67.append(rec7)
    dmax6_hits = [r["D"] for r in k6_scan if r["cp_sat_status"] in ("OPTIMAL", "FEASIBLE")]
    dmax6_unknown = [r["D"] for r in k6_scan if r["cp_sat_status"] not in ("OPTIMAL", "FEASIBLE", "INFEASIBLE")]
    result = {
        "paket_kodu": "STRAT-401445B24A",
        "solver": "OR-Tools CP-SAT 9.14.6206 (2 workers, seed=42)",
        "dmax6_hits_in_35_to_67": dmax6_hits,
        "dmax6_unknown_in_35_to_67": dmax6_unknown,
        "exact_D_max_6": max(dmax6_hits) if (dmax6_hits and not dmax6_unknown) else None,
        "witnesses_D65_to_100": d65_100,
        "k6_feasibility_D35_to_67": k6_scan,
        "exact_k_min_D37_to_67": kmin_37_67,
    }
    out_path = out_dir / "sidon_d65_100_and_dmax6_cpsat_STRAT-401445B24A.json"
    out_path.write_text(json.dumps(result, separators=(",", ":")), encoding="utf-8")


if __name__ == "__main__":
    main()
