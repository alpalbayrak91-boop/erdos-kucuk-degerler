#!/usr/bin/env python3
"""STRAT-193369AD01 / EYLEM-73811:
Independent verifier and OR-Tools CP-SAT scanner for modular Sidon embedding thresholds m_max(D)
and the sharpened disjoint wasted-pair analytical bound D_max(5) <= 32 (closing D >= 36).
"""
from __future__ import annotations

import json
import time
from itertools import product
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple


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


def disjoint_waste_analytical_bound(k: int) -> int:
    """Exact maximum of p*r - W over all valid Sidon trichotomies of the interior sums."""
    m_int = k - 2
    base_p = k - 1
    base_r = k - 1
    base_waste = m_int * (m_int + 1) // 2
    pairs = [(i, j) for i in range(1, m_int + 1) for j in range(i, m_int + 1)]
    best = -1
    for cfg in product(("lo", "eq", "hi"), repeat=len(pairs)):
        if cfg.count("eq") > 1:
            continue
        p = base_p + cfg.count("lo")
        r = base_r + cfg.count("hi")
        w = base_waste
        for (i, j), st in zip(pairs, cfg):
            if st == "lo":
                w += j
            elif st == "hi":
                w += k - 1 - i
        val = p * r - w
        if val > best:
            best = val
    return best


def exhaustive_k5_scan(d_lo: int = 23, d_hi: int = 32) -> Dict[int, List[Tuple[int, ...]]]:
    """Exhaustive scan of all 5-element Sidon sets on [0, D] for D in [d_lo, d_hi]."""
    hits: Dict[int, List[Tuple[int, ...]]] = {}
    for D in range(d_lo, d_hi + 1):
        found: List[Tuple[int, ...]] = []
        for a1 in range(1, D - 2):
            for a2 in range(a1 + 1, D - 1):
                s0 = {0, a1, a2, D, 2 * a1, a1 + a2, a1 + D, 2 * a2, a2 + D, 2 * D}
                if len(s0) < 10:
                    continue
                for a3 in range(a2 + 1, D):
                    ns = {a3, a1 + a3, a2 + a3, 2 * a3, a3 + D}
                    if len(ns) < 5 or not ns.isdisjoint(s0):
                        continue
                    A = (0, a1, a2, a3, D)
                    if verify_forcing_witness(D, A):
                        found.append(A)
        if found:
            hits[D] = found
    return hits


def solve_mmax_cpsat(D: int, minimize_k: bool = False, time_limit: float = 15.0) -> Dict[str, Any]:
    from ortools.sat.python import cp_model

    t0 = time.perf_counter()
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(D + 1)]
    model.Add(x[0] == 1)
    model.Add(x[D] == 1)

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

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = 42
    status = solver.Solve(model)
    dt = time.perf_counter() - t0
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A = [i for i in range(D + 1) if solver.Value(x[i]) == 1]
        ok = verify_forcing_witness(D, A)
        return {
            "D": D,
            "m_max": 2 * D + 1,
            "witness": A,
            "k": len(A),
            "cp_sat_status": solver.StatusName(status),
            "verified_independent": ok,
            "elapsed_sec": round(dt, 4),
        }
    return {
        "D": D,
        "m_max": None,
        "witness": None,
        "k": None,
        "cp_sat_status": solver.StatusName(status),
        "verified_independent": False,
        "elapsed_sec": round(dt, 4),
    }


def verify_json_file(json_path: Path) -> Dict[str, Any]:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    witnesses = data["witnesses_D17_to_64"]
    checked = 0
    for rec in witnesses:
        D = rec["D"]
        A = rec["witness"]
        assert rec["m_max"] == 2 * D + 1, f"m_max mismatch at D={D}"
        assert verify_forcing_witness(D, A), f"Witness verification failed at D={D}: {A}"
        checked += 1
    kmin_checked = 0
    for rec in data["exact_k_min_D1_to_36"]:
        if rec["D"] in (2, 5):
            continue
        assert verify_forcing_witness(rec["D"], rec["witness"]), f"k_min witness failed at D={rec['D']}"
        kmin_checked += 1
    return {
        "witnesses_checked": checked,
        "kmin_checked": kmin_checked,
        "d_range": data["d_range"],
        "all_verified": True,
    }
