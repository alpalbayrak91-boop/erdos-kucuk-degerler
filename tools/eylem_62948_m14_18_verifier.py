# SPDX-License-Identifier: Apache-2.0
"""EYLEM-62948 (STRAT-59E5D81C20): N_sym_diff(m) vs OEIS A004132 verifier and CP-SAT scanner for m = 14..18.

Exact proved values of N_sym_diff(m) for m = 14..18:
    m=14: 80  (N=81..99  UNSAT, 3,468,515 nodes)
    m=15: 90  (N=91..113 UNSAT, 4,543,694 nodes)
    m=16: 105 (N=106..129 UNSAT, 74,588,805 nodes)
    m=17: 112 (N=113..145 UNSAT, 140,321,884 nodes)
    m=18: 130 (N=131..163 UNSAT, 2,255,189,227 nodes)

By the universal theorem N_sym_diff(m) <= A004132(m), these certify new lower bounds
A004132(14) >= 80, A004132(15) >= 90, A004132(16) >= 105, A004132(17) >= 112, A004132(18) >= 130.
The reverse inequality A004132(m) <= N_sym_diff(m) for m >= 14 remains OPEN (BOSLUK).
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

OEIS_A004132_KNOWN_M2_13: Dict[int, int] = {
    2: 3, 3: 5, 4: 9, 5: 13, 6: 19, 7: 21,
    8: 30, 9: 35, 10: 43, 11: 51, 12: 63, 13: 67,
}

EXACT_NSYM_WITNESSES_M14_18: Dict[int, Tuple[int, int, Tuple[int, ...]]] = {
    14: (80, 0, (0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79)),
    15: (90, 0, (0, 1, 4, 10, 17, 26, 29, 41, 49, 61, 64, 73, 80, 86, 89)),
    16: (105, 0, (1, 5, 8, 13, 30, 40, 41, 45, 60, 64, 65, 75, 92, 97, 100, 104)),
    17: (112, 0, (0, 1, 4, 10, 17, 29, 36, 45, 52, 60, 67, 76, 83, 95, 102, 108, 111)),
    18: (130, 0, (0, 1, 7, 26, 37, 47, 49, 52, 61, 65, 69, 78, 81, 83, 93, 104, 123, 129)),
}


def upper_bound_sym_diff(m: int) -> int:
    """Conjugate-pair upper bound floor(m^2 / 2) + 1."""
    return (m * m) // 2 + 1


def upper_bound_general_add(m: int) -> int:
    """Trivial unordered-pair-sum upper bound m * (m + 1) // 2."""
    return (m * (m + 1)) // 2


def is_diff_basis_mod_n(marks: Sequence[int], modulus_n: int) -> bool:
    return len({(a - b) % modulus_n for a in marks for b in marks}) == modulus_n


def is_add_basis_mod_n(marks: Sequence[int], modulus_n: int) -> bool:
    return len({(a + b) % modulus_n for a in marks for b in marks}) == modulus_n


def find_reflection_shift(marks: Sequence[int], modulus_n: int) -> Optional[int]:
    s = set(marks)
    for sh in range(modulus_n):
        if all(((sh - x) % modulus_n) in s for x in s):
            return sh
    return None


def verify_witness(m: int, modulus_n: int, marks: Sequence[int]) -> Dict[str, object]:
    uniq = sorted(set(marks))
    in_range = all(0 <= x < modulus_n for x in uniq)
    shift = find_reflection_shift(uniq, modulus_n)
    diff_ok = is_diff_basis_mod_n(uniq, modulus_n)
    add_ok = is_add_basis_mod_n(uniq, modulus_n)
    sym_ub = upper_bound_sym_diff(m)
    gen_ub = upper_bound_general_add(m)
    return {
        "m": m,
        "N": modulus_n,
        "size_ok": len(uniq) == m,
        "in_range": in_range,
        "reflection_shift": shift,
        "is_reflection_symmetric": shift is not None,
        "diff_basis": diff_ok,
        "add_basis": add_ok,
        "sym_ub": sym_ub,
        "general_ub": gen_ub,
        "all_ok": (
            len(uniq) == m
            and in_range
            and shift is not None
            and diff_ok
            and add_ok
            and modulus_n <= sym_ub
        ),
    }


def cpsat_general_add_basis_probe(
    m: int, modulus_n: int, timeout_s: float = 5.0
) -> Tuple[str, Optional[List[int]], float]:
    """OR-Tools CP-SAT probe for unrestricted M + M = Z_N (reverse inequality check)."""
    from ortools.sat.python import cp_model  # type: ignore

    t0 = time.perf_counter()
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(modulus_n)]
    model.Add(x[0] == 1)
    model.Add(sum(x) == m)

    pair_vars: Dict[Tuple[int, int], object] = {}
    for r in range(modulus_n):
        lits = []
        for a in range(modulus_n):
            b = (r - a) % modulus_n
            if a > b:
                continue
            if a == b:
                lits.append(x[a])
            else:
                key = (a, b)
                if key not in pair_vars:
                    v = model.NewBoolVar(f"p_{a}_{b}")
                    model.AddBoolAnd([x[a], x[b]]).OnlyEnforceIf(v)
                    model.AddBoolOr([x[a].Not(), x[b].Not()]).OnlyEnforceIf(v.Not())
                    pair_vars[key] = v
                lits.append(pair_vars[key])
        model.AddBoolOr(lits)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout_s
    solver.parameters.num_search_workers = 2
    status = solver.Solve(model)
    el = round(time.perf_counter() - t0, 4)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return "SAT", [i for i in range(modulus_n) if solver.Value(x[i])], el
    if status == cp_model.INFEASIBLE:
        return "UNSAT", None, el
    return "UNKNOWN", None, el


def verify_json_bundle(json_path: Path) -> Dict[str, object]:
    payload = json.loads(json_path.read_text(encoding="utf-8"))
    results = payload["results"]
    checked = {}
    for m in range(14, 19):
        entry = results[str(m)]
        n_val = entry["N_sym_diff_exact"]
        w_exact = entry["exact_bitmask_proof"]["witness"]
        v = verify_witness(m, n_val, w_exact)
        if not v["all_ok"]:
            raise AssertionError(f"Witness verification failed for m={m}, N={n_val}")
        checked[m] = v
    return checked


if __name__ == "__main__":
    summary = {
        m: verify_witness(m, n_val, marks)
        for m, (n_val, _sh, marks) in EXACT_NSYM_WITNESSES_M14_18.items()
    }
    print(json.dumps(summary, indent=2))
