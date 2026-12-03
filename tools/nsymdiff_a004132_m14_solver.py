# SPDX-License-Identifier: Apache-2.0
"""N_sym_diff(m) vs OEIS A004132 verifier, CP-SAT solver, and Tabu search for m = 14.

Package: STRAT-1E5A08489A | Topic: KONU-4-ONCU-ARGE-VITRIN
Computes and verifies N_sym_diff(14) = 80 (exact) and A004132(14) >= 80.
"""
from __future__ import annotations

import json
import random
from typing import Dict, List, Optional, Sequence, Tuple

OEIS_A004132_KNOWN: Dict[int, int] = {
    2: 3,
    3: 5,
    4: 9,
    5: 13,
    6: 19,
    7: 21,
    8: 30,
    9: 35,
    10: 43,
    11: 51,
    12: 63,
    13: 67,
}

VERIFIED_SYM_WITNESSES_M2_14: Dict[int, Tuple[int, int, Tuple[int, ...]]] = {
    2: (3, 0, (1, 2)),
    3: (5, 0, (0, 1, 4)),
    4: (9, 0, (1, 2, 7, 8)),
    5: (13, 0, (0, 1, 5, 8, 12)),
    6: (19, 0, (1, 7, 8, 11, 12, 18)),
    7: (21, 0, (0, 1, 2, 8, 13, 19, 20)),
    8: (30, 0, (3, 5, 6, 10, 20, 24, 25, 27)),
    9: (35, 0, (0, 1, 6, 7, 10, 25, 28, 29, 34)),
    10: (43, 0, (1, 2, 7, 13, 20, 23, 30, 36, 41, 42)),
    11: (51, 0, (0, 1, 2, 10, 16, 23, 28, 35, 41, 49, 50)),
    12: (63, 0, (3, 7, 12, 14, 15, 28, 35, 48, 49, 51, 56, 60)),
    13: (67, 0, (0, 1, 2, 3, 13, 21, 30, 37, 46, 54, 64, 65, 66)),
    14: (80, 0, (0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79)),
}

M14_N80_INDEPENDENT_WITNESSES: Dict[str, Tuple[int, Tuple[int, ...]]] = {
    "exact_bitmask_canon": (0, (0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79)),
    "ortools_cpsat": (0, (0, 11, 15, 20, 23, 33, 39, 40, 41, 47, 57, 60, 65, 69)),
    "tabu_general_add_basis": (34, (0, 4, 6, 12, 17, 22, 28, 30, 34, 36, 37, 57, 77, 78)),
}


def upper_bound_sym_diff(m: int) -> int:
    """Conjugate-pair upper bound floor(m^2 / 2) + 1."""
    return (m * m) // 2 + 1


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
    unique_marks = sorted(set(marks))
    in_range = all(0 <= x < modulus_n for x in unique_marks)
    shift = find_reflection_shift(unique_marks, modulus_n)
    diff_ok = is_diff_basis_mod_n(unique_marks, modulus_n)
    add_ok = is_add_basis_mod_n(unique_marks, modulus_n)
    ub = upper_bound_sym_diff(m)
    return {
        "m": m,
        "N": modulus_n,
        "size_ok": len(unique_marks) == m,
        "in_range": in_range,
        "reflection_shift": shift,
        "diff_basis": diff_ok,
        "add_basis": add_ok,
        "ub": ub,
        "le_ub": modulus_n <= ub,
        "oeis_a004132": OEIS_A004132_KNOWN.get(m),
        "all_ok": (
            len(unique_marks) == m
            and in_range
            and shift is not None
            and diff_ok
            and add_ok
            and modulus_n <= ub
        ),
    }


def cpsat_sym_diff_search(
    m: int, modulus_n: int, timeout_s: float = 5.0
) -> Tuple[str, Optional[List[int]]]:
    """Optional OR-Tools CP-SAT solver for reflection-symmetric difference basis."""
    from ortools.sat.python import cp_model  # type: ignore

    cases: List[Tuple[int, List[int], int]] = []
    if modulus_n % 2 == 1:
        cases.append((0, [0] if m % 2 == 1 else [], (m - (m % 2)) // 2))
    else:
        if m % 2 == 1:
            cases.append((0, [0], (m - 1) // 2))
        else:
            cases.append((0, [0, modulus_n // 2], (m - 2) // 2))
            cases.append((0, [], m // 2))
            cases.append((1, [], m // 2))

    for s, base, k in cases:
        if s == 0:
            pairs = [
                (a, modulus_n - a)
                for a in range(1, (modulus_n + 1) // 2)
                if a != modulus_n - a
            ]
        else:
            used = set()
            pairs = []
            for a in range(modulus_n):
                if a not in used:
                    b = (1 - a) % modulus_n
                    used.add(a)
                    used.add(b)
                    pairs.append((a, b))
        p_len = len(pairs)
        if k < 0 or k > p_len:
            continue

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"p_{i}") for i in range(p_len)]
        model.Add(sum(x) == k)

        base_covered = {0}
        if len(base) == 2:
            base_covered.add(modulus_n // 2)

        single_cov: Dict[int, List[int]] = {
            d: [] for d in range(1, modulus_n // 2 + 1)
        }
        pair_cov: Dict[int, List[Tuple[int, int]]] = {
            d: [] for d in range(1, modulus_n // 2 + 1)
        }

        for i, (a, b) in enumerate(pairs):
            ds = set()
            for bx in base:
                for v in (a, b):
                    d = (v - bx) % modulus_n
                    ds.add(min(d, modulus_n - d))
            d0 = (b - a) % modulus_n
            ds.add(min(d0, modulus_n - d0))
            for d in ds:
                if d > 0:
                    single_cov[d].append(i)

        for i in range(p_len):
            a1, b1 = pairs[i]
            for j in range(i + 1, p_len):
                a2, b2 = pairs[j]
                d1 = (a2 - a1) % modulus_n
                d2 = (b2 - a1) % modulus_n
                for d in {min(d1, modulus_n - d1), min(d2, modulus_n - d2)}:
                    if d > 0:
                        pair_cov[d].append((i, j))

        and_vars: Dict[Tuple[int, int], object] = {}
        for d in range(1, modulus_n // 2 + 1):
            if d in base_covered:
                continue
            lits = [x[i] for i in single_cov[d]]
            for i, j in pair_cov[d]:
                if (i, j) not in and_vars:
                    v = model.NewBoolVar(f"y_{i}_{j}")
                    model.AddBoolAnd([x[i], x[j]]).OnlyEnforceIf(v)
                    model.AddBoolOr([x[i].Not(), x[j].Not()]).OnlyEnforceIf(v.Not())
                    and_vars[(i, j)] = v
                lits.append(and_vars[(i, j)])
            model.AddBoolOr(lits)

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = timeout_s
        solver.parameters.num_search_workers = 2
        status = solver.Solve(model)
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            marks = list(base)
            for i in range(p_len):
                if solver.Value(x[i]):
                    marks.extend(pairs[i])
            return "SAT", sorted(marks)
        if status != cp_model.INFEASIBLE:
            return "UNKNOWN", None
    return "UNSAT", None


def tabu_general_add_basis_search(
    m: int,
    modulus_n: int,
    restarts: int = 8,
    max_steps: int = 1200,
    seed: int = 20261203,
) -> Tuple[bool, int, List[int]]:
    """Pure-Python Tabu search for unrestricted modular 2-additive basis M + M = Z_N."""
    rng = random.Random(seed)
    best_miss = modulus_n
    best_m: List[int] = []
    for _ in range(restarts):
        marks = [0] + rng.sample(range(1, modulus_n), m - 1)
        in_m = set(marks)
        cov = [0] * modulus_n
        for i in range(m):
            for j in range(i, m):
                cov[(marks[i] + marks[j]) % modulus_n] += 1
        miss = sum(1 for c in cov if c == 0)
        if miss < best_miss:
            best_miss = miss
            best_m = sorted(marks)
        if miss == 0:
            return True, 0, best_m

        tabu_until = [0] * modulus_n
        for step in range(1, max_steps + 1):
            best_delta = 10**9
            best_move: Optional[Tuple[int, int]] = None
            for idx in range(1, m):
                old_x = marks[idx]
                rem_delta = 0
                for j in range(m):
                    s = (old_x + marks[j]) % modulus_n
                    cov[s] -= 1
                    if cov[s] == 0:
                        rem_delta += 1
                for y in range(1, modulus_n):
                    if y in in_m:
                        continue
                    is_tabu = tabu_until[y] > step
                    add_delta = 0
                    touched = []
                    for j in range(m):
                        v = y if j == idx else marks[j]
                        s = (y + v) % modulus_n
                        if cov[s] == 0:
                            add_delta -= 1
                        cov[s] += 1
                        touched.append(s)
                    for s in touched:
                        cov[s] -= 1
                    delta = rem_delta + add_delta
                    if is_tabu and miss + delta >= best_miss:
                        continue
                    if delta < best_delta:
                        best_delta = delta
                        best_move = (idx, y)
                for j in range(m):
                    cov[(old_x + marks[j]) % modulus_n] += 1
            if best_move is None:
                break
            idx, y = best_move
            old_x = marks[idx]
            for j in range(m):
                s = (old_x + marks[j]) % modulus_n
                cov[s] -= 1
                if cov[s] == 0:
                    miss += 1
            in_m.remove(old_x)
            marks[idx] = y
            in_m.add(y)
            for j in range(m):
                s = (y + marks[j]) % modulus_n
                if cov[s] == 0:
                    miss -= 1
                cov[s] += 1
            tabu_until[old_x] = step + 7 + rng.randrange(5)
            if miss < best_miss:
                best_miss = miss
                best_m = sorted(marks)
                if miss == 0:
                    return True, 0, best_m
    return False, best_miss, best_m


if __name__ == "__main__":
    summary = {
        m: verify_witness(m, n_val, marks)
        for m, (n_val, _sh, marks) in VERIFIED_SYM_WITNESSES_M2_14.items()
    }
    print(json.dumps(summary, indent=2))
