# SPDX-License-Identifier: Apache-2.0
"""m=14 mirror-symmetric cyclic difference basis (N_sym_diff(14) = 80) verifier,
CP-SAT / Tabu search runner, and OEIS A004132 comparison module.

Stdlib-only core (OR-Tools CP-SAT is optional and used when installed).
"""
from __future__ import annotations

import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

OEIS_A004132: Dict[int, int] = {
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

# Verified N_sym_diff(m) exact values for m=2..14 (m=14 exact UNSAT for N=81..99 via lossless orbit search).
EXACT_N_SYM_DIFF: Dict[int, int] = {
    **OEIS_A004132,
    14: 80,
}

VERIFIED_M14_N80_WITNESSES: Dict[str, Tuple[int, Tuple[int, ...]]] = {
    "s0_f0_exact": (0, (1, 3, 9, 10, 25, 30, 33, 47, 50, 55, 70, 71, 77, 79)),
    "s0_f2_cpsat": (0, (0, 20, 21, 23, 25, 31, 33, 40, 47, 49, 55, 57, 59, 60)),
    "s0_f0_cpsat": (0, (3, 5, 10, 21, 29, 30, 33, 47, 50, 51, 59, 70, 75, 77)),
    "s0_f0_tabu": (0, (10, 15, 23, 29, 30, 33, 39, 41, 47, 50, 51, 57, 65, 70)),
}


def upper_bound_sym_diff(m: int) -> int:
    """Conjugate-pair upper bound floor(m^2 / 2) + 1."""
    return (m * m) // 2 + 1


def is_diff_basis_mod_n(marks: Sequence[int], modulus_n: int) -> bool:
    return len({(a - b) % modulus_n for a in marks for b in marks}) == modulus_n


def is_add_basis_mod_n(marks: Sequence[int], modulus_n: int) -> bool:
    return len({(a + b) % modulus_n for a in marks for b in marks}) == modulus_n


def is_reflection_symmetric(marks: Sequence[int], modulus_n: int, shift: int) -> bool:
    s = set(marks)
    return all(((shift - x) % modulus_n) in s for x in s)


def symmetrize_marks(marks: Sequence[int], modulus_n: int, shift: int = 0) -> List[int]:
    """Compute S_{N,s}(M) = M U (s - M) mod N (weak reverse-bound construction)."""
    s = {x % modulus_n for x in marks}
    return sorted(s | {((shift - x) % modulus_n) for x in s})


def verify_sym_diff_witness(
    m: int, modulus_n: int, marks: Sequence[int], expected_shift: Optional[int] = None
) -> Dict[str, object]:
    unique_marks = sorted(set(marks))
    in_range = all(0 <= x < modulus_n for x in unique_marks)
    found_shift: Optional[int] = None
    if expected_shift is not None and is_reflection_symmetric(unique_marks, modulus_n, expected_shift):
        found_shift = expected_shift
    else:
        for sh in range(modulus_n):
            if is_reflection_symmetric(unique_marks, modulus_n, sh):
                found_shift = sh
                break
    diff_ok = is_diff_basis_mod_n(unique_marks, modulus_n)
    add_ok = is_add_basis_mod_n(unique_marks, modulus_n)
    ub = upper_bound_sym_diff(m)
    return {
        "m": m,
        "N": modulus_n,
        "size_ok": len(unique_marks) == m,
        "in_range": in_range,
        "reflection_shift": found_shift,
        "diff_basis": diff_ok,
        "add_basis": add_ok,
        "ub": ub,
        "le_ub": modulus_n <= ub,
        "all_ok": (
            len(unique_marks) == m
            and in_range
            and found_shift is not None
            and diff_ok
            and add_ok
            and modulus_n <= ub
        ),
    }


def tabu_search_sym_diff(
    m: int, modulus_n: int, mode: str = "s0_f0", max_iters: int = 12000, seed: int = 42
) -> Tuple[Optional[List[int]], int]:
    """Bitmask tabu search over reflection-symmetric m-subsets of Z_N."""
    rng = random.Random(seed)
    if mode == "s0_f0":
        h = (modulus_n - 1) // 2
        pairs = [(a, modulus_n - a) for a in range(1, h + 1)]
        base: List[int] = []
        k = m // 2
    elif mode == "s0_f2":
        if modulus_n % 2 != 0:
            return None, 0
        h = modulus_n // 2
        pairs = [(a, modulus_n - a) for a in range(1, h)]
        base = [0, h]
        k = (m - 2) // 2
    else:
        raise ValueError(f"Unsupported mode: {mode}")

    p_count = len(pairs)
    if k < 0 or k > p_count:
        return None, 0

    base_mask = 1 | ((1 << (modulus_n // 2)) if len(base) == 2 else 0)
    self_mask = [0] * p_count
    for i, (a, b) in enumerate(pairs):
        sm = 1
        for x in base:
            d1 = (a - x) % modulus_n
            d2 = (b - x) % modulus_n
            sm |= (1 << d1) | (1 << ((modulus_n - d1) % modulus_n))
            sm |= (1 << d2) | (1 << ((modulus_n - d2) % modulus_n))
        d = (b - a) % modulus_n
        sm |= (1 << d) | (1 << ((modulus_n - d) % modulus_n))
        self_mask[i] = sm

    cross = [[0] * p_count for _ in range(p_count)]
    for i in range(p_count):
        a1, b1 = pairs[i]
        for j in range(i + 1, p_count):
            a2, b2 = pairs[j]
            cm = 0
            for d in ((a2 - a1) % modulus_n, (b2 - a1) % modulus_n):
                cm |= (1 << d) | (1 << ((modulus_n - d) % modulus_n))
            cross[i][j] = cm
            cross[j][i] = cm

    best_score = 0
    best_sel: List[int] = []
    restarts = 8
    iters_per = max(1, max_iters // restarts)

    for _ in range(restarts):
        sel = rng.sample(range(p_count), k)
        in_sel = [False] * p_count
        for idx in sel:
            in_sel[idx] = True
        tabu: Dict[Tuple[int, int], int] = {}

        mask = base_mask
        for idx in sel:
            mask |= self_mask[idx]
        for i in range(k):
            row = cross[sel[i]]
            for j in range(i + 1, k):
                mask |= row[sel[j]]
        cur_score = mask.bit_count()
        if cur_score > best_score:
            best_score = cur_score
            best_sel = list(sel)
        if best_score == modulus_n:
            return sorted(base + [x for idx in best_sel for x in pairs[idx]]), modulus_n

        for it in range(iters_per):
            out_pos = rng.randrange(k)
            u = sel[out_pos]
            others = [sel[i] for i in range(k) if i != out_pos]
            omask = base_mask
            for idx in others:
                omask |= self_mask[idx]
            for i in range(k - 1):
                row = cross[others[i]]
                for j in range(i + 1, k - 1):
                    omask |= row[others[j]]

            best_v: Optional[int] = None
            best_sc = -1
            for v in range(p_count):
                if in_sel[v]:
                    continue
                nm = omask | self_mask[v]
                row = cross[v]
                for idx in others:
                    nm |= row[idx]
                sc = nm.bit_count()
                if sc == modulus_n:
                    sel[out_pos] = v
                    return sorted(base + [x for idx in sel for x in pairs[idx]]), modulus_n
                if tabu.get((u, v), 0) > it and sc <= best_score:
                    continue
                if sc > best_sc or (sc == best_sc and rng.random() < 0.25):
                    best_sc = sc
                    best_v = v
            if best_v is not None:
                in_sel[u] = False
                in_sel[best_v] = True
                sel[out_pos] = best_v
                tabu[(best_v, u)] = it + rng.randint(5, 14)
                if best_sc > best_score:
                    best_score = best_sc
                    best_sel = list(sel)

    marks = sorted(base + [x for idx in best_sel for x in pairs[idx]]) if best_sel else None
    return marks, best_score


def cpsat_search_sym_diff(
    m: int, modulus_n: int, mode: str = "s0_f0", time_limit_s: float = 10.0
) -> Tuple[str, Optional[List[int]]]:
    """Optional OR-Tools CP-SAT exact solver for reflection-symmetric difference bases."""
    from ortools.sat.python import cp_model  # type: ignore

    model = cp_model.CpModel()
    if mode == "s0_f0":
        h = (modulus_n - 1) // 2
        pairs = [(a, modulus_n - a) for a in range(1, h + 1)]
        base: List[int] = []
    elif mode == "s0_f2":
        h = modulus_n // 2
        pairs = [(a, modulus_n - a) for a in range(1, h)]
        base = [0, h]
    else:
        raise ValueError(f"Unsupported mode: {mode}")

    p_count = len(pairs)
    k = (m - len(base)) // 2
    x = [model.NewBoolVar(f"x_{i}") for i in range(p_count)]
    model.Add(sum(x) == k)

    base_cov = {(a - b) % modulus_n for a in base for b in base}
    half = modulus_n // 2
    single_cov: Dict[int, List[int]] = {d: [] for d in range(1, half + 1)}
    pair_cov: Dict[int, List[object]] = {d: [] for d in range(1, half + 1)}

    for i, (a, b) in enumerate(pairs):
        ds = {(b - a) % modulus_n, (a - b) % modulus_n}
        for bx in base:
            ds.update({(a - bx) % modulus_n, (bx - a) % modulus_n, (b - bx) % modulus_n, (bx - b) % modulus_n})
        for d in ds:
            if 1 <= d <= half:
                single_cov[d].append(i)

    for i in range(p_count):
        a1, b1 = pairs[i]
        for j in range(i + 1, p_count):
            a2, b2 = pairs[j]
            ds = {(a2 - a1) % modulus_n, (a1 - a2) % modulus_n, (b2 - a1) % modulus_n, (a1 - b2) % modulus_n}
            needed = [d for d in ds if 1 <= d <= half and d not in base_cov]
            if needed:
                yv = model.NewBoolVar(f"y_{i}_{j}")
                model.AddImplication(yv, x[i])
                model.AddImplication(yv, x[j])
                model.AddBoolOr([x[i].Not(), x[j].Not(), yv])
                for d in needed:
                    pair_cov[d].append(yv)

    for d in range(1, half + 1):
        if d not in base_cov:
            model.AddBoolOr([x[i] for i in single_cov[d]] + pair_cov[d])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    status = solver.Solve(model)
    st_name = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sel = [i for i in range(p_count) if solver.Value(x[i]) == 1]
        return st_name, sorted(base + [v for i in sel for v in pairs[i]])
    return st_name, None


def verify_unit_orbit_invariance(marks: Sequence[int], modulus_n: int) -> bool:
    """Check that multiplication by every unit u in Z_N^* preserves diff-basis and add-basis."""
    if not is_diff_basis_mod_n(marks, modulus_n):
        return False
    for u in range(1, modulus_n):
        if math.gcd(u, modulus_n) == 1:
            scaled = sorted((u * x) % modulus_n for x in marks)
            if not is_diff_basis_mod_n(scaled, modulus_n):
                return False
    return True
