"""Pure-stdlib verifier for the universal 6p-EDO {0,2}/{1} CRT fiber lifting
theorem harvested and independently verified from OM-ULTRAMATH #28 (chat-f05478c7c3).

Verifies:
1. Complete 4096 -> 13 Z_6 fiber classification (and 6 pairs for |A|=2, |B|=1).
2. Exact Fourier identity for b != 0 and corrected b = 0 formula F_S(a,0) = p*w^a + (1+w^{2a}-w^a)*j.
3. Exact stabilizer ratio |Stab_Aff(S)| = 2 * |Stab_Aff(T)| and |Stab_D(S)| = |Stab_D(T)| on p=5, 7.
4. Exact 157 action on (SA174, SB174): 4-cycle on sets, dihedral-class swap [SA174] <-> [SB174].
5. Exact k = 9 unbalanced polygon-free Z-triple counterexample (6*T29_1, 6*T29_2, 6*T29_3) in Z_174.

Zero external dependencies, zero ast.Assert (python3 -O safe), zero chr(36).
"""

from __future__ import annotations

import cmath
import json
import math
from itertools import combinations
from typing import Dict, List, Sequence, Tuple

W_POW6: Tuple[Tuple[int, int], ...] = (
    (1, 0),
    (0, 1),
    (-1, 1),
    (-1, 0),
    (0, -1),
    (1, -1),
)

PHI174_TAIL: Tuple[int, ...] = (
    1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0,
    -1, -1, 0, 1, 1, 0, -1, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0,
    -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1,
)

T29_TRIPLE: Tuple[Tuple[int, ...], ...] = (
    (0, 1, 3, 4, 7, 9, 11, 12, 16),
    (0, 2, 4, 5, 7, 8, 11, 12, 20),
    (0, 4, 7, 8, 9, 11, 12, 14, 20),
)

A29_STAB2: Tuple[int, ...] = (0, 1, 3, 4, 8, 11, 12, 13, 20)
B29_STAB2: Tuple[int, ...] = (0, 1, 8, 9, 10, 12, 13, 17, 20)


def classify_z6_fibers() -> Tuple[List[Tuple[List[int], List[int]]], List[Tuple[List[int], List[int]]]]:
    def w_sum(s: Sequence[int]) -> Tuple[int, int]:
        return (sum(W_POW6[r][0] for r in s), sum(W_POW6[r][1] for r in s))

    def has_2gon(s: frozenset[int]) -> bool:
        return any((r + 3) % 6 in s for r in s)

    def has_3gon(s: frozenset[int]) -> bool:
        return any(((r + 2) % 6 in s and (r + 4) % 6 in s) for r in s)

    valid_all: List[Tuple[List[int], List[int]]] = []
    valid_2_1: List[Tuple[List[int], List[int]]] = []
    for mask_a in range(64):
        a_set = frozenset(r for r in range(6) if (mask_a >> r) & 1)
        if has_2gon(a_set) or has_3gon(a_set):
            continue
        wa = w_sum(a_set)
        for mask_b in range(64):
            b_set = frozenset(r for r in range(6) if (mask_b >> r) & 1)
            if (a_set & b_set) or has_2gon(b_set) or has_3gon(b_set):
                continue
            if wa == w_sum(b_set):
                pair = (sorted(a_set), sorted(b_set))
                valid_all.append(pair)
                if len(a_set) == 2 and len(b_set) == 1:
                    valid_2_1.append(pair)
    return valid_all, valid_2_1


def crt_lift_6p(t_subset: Sequence[int], p: int) -> List[int]:
    t_set = set(t_subset)
    return sorted(
        x for x in range(6 * p)
        if ((x % p in t_set) and (x % 6 in (0, 2))) or ((x % p not in t_set) and (x % 6 == 1))
    )


def check_fourier_identities(p: int = 5, t_subset: Sequence[int] = (0, 1)) -> float:
    s_set = crt_lift_6p(t_subset, p)
    w = cmath.exp(2j * math.pi / 6.0)
    max_err = 0.0
    for a in range(6):
        # b = 0 formula: p * w^a + (1 + w^(2a) - w^a) * j
        lhs0 = sum(cmath.exp(2j * math.pi * (a * (x % 6) / 6.0)) for x in s_set)
        rhs0 = p * (w ** a) + (1.0 + (w ** (2 * a)) - (w ** a)) * len(t_subset)
        max_err = max(max_err, abs(lhs0 - rhs0))
        # b != 0 formula: (1 + w^(2a) - w^a) * F_T(b)
        for b in range(1, p):
            lhs = sum(cmath.exp(2j * math.pi * (a * (x % 6) / 6.0 + b * (x % p) / float(p))) for x in s_set)
            ft_b = sum(cmath.exp(2j * math.pi * (b * u / float(p))) for u in t_subset)
            rhs = (1.0 + (w ** (2 * a)) - (w ** a)) * ft_b
            max_err = max(max_err, abs(lhs - rhs))
    return max_err


def stabilizer_sizes(n: int, subset: Sequence[int]) -> Tuple[int, int]:
    xs = frozenset(subset)
    aff = 0
    dih = 0
    for m in range(1, n):
        if math.gcd(m, n) != 1:
            continue
        for t in range(n):
            if frozenset((m * x + t) % n for x in xs) == xs:
                aff += 1
                if m in (1, n - 1):
                    dih += 1
    return aff, dih


def verify_stabilizer_ratios() -> Tuple[int, bool]:
    checked = 0
    for p, js in ((5, (1, 2, 3, 4)), (7, (2, 3))):
        for j in js:
            for comb in combinations(range(p), j):
                s_lift = crt_lift_6p(comb, p)
                a_t, d_t = stabilizer_sizes(p, comb)
                a_s, d_s = stabilizer_sizes(6 * p, s_lift)
                checked += 1
                if a_s != 2 * a_t or d_s != d_t:
                    return checked, False
    return checked, True


def interval_content_vector(s: Sequence[int], n: int = 174) -> Tuple[int, ...]:
    vec = [0] * (n // 2)
    s_list = list(s)
    for i in range(len(s_list)):
        for j in range(i + 1, len(s_list)):
            d = abs(s_list[j] - s_list[i])
            if d > n // 2:
                d = n - d
            vec[d - 1] += 1
    return tuple(vec)


def is_dihedral_equiv(a: Sequence[int], b: Sequence[int], n: int = 174) -> bool:
    if len(a) != len(b):
        return False
    b_set = set(b)
    for sgn in (1, -1):
        for shift in range(n):
            if all(((sgn * x + shift) % n) in b_set for x in a):
                return True
    return False


def is_polygon_free(s: Sequence[int], n: int = 174, primes: Sequence[int] = (2, 3, 29)) -> bool:
    s_set = set(s)
    for m in primes:
        step = n // m
        for r in range(step):
            if all((r + t * step) in s_set for t in range(m)):
                return False
    return True


def poly_mod_phi174_is_zero(s: Sequence[int]) -> bool:
    s_set = set(s)
    work = [1 if d in s_set else 0 for d in range(173, -1, -1)]
    steps = len(work) - 56
    for idx in range(steps):
        lead = work[idx]
        if lead != 0:
            for j in range(56):
                work[idx + 1 + j] -= lead * PHI174_TAIL[j]
    return all(c == 0 for c in work[steps:])


def run_full_audit() -> Dict[str, object]:
    valid_all, valid_2_1 = classify_z6_fibers()
    fourier_err = check_fourier_identities(5, (0, 1))
    stab_checked, stab_ok = verify_stabilizer_ratios()

    sa = crt_lift_6p(A29_STAB2, 29)
    sb = crt_lift_6p(B29_STAB2, 29)
    mul157 = lambda s: sorted((157 * u) % 174 for u in s)
    sa1 = mul157(sa)
    sa2 = mul157(sa1)
    sa4 = mul157(mul157(sa2))
    cycle157_ok = (
        sa1 != sb
        and is_dihedral_equiv(sa1, sb, 174)
        and sa2 != sa
        and is_dihedral_equiv(sa2, sa, 174)
        and sa4 == sa
    )

    k9 = [[6 * u for u in t] for t in T29_TRIPLE]
    icvs_k9 = [interval_content_vector(s, 174) for s in k9]
    k9_ok = (
        all(len(s) == 9 for s in k9)
        and icvs_k9[0] == icvs_k9[1] == icvs_k9[2]
        and not is_dihedral_equiv(k9[0], k9[1], 174)
        and not is_dihedral_equiv(k9[0], k9[2], 174)
        and not is_dihedral_equiv(k9[1], k9[2], 174)
        and all(is_polygon_free(s, 174) for s in k9)
        and all(not poly_mod_phi174_is_zero(s) for s in k9)
    )

    all_ok = (
        len(valid_all) == 13
        and len(valid_2_1) == 6
        and fourier_err < 1e-12
        and stab_checked == 86
        and stab_ok
        and cycle157_ok
        and k9_ok
    )
    return {
        "all_ok": all_ok,
        "z6_valid_all_count": len(valid_all),
        "z6_valid_2_1_count": len(valid_2_1),
        "fourier_max_err": fourier_err,
        "stab_ratio_checked": stab_checked,
        "stab_ratio_ok": stab_ok,
        "cycle157_4cycle_and_dihedral_swap_ok": cycle157_ok,
        "k9_unbalanced_counterexample_ok": k9_ok,
    }


if __name__ == "__main__":
    res = run_full_audit()
    print(json.dumps(res, indent=2))
    if not res["all_ok"]:
        raise SystemExit(1)
    print("UNIVERSAL_6P_CRT_FIBER_LIFT_AUDIT_OK")
