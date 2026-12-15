"""Pure-stdlib verifier for the 174-EDO (p=29, k=38, j=9) polygon-free
perfectly balanced homometric Z-triple (S174_1, S174_2, S174_3) and the
lifted |Stab|=2 affine involution pair (SA174, SB174, a=157).

Zero external dependencies, zero ast.Assert (python3 -O safe), zero chr(36).
"""

from __future__ import annotations

import json
import math
from typing import Dict, List, Sequence, Tuple

N_EDO: int = 174
P_PRIME: int = 29
DEG_PHI174: int = 56

# Monic Phi_174(x) trailing 56 coefficients (high-degree-first, x^55 down to x^0):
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


def crt_lift_6p(subset_p: Sequence[int], p: int = P_PRIME) -> List[int]:
    """Lift T subset Z_p to polygon-free balanced S subset Z_{6p} via {0,2}/{1} fibers."""
    n_val = 6 * p
    t_set = set(subset_p)
    out: List[int] = []
    for u in range(p):
        residues = (0, 2) if u in t_set else (1,)
        for r in residues:
            for q in range(6):
                v = u + q * p
                if v % 6 == r:
                    out.append(v % n_val)
                    break
    return sorted(out)


def poly_mod_phi174(coeffs_desc: Sequence[int]) -> List[int]:
    """Exact integer remainder modulo monic Phi_174(x) (degree 56), high-degree-first."""
    work = list(coeffs_desc)
    if len(work) <= DEG_PHI174:
        return [0] * (DEG_PHI174 - len(work)) + work
    steps = len(work) - DEG_PHI174
    for idx in range(steps):
        lead = work[idx]
        if lead != 0:
            for j in range(DEG_PHI174):
                work[idx + 1 + j] -= lead * PHI174_TAIL[j]
    return work[steps:]


def indicator_poly_desc(s: Sequence[int], n: int = N_EDO) -> List[int]:
    s_set = set(s)
    return [1 if d in s_set else 0 for d in range(n - 1, -1, -1)]


def is_polygon_free(s: Sequence[int], n: int = N_EDO, primes: Sequence[int] = (2, 3, 29)) -> bool:
    s_set = set(s)
    for m in primes:
        step = n // m
        for r in range(step):
            if all((r + t * step) in s_set for t in range(m)):
                return False
    return True


def interval_content_vector(s: Sequence[int], n: int = N_EDO) -> Tuple[int, ...]:
    vec = [0] * (n // 2)
    s_list = list(s)
    for i in range(len(s_list)):
        for j in range(i + 1, len(s_list)):
            d = abs(s_list[j] - s_list[i])
            if d > n // 2:
                d = n - d
            vec[d - 1] += 1
    return tuple(vec)


def is_dihedral_equiv(a: Sequence[int], b: Sequence[int], n: int = N_EDO) -> bool:
    if len(a) != len(b):
        return False
    b_set = set(b)
    for sgn in (1, -1):
        for shift in range(n):
            if all(((sgn * x + shift) % n) in b_set for x in a):
                return True
    return False


def dft_fundamental_norm(s: Sequence[int], n: int = N_EDO) -> float:
    re = sum(math.cos(2.0 * math.pi * v / n) for v in s)
    im = sum(math.sin(2.0 * math.pi * v / n) for v in s)
    return math.hypot(re, im)


def run_full_audit() -> Dict[str, object]:
    full_phi174 = (1,) + PHI174_TAIL
    lifted = [crt_lift_6p(t) for t in T29_TRIPLE]
    s1, s2, s3 = lifted
    rem_zero = [all(c == 0 for c in poly_mod_phi174(indicator_poly_desc(s))) for s in lifted]
    pf_flags = [is_polygon_free(s) for s in lifted]
    icvs = [interval_content_vector(s) for s in lifted]
    icv_equal = (icvs[0] == icvs[1]) and (icvs[0] == icvs[2])
    non_dih = [
        not is_dihedral_equiv(s1, s2),
        not is_dihedral_equiv(s1, s3),
        not is_dihedral_equiv(s2, s3),
    ]
    dft_norms = [dft_fundamental_norm(s) for s in lifted]

    # Check lifted |Stab|=2 pair under a = 157 (157 = 1 mod 6, 12 mod 29)
    sa = crt_lift_6p(A29_STAB2)
    sb = crt_lift_6p(B29_STAB2)
    sa_157 = sorted((157 * v) % N_EDO for v in sa)
    sb_157 = sorted((157 * v) % N_EDO for v in sb)
    stab2_checks = {
        "balanced": [
            all(c == 0 for c in poly_mod_phi174(indicator_poly_desc(sa))),
            all(c == 0 for c in poly_mod_phi174(indicator_poly_desc(sb))),
        ],
        "polygon_free": [is_polygon_free(sa), is_polygon_free(sb)],
        "icv_equal": interval_content_vector(sa) == interval_content_vector(sb),
        "non_dihedral": not is_dihedral_equiv(sa, sb),
        "swap_157_a_to_b": is_dihedral_equiv(sa_157, sb),
        "swap_157_b_to_a": is_dihedral_equiv(sb_157, sa),
    }

    all_ok = (
        len(PHI174_TAIL) == DEG_PHI174
        and full_phi174 == full_phi174[::-1]
        and all(len(s) == 38 for s in lifted)
        and all(rem_zero)
        and all(pf_flags)
        and icv_equal
        and max(icvs[0]) < 64
        and sum(icvs[0]) == 38 * 37 // 2
        and all(non_dih)
        and all(v < 1e-12 for v in dft_norms)
        and all(stab2_checks["balanced"])
        and all(stab2_checks["polygon_free"])
        and bool(stab2_checks["icv_equal"])
        and bool(stab2_checks["non_dihedral"])
        and bool(stab2_checks["swap_157_a_to_b"])
        and bool(stab2_checks["swap_157_b_to_a"])
    )
    return {
        "all_ok": all_ok,
        "cards": [len(s) for s in lifted],
        "rem_zero_phi174": rem_zero,
        "polygon_free": pf_flags,
        "icv_equal": icv_equal,
        "icv_max": max(icvs[0]),
        "icv_sum": sum(icvs[0]),
        "pairwise_non_dihedral": non_dih,
        "dft_norms": dft_norms,
        "stab2_lifted": stab2_checks,
    }


if __name__ == "__main__":
    res = run_full_audit()
    print(json.dumps(res, indent=2))
    if not res["all_ok"]:
        raise SystemExit(1)
    print("PB174_ZTRIPLE_LIFT_AUDIT_OK")
