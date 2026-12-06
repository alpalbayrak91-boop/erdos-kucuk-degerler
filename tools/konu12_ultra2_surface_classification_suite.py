#!/usr/bin/env python3
"""
KONU-12 Dalga-6 (ultra-2, COI=0): Odd 3-Layer Prism C_{2m+1} x P_3 7th-Order Rational OGF,
Complete 4-Manifold Topological Percolation Classification (Cylinder, Mobius, Torus, Klein Bottle),
and 3x COI=0 Fleet Audit & Repair Suite (pro-11 Tur-1/Tur-2, keremp309 AG3 Buchbinder-Naor).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Date: 2026-12-06
Policy: Zero ASCII-36, 0.0000 USD, deterministic stdlib-only exact arithmetic.
"""

from __future__ import annotations
import hashlib
import itertools
import json
from typing import Dict, List, Tuple


def build_surface_adj(n: int, closed_vertical: bool, non_orientable: bool) -> List[int]:
    """
    Build 3n-vertex 2-manifold graph:
      (False, False) -> Cylinder C_n x P_3
      (False, True)  -> Mobius Ribbon M(n, 3)  (j -> 2 - j)
      (True,  False) -> Flat Torus C_n x C_3
      (True,  True)  -> Klein Bottle K(n, 3)   (j -> (3 - j) % 3)
    """
    v_count = 3 * n
    adj = [0] * v_count
    for i in range(n):
        u0, u1, u2 = 3 * i, 3 * i + 1, 3 * i + 2
        adj[u0] |= 1 << u1
        adj[u1] |= (1 << u0) | (1 << u2)
        adj[u2] |= 1 << u1
        if closed_vertical:
            adj[u0] |= 1 << u2
            adj[u2] |= 1 << u0
        for j in range(3):
            u = 3 * i + j
            if i < n - 1:
                v = 3 * (i + 1) + j
            else:
                if not non_orientable:
                    j2 = j
                elif closed_vertical:
                    j2 = (3 - j) % 3
                else:
                    j2 = 2 - j
                v = j2
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def percolates_2neighbor(adj: List[int], seed_mask: int) -> bool:
    v_count = len(adj)
    full = (1 << v_count) - 1
    cur = seed_mask
    while True:
        nxt = cur
        rem = full ^ cur
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            nb = adj[v] & cur
            if nb & (nb - 1):
                nxt |= 1 << v
        if nxt == cur:
            return cur == full
        cur = nxt


def brute_surface_census(n: int, closed_vertical: bool, non_orientable: bool, seed_size: int) -> int:
    adj = build_surface_adj(n, closed_vertical, non_orientable)
    v_count = 3 * n
    total = 0
    for comb in itertools.combinations(range(v_count), seed_size):
        mask = 0
        for idx in comb:
            mask |= 1 << idx
        if percolates_2neighbor(adj, mask):
            total += 1
    return total


def q_odd_prism3_closed_form(m: int) -> int:
    """Exact q_odd(m) = c_2(C_{2m+1} x P_3) / (2m + 1) for all m >= 1."""
    if m < 1:
        raise ValueError("m must be >= 1")
    if m == 1:
        return 14
    r = m - 2
    num = (1260 * r - 564) * (3 ** r) - (r ** 4 + 10 * r ** 3 + 41 * r ** 2 - 76 * r - 1632) * (2 ** r)
    if num % 12 != 0:
        raise AssertionError(f"12-divisibility failed at m={m}")
    return num // 12


def c2_torus_klein_closed_form(n: int) -> int:
    """Exact c_2(C_n x C_3) = c_2(K(n, 3)) for all n >= 3."""
    if n < 3:
        raise ValueError("n must be >= 3")
    if n % 2 == 1:
        m = (n - 1) // 2
        return 2 * (2 * m + 1) * (3 ** m)
    k = n // 2
    return 2 * k * (4 * k + 3) * (3 ** (k - 1))


def expand_rational_ogf(num_coeffs: List[int], den_coeffs: List[int], count: int) -> List[int]:
    out = [0] * count
    for n in range(count):
        acc = num_coeffs[n] if n < len(num_coeffs) else 0
        for j in range(1, min(n + 1, len(den_coeffs))):
            acc -= den_coeffs[j] * out[n - j]
        out[n] = acc
    return out


def audit_pro11_museum() -> Dict[str, object]:
    """Verify COI=0 counterexample & abandonment-order fix on pro-11 Tur-2."""
    def eval_layout(layout: List[int], alpha: float, rho: float, th: float = 0.0, art_only_th: bool = False) -> float:
        a = 1.0
        total = 0.0
        for bit in layout:
            if th > 0.0 and (not art_only_th) and a < th:
                break
            if bit == 1:
                if th > 0.0 and art_only_th and a < th:
                    break
                total += a
                a = alpha * a
            else:
                a = (1.0 - rho) * a + rho
        return total

    # 1. Zero-abandonment (th = 0.0) counterexample at N=4, alpha=0.05, rho=0.40
    scores_n4 = {
        "".join(str(b) for b in bits): eval_layout(list(bits), 0.05, 0.40, 0.0)
        for bits in itertools.product((0, 1), repeat=4)
    }
    best_pat = max(scores_n4, key=scores_n4.get)

    # 2. Pre-check vs art-only check at pro-11 Section-3 tuple (0.60, 0.20, 0.75)
    precheck_1001 = eval_layout([1, 0, 0, 1], 0.60, 0.20, 0.75, art_only_th=False)
    artonly_10001 = eval_layout([1, 0, 0, 0, 1], 0.60, 0.20, 0.75, art_only_th=True)

    return {
        "zero_abandon_best_N4": best_pat,
        "j_1001": round(scores_n4["1001"], 6),
        "j_1011": round(scores_n4["1011"], 6),
        "precheck_060_020_075_1001": round(precheck_1001, 6),
        "artonly_060_020_075_10001": round(artonly_10001, 6),
    }


def audit_keremp309_bn_shadow() -> Dict[str, object]:
    """Verify sub-quantum stall and lStar >= 10000 strict reachability on AG3 bnShadowStep."""
    def step_k(l_star: int, ratio_bps: int, steps: int) -> int:
        cur = l_star
        for _ in range(steps):
            cur = (cur * ratio_bps) // 10000
        return cur

    stalled = step_k(9999, 10001, 500)
    progressed = step_k(10000, 10001, 50)
    return {
        "subquantum_9999_after_500_steps": stalled,
        "quantum_10000_after_50_steps": progressed,
    }


def run_all_benchmarks() -> Dict[str, object]:
    ogf_odd = expand_rational_ogf(
        [0, 14, -135, 552, -1264, 1836, -1804, 1120, -336],
        [1, -16, 109, -410, 920, -1232, 912, -288],
        15,
    )
    for m in range(1, 15):
        assert ogf_odd[m] == q_odd_prism3_closed_form(m)

    for n in (3, 4, 5, 6, 7):
        b2 = n // 2 + 1
        t_cnt = brute_surface_census(n, closed_vertical=True, non_orientable=False, seed_size=b2)
        k_cnt = brute_surface_census(n, closed_vertical=True, non_orientable=True, seed_size=b2)
        assert t_cnt == k_cnt == c2_torus_klein_closed_form(n)

    assert brute_surface_census(3, False, False, 3) == 3 * q_odd_prism3_closed_form(1)
    assert brute_surface_census(5, False, False, 4) == 5 * q_odd_prism3_closed_form(2)

    m_aud = audit_pro11_museum()
    assert m_aud["zero_abandon_best_N4"] == "1001"
    k_aud = audit_keremp309_bn_shadow()
    assert k_aud["subquantum_9999_after_500_steps"] == 9999
    assert k_aud["quantum_10000_after_50_steps"] >= 10050

    return {
        "status": "OK",
        "q_odd_prism3_1_to_10": [q_odd_prism3_closed_form(m) for m in range(1, 11)],
        "c2_torus_klein_3_to_12": [c2_torus_klein_closed_form(n) for n in range(3, 13)],
        "pro11_museum_audit": m_aud,
        "keremp309_bn_audit": k_aud,
    }


if __name__ == "__main__":
    with open(__file__, "rb") as _fh:
        raw = _fh.read()
    assert 36 not in raw
    out = run_all_benchmarks()
    out["sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(out, indent=2))
