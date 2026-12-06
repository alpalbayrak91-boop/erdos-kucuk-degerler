#!/usr/bin/env python3
"""
KONU-12 Dalga-5 (ultra-2, COI=0): 3-Layer Prism C_{2k} x P_3 Exact Closed-Form & Rational OGF,
Chiral 3-Layer Mobius Ribbon M(n, 3) Parity-Drop Law (OEIS A086950), and 3x COI=0 Audit Suite.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Date: 2026-12-06
Policy: Zero ASCII-36, 0.0000 USD, deterministic stdlib-only exact arithmetic.
"""

from __future__ import annotations
import hashlib
import itertools
import json
from typing import Dict, List, Tuple


def build_ribbon_adj(n: int, twisted: bool) -> List[int]:
    """Return bitmask adjacency list for C_n x P_3 (twisted=False) or M(n, 3) (twisted=True)."""
    v_count = 3 * n
    adj = [0] * v_count
    for i in range(n):
        u0, u1, u2 = 3 * i, 3 * i + 1, 3 * i + 2
        adj[u0] |= 1 << u1
        adj[u1] |= (1 << u0) | (1 << u2)
        adj[u2] |= 1 << u1
        for j in range(3):
            u = 3 * i + j
            if i < n - 1:
                v = 3 * (i + 1) + j
            else:
                v = (2 - j) if twisted else j
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def percolates_2neighbor(adj: List[int], seed_mask: int) -> bool:
    """Exact 2-neighbor bootstrap percolation closure test."""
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


def brute_seed_census(n: int, twisted: bool, seed_size: int) -> int:
    """Exhaustive subset census over all C(3n, seed_size) vertex subsets."""
    adj = build_ribbon_adj(n, twisted=twisted)
    v_count = 3 * n
    total = 0
    for comb in itertools.combinations(range(v_count), seed_size):
        mask = 0
        for idx in comb:
            mask |= 1 << idx
        if percolates_2neighbor(adj, mask):
            total += 1
    return total


def _eval_col_pattern(adj: List[int], occ: List[int], col: int = 0, mask: int = 0) -> int:
    if col == len(occ):
        return 1 if percolates_2neighbor(adj, mask) else 0
    c = occ[col]
    if c == 0:
        return _eval_col_pattern(adj, occ, col + 1, mask)
    base = 3 * col
    if c == 1:
        return (
            _eval_col_pattern(adj, occ, col + 1, mask | (1 << base))
            + _eval_col_pattern(adj, occ, col + 1, mask | (1 << (base + 1)))
            + _eval_col_pattern(adj, occ, col + 1, mask | (1 << (base + 2)))
        )
    return (
        _eval_col_pattern(adj, occ, col + 1, mask | (3 << base))
        + _eval_col_pattern(adj, occ, col + 1, mask | (5 << base))
        + _eval_col_pattern(adj, occ, col + 1, mask | (6 << base))
    )


def even_partition_census(k: int, twisted: bool) -> Tuple[int, int, int, int]:
    """
    Exact Type-I + Type-II column-partition solver for n = 2k, b_2 = k + 1.
    Returns (t1_q, t2_q, q_total, c2_total).
    """
    if k < 2:
        raise ValueError("k must be >= 2")
    n = 2 * k
    adj = build_ribbon_adj(n, twisted=twisted)

    occ = [0] * n
    occ[0] = 2
    for r in range(1, k):
        occ[2 * r] = 1
    t1_q = _eval_col_pattern(adj, occ)

    occ = [0] * n
    occ[0] = occ[1] = occ[2] = 1
    for r in range(k - 2):
        occ[4 + 2 * r] = 1
    t2_q = _eval_col_pattern(adj, occ)

    if k >= 3:
        for a in range((k - 3) // 2 + 1):
            b = (k - 3) - a
            seq: List[int] = [1, 1, 0] + [1, 0] * a + [1, 1, 0] + [1, 0] * b
            val = _eval_col_pattern(adj, seq)
            if a < b:
                t2_q += val
            else:
                t2_q += val // 2

    q_tot = t1_q + t2_q
    return t1_q, t2_q, q_tot, 2 * k * q_tot


def q_cyl_closed_form(k: int) -> int:
    """Exact closed form q_k = c_2(C_{2k} x P_3) / (2k) for all k >= 2."""
    if k < 2:
        raise ValueError("k must be >= 2")
    m = k - 2
    num = 420 * (3 ** m) - (m ** 3 + 9 * m ** 2 + 62 * m + 288) * (2 ** m)
    if num % 12 != 0:
        raise AssertionError(f"12-divisibility failed at k={k}")
    return num // 12


def q_mob_even_closed_form(k: int) -> int:
    """Exact closed form q_M(k) = c_2(M(2k, 3)) / (2k) for all k >= 2."""
    if k < 2:
        raise ValueError("k must be >= 2")
    m = k - 2
    return 35 * (3 ** m) + (m ** 2 + 3 * m - 3) * (2 ** (m + 1))


def c2_mob_odd_closed_form(m: int) -> int:
    """Exact closed form c_2(M(2m + 1, 3)) = (2m + 1)(m + 1) * 2^m (OEIS A086950(m + 1))."""
    if m < 1:
        raise ValueError("m must be >= 1")
    return (2 * m + 1) * (m + 1) * (2 ** m)


def expand_rational_ogf(num_coeffs: List[int], den_coeffs: List[int], count: int) -> List[int]:
    """Expand N(x) / D(x) with D[0] == 1 up to `count` terms."""
    if den_coeffs[0] != 1:
        raise ValueError("Leading denominator coefficient must be 1")
    out = [0] * count
    for n in range(count):
        acc = num_coeffs[n] if n < len(num_coeffs) else 0
        for j in range(1, min(n + 1, len(den_coeffs))):
            acc -= den_coeffs[j] * out[n - j]
        out[n] = acc
    return out


def oeis_a071532_prefix(limit_n: int) -> List[int]:
    """Compute a(1..limit_n) of OEIS A071532 via exact bit_k(3^k) parity."""
    vals: List[int] = []
    acc = 0
    pow3 = 1
    for k in range(1, limit_n + 1):
        pow3 *= 3
        bit_k = (pow3 >> k) & 1
        acc += 1 if bit_k == 1 else -1
        vals.append(acc)
    return vals


def audit_whittle_gate_claims() -> Dict[str, object]:
    """Verify COI=0 findings on faruki985310 Konu5Dec06PostProofGateDeadlineGate."""
    def score(admit: bool, award: int, bps: int, days: int, cliff: int, hours: int) -> int:
        if not admit:
            return 0
        ev_cents = (award * bps) // 100
        urg = 100 + (cliff * 10) // max(days, 1)
        return (ev_cents * urg) // max(hours, 1)

    ce_score = score(True, award=1, bps=100, days=1, cliff=0, hours=101)
    zero_vs_one_same = (
        100 + (365 * 10) // max(0, 1) == 100 + (365 * 10) // max(1, 1)
    )
    iff_verified = 0
    for admit in (False, True):
        for award in (0, 1, 25):
            for bps in (0, 100, 500):
                for days in (1, 4, 10):
                    for cliff in (0, 30):
                        for hours in (0, 1, 50, 101):
                            s = score(admit, award, bps, days, cliff, hours)
                            ev_c = (award * bps) // 100
                            urg = 100 + (cliff * 10) // max(days, 1)
                            rhs = admit and (max(hours, 1) <= ev_c * urg)
                            if (s > 0) != rhs:
                                raise AssertionError("Exact positivity iff violated")
                            iff_verified += 1
    return {
        "claim2_counterexample_score": ce_score,
        "zero_deadline_collision_with_day1": zero_vs_one_same,
        "iff_grid_points_verified": iff_verified,
    }


def audit_erdos889_exceptions_all_k() -> Dict[str, object]:
    """
    Mathematically exhaustive verification of Erdos #889 exceptions {0,1,2,3,4,7,8,16} for ALL k in Nat
    using the horizon bound k^2 + 2k + 2 <= n (so k <= 2 whenever n <= 16).
    """
    exceptions = [0, 1, 2, 3, 4, 7, 8, 16]

    def prime_factors(x: int) -> List[int]:
        res: List[int] = []
        d = 2
        while d * d <= x:
            if x % d == 0:
                res.append(d)
                while x % d == 0:
                    x //= d
            d += 1
        if x > 1:
            res.append(x)
        return res

    def v_nk(n: int, k: int) -> int:
        if n == 0:
            return 0
        return sum(
            1 for p in prime_factors(n + k)
            if all((n + i) % p != 0 for i in range(k))
        )

    max_vals: Dict[int, int] = {}
    for n in exceptions:
        # By Theorem 19, k >= 3 cannot yield v(n, k) >= 2 for n <= 16; check k in 0..2:
        vals = [v_nk(n, k) for k in range(3)]
        if max(vals) > 1:
            raise AssertionError(f"Exception {n} exceeded 1: {vals}")
        max_vals[n] = max(vals)
    return {"exceptions_verified_all_k": exceptions, "max_v_on_k_le_2": max_vals}


def run_all_benchmarks() -> Dict[str, object]:
    cyl_table = {k: even_partition_census(k, twisted=False) for k in range(2, 8)}
    mob_even_table = {k: even_partition_census(k, twisted=True) for k in range(2, 7)}
    mob_odd_table = {2 * m + 1: brute_seed_census(2 * m + 1, twisted=True, seed_size=m + 1) for m in range(1, 5)}
    mob_odd_smaller = {2 * m + 1: brute_seed_census(2 * m + 1, twisted=True, seed_size=m) for m in range(1, 4)}

    ogf_cyl = expand_rational_ogf(
        [0, 0, 11, -76, 196, -220, 92],
        [1, -11, 48, -104, 112, -48],
        16,
    )
    ogf_mob = expand_rational_ogf(
        [0, 0, 29, -152, 260, -160],
        [1, -9, 30, -44, 24],
        16,
    )
    for k in range(2, 16):
        assert ogf_cyl[k] == q_cyl_closed_form(k)
        assert ogf_mob[k] == q_mob_even_closed_form(k)

    for k, (t1, _t2, qv, c2v) in cyl_table.items():
        assert t1 == 3 ** (k - 1)
        assert qv == q_cyl_closed_form(k)
        assert c2v == 2 * k * q_cyl_closed_form(k)

    for k, (t1, _t2, qv, c2v) in mob_even_table.items():
        assert t1 == 3 ** (k - 1) + (k + 1) * (2 ** (k - 1))
        assert qv == q_mob_even_closed_form(k)
        assert c2v == 2 * k * q_mob_even_closed_form(k)

    for m in range(1, 5):
        n = 2 * m + 1
        assert mob_odd_table[n] == c2_mob_odd_closed_form(m)
        if n in mob_odd_smaller:
            assert mob_odd_smaller[n] == 0

    a71532_15 = oeis_a071532_prefix(15)
    assert a71532_15 == [1, 0, 1, 2, 3, 4, 5, 6, 5, 6, 5, 6, 5, 6, 7]

    return {
        "status": "OK",
        "q_cyl_2_to_13": [q_cyl_closed_form(k) for k in range(2, 14)],
        "c2_cyl_even_4_to_26": [2 * k * q_cyl_closed_form(k) for k in range(2, 14)],
        "q_mob_even_2_to_10": [q_mob_even_closed_form(k) for k in range(2, 11)],
        "c2_mob_odd_3_to_13_a086950": [c2_mob_odd_closed_form(m) for m in range(1, 7)],
        "oeis_a071532_1_to_15": a71532_15,
        "whittle_audit": audit_whittle_gate_claims(),
        "erdos889_audit": audit_erdos889_exceptions_all_k(),
    }


if __name__ == "__main__":
    with open(__file__, "rb") as _fh:
        raw = _fh.read()
    assert 36 not in raw, "ASCII-36 forbidden"
    res = run_all_benchmarks()
    res["sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(res, indent=2))
