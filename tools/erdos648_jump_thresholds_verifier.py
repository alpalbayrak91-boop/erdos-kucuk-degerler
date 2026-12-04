#!/usr/bin/env python3
"""Erdos Problem #648 Jump Thresholds J(t) 3-Method Verifier & Cambie Constant Tracker.

Work Item: FLEX-202612021346-25C9A2 (KONU-10-DISIPLINLERARASI-BILIM)
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Cost: 0.0000 USD | KURAL-3 compliant (chr(36) == 0).

Computes and independently cross-verifies:
1. Method A: O(N log g(N)) patience-sorting / bisect algorithm for strictly decreasing
   greatest prime factor (GPF) chains up to N = 500,000 (465 exact jump thresholds).
2. Method B: Independent O(M^2) exact dynamic programming over m <= 3,000 (44 jumps,
   2,999 values of g_le(m)) asserting 100% parity with Method A.
3. Method C: Explicit witness chain reconstruction verifying 2 <= a_1 < ... < a_t <= J_le(t)
   and P(a_1) > ... > P(a_t) for every jump threshold t = 1..50.
4. Smoothness milestones: first t where P(J_le(t)) attains p in {2, 3, 5, 7, 11, 13, 17}.
5. Empirical ratio c(m) = g_le(m) / sqrt(m / log m) for Cambie's open constant c in [2, 2*sqrt(2)].
"""
from __future__ import annotations

import bisect
import hashlib
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


EXPECTED_JUMPS_LT_33: List[int] = [
    3, 5, 9, 17, 33, 49, 55, 65, 109, 121, 129, 193, 226, 244, 257,
    325, 385, 433, 451, 487, 513, 649, 730, 801, 865, 973, 1025,
    1126, 1153, 1297, 1401, 1441, 1459,
]


def sieve_max_prime_factor(n_max: int) -> List[int]:
    gpf = [0] * (n_max + 2)
    for p in range(2, n_max + 2):
        if gpf[p] == 0:
            for mult in range(p, n_max + 2, p):
                gpf[mult] = p
    return gpf


def compute_jumps_patience(n_max: int = 500000) -> Dict[str, Any]:
    """Method A: O(N log g(N)) patience sorting with predecessor tracking."""
    gpf = sieve_max_prime_factor(n_max)
    neg_tails: List[int] = []
    tail_elem: List[int] = []
    prev_elem: Dict[int, Optional[int]] = {}
    jumps_le: List[int] = []
    jumps_lt: List[int] = []
    jump_gpf: List[int] = []
    first_prime_hit: Dict[int, Tuple[int, int, int]] = {}
    checkpoints: Dict[int, Tuple[int, float]] = {}
    checkpoint_set = {100, 500, 1000, 5000, 10000, 50000, 100000, 200000, 500000}

    cur = 0
    for m in range(2, n_max + 1):
        pm = gpf[m]
        key = -pm
        idx = bisect.bisect_left(neg_tails, key)
        prev_elem[m] = tail_elem[idx - 1] if idx > 0 else None
        if idx == len(neg_tails):
            neg_tails.append(key)
            tail_elem.append(m)
        else:
            neg_tails[idx] = key
            tail_elem[idx] = m
        g_le = len(neg_tails)
        if g_le > cur:
            cur = g_le
            jumps_le.append(m)
            jumps_lt.append(m + 1)
            jump_gpf.append(pm)
            if pm not in first_prime_hit:
                first_prime_hit[pm] = (cur, m, m + 1)
        if m in checkpoint_set:
            c_est = g_le / math.sqrt(m / math.log(m))
            checkpoints[m] = (g_le, round(c_est, 6))

    return {
        "n_max": n_max,
        "gpf": gpf,
        "prev_elem": prev_elem,
        "jumps_le": jumps_le,
        "jumps_lt": jumps_lt,
        "jump_gpf": jump_gpf,
        "first_prime_hit": first_prime_hit,
        "checkpoints": checkpoints,
    }


def compute_jumps_exact_dp(m_max: int = 3000) -> Tuple[List[int], List[int]]:
    """Method B: Independent O(M^2) exact DP for g_le(m) and jump thresholds."""
    gpf = sieve_max_prime_factor(m_max)
    dp = [0] * (m_max + 1)
    jumps_le: List[int] = []
    g_prefix: List[int] = []
    best_so_far = 0
    for m in range(2, m_max + 1):
        pm = gpf[m]
        best = 1
        for k in range(2, m):
            if gpf[k] > pm and dp[k] + 1 > best:
                best = dp[k] + 1
        dp[m] = best
        if best > best_so_far:
            best_so_far = best
            jumps_le.append(m)
        g_prefix.append(best_so_far)
    return jumps_le, g_prefix


def reconstruct_witness_chain(
    end_m: int, prev_elem: Dict[int, Optional[int]]
) -> List[int]:
    chain: List[int] = []
    x: Optional[int] = end_m
    while x is not None:
        chain.append(x)
        x = prev_elem[x]
    chain.reverse()
    return chain


def is_valid_chain(chain: List[int], upper_exclusive: int, gpf: List[int]) -> bool:
    if not chain:
        return True
    if chain[0] < 2 or chain[-1] >= upper_exclusive:
        return False
    for i in range(len(chain) - 1):
        if not (chain[i] < chain[i + 1] and gpf[chain[i]] > gpf[chain[i + 1]]):
            return False
    return True


def run_verification(n_max: int = 500000, dp_max: int = 3000, witness_t_max: int = 50) -> Dict[str, Any]:
    res_a = compute_jumps_patience(n_max)
    jumps_le_b, _ = compute_jumps_exact_dp(dp_max)
    count_b = len(jumps_le_b)
    assert res_a["jumps_le"][:count_b] == jumps_le_b, "Method A vs Method B mismatch"
    assert res_a["jumps_lt"][:33] == EXPECTED_JUMPS_LT_33, "Mismatch with Aday 7 J_lt(1..33)"
    assert all(lt == le + 1 for lt, le in zip(res_a["jumps_lt"], res_a["jumps_le"]))

    gpf = res_a["gpf"]
    prev_elem = res_a["prev_elem"]
    for t in range(1, min(witness_t_max, len(res_a["jumps_le"])) + 1):
        end_m = res_a["jumps_le"][t - 1]
        chain = reconstruct_witness_chain(end_m, prev_elem)
        assert len(chain) == t, f"Witness length mismatch at t={t}"
        assert is_valid_chain(chain, end_m + 1, gpf), f"Invalid witness chain at t={t}"

    src_path = Path(__file__)
    src_bytes = src_path.read_bytes()
    assert 36 not in src_bytes, "KURAL-3 violation: ASCII-36 found"

    return {
        "status": "PASS",
        "n_max": n_max,
        "total_jumps": len(res_a["jumps_le"]),
        "method_b_dp_max": dp_max,
        "method_b_verified_jumps": count_b,
        "method_c_verified_witnesses": min(witness_t_max, len(res_a["jumps_le"])),
        "jumps_lt_1_to_60": res_a["jumps_lt"][:60],
        "jumps_le_1_to_60": res_a["jumps_le"][:60],
        "first_prime_milestones": {
            str(p): {"t": vals[0], "J_le": vals[1], "J_lt": vals[2]}
            for p, vals in sorted(res_a["first_prime_hit"].items())
        },
        "cambie_checkpoints": {
            str(m): {"g_le": vals[0], "c_est": vals[1]}
            for m, vals in sorted(res_a["checkpoints"].items())
        },
        "sha256": hashlib.sha256(src_bytes).hexdigest(),
    }


if __name__ == "__main__":
    print(json.dumps(run_verification(), indent=2))
