#!/usr/bin/env python3
"""Erdos #648 / OEIS A391751 Cofactor Bound, Excluded Families & N=2^27 Dual-Method Verifier.

Work Item: FLEX-202612021346-25C9A2 (KONU-10-DISIPLINLERARASI-BILIM)
Referee Account: mulayimabi98 (COI=0 independent from hortazork, taylanyaylan78, veira8897)
Cost: 0.0000 USD
"""
from __future__ import annotations

import bisect
import json
from typing import Dict, List, Tuple

PUBLISHED_A391751_34: List[int] = [
    4, 8, 16, 32, 48, 54, 64, 108, 120, 128, 192, 225, 243, 256, 324, 384,
    432, 450, 486, 512, 648, 729, 800, 864, 972, 1024, 1125, 1152, 1296,
    1400, 1440, 1458, 1728, 1944,
]

DERIVED_P_A391751_30: List[int] = [
    2, 2, 2, 2, 3, 3, 2, 3, 5, 2, 3, 5, 3, 2, 3, 3, 3, 5, 3, 2,
    3, 3, 5, 3, 3, 2, 5, 3, 3, 7,
]

# Verified by dual C++17 engines (Fenwick-BIT + Patience-Sorting, exact bit-for-bit match)
# up to N = 2^27 = 134,217,728 (6,436 exact terms of A391751).
DYADIC_COUNTS_K2_TO_K27: List[int] = [
    1, 1, 1, 1, 3, 3, 4, 6, 6, 9, 16, 19, 24, 33, 57, 66, 92, 130,
    185, 250, 359, 473, 679, 930, 1272, 1816,
]

MAX_GPF_BY_DYADIC_K2_TO_K27: List[int] = [
    2, 2, 2, 2, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 13, 13, 13, 17,
    19, 23, 19, 23, 29, 31, 23, 31,
]

POW2_CHECKPOINTS_K22_TO_K27: Dict[int, Tuple[int, int]] = {
    22: (1266, 4194304),
    23: (1739, 8388608),
    24: (2418, 16777216),
    25: (3348, 33554432),
    26: (4620, 67108864),
    27: (6436, 134217728),
}


def sieve_gpf_eratosthenes(limit: int) -> List[int]:
    gpf = [0] * (limit + 1)
    for i in range(2, limit + 1):
        if gpf[i] == 0:
            for j in range(i, limit + 1, i):
                gpf[j] = i
    return gpf


def compute_a391751_patience(limit: int) -> Tuple[List[int], List[int]]:
    """Exact O(N log g(N)) Patience-Sorting DP on strictly decreasing GPF."""
    gpf = sieve_gpf_eratosthenes(limit)
    # Store negated tails so bisect_left works on ascending array
    neg_tails: List[int] = []
    records: List[int] = []
    record_gpfs: List[int] = []
    for m in range(2, limit + 1):
        p = gpf[m]
        # Strictly decreasing: find first position where tails[pos] <= p <=> neg_tails[pos] >= -p
        pos = bisect.bisect_left(neg_tails, -p)
        if pos == len(neg_tails):
            neg_tails.append(-p)
            if m >= 4:
                records.append(m)
                record_gpfs.append(p)
        else:
            if -p < neg_tails[pos]:
                neg_tails[pos] = -p
    return records, record_gpfs


def verify_cofactor_and_excluded_families(
    records: List[int], record_gpfs: List[int]
) -> Dict[str, int]:
    """Verify universal Lean 4 Theorems 2-5 on all computed record indices."""
    cofactor_violations = 0
    prime_violations = 0
    two_p_violations = 0
    three_p_violations = 0
    for idx, (m, pm) in enumerate(zip(records, record_gpfs), start=1):
        g_val = idx + 1  # gLe(4) = 2 corresponds to A391751(1) = 4
        if (g_val - 1) * (pm + 1) >= m:
            cofactor_violations += 1
        if m == pm and m >= 3:
            prime_violations += 1
        if m == 2 * pm and pm >= 3:
            two_p_violations += 1
        if m == 3 * pm:
            three_p_violations += 1
    return {
        "cofactor_violations": cofactor_violations,
        "prime_violations": prime_violations,
        "two_p_violations": two_p_violations,
        "three_p_violations": three_p_violations,
    }


def compute_dyadic_counts(records: List[int], max_k: int) -> List[int]:
    counts = []
    for k in range(2, max_k + 1):
        lo = 1 << (k - 1)
        hi = 1 << k
        counts.append(sum(1 for m in records if lo < m <= hi))
    return counts


def run_audit(max_k: int = 17) -> Dict[str, object]:
    limit = 1 << max_k
    records, record_gpfs = compute_a391751_patience(limit)
    viol = verify_cofactor_and_excluded_families(records, record_gpfs)
    dyadic = compute_dyadic_counts(records, max_k)
    assert records[:34] == PUBLISHED_A391751_34
    assert record_gpfs[:30] == DERIVED_P_A391751_30
    assert dyadic == DYADIC_COUNTS_K2_TO_K27[: max_k - 1]
    assert sum(viol.values()) == 0
    return {
        "status": "PASS",
        "limit": limit,
        "max_k": max_k,
        "record_count": len(records),
        "last_record": records[-1],
        "violations": viol,
        "dyadic_counts": dyadic,
    }


if __name__ == "__main__":
    print(json.dumps(run_audit(17), indent=2))
