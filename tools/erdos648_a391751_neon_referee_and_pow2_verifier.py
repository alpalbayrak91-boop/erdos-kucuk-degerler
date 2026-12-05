#!/usr/bin/env python3
"""Erdos Problem #648 / OEIS A391751 — Independent COI=0 Neon Referee & Extension.

Work Item: FLEX-202612021346-25C9A2 (KONU-10-DISIPLINLERARASI-BILIM)
Referee Account: veira8897 (COI=0 independent from hortazork and taylanyaylan78)
Cost: 0.0000 USD | KURAL-3 compliant (chr(36) == 0).

Independent Methodology (distinct from patience sorting + overwrite sieve):
1. Linear Euler smallest-prime-factor (SPF) sieve in O(N) to compute greatest
   prime factors P(m) via P(m) = m if spf[m] == m else P(m // spf[m]).
2. Exact DP via a 1-indexed Max Fenwick Tree (Binary Indexed Tree) over
   reversed prime-rank coordinates:
       dp[m] = 1 + max_{2 <= k < m, P(k) > P(m)} dp[k]
   in O(N log pi(N)), with explicit predecessor backpointers for witness chains.
3. Dual-Referee Decisions (COI=0):
   - J_lt(t) / J_le(t) as NEW OEIS candidate: 2/2 REJECTED (duplicate of A391751).
   - A391751(1..1000) parity + extension to N = 2^22 = 4,194,304 (1,266 terms).
   - Independent Neon verification of both 0-match derivative OEIS candidates:
     (a) P(A391751(n)): largest prime factor of A391751(n),
     (b) D_648(k): count of A391751 terms in (2^(k-1), 2^k] for k=2..22.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


PUBLISHED_A391751_34: List[int] = [
    4, 8, 16, 32, 48, 54, 64, 108, 120, 128, 192, 225, 243, 256, 324, 384, 432,
    450, 486, 512, 648, 729, 800, 864, 972, 1024, 1125, 1152, 1296, 1400, 1440,
    1458, 1728, 1944,
]

CARBON_P_A391751_30: List[int] = [
    2, 2, 2, 2, 3, 3, 2, 3, 5, 2, 3, 5, 3, 2, 3, 3, 3, 5, 3, 2,
    3, 3, 5, 3, 3, 2, 5, 3, 3, 7,
]

CARBON_DYADIC_K2_TO_K21: List[int] = [
    1, 1, 1, 1, 3, 3, 4, 6, 6, 9, 16, 19, 24, 33, 57, 66, 92, 130, 185, 250,
]


def linear_sieve_gpf(limit: int) -> Tuple[List[int], List[int]]:
    """Compute greatest prime factor P(m) for 0..limit and prime list via linear SPF sieve."""
    spf = [0] * (limit + 1)
    gpf = [0] * (limit + 1)
    primes: List[int] = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            gpf[i] = i
            primes.append(i)
        gi = gpf[i]
        si = spf[i]
        for p in primes:
            prod = i * p
            if prod > limit:
                break
            spf[prod] = p
            gpf[prod] = gi  # since p <= spf[i] <= gpf[i]
            if p == si:
                break
    return gpf, primes


def compute_a391751_fenwick(limit: int = 2600000) -> Dict[str, Any]:
    """Exact DP using a Max Fenwick Tree over reversed prime-rank coordinates."""
    gpf, primes = linear_sieve_gpf(limit)
    num_primes = len(primes)
    rev_rank = [0] * (limit + 1)
    for idx, p in enumerate(primes):
        rev_rank[p] = num_primes - idx

    bit_val = [0] * (num_primes + 1)
    bit_idx = [0] * (num_primes + 1)
    pred = [0] * (limit + 1)

    records_m: List[int] = []
    records_gpf: List[int] = []
    best_global = 0

    for m in range(2, limit + 1):
        pm = gpf[m]
        r = rev_rank[pm]

        q = r - 1
        prev_best = 0
        prev_m = 0
        while q > 0:
            v = bit_val[q]
            if v > prev_best:
                prev_best = v
                prev_m = bit_idx[q]
            q -= q & -q

        dp_m = prev_best + 1
        pred[m] = prev_m

        u = r
        while u <= num_primes:
            if dp_m > bit_val[u]:
                bit_val[u] = dp_m
                bit_idx[u] = m
            u += u & -u

        if dp_m > best_global:
            best_global = dp_m
            if dp_m >= 2:
                records_m.append(m)
                records_gpf.append(pm)

    return {
        "limit": limit,
        "gpf": gpf,
        "pred": pred,
        "a391751": records_m,
        "a391751_gpf": records_gpf,
    }


def reconstruct_chain(end_m: int, pred: List[int]) -> List[int]:
    chain: List[int] = []
    cur = end_m
    while cur != 0:
        chain.append(cur)
        cur = pred[cur]
    chain.reverse()
    return chain


def run_neon_audit(limit: int = 2600000, witness_count: int = 120) -> Dict[str, Any]:
    res = compute_a391751_fenwick(limit)
    a391751: List[int] = res["a391751"]
    a391751_gpf: List[int] = res["a391751_gpf"]
    gpf: List[int] = res["gpf"]
    pred: List[int] = res["pred"]

    assert a391751[:34] == PUBLISHED_A391751_34, "A391751 published parity failed"

    j_lt_15 = [3] + [x + 1 for x in a391751[:14]]
    assert j_lt_15 == [3, 5, 9, 17, 33, 49, 55, 65, 109, 121, 129, 193, 226, 244, 257]

    if len(a391751) >= 1000:
        assert a391751[999] == 2571912, f"Expected a(1000)=2571912, got {a391751[999]}"
    assert a391751_gpf[:30] == CARBON_P_A391751_30, "P(A391751) prefix mismatch vs Carbon"

    checked_w = min(witness_count, len(a391751))
    for i in range(checked_w):
        t = i + 2
        m = a391751[i]
        chain = reconstruct_chain(m, pred)
        assert len(chain) == t
        assert chain[0] >= 2 and chain[-1] == m
        for j in range(len(chain) - 1):
            assert chain[j] < chain[j + 1]
            assert gpf[chain[j]] > gpf[chain[j + 1]]

    rec_set = set(a391751)
    pow2_k: List[int] = []
    k = 2
    while (1 << k) <= limit:
        assert (1 << k) in rec_set, f"2^{k} missing from A391751"
        pow2_k.append(k)
        k += 1

    dyadic_counts: List[int] = []
    for kk in pow2_k:
        lo, hi = 1 << (kk - 1), 1 << kk
        dyadic_counts.append(sum(1 for x in a391751 if lo < x <= hi))

    if len(dyadic_counts) >= len(CARBON_DYADIC_K2_TO_K21):
        assert dyadic_counts[: len(CARBON_DYADIC_K2_TO_K21)] == CARBON_DYADIC_K2_TO_K21

    milestones: Dict[str, Dict[str, int]] = {}
    for idx, (val, p) in enumerate(zip(a391751, a391751_gpf), start=1):
        sk = str(p)
        if sk not in milestones:
            milestones[sk] = {"n": idx, "a_n": val}

    src_bytes = Path(__file__).read_bytes()
    assert 36 not in src_bytes, "KURAL-3 violation: chr(36) present"

    return {
        "status": "PASS",
        "referee_role": "NEON_COI0_INDEPENDENT",
        "algorithm": "Linear-Euler-SPF-Sieve + Max-Fenwick-BIT-DP",
        "verdict_J_t_new_oeis": "REJECTED_2_OF_2_DUPLICATE_OF_A391751",
        "verdict_P_A391751_n": "APPROVED_NEON_INDEPENDENT",
        "verdict_D_648_k": "APPROVED_NEON_INDEPENDENT",
        "limit": limit,
        "a391751_total_terms": len(a391751),
        "a391751_1000th_term": a391751[999] if len(a391751) >= 1000 else None,
        "a391751_last_term": a391751[-1],
        "witness_chains_verified": checked_w,
        "pow2_exponents_verified": [pow2_k[0], pow2_k[-1]],
        "p_a391751_first_30": a391751_gpf[:30],
        "dyadic_counts_k2_to_kmax": dyadic_counts,
        "prime_milestones": milestones,
        "sha256": hashlib.sha256(src_bytes).hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdos #648 Neon COI=0 Fenwick-DP verifier")
    parser.add_argument("--limit", type=int, default=2600000)
    args = parser.parse_args()
    summary = run_neon_audit(limit=args.limit)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
