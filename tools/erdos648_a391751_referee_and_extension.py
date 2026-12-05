#!/usr/bin/env python3
"""Erdos Problem #648 — Independent COI=0 Referee Audit & OEIS A391751 Extension (n=1..1000).

Work Item: FLEX-202612021346-25C9A2 (KONU-10-DISIPLINLERARASI-BILIM)
Referee Account: taylanyaylan78 (COI=0 independent from producer hortazork@gmail.com)
Cost: 0.0000 USD | KURAL-3 compliant (chr(36) == 0).
"""
from __future__ import annotations

import argparse
import bisect
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


PUBLISHED_A391751_34: List[int] = [
    4, 8, 16, 32, 48, 54, 64, 108, 120, 128, 192, 225, 243, 256, 324, 384, 432,
    450, 486, 512, 648, 729, 800, 864, 972, 1024, 1125, 1152, 1296, 1400, 1440,
    1458, 1728, 1944,
]

PUBLISHED_A391750_PREFIX_65: List[int] = [
    1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6,
    6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8,
]


def sieve_gpf(limit: int) -> List[int]:
    """Compute greatest prime factor P(m) for 0 <= m <= limit."""
    gpf = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if gpf[p] == 0:
            for mult in range(p, limit + 1, p):
                gpf[mult] = p
    return gpf


def compute_a391751_patience(limit: int = 2600000) -> Dict[str, Any]:
    """Method A: O(N log g(N)) patience sorting for A391750 and A391751."""
    gpf = sieve_gpf(limit)
    neg_tails: List[int] = []
    tail_idx: List[int] = []
    pred: Dict[int, Optional[int]] = {}
    a391750_prefix: List[int] = []
    records_all: List[Tuple[int, int, int]] = []

    cur = 0
    for m in range(2, limit + 1):
        key = -gpf[m]
        pos = bisect.bisect_left(neg_tails, key)
        pred[m] = tail_idx[pos - 1] if pos > 0 else None
        if pos == len(neg_tails):
            neg_tails.append(key)
            tail_idx.append(m)
        else:
            neg_tails[pos] = key
            tail_idx[pos] = m
        g_val = len(neg_tails)
        if m <= 66:
            a391750_prefix.append(g_val)
        if g_val > cur:
            cur = g_val
            records_all.append((cur, m, gpf[m]))

    a391751 = [r[1] for r in records_all[1:]]
    a391751_gpf = [r[2] for r in records_all[1:]]
    return {
        "limit": limit,
        "gpf": gpf,
        "pred": pred,
        "a391750_prefix": a391750_prefix,
        "a391751": a391751,
        "a391751_gpf": a391751_gpf,
    }


def compute_a391751_exact_dp(dp_limit: int = 3000) -> List[int]:
    """Method B: Independent O(M^2) exact dynamic programming for A391751."""
    gpf = sieve_gpf(dp_limit)
    dp = [0] * (dp_limit + 1)
    best_so_far = 0
    records: List[int] = []
    for m in range(2, dp_limit + 1):
        pm = gpf[m]
        best = 1
        for k in range(2, m):
            if gpf[k] > pm and dp[k] + 1 > best:
                best = dp[k] + 1
        dp[m] = best
        if best > best_so_far:
            best_so_far = best
            if best >= 2:
                records.append(m)
    return records


def reconstruct_chain(end_m: int, pred: Dict[int, Optional[int]]) -> List[int]:
    chain: List[int] = []
    x: Optional[int] = end_m
    while x is not None:
        chain.append(x)
        x = pred[x]
    chain.reverse()
    return chain


def run_audit(limit: int = 2600000, dp_limit: int = 3000, witness_count: int = 100) -> Dict[str, Any]:
    res = compute_a391751_patience(limit)
    a391751: List[int] = res["a391751"]
    a391751_gpf: List[int] = res["a391751_gpf"]
    gpf: List[int] = res["gpf"]
    pred: Dict[int, Optional[int]] = res["pred"]

    assert a391751[:34] == PUBLISHED_A391751_34, "A391751 published parity failed"
    assert res["a391750_prefix"][:65] == PUBLISHED_A391750_PREFIX_65, "A391750 parity failed"

    dp_records = compute_a391751_exact_dp(dp_limit)
    assert a391751[:len(dp_records)] == dp_records, "Method A vs Method B DP mismatch"

    j_lt_15 = [3] + [x + 1 for x in a391751[:14]]
    assert j_lt_15 == [3, 5, 9, 17, 33, 49, 55, 65, 109, 121, 129, 193, 226, 244, 257]

    checked_witnesses = min(witness_count, len(a391751))
    for i in range(checked_witnesses):
        t = i + 2
        end_m = a391751[i]
        chain = reconstruct_chain(end_m, pred)
        assert len(chain) == t
        assert chain[0] >= 2 and chain[-1] == end_m
        for j in range(len(chain) - 1):
            assert chain[j] < chain[j + 1]
            assert gpf[chain[j]] > gpf[chain[j + 1]]

    rec_set = set(a391751)
    pow2_checked: List[int] = []
    k = 2
    while (1 << k) <= limit:
        assert (1 << k) in rec_set, f"2^{k} missing from A391751"
        pow2_checked.append(k)
        k += 1

    prime_milestones: Dict[str, Dict[str, int]] = {}
    for idx, (val, p) in enumerate(zip(a391751, a391751_gpf), start=1):
        key = str(p)
        if key not in prime_milestones:
            prime_milestones[key] = {"n": idx, "a_n": val}

    dyadic_counts: List[int] = []
    for kk in pow2_checked:
        lo, hi = 1 << (kk - 1), 1 << kk
        dyadic_counts.append(sum(1 for m in a391751 if lo < m <= hi))

    src_bytes = Path(__file__).read_bytes()
    assert 36 not in src_bytes, "KURAL-3 violation: chr(36) present"

    return {
        "status": "PASS",
        "verdict_for_J_t_as_new_oeis": "REJECTED_DUPLICATE_OF_A391751",
        "limit": limit,
        "a391751_total_terms": len(a391751),
        "a391751_1000th_term": a391751[999] if len(a391751) >= 1000 else None,
        "a391751_published_parity": 34,
        "dp_verified_terms": len(dp_records),
        "witness_chains_verified": checked_witnesses,
        "pow2_exponents_verified": [pow2_checked[0], pow2_checked[-1]],
        "prime_milestones": prime_milestones,
        "p_a391751_first_30": a391751_gpf[:30],
        "dyadic_counts_k2_to_kmax": dyadic_counts,
        "sha256": hashlib.sha256(src_bytes).hexdigest(),
    }


def write_bfile(path: Path, a391751: List[int], count: int = 1000) -> str:
    lines = [f"{i} {val}" for i, val in enumerate(a391751[:count], start=1)]
    content = "\n".join(lines) + "\n"
    path.write_text(content, encoding="utf-8")
    return hashlib.sha256(content.encode("utf-8")).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdos #648 A391751 referee & extension verifier")
    parser.add_argument("--limit", type=int, default=2600000)
    parser.add_argument("--dp-limit", type=int, default=3000)
    parser.add_argument("--write-bfile", type=str, default="")
    args = parser.parse_args()

    summary = run_audit(limit=args.limit, dp_limit=args.dp_limit)
    if args.write_bfile:
        res = compute_a391751_patience(args.limit)
        b_sha = write_bfile(Path(args.write_bfile), res["a391751"], count=1000)
        summary["bfile_path"] = args.write_bfile
        summary["bfile_sha256"] = b_sha
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
