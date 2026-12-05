#!/usr/bin/env python3
"""Deterministic verifier for OEIS A110475 (FormalConjectures/OEIS/110475.lean)
and its structural equivalence with OEIS A346041 (unique semiprime divisor).

Checks:
  1. Exact A110475(n) values via smallest-prime-factor sieve.
  2. Exact identity {n <= N : A110475(n) = 1} == {n <= N : n has exactly 1 semiprime divisor} (A346041).
  3. Exhaustive check of OeisA110475.conjecture (exceptional set {1,2,3,4,5,6,7,9,11}) for 1 <= m <= N.
  4. Unordered pair representation count r_110475(m) = #{(x, y) : x <= y, a(x)=a(y)=1, x+y=m}.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
from typing import Dict, List, Tuple

EXCEPTIONAL_SET = (1, 2, 3, 4, 5, 6, 7, 9, 11)


def build_spf(limit: int) -> List[int]:
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factorize(n: int, spf: List[int]) -> List[Tuple[int, int]]:
    if n <= 1:
        return []
    out: List[Tuple[int, int]] = []
    x = n
    while x > 1:
        p = spf[x]
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        out.append((p, e))
    return out


def a110475(n: int, spf: List[int]) -> int:
    fac = factorize(n, spf)
    if not fac:
        return 0
    distinct = len(fac)
    gt1 = sum(1 for _, e in fac if e > 1)
    return (distinct - 1) + gt1


def semiprime_divisor_count(n: int, spf: List[int]) -> int:
    """Exact number of semiprime divisors (p*q with p <= q primes) of n."""
    fac = factorize(n, spf)
    distinct = len(fac)
    sq_divisors = sum(1 for _, e in fac if e >= 2)
    pair_divisors = distinct * (distinct - 1) // 2
    return sq_divisors + pair_divisors


def verify_range(limit: int = 100000, count_limit: int = 60) -> Dict[str, object]:
    spf = build_spf(limit)
    a_vals = [a110475(n, spf) for n in range(limit + 1)]
    s_list = [n for n in range(1, limit + 1) if a_vals[n] == 1]
    s_set = set(s_list)

    # Verify exact A110475(n)=1 <-> A346041(n) equivalence on 1..limit
    a346041_mismatches = [
        n for n in range(1, limit + 1)
        if (a_vals[n] == 1) != (semiprime_divisor_count(n, spf) == 1)
    ]
    assert not a346041_mismatches, f"A346041 mismatch at {a346041_mismatches[:5]}"

    exceptional: List[int] = []
    for m in range(1, limit + 1):
        ok = False
        half = m // 2
        for x in s_list:
            if x > half:
                break
            if (m - x) in s_set:
                ok = True
                break
        if not ok:
            exceptional.append(m)
    assert tuple(exceptional) == EXCEPTIONAL_SET, (
        f"Unexpected exceptional set: {exceptional}"
    )

    r_counts: List[int] = []
    for m in range(1, count_limit + 1):
        c = 0
        half = m // 2
        for x in s_list:
            if x > half:
                break
            if (m - x) in s_set:
                c += 1
        r_counts.append(c)

    report: Dict[str, object] = {
        "limit": limit,
        "a110475_first_25": a_vals[1:26],
        "one_symbol_count": len(s_list),
        "one_symbol_first_20": s_list[:20],
        "a346041_equivalence_mismatches": len(a346041_mismatches),
        "exceptional_set": exceptional,
        "r_110475_first_40": r_counts[:40],
        "self_test": "PASS",
    }
    if os.path.exists(__file__):
        with open(__file__, "rb") as fh:
            raw = fh.read()
        report["file_bytes"] = len(raw)
        report["file_sha256"] = hashlib.sha256(raw).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(verify_range(), indent=2))
