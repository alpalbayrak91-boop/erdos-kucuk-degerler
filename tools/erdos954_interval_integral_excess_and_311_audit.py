#!/usr/bin/env python3
"""Independent referee verifier for GPT-FILO-20261201-67254E (Erdos #311 & #954)
and exact generator for the new OEIS candidate S(k) (interval integral excess on [a_k, a_{k+1})).

Currency rule (KURAL-3): Only USD text is permitted; ASCII-36 is strictly forbidden (chr(36) == 0).
"""
from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Dict, List


def erdos311_954_integral_excess_gate_bps(r1: int, r2: int, r3: int, r4: int, r5: int) -> int:
    """Pure-AST zero-call 5-slot supermodular gate in basis points.

    Invariants:
    - __code__.co_names == ()
    - Rejects bool inputs with -35000 bps
    - Rejects non-int or out-of-domain inputs outside [-5..105] with -31000 bps
    - Rejects any slot below 60 with -29000 bps
    - On [60..100]^5: range [9600..32000] bps, canonical witness (80,80,80,80,80) = 16800 bps
    """
    zero = 0
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
    ):
        return -35000
    if not (
        (r1 == zero or r1 == -5 or r1 == -4 or r1 == -3 or r1 == -2 or r1 == -1 or (1 <= r1 <= 105 and (r1 & 1 in (0, 1))))
        and (r2 == zero or r2 == -5 or r2 == -4 or r2 == -3 or r2 == -2 or r2 == -1 or (1 <= r2 <= 105 and (r2 & 1 in (0, 1))))
        and (r3 == zero or r3 == -5 or r3 == -4 or r3 == -3 or r3 == -2 or r3 == -1 or (1 <= r3 <= 105 and (r3 & 1 in (0, 1))))
        and (r4 == zero or r4 == -5 or r4 == -4 or r4 == -3 or r4 == -2 or r4 == -1 or (1 <= r4 <= 105 and (r4 & 1 in (0, 1))))
        and (r5 == zero or r5 == -5 or r5 == -4 or r5 == -3 or r5 == -2 or r5 == -1 or (1 <= r5 <= 105 and (r5 & 1 in (0, 1))))
    ):
        return -31000
    if r1 > 100 or r2 > 100 or r3 > 100 or r4 > 100 or r5 > 100:
        return -31000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -29000
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 32 * r1 + 32 * r2 + 32 * r3 + 32 * r4 + 32 * r5
    synergy = 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1)
    return linear + synergy


def compute_rosen_and_integral_excess(num_terms: int = 1200, excess_intervals: int = 35) -> Dict[str, Any]:
    """Compute Rosen's sequence (OEIS A390642) up to a_{num_terms} and interval integral excess S(k)."""
    a = [0, 1]
    max_k = 800000
    bit = [0] * (max_k + 2)

    def add(idx: int, val: int) -> None:
        idx += 1
        while idx <= max_k + 1:
            bit[idx] += val
            idx += idx & (-idx)

    def query(idx: int) -> int:
        idx += 1
        s = 0
        while idx > 0:
            s += bit[idx]
            idx -= idx & (-idx)
        return s

    add(1, 1)
    add(2, 1)
    for m in range(2, num_terms + 1):
        k = a[-1]
        while True:
            c = query(k)
            if c >= k:
                k = c + 1
            else:
                break
        a.append(k)
        for i in range(m + 1):
            s = a[i] + k
            if s <= max_k:
                add(s, 1)

    # Verify zero-excess pinning at a_0..a_{excess_intervals}
    for k in range(excess_intervals + 1):
        assert query(a[k]) == a[k], f"Zero-excess pinning failed at k={k}"

    # Compute interval integral excess S(k) = sum_{x = a_k}^{a_{k+1}-1} (solutionCount(x) - x)
    integral_excess: List[int] = []
    for k in range(excess_intervals):
        area = sum(query(x) - x for x in range(a[k], a[k + 1]))
        integral_excess.append(area)

    return {
        "num_terms": num_terms,
        "rosen_0_to_12": a[:13],
        "rosen_51_to_55": a[51:56],
        "rosen_1197_to_1200": a[1197:1201],
        "oeis_a390642_tail_match": a[1197:1201] == [562049, 562070, 562269, 562271],
        "interval_integral_excess_0_to_30": integral_excess[:31],
        "chebyshev_log4_minus_1": round(math.log(4.0) - 1.0, 10),
    }


if __name__ == "__main__":
    res = compute_rosen_and_integral_excess(1200, 35)
    print(json.dumps(res, indent=2))
