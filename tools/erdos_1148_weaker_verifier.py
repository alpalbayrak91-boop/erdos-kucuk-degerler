"""Constructive verifier for Erdos Problem #1148 weaker bound (max(x^2,y^2,z^2) <= n + 2*sqrt(n))
and strict bound check (6563 counterexample).
Zero external dependencies, zero chr(36).
"""
from __future__ import annotations

import hashlib
import json
import math
from typing import Dict, Tuple


def construct_erdos_1148_weaker_witness(n: int) -> Tuple[int, int, int]:
    """Return (x, y, z) with n = x^2 + y^2 - z^2 and max(x^2, y^2, z^2) <= n + 2*sqrt(n)."""
    if n < 0:
        raise ValueError("n must be non-negative")
    k = math.isqrt(n)
    d = n - k * k
    if d == 0:
        return (k, 0, 0)
    if d % 2 == 1:
        m = (d - 1) // 2
        return (k, m + 1, m)
    m = d // 2
    return (k + 1, k - m, k - m + 1)


def is_strict_erdos_1148(n: int) -> bool:
    """Check if n = x^2 + y^2 - z^2 with max(x^2, y^2, z^2) <= n."""
    lim = math.isqrt(n)
    squares = {i * i for i in range(lim + 1)}
    for x in range(lim + 1):
        x2 = x * x
        for z in range(lim + 1):
            y2 = n + z * z - x2
            if 0 <= y2 <= n and y2 in squares:
                return True
    return False


def verify_range_weaker(lo: int = 0, hi: int = 100000) -> Dict[str, object]:
    failures = 0
    max_ratio = 0.0
    for n in range(lo, hi + 1):
        x, y, z = construct_erdos_1148_weaker_witness(n)
        rhs = n + 2.0 * math.sqrt(n)
        if x * x + y * y - z * z != n or max(x * x, y * y, z * z) > rhs + 1e-12:
            failures += 1
        if n > 0:
            max_ratio = max(max_ratio, (max(x * x, y * y, z * z) - n) / (2.0 * math.sqrt(n)))
    return {
        "checked": hi - lo + 1,
        "failures": failures,
        "max_excess_over_2sqrt_n": round(max_ratio, 6),
        "strict_6563": is_strict_erdos_1148(6563),
    }


if __name__ == "__main__":
    out = verify_range_weaker(0, 100000)
    print(json.dumps(out, indent=2))
