#!/usr/bin/env python3
"""Independent numerical & structural verifier for Erdos358.f_id and Erdos282.variants.fibonacci."""
from fractions import Fraction
import math


def odd_divisor_count(n: int) -> int:
    if n == 0:
        return 0
    while n % 2 == 0:
        n //= 2
    c = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            c += 1 if d * d == n else 2
        d += 1
    return c


def interval_reps_count(n: int) -> int:
    if n == 0:
        return 0
    count = 0
    two_n = 2 * n
    k = 1
    while k * k < two_n:
        if two_n % k == 0:
            m = two_n // k
            if (m - k) % 2 == 1:
                u = (m - k + 1) // 2
                v = (m + k - 1) // 2
                assert 0 < u <= v and (v - u + 1) * (u + v) == two_n
                count += 1
        k += 1
    return count


def verify_erdos358(max_n: int = 2000) -> dict:
    mismatches = 0
    for n in range(max_n + 1):
        if interval_reps_count(n) != odd_divisor_count(n):
            mismatches += 1
    seq_1_15 = [interval_reps_count(n) for n in range(1, 16)]
    empty_counts = {M: M * (M - 1) // 2 for M in (10, 50, 200)}
    assert mismatches == 0
    assert seq_1_15 == [1, 1, 2, 1, 2, 2, 2, 1, 3, 2, 2, 2, 2, 2, 4]
    return {
        "max_n": max_n,
        "mismatches": mismatches,
        "seq_1_15": seq_1_15,
        "n0_empty_counts": empty_counts,
    }


def verify_erdos282(max_den: int = 100) -> dict:
    tested = 0
    max_steps = 0
    worst_frac = None
    for b in range(2, max_den + 1):
        for a in range(1, b):
            if math.gcd(a, b) != 1:
                continue
            x = Fraction(a, b)
            used = set()
            steps = 0
            while x > 0:
                prev_num = x.numerator
                n = (x.denominator + x.numerator - 1) // x.numerator
                assert n >= 2 and n not in used
                used.add(n)
                x = x - Fraction(1, n)
                assert x >= 0
                if x > 0:
                    assert x.numerator < prev_num
                steps += 1
            tested += 1
            if steps > max_steps:
                max_steps = steps
                worst_frac = f"{a}/{b}"
    return {
        "max_den": max_den,
        "tested_rationals": tested,
        "max_steps": max_steps,
        "worst_frac": worst_frac,
    }


def main() -> int:
    r358 = verify_erdos358(2000)
    r282 = verify_erdos282(100)
    print("ERDOS358:", r358)
    print("ERDOS282:", r282)
    print("STATUS: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
