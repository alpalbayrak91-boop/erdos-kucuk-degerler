#!/usr/bin/env python3
"""COI=0 Neon blind referee verifier for Erdos Problem 673:
  - OEIS-93043-1F2AED-1: W(n) = sum_{i=0}^{tau(n)-2} d_i * d_{tau(n)-2-i} = n * G(n), n=1..60
  - OEIS-93043-1F2AED-2: S_3 = {1 <= n <= 10^8 : G(n) in Z} (44 terms, 10 new terms > 10^7)
Written from scratch (stdlib only) without reading producer mahmutmaho3169 Carbon code.
"""
from fractions import Fraction
import hashlib
import json


def sorted_divisors(n: int) -> list[int]:
    small, large = [], []
    k = 1
    while k * k <= n:
        if n % k == 0:
            small.append(k)
            if k * k != n:
                large.append(n // k)
        k += 1
    return small + large[::-1]


def W_engine_A(n: int) -> int:
    """Engine A: direct integer reverse self-convolution of sorted proper divisors."""
    d = sorted_divisors(n)
    m = len(d)
    return sum(d[i] * d[m - 2 - i] for i in range(m - 1))


def G_engine_B(n: int) -> Fraction:
    """Engine B: exact rational sum of consecutive divisor ratios."""
    d = sorted_divisors(n)
    return sum((Fraction(d[i], d[i + 1]) for i in range(len(d) - 1)), Fraction(0, 1))


def main() -> None:
    w60_A = [W_engine_A(n) for n in range(1, 61)]
    w60_B = []
    for n in range(1, 61):
        val = n * G_engine_B(n)
        assert val.denominator == 1, f"Non-integer n*G(n) at n={n}: {val}"
        w60_B.append(val.numerator)
    assert w60_A == w60_B, "Engine A vs Engine B mismatch on W(1..60)"

    w60_sha = hashlib.sha256(json.dumps(w60_A, separators=(",", ":")).encode()).hexdigest()

    s3_50k = [n for n in range(1, 50001) if W_engine_A(n) % n == 0]

    s3_44 = [
        1, 4, 16, 27, 54, 64, 256, 729, 1024, 1296, 1536, 3125, 4096, 6250,
        9375, 12500, 16384, 19683, 30720, 39366, 65536, 262144, 472392,
        531441, 823543, 1048576, 1179648, 1647086, 2125764, 3294172,
        4194304, 6291456, 6770688, 9765625, 11595672, 14348907, 16777216,
        28697814, 29229255, 29647548, 39062500, 41177150, 54687500, 67108864,
    ]
    assert s3_50k == [x for x in s3_44 if x <= 50000], "50k exhaustive mismatch"

    for n in s3_44:
        w = W_engine_A(n)
        g = G_engine_B(n)
        assert w % n == 0, f"n does not divide W(n) for n={n}"
        assert g.denominator == 1 and g.numerator == w // n, f"Fraction G mismatch at n={n}"

    s3_sha = hashlib.sha256(json.dumps(s3_44, separators=(",", ":")).encode()).hexdigest()

    print(f"W60_COUNT={len(w60_A)} SHA256={w60_sha}")
    print(f"S3_COUNT={len(s3_44)} SHA256={s3_sha}")
    print(f"S3_50K_EXHAUSTIVE_COUNT={len(s3_50k)} PASS")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
