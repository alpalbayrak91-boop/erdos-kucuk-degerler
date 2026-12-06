#!/usr/bin/env python3
"""Clean-room independent Neon verifier for Erdos Problem #673 and OEIS A227993.

Package: PAKET-K4-ERDOS673-NEON-S3-20261205
Account: keremp309 (Neon COI=0 referee vs mahmutmaho3169 Carbon FLEX-202612022147-7A3958)
Dependencies: Python 3 stdlib only (no third-party packages, no floating point).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import sys
from typing import Dict, List, Tuple

# Full 55 terms of OEIS A227993 (b227993.txt, Amiram Eldar, k > 1 up to 10460353203).
# S_3 in AlpLab prepends 1 (empty sum G(1) = 0), so S_3[2..44] == A227993[1..43]
# and S_3[2..51] == A227993[1..50] (all terms <= 10^9).
A227993_BFILE_55: Tuple[int, ...] = (
    4, 16, 27, 54, 64, 256, 729, 1024, 1296, 1536,
    3125, 4096, 6250, 9375, 12500, 16384, 19683, 30720, 39366, 65536,
    262144, 472392, 531441, 823543, 1048576, 1179648, 1647086, 2125764, 3294172, 4194304,
    6291456, 6770688, 9765625, 11595672, 14348907, 16777216, 28697814, 29229255, 29647548, 39062500,
    41177150, 54687500, 67108864, 125000000, 128472708, 268435456, 335544320, 368947264, 387420489, 498091128,
    1073741824, 1337982976, 2656250000, 4294967296, 10460353203,
)

EXPECTED_G_A227993_55: Tuple[int, ...] = (
    1, 2, 1, 4, 3, 4, 2, 5, 18, 13,
    1, 6, 5, 5, 10, 7, 3, 38, 11, 8,
    9, 32, 4, 1, 10, 41, 6, 26, 12, 11,
    30, 89, 2, 57, 5, 12, 18, 37, 56, 19,
    33, 44, 13, 53, 79, 14, 37, 46, 6, 78,
    15, 73, 90, 16, 7,
)

EXPECTED_SHA_S3_21 = "82bece8c5f9838f9aa591176a325e22e237df209b5c9093d177ccd34b2c50789"
EXPECTED_SHA_S3_34 = "e61c9cbeaedb95c496ec1f41bc4a08289ffaac80f69f01799d4c73f19fc5d853"
EXPECTED_SHA_S3_22_34 = "4d061bc154627c492fa5f66278fa00f377c024b00d72165e4c1890b2f9b0764f"
EXPECTED_SHA_S3_44 = "f4ec997cdf5d60daa0fec2a9adf9fdefffb399019c475f6c8d2eed30ff6e6ea7"
EXPECTED_SHA_S3_51 = "19967e99ce755749e3528710a7e58af32280247a8a8a6f7b333a302208734a72"
EXPECTED_SHA_W_60 = "475a2c952b6163043e71f94b67db5622b8712512c3091911aa73341c8e505409"
EXPECTED_SHA_S1_30 = "4c482332c8616d12566aaac8c36693f4b84c32c8a36aecae6b2d448c22dc62de"
EXPECTED_SHA_S2_30 = "40cf94b9a69f1f169f3c51772ede8c87ab285dd341b10d45b955b514bbda3993"


def canonical_list_sha256(seq: List[int]) -> str:
    payload = json.dumps(seq, separators=(",", ":")).encode("ascii")
    return hashlib.sha256(payload).hexdigest()


def factorize(n: int) -> Dict[int, int]:
    if n < 1:
        raise ValueError("n must be >= 1")
    out: Dict[int, int] = {}
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            out[d] = e
        d = 3 if d == 2 else d + 2
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def sorted_divisors_trial(n: int) -> List[int]:
    """Direct trial-division sorted divisors without factorization shortcuts."""
    if n < 1:
        raise ValueError("n must be >= 1")
    small: List[int] = []
    large: List[int] = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            q = n // d
            if q != d:
                large.append(q)
        d += 1
    return small + large[::-1]


def sorted_divisors_from_factors(fac: Dict[int, int]) -> List[int]:
    divs = [1]
    for p, e in fac.items():
        cur: List[int] = []
        pk = 1
        for _ in range(e + 1):
            for v in divs:
                cur.append(v * pk)
            pk *= p
        divs = cur
    divs.sort()
    return divs


def G_fraction(n: int) -> Fraction:
    """Exact rational G(n) = sum_{1 <= i < tau(n)} d_i / d_{i+1}."""
    if n <= 1:
        return Fraction(0, 1)
    ds = sorted_divisors_from_factors(factorize(n))
    return sum((Fraction(ds[i], ds[i + 1]) for i in range(len(ds) - 1)), Fraction(0, 1))


def W_self_convolution(n: int) -> int:
    """Exact integer reverse self-convolution W(n) = sum_{i=0}^{tau-2} d_i * d_{tau-2-i} = n * G(n)."""
    if n <= 1:
        return 0
    ds = sorted_divisors_from_factors(factorize(n))
    t = len(ds)
    return sum(ds[i] * ds[t - 2 - i] for i in range(t - 1))


def G_height_closed_form(p: int, q: int, b: int) -> Tuple[int, Fraction]:
    """Unified exact closed form for G(q * p^b), distinct primes p, q, p^r < q < p^(r+1), b >= r."""
    if p == q or p < 2 or q < 2:
        raise ValueError("p and q must be distinct primes")
    r = 0
    pr = 1
    while pr * p < q:
        pr *= p
        r += 1
    if b < r:
        raise ValueError(f"requires b >= r={r}, got b={b}")
    pr1 = pr * p
    p2r1 = pr1 * pr
    num = 2 * r * q * pr + p2r1 + (b - r) * (p2r1 + q * q)
    den = q * pr1
    return r, Fraction(num, den)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d = 3 if d == 2 else d + 2
    return True


def verify_all(exhaustive_limit: int = 50000, prime_limit: int = 53) -> Dict[str, object]:
    # 1. Exhaustive zero-shortcut Fraction check on [1..exhaustive_limit]
    ex_hits: List[Tuple[int, int]] = []
    for n in range(1, exhaustive_limit + 1):
        ds = sorted_divisors_trial(n)
        g = sum((Fraction(ds[i], ds[i + 1]) for i in range(len(ds) - 1)), Fraction(0, 1))
        w = sum(ds[i] * ds[len(ds) - 2 - i] for i in range(len(ds) - 1))
        if g * n != w:
            raise AssertionError(f"W(n) != n*G(n) at n={n}")
        if g.denominator == 1:
            ex_hits.append((n, g.numerator))

    expected_ex = [(1, 0)] + [
        (val, gv)
        for val, gv in zip(A227993_BFILE_55, EXPECTED_G_A227993_55)
        if val <= exhaustive_limit
    ]
    if ex_hits != expected_ex:
        raise AssertionError(f"Exhaustive mismatch up to {exhaustive_limit}: {ex_hits} vs {expected_ex}")

    # 2. All 55 terms of live A227993 (including S3 terms 22..34 = A227993[21..33])
    g_checked: List[int] = []
    for idx, (val, exp_g) in enumerate(zip(A227993_BFILE_55, EXPECTED_G_A227993_55), start=1):
        fac = factorize(val)
        # Check sqrt(n)-smoothness certificate on every witness
        for p in fac:
            if p * p > val:
                raise AssertionError(f"Smoothness violated at n={val}, p={p}")
        g = G_fraction(val)
        w = W_self_convolution(val)
        if g.denominator != 1 or g.numerator != exp_g or w != val * exp_g:
            raise AssertionError(f"A227993({idx})={val}: got G={g}, expected {exp_g}")
        g_checked.append(g.numerator)

    # Specifically verify first 4-prime and 5-prime witnesses
    f4 = factorize(6770688)
    if f4 != {2: 12, 3: 1, 19: 1, 29: 1} or G_fraction(6770688) != Fraction(89, 1):
        raise AssertionError("4-prime witness 6770688 failed")
    f5 = factorize(498091128)
    if f5 != {2: 3, 3: 1, 23: 1, 71: 2, 179: 1} or G_fraction(498091128) != Fraction(78, 1):
        raise AssertionError("5-prime witness 498091128 failed")

    # 3. Verify S1(1..60), S2(1..60), W(1..60) hashes
    s1_60 = [G_fraction(n).numerator for n in range(1, 61)]
    s2_60 = [G_fraction(n).denominator for n in range(1, 61)]
    w_60 = [W_self_convolution(n) for n in range(1, 61)]
    if canonical_list_sha256(s1_60[:30]) != EXPECTED_SHA_S1_30:
        raise AssertionError("S1_30 SHA mismatch")
    if canonical_list_sha256(s2_60[:30]) != EXPECTED_SHA_S2_30:
        raise AssertionError("S2_30 SHA mismatch")
    if canonical_list_sha256(w_60) != EXPECTED_SHA_W_60:
        raise AssertionError("W_60 SHA mismatch")

    # 4. Verify S3 slice hashes
    s3_21 = [1] + [v for v in A227993_BFILE_55 if v <= 10**5]
    s3_34 = [1] + [v for v in A227993_BFILE_55 if v <= 10**7]
    s3_22_34 = s3_34[21:]
    s3_44 = [1] + [v for v in A227993_BFILE_55 if v <= 10**8]
    s3_51 = [1] + [v for v in A227993_BFILE_55 if v <= 10**9]
    if canonical_list_sha256(s3_21) != EXPECTED_SHA_S3_21:
        raise AssertionError("S3_21 SHA mismatch")
    if canonical_list_sha256(s3_34) != EXPECTED_SHA_S3_34:
        raise AssertionError("S3_34 SHA mismatch")
    if canonical_list_sha256(s3_22_34) != EXPECTED_SHA_S3_22_34:
        raise AssertionError("S3_22_34 SHA mismatch")
    if canonical_list_sha256(s3_44) != EXPECTED_SHA_S3_44:
        raise AssertionError("S3_44 SHA mismatch")
    if canonical_list_sha256(s3_51) != EXPECTED_SHA_S3_51:
        raise AssertionError("S3_51 SHA mismatch")

    # 5. Family III: G(3 * 2^b) = (17*b + 3) / 12 for b = 1..60
    fam3_int_exps: List[int] = []
    for b in range(1, 61):
        g = G_fraction(3 * (2 ** b))
        if g != Fraction(17 * b + 3, 12):
            raise AssertionError(f"Family III failed at b={b}")
        if (g.denominator == 1) != (b % 12 == 9):
            raise AssertionError(f"Family III mod-12 failed at b={b}")
        if g.denominator == 1:
            fam3_int_exps.append(b)

    # 6. Unified arbitrary-height theorem G(q * p^b) across distinct primes <= prime_limit
    primes = [x for x in range(2, prime_limit + 1) if is_prime(x)]
    height_cases = 0
    max_r = 0
    for p in primes:
        for q in primes:
            if p == q:
                continue
            r0 = 0
            pr = 1
            while pr * p < q:
                pr *= p
                r0 += 1
            max_r = max(max_r, r0)
            for b in range(r0, r0 + 8):
                ds = sorted_divisors_from_factors({p: b, q: 1})
                g_dir = sum((Fraction(ds[i], ds[i + 1]) for i in range(len(ds) - 1)), Fraction(0, 1))
                r_out, g_cf = G_height_closed_form(p, q, b)
                if r_out != r0 or g_dir != g_cf:
                    raise AssertionError(f"Height closed form mismatch p={p} q={q} b={b}")
                cond = ((b - r0 + 1) % q == 0) and ((2 * r0 * pr + (b - r0) * q) % (pr * p) == 0)
                if (g_cf.denominator == 1) != cond:
                    raise AssertionError(f"Integrality iff mismatch p={p} q={q} b={b}")
                height_cases += 1

    # 7. OEIS A227993 Comment #1 erratum check: G(4^m) = m != 2*m for m = 1..30
    for m in range(1, 31):
        ds = [1 << i for i in range(2 * m + 1)]
        g = sum((Fraction(ds[i], ds[i + 1]) for i in range(len(ds) - 1)), Fraction(0, 1))
        if g != Fraction(m, 1) or g == Fraction(2 * m, 1):
            raise AssertionError(f"A227993 comment erratum check failed at m={m}")

    # 8. Spot-check higher-height predicted witnesses beyond b227993.txt (10460353203)
    beyond_witnesses = [
        (2, 3, 33, 47),
        (3, 19, 20, 23),
        (2, 11, 35, 49),
    ]
    for p, q, b, exp_g in beyond_witnesses:
        ds = sorted_divisors_from_factors({p: b, q: 1})
        g_dir = sum((Fraction(ds[i], ds[i + 1]) for i in range(len(ds) - 1)), Fraction(0, 1))
        _, g_cf = G_height_closed_form(p, q, b)
        if g_dir != Fraction(exp_g, 1) or g_cf != Fraction(exp_g, 1):
            raise AssertionError(f"Beyond witness failed: {q}*{p}^{b}")

    return {
        "status": "PASS",
        "package": "PAKET-K4-ERDOS673-NEON-S3-20261205",
        "account": "keremp309",
        "referee_family": "neon",
        "exhaustive_fraction_limit": exhaustive_limit,
        "exhaustive_hits_count": len(ex_hits),
        "a227993_bfile_verified": len(g_checked),
        "s3_22_34_terms": s3_22_34,
        "s3_22_34_sha256": EXPECTED_SHA_S3_22_34,
        "s3_34_sha256": EXPECTED_SHA_S3_34,
        "s3_44_sha256": EXPECTED_SHA_S3_44,
        "s3_51_sha256": EXPECTED_SHA_S3_51,
        "w_60_sha256": EXPECTED_SHA_W_60,
        "g_a227993_55_sha256": canonical_list_sha256(g_checked),
        "family3_int_exps_1_60": fam3_int_exps,
        "height_theorem_cases": height_cases,
        "height_theorem_max_r": max_r,
        "a227993_comment1_erratum_verified": "G(4^m) = m != 2*m for m=1..30",
        "beyond_bfile_witnesses_verified": [
            {"expr": f"{q}*{p}^{b}", "n": q * (p ** b), "G": exp_g}
            for p, q, b, exp_g in beyond_witnesses
        ],
        "cost_usd": "0.0000 USD",
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Clean-room Neon verifier for Erdos #673 / A227993")
    parser.add_argument("--limit", type=int, default=50000, help="Exhaustive Fraction scan limit")
    parser.add_argument("--prime-limit", type=int, default=53, help="Max prime for G(q*p^b) grid")
    args = parser.parse_args(argv)
    report = verify_all(exhaustive_limit=args.limit, prime_limit=args.prime_limit)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
