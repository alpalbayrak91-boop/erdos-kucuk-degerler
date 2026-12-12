#!/usr/bin/env python3
"""
COI=0 Clean-Room CARBON Blind Referee Verifier & Base-b Euler-Threshold Extension
Targets:
  1. OEIS-20700-1DB13F-1 (S_selfpow): Positive integers n = d^k (k >= 0), d = # base-10 digits of n
  2. OEIS-20700-1DB13F-2 (D_admissible): Positive integers d such that some d^k (k >= 0) has d base-10 digits
  3. Base-b generalization d_min(b) (b >= 2): Smallest positive integer d with no d-digit power d^k in base b,
     governed by the Euler-power phase transitions (1 + c/b)^(b + c - 1) < b around b ~ exp(c).

Referee: faruki985310 (CARBON family; COI=0: producer alpeinstein2018 & fsporkulubu9, Neon veira8897;
         neither producer nor Neon source files were read).
Cost: 0.00 USD
"""

from __future__ import annotations

import decimal
import hashlib
import json
import math
import sys
import time
import unittest
import urllib.parse
import urllib.request
from typing import Dict, List, Tuple

CLAIMED_S_SELFPOW: List[int] = [
    1, 16, 32, 64, 243, 729, 1024, 4096, 15625, 78125,
    279936, 5764801, 16777216, 387420489, 1000000000,
    25937424601, 743008370688, 1792160394037,
]

CLAIMED_D_ADMISSIBLE: List[int] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 37, 38, 39, 41,
    43, 45, 47, 48, 50, 52, 54, 56, 57, 59, 61, 63, 64,
]

CLAIMED_S_SHA256 = "f5a7efd0f1b3df045f69bf9c1e772039ca632917505edd4f8c99a3aeed522439"
CLAIMED_D_SHA256 = "55e3549d8eee6218e6e5e24be4fe6e6338a44a0e09418eedd2f0b35e5838758c"

EXPECTED_D_MIN_B2_TO_B45: List[int] = [
    3, 6, 7, 10, 8, 9, 16, 27, 17, 18, 17, 18, 24, 23, 24, 30, 29,
    22, 23, 24, 28, 32, 33, 37, 41, 45, 49, 53, 57, 44, 42, 43, 62,
    42, 43, 44, 55, 56, 54, 55, 56, 67, 65, 56,
]


def canonical_terms_sha256(terms: List[int]) -> str:
    payload = json.dumps(terms, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def engine1_bigint_band_slice(max_d: int, base: int = 10) -> Tuple[List[int], List[int], Dict[int, List[int]]]:
    """Engine 1: Exact arbitrary-precision integer multiplication per base-b digit band."""
    s_terms: List[int] = []
    d_adm: List[int] = []
    exp_map: Dict[int, List[int]] = {}

    low = 1
    high = base
    for d in range(1, max_d + 1):
        if d == 1:
            s_terms.append(1)
            d_adm.append(1)
            exp_map[1] = [0]
        else:
            ks: List[int] = []
            val = 1
            k = 0
            while val < high:
                if val >= low:
                    s_terms.append(val)
                    ks.append(k)
                val *= d
                k += 1
            if ks:
                d_adm.append(d)
                exp_map[d] = ks
        low = high
        high *= base

    return sorted(set(s_terms)), d_adm, exp_map


def engine2_bruteforce_integer_scan(limit_n: int = 1_000_000) -> List[int]:
    """Engine 2: Direct integer scan n = 1..limit_n via repeated exact divmod without grouping by d."""
    hits: List[int] = []
    for n in range(1, limit_n + 1):
        d = len(str(n))
        if d == 1:
            if n == 1:
                hits.append(1)
            continue
        m = n
        while m > 1:
            q, r = divmod(m, d)
            if r != 0:
                break
            m = q
        if m == 1:
            hits.append(n)
    return hits


def engine3_certified_decimal_log_solver(max_d: int, base: int = 10) -> Tuple[List[int], int]:
    """
    Engine 3: Certified 80-digit Decimal logarithmic interval solver with exact BigInt
    verification whenever k * log_b(d) lies within 1e-35 of an integer boundary.
    """
    ctx = decimal.Context(prec=80, rounding=decimal.ROUND_HALF_EVEN)
    ln_b = ctx.ln(decimal.Decimal(base))
    guard = decimal.Decimal("1e-35")

    d_adm: List[int] = [1]
    exact_fallbacks = 0

    for d in range(2, max_d + 1):
        log_b_d = ctx.divide(ctx.ln(decimal.Decimal(d)), ln_b)
        q_low = ctx.divide(decimal.Decimal(d - 1), log_b_d)
        q_high = ctx.divide(decimal.Decimal(d), log_b_d)
        k_lo = max(0, int(q_low.to_integral_value(rounding=decimal.ROUND_FLOOR)) - 1)
        k_hi = int(q_high.to_integral_value(rounding=decimal.ROUND_CEILING)) + 1

        ok = False
        for k in range(k_lo, k_hi + 1):
            prod = ctx.multiply(decimal.Decimal(k), log_b_d)
            d_lo = prod - decimal.Decimal(d - 1)
            d_hi = decimal.Decimal(d) - prod
            if abs(d_lo) <= guard or abs(d_hi) <= guard:
                exact_fallbacks += 1
                val = pow(d, k)
                if (base ** (d - 1)) <= val < (base ** d):
                    ok = True
                    break
            elif d_lo > guard and d_hi > guard:
                ok = True
                break
        if ok:
            d_adm.append(d)

    return d_adm, exact_fallbacks


def engine4_binary_search_exponent(max_d: int, base: int = 10) -> List[int]:
    """Engine 4: Pure integer binary search on k in [0, d] testing base^(d-1) <= d^k < base^d."""
    d_adm: List[int] = [1]
    low_pow = base
    high_pow = base * base
    for d in range(2, max_d + 1):
        lo, hi = 0, max(d, 4)
        # Ensure d^hi >= low_pow for d < base
        while pow(d, hi) < low_pow:
            hi *= 2
        # Find smallest k with d^k >= low_pow
        while lo < hi:
            mid = (lo + hi) // 2
            if pow(d, mid) >= low_pow:
                hi = mid
            else:
                lo = mid + 1
        if pow(d, lo) < high_pow:
            d_adm.append(d)
        low_pow = high_pow
        high_pow *= base
    return d_adm


def compute_d_min_across_bases(max_b: int = 65) -> List[int]:
    """Smallest non-admissible digit count d_min(b) for base b = 2..max_b."""
    seq: List[int] = []
    for b in range(2, max_b + 1):
        d = 1
        while True:
            if d == 1:
                d += 1
                continue
            low = b ** (d - 1)
            high = low * b
            val = 1
            ok = False
            while val < high:
                if val >= low:
                    ok = True
                    break
                val *= d
            if not ok:
                seq.append(d)
                break
            d += 1
    return seq


class TestCarbonOeis20700CleanRoom(unittest.TestCase):
    def test_1_s_selfpow_18_terms_and_sha256(self) -> None:
        s_d13, _, _ = engine1_bigint_band_slice(13, 10)
        self.assertEqual(s_d13, CLAIMED_S_SELFPOW)
        self.assertEqual(canonical_terms_sha256(s_d13), CLAIMED_S_SHA256)

    def test_2_d_admissible_43_terms_and_sha256(self) -> None:
        _, d_64, _ = engine1_bigint_band_slice(64, 10)
        self.assertEqual(d_64, CLAIMED_D_ADMISSIBLE)
        self.assertEqual(canonical_terms_sha256(d_64), CLAIMED_D_SHA256)

    def test_3_bruteforce_1m_agreement(self) -> None:
        bf = engine2_bruteforce_integer_scan(1_000_000)
        self.assertEqual(bf, CLAIMED_S_SELFPOW[:11])

    def test_4_four_engines_exact_cross_validation(self) -> None:
        _, d_e1, exp_map = engine1_bigint_band_slice(600, 10)
        d_e3, _ = engine3_certified_decimal_log_solver(600, 10)
        d_e4 = engine4_binary_search_exponent(600, 10)
        self.assertEqual(d_e1, d_e3)
        self.assertEqual(d_e1, d_e4)
        # Uniqueness theorem for all d >= 6
        for d, ks in exp_map.items():
            if d >= 6:
                self.assertEqual(len(ks), 1)

    def test_5_pow10_a014950_and_37_divergence_witness(self) -> None:
        d_10k, _ = engine3_certified_decimal_log_solver(10_000, 10)
        d_set = set(d_10k)
        self.assertIn(10, d_set)
        self.assertNotIn(100, d_set)
        self.assertIn(1000, d_set)
        self.assertNotIn(10000, d_set)
        # Exact divergence witness a(27) = 37 (splitting D_admissible from A122937, A032966, A204315)
        self.assertEqual(CLAIMED_D_ADMISSIBLE[26], 37)
        self.assertEqual(len(str(37 ** 23)), 37)

    def test_6_base_b_euler_phase_transitions(self) -> None:
        d_min = compute_d_min_across_bases(60)
        self.assertEqual(d_min[:44], EXPECTED_D_MIN_B2_TO_B45)
        # Universal Euler bounds: d_min(2) == 3; for b >= 3, d_min(b) >= b + 2; for b >= 8, d_min(b) >= b + 3;
        # for b >= 22, d_min(b) >= b + 4; sharp equality at b=6 (8), b=7 (9), b=19..21 (22..24), b=54..56 (58..60).
        for idx, val in enumerate(d_min):
            b = idx + 2
            if b >= 3:
                self.assertGreaterEqual(val, b + 2)
            if b >= 8:
                self.assertGreaterEqual(val, b + 3)
            if b >= 22:
                self.assertGreaterEqual(val, b + 4)


def run_summary() -> Dict[str, object]:
    t0 = time.perf_counter()
    s_d30, _, _ = engine1_bigint_band_slice(30, 10)
    s_d100, _, _ = engine1_bigint_band_slice(100, 10)
    d_50k, fallbacks = engine3_certified_decimal_log_solver(50_000, 10)
    d_min_65 = compute_d_min_across_bases(65)
    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "s_selfpow_18_sha256": canonical_terms_sha256(CLAIMED_S_SELFPOW),
        "s_selfpow_d14_to_d30": s_d30[18:],
        "s_selfpow_d100_count": len(s_d100),
        "d_admissible_43_sha256": canonical_terms_sha256(CLAIMED_D_ADMISSIBLE),
        "d_admissible_50k_count": len(d_50k),
        "decimal_exact_fallbacks_50k": fallbacks,
        "d_min_b2_to_b65": d_min_65,
    }


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestCarbonOeis20700CleanRoom)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        sys.exit(1)
    print(json.dumps(run_summary(), indent=2))
