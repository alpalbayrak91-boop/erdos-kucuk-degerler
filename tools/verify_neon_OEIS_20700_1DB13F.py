#!/usr/bin/env python3
"""
COI=0 Clean-Room NEON Blind Referee Verifier
Package: FLEX-202612112201-5E7D96 | Account: veira8897@gmail.com
Candidates:
  - OEIS-20700-1DB13F-1 (S_selfpow)
  - OEIS-20700-1DB13F-2 (D_admissible)

Three independent offline exact mathematical engines:
  Engine A: Pure-integer binary search for 10^(d-1) <= d^k < 10^d (zero float)
  Engine B: Direct brute-force integer scan n = 1..1,000,000 (d <= 6 completeness)
  Engine C: 100-digit Decimal log10 interval + exact integer boundary guard (d <= 500)
"""

import decimal
import hashlib
import json
import sys
import unittest

EXPECTED_S_SELFPOW = [
    1, 16, 32, 64, 243, 729, 1024, 4096, 15625, 78125, 279936,
    5764801, 16777216, 387420489, 1000000000, 25937424601,
    743008370688, 1792160394037,
]
EXPECTED_S_SELFPOW_SHA256 = "f5a7efd0f1b3df045f69bf9c1e772039ca632917505edd4f8c99a3aeed522439"

EXPECTED_D_ADMISSIBLE = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24,
    26, 28, 30, 32, 34, 36, 37, 38, 39, 41, 43, 45, 47, 48, 50, 52, 54, 56,
    57, 59, 61, 63, 64,
]
EXPECTED_D_ADMISSIBLE_SHA256 = "55e3549d8eee6218e6e5e24be4fe6e6338a44a0e09418eedd2f0b35e5838758c"


def compact_sha256(terms):
    return hashlib.sha256(json.dumps(terms, separators=(",", ":")).encode()).hexdigest()


def engine_a_exact_int(max_d):
    s_terms = []
    d_terms = []
    witnesses = {}
    for d in range(1, max_d + 1):
        if d == 1:
            s_terms.append(1)
            d_terms.append(1)
            witnesses[1] = [(0, 1)]
            continue
        low_bound = 10 ** (d - 1)
        high_bound = 10 ** d
        lo, hi = 1, 1
        while pow(d, hi) < low_bound:
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if pow(d, mid) >= low_bound:
                hi = mid
            else:
                lo = mid + 1
        k = lo
        found = []
        while True:
            val = pow(d, k)
            if val >= high_bound:
                break
            if val >= low_bound:
                found.append((k, val))
                s_terms.append(val)
            k += 1
        if found:
            d_terms.append(d)
            witnesses[d] = found
    return s_terms, d_terms, witnesses


def engine_b_bruteforce(limit_n=1000000):
    found = []
    for n in range(1, limit_n):
        d = len(str(n))
        if d == 1:
            if n == 1:
                found.append(n)
            continue
        x = n
        while x % d == 0:
            x //= d
        if x == 1:
            found.append(n)
    return found


def engine_c_decimal_log10(max_d):
    ctx = decimal.Context(prec=100)
    d_terms = [1]
    for d in range(2, max_d + 1):
        ld = ctx.log10(decimal.Decimal(d))
        lo_r = decimal.Decimal(d - 1) / ld
        k_cand = int(lo_r.to_integral_value(rounding=decimal.ROUND_CEILING))
        ok = False
        for kc in (max(0, k_cand - 1), k_cand, k_cand + 1):
            if 10 ** (d - 1) <= pow(d, kc) < 10 ** d:
                ok = True
                break
        if ok:
            d_terms.append(d)
    return d_terms


class TestOeis20700NeonReferee(unittest.TestCase):
    def test_s_selfpow_exact_and_sha256(self):
        s_terms, _, _ = engine_a_exact_int(13)
        self.assertEqual(s_terms, EXPECTED_S_SELFPOW)
        self.assertEqual(compact_sha256(s_terms), EXPECTED_S_SELFPOW_SHA256)

    def test_d_admissible_exact_and_sha256(self):
        _, d_terms, _ = engine_a_exact_int(64)
        self.assertEqual(d_terms, EXPECTED_D_ADMISSIBLE)
        self.assertEqual(compact_sha256(d_terms), EXPECTED_D_ADMISSIBLE_SHA256)

    def test_bruteforce_d6(self):
        bf = engine_b_bruteforce(1000000)
        self.assertEqual(bf, EXPECTED_S_SELFPOW[:11])

    def test_decimal_log10_matches_d500(self):
        _, d_a, _ = engine_a_exact_int(500)
        d_c = engine_c_decimal_log10(500)
        self.assertEqual(d_a, d_c)
        self.assertEqual(len(d_a), 230)

    def test_ten_power_divisibility_law(self):
        for m in range(1, 5):
            d = 10 ** m
            expected = ((10 ** m - 1) % m == 0)
            if expected:
                k = (10 ** m - 1) // m
                self.assertTrue(10 ** (d - 1) <= pow(d, k) < 10 ** d)
            else:
                k_lo = (10 ** m - 1) // m
                self.assertTrue(pow(d, k_lo) < 10 ** (d - 1))
                self.assertTrue(pow(d, k_lo + 1) >= 10 ** d)


if __name__ == "__main__":
    s13, _, _ = engine_a_exact_int(13)
    _, d64, w64 = engine_a_exact_int(64)
    print(f"S_selfpow_18_OK={s13 == EXPECTED_S_SELFPOW} sha256={compact_sha256(s13)}")
    print(f"D_admissible_43_OK={d64 == EXPECTED_D_ADMISSIBLE} sha256={compact_sha256(d64)}")
    print(f"Divergence_witness_d37: 37^{w64[37][0][0]} = {w64[37][0][1]} (digits={len(str(w64[37][0][1]))})")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOeis20700NeonReferee)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    sys.exit(0 if res.wasSuccessful() else 1)
