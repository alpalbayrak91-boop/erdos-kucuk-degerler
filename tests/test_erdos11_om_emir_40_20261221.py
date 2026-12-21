#!/usr/bin/env python3
"""Unit tests for Erdos Problem 11 OM-EMIR-40 mathematical audit and exact certificates.

Python -O safe, zero bare asserts, zero ASCII-36 characters.
"""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT.parent) not in sys.path:
    sys.path.insert(0, str(ROOT.parent))

import erdos_11_om_emir_40_audit_20261221 as m


class TestErdos11OmEmir40(unittest.TestCase):
    def test_01_target40_200k_baseline_and_unnormalized_collapse(self) -> None:
        res = m.analyze_sieve_interval(200000)
        self.assertEqual(res["odd_cnt"], 99999)
        self.assertEqual(res["exc_0"], [])
        self.assertEqual(res["exc_1"], [])
        self.assertEqual(res["sum_r0"], 1312217)
        self.assertEqual(res["sum_r1"], 1271690)
        self.assertEqual((res["r0_le5_cnt"], res["r0_le5_max_n"]), (88, 1933))
        self.assertEqual((res["r1_le5_cnt"], res["r1_le5_max_n"]), (117, 2543))
        self.assertLess(int(res["r1_le5_max_n"]), 1093 * 1093)
        min_r0 = res["min_n_r0"]
        self.assertIsInstance(min_r0, dict)
        self.assertNotIn(1, min_r0)

    def test_02_dual_engine_exact_m1_and_c1_sequences(self) -> None:
        m1_35, c1_35 = m.compute_exact_m1_and_c1(35)
        self.assertEqual(m1_35, m.EXPECTED_M1_1_35)
        self.assertEqual(c1_35, m.EXPECTED_C1_1_35)
        res200k = m.analyze_sieve_interval(200000)
        min_r1 = res200k["min_n_r1"]
        for k in range(1, 18):
            self.assertEqual(min_r1[k], m1_35[k - 1])
            self.assertEqual(m1_35[k - 1] - (1 << k), c1_35[k - 1])

    def test_03_dual_engine_exact_m0_and_c0_sequences(self) -> None:
        m0_35, c0_35 = m.compute_exact_m0_and_c0(35)
        self.assertEqual(m0_35, m.EXPECTED_M0_2_35)
        self.assertEqual(c0_35, m.EXPECTED_C0_2_35)
        res200k = m.analyze_sieve_interval(200000)
        min_r0 = res200k["min_n_r0"]
        for k in range(2, 19):
            self.assertEqual(min_r0[k], m0_35[k - 2])
            self.assertEqual(m0_35[k - 2] - (1 << (k - 1)), c0_35[k - 2])

    def test_04_mod_9_mod_30_mod_60_obstruction_laws(self) -> None:
        m1_35, _ = m.compute_exact_m1_and_c1(35)
        m0_35, _ = m.compute_exact_m0_and_c0(35)
        for k in range(6, 36):
            self.assertEqual(m1_35[k - 1] % 3, 0, f"Expected 3 | M_1({k})")
        for k in range(20, 36):
            self.assertEqual(m1_35[k - 1] % 30, 15, f"Expected M_1({k}) == 15 mod 30")
        for k in range(3, 36):
            self.assertEqual(m0_35[k - 2] % 4, 3, f"Expected M_0({k}) == 3 mod 4")
        for k in range(7, 36):
            self.assertEqual(m0_35[k - 2] % 12, 3, f"Expected M_0({k}) == 3 mod 12")
        for k in range(21, 36):
            self.assertEqual(m0_35[k - 2] % 60, 15, f"Expected M_0({k}) == 15 mod 60")

    def test_05_wieferich_single_period_separation_and_a377587_witnesses(self) -> None:
        wief = m.analyze_wieferich_and_crt(4000)
        self.assertEqual(wief["odd_primes_le_1000"], 167)
        self.assertEqual(wief["wieferich_le_limit"], [(1093, 364, 364), (3511, 1755, 1755)])
        for idx_m, term in enumerate(m.OEIS_A377587_1_12, start=1):
            ok_w, cert = m.verify_a377587_witness(term, idx_m)
            self.assertTrue(ok_w, f"A377587({idx_m}) failed")
            self.assertEqual(len(cert), idx_m)
        ok_13, cert_13 = m.verify_a377587_witness(m.KERR_A377587_13_UPPER_WITNESS, 13)
        self.assertTrue(ok_13)
        self.assertEqual(len(cert_13), 13)

    def test_06_rakhmanov_k25_crt_moment_breakthrough_verification(self) -> None:
        diffs27 = m.local_crt_moment_differences_k25(list(range(1, 25)) + [27])
        self.assertEqual(diffs27, [0, 0, 0, 40, 182, 310, 250, 95, 13, 0])
        self.assertTrue(all(d >= 0 for d in diffs27))
        self.assertTrue(any(d > 0 for d in diffs27))


if __name__ == "__main__":
    unittest.main()
