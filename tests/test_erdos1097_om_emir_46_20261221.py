#!/usr/bin/env python3
"""Unit tests for OM-EMIR-46 mathematical audit (Target 46 RET) and Real Erdos #1097
exact small-parameter certificates (n <= 10 exact, n = 11..12 constructive lower bounds).

Python -O safe, zero ASCII-36 characters.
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

import erdos_1097_om_emir_46_audit_20261221 as m


class TestErdos1097OmEmir46(unittest.TestCase):
    def test_01_refute_target46_k2_and_6_3_claims_dual_engine(self) -> None:
        for n, claimed in m.TARGET46_CLAIMED_K2.items():
            val_a, wit_a = m.exact_1avoiding_engine_coloring_bnb(n, 2, use_sn_symmetry=False)
            val_b = m.exact_1avoiding_engine_conflict_mis(n, 2)
            self.assertEqual(val_a, val_b)
            self.assertEqual(val_a, n // 2)
            self.assertNotEqual(val_a, claimed)
            ok, msg = m.verify_1avoiding_family(n, 2, wit_a)
            self.assertTrue(ok, msg)

        val63_a, wit63_a = m.exact_1avoiding_engine_coloring_bnb(6, 3, use_sn_symmetry=False)
        val63_b = m.exact_1avoiding_engine_conflict_mis(6, 3)
        self.assertEqual(val63_a, 4)
        self.assertEqual(val63_b, 4)
        self.assertGreater(val63_a, m.TARGET46_CLAIMED_6_3)
        ok63, msg63 = m.verify_1avoiding_family(6, 3, wit63_a)
        self.assertTrue(ok63, msg63)

    def test_02_refute_target46_general_upper_bound_and_frankl_furedi(self) -> None:
        violating_pairs = [(4, 3), (5, 4), (6, 4), (8, 5)]
        for n, k in violating_pairs:
            val, wit = m.exact_1avoiding_engine_coloring_bnb(n, k, use_sn_symmetry=True)
            u_claim = m.target46_claimed_upper_bound(n, k)
            self.assertGreater(val, u_claim, f"Expected violation at ({n},{k})")
            ok, msg = m.verify_1avoiding_family(n, k, wit)
            self.assertTrue(ok, msg)

        for n in range(7, 14):
            val, wit = m.exact_1avoiding_engine_coloring_bnb(n, 3, use_sn_symmetry=True)
            self.assertEqual(val, m.frankl_furedi_k3_formula(n))
            ok, msg = m.verify_1avoiding_family(n, 3, wit)
            self.assertTrue(ok, msg)

        for n, expected in m.EXACT_1AVOIDING_K4_8_12.items():
            val, wit = m.exact_1avoiding_engine_coloring_bnb(n, 4, use_sn_symmetry=True)
            self.assertEqual(val, expected)
            ok, msg = m.verify_1avoiding_family(n, 4, wit)
            self.assertTrue(ok, msg)

    def test_03_real_erdos1097_witnesses_n1_to_12_and_midpoint_cap(self) -> None:
        for n in range(1, 11):
            wit = m.ERDOS1097_WITNESSES[n]
            self.assertEqual(len(wit), n)
            diffs = m.distinct_positive_3ap_differences(wit)
            self.assertEqual(len(diffs), m.ERDOS1097_EXACT_G_POS_1_10[n - 1])
            self.assertEqual(2 * len(diffs), m.ERDOS1097_EXACT_G_LEAN_1_10[n - 1])
            self.assertLessEqual(len(diffs), m.midpoint_reflection_upper_bound(n))
            self.assertEqual(m.midpoint_reflection_upper_bound(n), ((n - 1) * (n - 1)) // 4)

        self.assertEqual(
            m.distinct_positive_3ap_differences(m.ERDOS1097_WITNESSES[10]),
            [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 16, 17, 22],
        )
        self.assertEqual(len(m.distinct_positive_3ap_differences(m.ERDOS1097_WITNESSES[11])), 15)
        self.assertEqual(len(m.distinct_positive_3ap_differences(m.ERDOS1097_WITNESSES[12])), 18)

    def test_04_real_erdos1097_dual_symmetry_exact_n1_to_8_and_n9(self) -> None:
        for n in range(1, 9):
            lb_sym, ub_sym, _, _ = m.exact_erdos1097_rational_max_diffs(n, use_reflection_symmetry=True)
            lb_nosym, ub_nosym, _, _ = m.exact_erdos1097_rational_max_diffs(n, use_reflection_symmetry=False)
            expected = m.ERDOS1097_EXACT_G_POS_1_10[n - 1]
            self.assertEqual((lb_sym, ub_sym, lb_nosym, ub_nosym), (expected, expected, expected, expected))

        lb9, ub9, _, nodes9 = m.exact_erdos1097_rational_max_diffs(
            9, use_reflection_symmetry=True, init_lb=10
        )
        self.assertEqual(lb9, 10)
        self.assertEqual(ub9, 10)
        self.assertGreater(nodes9, 1000)


if __name__ == "__main__":
    unittest.main()
