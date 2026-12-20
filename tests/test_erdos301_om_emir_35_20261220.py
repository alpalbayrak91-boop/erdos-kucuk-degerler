#!/usr/bin/env python3
"""Unit tests for Erdos Problem 301 OM-EMIR-35 mathematical audit and exact certificates.

Python -O safe, zero ASCII-36 characters.
"""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT.parent) not in sys.path:
    sys.path.insert(0, str(ROOT.parent))

import erdos_301_om_emir_35_audit_20261220 as m


class TestErdos301OmEmir35(unittest.TestCase):
    def test_01_target35_small_parameters_and_witness16(self) -> None:
        ok, viol = m.verify_unit_fraction_free_exact(m.TARGET35_WITNESS_16)
        self.assertTrue(ok, f"Unexpected violation: {viol}")
        self.assertEqual(len(m.TARGET35_WITNESS_16), 13)
        ok_bad1, viol_bad1 = m.verify_unit_fraction_free_exact([1, 2, 3, 4, 5, 6])
        self.assertFalse(ok_bad1)
        self.assertEqual(viol_bad1, [1, 2, 3, 6])
        ok_bad2, viol_bad2 = m.verify_unit_fraction_free_exact([2, 3, 4, 5, 6])
        self.assertFalse(ok_bad2)
        self.assertEqual(viol_bad2, [2, 3, 6])

    def test_02_dual_engine_forbidden_hypergraph_and_oeis_candidates(self) -> None:
        _, min35, eq_lcm35, min_lcm35 = m.enumerate_forbidden_engine_lcm(35)
        eq_frac18, min_frac18 = m.enumerate_forbidden_engine_fraction(18)
        self.assertEqual(eq_lcm35[:18], eq_frac18)
        self.assertEqual(min_lcm35[:18], min_frac18)
        self.assertEqual(min_lcm35[:16], m.TARGET35_MIN_FORB_1_16)
        self.assertEqual(min_lcm35, m.EXPECTED_MIN_FORB_1_35)
        self.assertEqual(eq_lcm35, m.EXPECTED_UNIQ_EQ_1_35)
        self.assertEqual([min_lcm35[i - 1] for i in (6, 12, 15, 18, 20, 24, 28, 30, 35)],
                         [1, 3, 6, 10, 15, 21, 42, 58, 98])
        self.assertEqual(len(min35), 98)

    def test_03_exact_f_1_to_35_matches_oeis_a390394(self) -> None:
        _, min35, _, _ = m.enumerate_forbidden_engine_lcm(35)
        f35, wits35 = m.solve_exact_f_via_hitting_set(35, min35)
        self.assertEqual(f35[:16], m.TARGET35_F_1_16)
        self.assertEqual(f35, m.OEIS_A390394_1_35)
        for n in range(1, 36):
            ok, viol = m.verify_unit_fraction_free_exact(wits35[n])
            self.assertTrue(ok, f"Invalid witness at N={n}: {viol}")
            self.assertEqual(len(wits35[n]), f35[n - 1])

    def test_04_divisor_block_bounds_surpass_wang_667_806(self) -> None:
        _, _, d12, w12, c12 = m.compute_divisor_block_exact(12, include_one=True)
        _, a720, d720, w720, c720 = m.compute_divisor_block_exact(720, include_one=False)
        _, a1680, d1680, w1680, c1680 = m.compute_divisor_block_exact(1680, include_one=True)
        d5040, w5040, c5040 = m.divisor_block_density_and_bound_from_alphas(5040, m.ALPHAS_M5040, include_one=True)
        self.assertEqual((d12, w12, c12), (Fraction(3, 7), Fraction(1, 4), Fraction(25, 28)))
        self.assertEqual((d720, w720, c720, a720[-1]), (Fraction(120, 403), Fraction(139, 240), Fraction(667, 806), 11))
        self.assertEqual((d1680, w1680, c1680, a1680[-1]), (Fraction(35, 124), Fraction(1087, 1680), Fraction(4865, 5952), 14))
        self.assertEqual((d5040, w5040, c5040), (Fraction(105, 403), Fraction(3907, 5040), Fraction(15437, 19344)))
        chain = [
            Fraction(5179831, 6604416),
            Fraction(192041, 244608),
            Fraction(743221, 943488),
            Fraction(61487, 77376),
            Fraction(2233, 2808),
            c5040,
            Fraction(839, 1040),
            c1680,
            c720,
            Fraction(145, 168),
            c12,
        ]
        for lo, hi in zip(chain, chain[1:]):
            self.assertLess(lo, hi)

    def test_05_strengthened_one_union_top_half_lower_bound(self) -> None:
        for n in range(2, 120):
            h_sum = m.top_half_harmonic_sum(n)
            self.assertLessEqual(h_sum, Fraction(5, 6))
            self.assertLess(h_sum, Fraction(1, 1))
        for n in range(2, 40):
            cand = [1] + list(range(n // 2 + 1, n + 1))
            ok, viol = m.verify_unit_fraction_free_exact(cand)
            self.assertTrue(ok, f"Violation in {{1}} union (N/2, N] at N={n}: {viol}")
            self.assertEqual(len(cand), (n + 1) // 2 + 1)


if __name__ == "__main__":
    unittest.main()
