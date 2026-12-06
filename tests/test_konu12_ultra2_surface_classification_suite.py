#!/usr/bin/env python3
"""Strict -O -W error unit test suite for KONU-12 Dalga-6."""

import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))
import konu12_ultra2_surface_classification_suite as s  # noqa: E402


class TestKonu12Dalga6Suite(unittest.TestCase):
    def test_01_odd_prism3_closed_form_and_ogf(self) -> None:
        expected = [14, 89, 450, 1975, 7996, 30725, 113786, 409839, 1444112]
        self.assertEqual([s.q_odd_prism3_closed_form(m) for m in range(1, 10)], expected)
        self.assertEqual(19 * s.q_odd_prism3_closed_form(9), 27438128)
        ogf = s.expand_rational_ogf(
            [0, 14, -135, 552, -1264, 1836, -1804, 1120, -336],
            [1, -16, 109, -410, 920, -1232, 912, -288],
            20,
        )
        for m in range(1, 20):
            self.assertEqual(ogf[m], s.q_odd_prism3_closed_form(m))

    def test_02_torus_klein_orientability_invariance(self) -> None:
        expected_tk = [18, 132, 90, 810, 378, 4104, 1458, 18630, 5346, 78732]
        self.assertEqual([s.c2_torus_klein_closed_form(n) for n in range(3, 13)], expected_tk)
        for n in range(3, 8):
            b2 = n // 2 + 1
            self.assertEqual(s.brute_surface_census(n, True, False, b2 - 1), 0)
            self.assertEqual(s.brute_surface_census(n, True, True, b2 - 1), 0)
            t_c2 = s.brute_surface_census(n, True, False, b2)
            k_c2 = s.brute_surface_census(n, True, True, b2)
            self.assertEqual(t_c2, k_c2)
            self.assertEqual(t_c2, s.c2_torus_klein_closed_form(n))

    def test_03_four_surface_strict_hierarchy(self) -> None:
        for n in (3, 5, 7):
            m = (n - 1) // 2
            mob_c2 = s.brute_surface_census(n, False, True, m + 1)
            tor_c2 = s.c2_torus_klein_closed_form(n)
            self.assertEqual(s.brute_surface_census(n, False, False, m + 1), 0)
            self.assertLess(mob_c2, tor_c2)
        for n in (4, 6):
            k = n // 2
            cyl_c2 = s.brute_surface_census(n, False, False, k + 1)
            mob_c2 = s.brute_surface_census(n, False, True, k + 1)
            tor_c2 = s.c2_torus_klein_closed_form(n)
            self.assertLess(cyl_c2, mob_c2)
            self.assertLess(mob_c2, tor_c2)

    def test_04_pro11_museum_coi0_audit(self) -> None:
        res = s.audit_pro11_museum()
        self.assertEqual(res["zero_abandon_best_N4"], "1001")
        self.assertGreater(res["j_1001"], res["j_1011"])
        self.assertEqual(res["precheck_060_020_075_1001"], 1.0)
        self.assertGreater(res["artonly_060_020_075_10001"], 1.75)

    def test_05_keremp309_ag3_bn_coi0_audit(self) -> None:
        res = s.audit_keremp309_bn_shadow()
        self.assertEqual(res["subquantum_9999_after_500_steps"], 9999)
        self.assertGreaterEqual(res["quantum_10000_after_50_steps"], 10050)

    def test_06_zero_ascii36_hygiene(self) -> None:
        root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
        for rel in (
            "formal/Konu12SurfaceClassificationOddPrismAndAudits.lean",
            "tools/konu12_ultra2_surface_classification_suite.py",
            "tests/test_konu12_ultra2_surface_classification_suite.py",
            "konu12/konu12_ultra2_dalga6_topolojik_perkolasyon_rapor.md",
        ):
            with open(os.path.join(root, rel), "rb") as fh:
                raw = fh.read()
            self.assertNotIn(36, raw)


if __name__ == "__main__":
    unittest.main()
