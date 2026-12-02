#!/usr/bin/env python3
"""Unit tests for Danzer 9-gon cyclic modality, convexity, C3 symmetry, and plateau-safe sign changes."""

import unittest
from fractions import Fraction

from tools.erdos97_danzer_bimodal_valley_check import (
    CCW,
    DANZER,
    analyze_cyclic_modality,
    count_sign_changes_plateau_safe,
    dist_sq,
    verify_c3_rotational_symmetry,
    verify_strict_convexity_ccw,
    verify_three_equidistant_shells,
)


class TestErdos97DanzerBimodalValleyCheck(unittest.TestCase):
    def test_c3_rotational_symmetry(self):
        res = verify_c3_rotational_symmetry()
        self.assertTrue(res["all_orbits_c3_invariant"])
        self.assertEqual(res["orbits"], {"A": True, "B": True, "C": True})

    def test_strict_convexity_ccw(self):
        res = verify_strict_convexity_ccw()
        self.assertTrue(res["all_strict_convex_ccw"])
        self.assertEqual(len(res["triples"]), 9)
        for t in res["triples"]:
            self.assertTrue(t["positive"], msg=f"Non-convex turn at {t}")

    def test_three_equidistant_shells_all_vertices(self):
        res = verify_three_equidistant_shells()
        self.assertTrue(res["all_have_3_equidistant"])
        for u in ("A1", "A2", "A3"):
            self.assertIn("12", res["vertices"][u]["shells_of_3"])
        for u in ("B1", "B2", "B3"):
            self.assertIn("259428/10927", res["vertices"][u]["shells_of_3"])
        for u in ("C1", "C2", "C3"):
            self.assertIn("379164/18529", res["vertices"][u]["shells_of_3"])

    def test_orbit_modality_and_plateau_safe_sign_changes(self):
        mod = analyze_cyclic_modality()
        for u in ("A1", "A2", "A3", "C1", "C2", "C3"):
            self.assertTrue(mod[u]["is_unimodal"])
            self.assertEqual(mod[u]["sign_changes"], 1)
            self.assertFalse(mod[u]["interior_valley_at_k5"])
        for u in ("B1", "B2", "B3"):
            self.assertFalse(mod[u]["is_unimodal"])
            # True bimodal profile (+1 -> 0 -> -1 -> +1 -> -1) has 3 nonzero sign changes
            self.assertEqual(mod[u]["sign_changes"], 3)
            # Original adjacent-diff formula missed the +1 -> 0 -> -1 transition and returned 2
            self.assertEqual(mod[u]["raw_adjacent_sign_changes"], 2)
            self.assertTrue(mod[u]["interior_valley_at_k5"])
            self.assertEqual(mod[u]["k4_d2"], "259428/10927")
            self.assertEqual(mod[u]["k5_d2"], "236196/10927")
            self.assertEqual(mod[u]["k6_d2"], "259428/10927")

    def test_plateau_blind_regression_counterexample(self):
        # Sequence with flat plateaus at every extremum: naive adjacent diffs give 0 sign changes
        seq = [1, 2, 2, 1, 1, 2, 2, 1]
        diffs = [1 if seq[k + 1] > seq[k] else (-1 if seq[k + 1] < seq[k] else 0) for k in range(len(seq) - 1)]
        naive = sum(1 for k in range(len(diffs) - 1) if diffs[k] * diffs[k + 1] < 0)
        self.assertEqual(naive, 0)
        self.assertEqual(count_sign_changes_plateau_safe(seq), 3)

    def test_exact_scaled_integer_parity_with_lean(self):
        scale = 10927 * 18529
        d_b1_c2 = dist_sq(DANZER["B1"], DANZER["C2"]) * (scale ** 2)
        d_b1_a3 = dist_sq(DANZER["B1"], DANZER["A3"]) * (scale ** 2)
        d_b1_b3 = dist_sq(DANZER["B1"], DANZER["B3"]) * (scale ** 2)
        self.assertEqual(d_b1_c2, Fraction(259428 * 10927 * (18529 ** 2), 1))
        self.assertEqual(d_b1_b3, d_b1_c2)
        self.assertLess(d_b1_a3, d_b1_c2)


if __name__ == "__main__":
    unittest.main()
