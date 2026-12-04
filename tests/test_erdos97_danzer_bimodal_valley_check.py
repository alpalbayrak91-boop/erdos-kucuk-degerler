#!/usr/bin/env python3
"""Unit tests for Danzer 9-gon SG-1/SG-2 fixes, LMFDB 219.b2 moduli, Universal Valley, and Rotating Calipers."""

from fractions import Fraction
import math
import unittest

from tools.erdos97_danzer_bimodal_valley_check import (
    CCW,
    DANZER,
    LMFDB_219B2_P_INF,
    LMFDB_219B2_P_TOR,
    analyze_cyclic_modality,
    construct_danzer_from_lmfdb_219b2,
    count_anchored_cyclic_sign_changes,
    count_sign_changes_plateau_safe,
    cross_div_sqrt3,
    dist_sq,
    is_cyclically_unimodal,
    lmfdb_219b2_eds_sqrt_denominators,
    mul_lmfdb_219b2,
    on_lmfdb_219b2,
    rotating_calipers_antipodal_farthest_step,
    unimodal_bsearch_farthest_step,
    verify_c3_rotational_symmetry,
    verify_strict_convexity_ccw,
    verify_three_equidistant_shells,
    verify_universal_danzer_valley_identity,
)


class TestErdos97DanzerBimodalValleyCheck(unittest.TestCase):
    def test_c3_rotational_symmetry(self):
        res = verify_c3_rotational_symmetry()
        self.assertTrue(res["all_orbits_c3_invariant"])
        self.assertEqual(res["orbits"], {"A": True, "B": True, "C": True})

    def test_strict_convexity_ccw_84_and_fan(self):
        res = verify_strict_convexity_ccw()
        self.assertTrue(res["all_strict_convex_ccw"])
        self.assertTrue(res["all_local_consecutive_ccw"])
        self.assertTrue(res["all_fan_winding1_ccw"])
        self.assertTrue(res["all_ordered_triples_ccw"])
        self.assertEqual(res["ordered_triples_checked"], 84)
        self.assertEqual(res["min_ordered_det_div_sqrt3"], "9211488/28923769")

    def test_sg1_star_nonagram_rejected_by_fan_and_84_triples(self):
        star2_order = [CCW[(2 * i) % 9] for i in range(9)]
        res = verify_strict_convexity_ccw(DANZER, star2_order)
        # Local 9 consecutive turns are ALL positive on a {9/2} star polygon:
        self.assertTrue(res["all_local_consecutive_ccw"])
        # Hardened fan-winding-1 and 84-triple guards reject it:
        self.assertFalse(res["all_fan_winding1_ccw"])
        self.assertFalse(res["all_ordered_triples_ccw"])
        self.assertFalse(res["all_strict_convex_ccw"])

    def test_three_equidistant_shells_and_no_four_equidistant(self):
        res = verify_three_equidistant_shells()
        self.assertTrue(res["all_have_3_equidistant"])
        self.assertTrue(res["no_4_equidistant"])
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
            self.assertEqual(mod[u]["anchored_sign_changes"], 1)
            self.assertFalse(mod[u]["interior_valley_at_k5"])
        for u in ("B1", "B2", "B3"):
            self.assertFalse(mod[u]["is_unimodal"])
            self.assertEqual(mod[u]["sign_changes"], 3)
            self.assertEqual(mod[u]["anchored_sign_changes"], 3)
            self.assertEqual(mod[u]["raw_adjacent_sign_changes"], 2)
            self.assertTrue(mod[u]["interior_valley_at_k5"])
            self.assertEqual(mod[u]["k4_d2"], "259428/10927")
            self.assertEqual(mod[u]["k5_d2"], "236196/10927")
            self.assertEqual(mod[u]["k6_d2"], "259428/10927")

    def test_plateau_blind_regression_counterexample(self):
        seq = [Fraction(x, 1) for x in (1, 2, 2, 1, 1, 2, 2, 1)]
        diffs = [1 if seq[k + 1] > seq[k] else (-1 if seq[k + 1] < seq[k] else 0) for k in range(len(seq) - 1)]
        naive = sum(1 for k in range(len(diffs) - 1) if diffs[k] * diffs[k + 1] < 0)
        self.assertEqual(naive, 0)
        self.assertEqual(count_sign_changes_plateau_safe(seq), 3)

    def test_sg2_u_valley_anchored_vs_open_counterexample(self):
        u_valley = [Fraction(x, 1) for x in (5, 4, 3, 2, 3, 4, 5, 6)]
        # Open sequence has only 1 sign flip (-1 -> +1), fooling unanchored sign_changes <= 1:
        self.assertEqual(count_sign_changes_plateau_safe(u_valley), 1)
        # Anchored [0] + seq + [0] detects 3 sign flips (+1 -> -1 -> +1 -> -1):
        self.assertEqual(count_anchored_cyclic_sign_changes(u_valley), 3)
        self.assertFalse(is_cyclically_unimodal(u_valley))

    def test_exact_scaled_integer_parity_with_lean(self):
        scale = 10927 * 18529
        d_b1_c2 = dist_sq(DANZER["B1"], DANZER["C2"]) * (scale ** 2)
        d_b1_a3 = dist_sq(DANZER["B1"], DANZER["A3"]) * (scale ** 2)
        d_b1_b3 = dist_sq(DANZER["B1"], DANZER["B3"]) * (scale ** 2)
        self.assertEqual(d_b1_c2, Fraction(259428 * 10927 * (18529 ** 2), 1))
        self.assertEqual(d_b1_b3, d_b1_c2)
        self.assertLess(d_b1_a3, d_b1_c2)

    def test_universal_danzer_valley_identity_on_and_off_circle(self):
        # On circle (Danzer B2):
        on_res = verify_universal_danzer_valley_identity(DANZER["B2"])
        self.assertTrue(on_res["identity_holds"])
        self.assertTrue(on_res["on_a3_circle"])
        self.assertEqual(on_res["lhs"], "-23232/10927")
        # Off circle (arbitrary rational point):
        off_res = verify_universal_danzer_valley_identity((Fraction(7, 5), Fraction(-3, 11)))
        self.assertTrue(off_res["identity_holds"])
        self.assertFalse(off_res["on_a3_circle"])

    def test_lmfdb_219b2_parametrization_and_second_convex_witness_3g(self):
        self.assertTrue(on_lmfdb_219b2(LMFDB_219B2_P_INF))
        self.assertTrue(on_lmfdb_219b2(LMFDB_219B2_P_TOR))
        self.assertIsNone(mul_lmfdb_219b2(3, LMFDB_219B2_P_TOR))
        self.assertEqual(lmfdb_219b2_eds_sqrt_denominators(6), [1, 9, 206, 11403, 429029, 3771625572])

        w2 = construct_danzer_from_lmfdb_219b2(2, 0, 1)
        self.assertEqual(w2["m"], Fraction(243, 155))
        self.assertEqual(w2["k"], Fraction(229, 85))
        self.assertEqual(w2["points"], DANZER)
        self.assertTrue(w2["convexity_standard_ccw"])

        w3 = construct_danzer_from_lmfdb_219b2(3, 0, 1)
        self.assertEqual(w3["m"], Fraction(63654, 45899))
        self.assertEqual(w3["k"], Fraction(111631, 56423))
        self.assertEqual(w3["denB"], 3457328773)
        self.assertEqual(w3["denC"], 5503036237)
        self.assertTrue(w3["convexity_standard_ccw"])
        pts3 = w3["points"]
        self.assertTrue(verify_c3_rotational_symmetry(pts3)["all_orbits_c3_invariant"])
        self.assertTrue(verify_three_equidistant_shells(pts3)["all_have_3_equidistant"])
        mod3 = analyze_cyclic_modality(pts3)
        self.assertEqual(mod3["A1"]["anchored_sign_changes"], 1)
        self.assertEqual(mod3["B1"]["anchored_sign_changes"], 3)
        self.assertEqual(mod3["C1"]["anchored_sign_changes"], 1)
        # Non-similarity check: R_B / R_A differs between [2]P_inf and [3]P_inf
        rb_2 = dist_sq(DANZER["B1"], DANZER["B2"])
        rb_3 = dist_sq(pts3["B1"], pts3["B2"])
        self.assertNotEqual(rb_2, rb_3)

    def test_perturbed_convex_antipodal_bsearch_trap_vs_rotating_calipers(self):
        poly = [DANZER[u] for u in CCW]
        eps = Fraction(1, 1000)
        poly[7] = (poly[7][0] * (1 + eps), poly[7][1] * (1 + eps))  # B3 scaled by 1001/1000
        # All 84 ordered triples remain strictly CCW:
        for i in range(9):
            for j in range(i + 1, 9):
                for k in range(j + 1, 9):
                    self.assertGreater(cross_div_sqrt3(poly[i], poly[j], poly[k]), 0)
        bsearch_step, bsearch_d2 = unimodal_bsearch_farthest_step(poly, anchor_idx=1)
        caliper_step, caliper_d2 = rotating_calipers_antipodal_farthest_step(poly, anchor_idx=1)
        brute_step = max(range(1, 9), key=lambda s: dist_sq(poly[1], poly[(1 + s) % 9]))
        brute_d2 = dist_sq(poly[1], poly[(1 + brute_step) % 9])
        self.assertEqual(bsearch_step, 3)
        self.assertEqual(caliper_step, 6)
        self.assertEqual(brute_step, 6)
        self.assertEqual(caliper_d2, brute_d2)
        self.assertLess(bsearch_d2, caliper_d2)


if __name__ == "__main__":
    unittest.main()
