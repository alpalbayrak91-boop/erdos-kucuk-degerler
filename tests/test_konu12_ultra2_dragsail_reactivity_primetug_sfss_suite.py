#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Unit tests for KONU-12 Ultra-2 Dalga-19 Verification & Discovery Suite.
Zero raw `assert` statements (ast.Assert = 0; fully active under `python3 -O`).
"""

from __future__ import annotations

import math
import os
import sys
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))

import konu12_ultra2_dragsail_reactivity_primetug_sfss_suite as d19


class TestKonu12Ultra2Dalga19Suite(unittest.TestCase):
    def test_01_kessler_finite_radius_shielding_and_sign_inversion(self) -> None:
        bus = d19.DragSailBus()
        gamma_static = d19.kessler_static_shielding_factor(bus.kappa, 1.50, bus.r_bus_m)
        self.assertGreater(gamma_static, 15.5)

        im_res = d19.simulate_kerr_macdonald_deorbit(
            650.0, bus, phase_rad=0.0, r_der_m=1.50, policy=lambda t, h, f, ao: True
        )
        ns_res = d19.simulate_kerr_macdonald_deorbit(
            650.0, bus, phase_rad=0.0, r_der_m=1.50, policy=lambda t, h, f, ao: False
        )
        dl_res = d19.simulate_kerr_macdonald_deorbit(
            650.0, bus, phase_rad=0.0, r_der_m=1.50, policy=lambda t, h, f, ao: t >= 3.4
        )
        self.assertGreater(im_res.risk_point_m2_yr, 2.5 * ns_res.risk_point_m2_yr)
        self.assertLess(5.5 * im_res.risk_kessler_m2_yr, ns_res.risk_kessler_m2_yr)
        self.assertLess(dl_res.risk_kessler_m2_yr, im_res.risk_kessler_m2_yr)

        w_ratio = (ns_res.risk_point_m2_yr / bus.area_bus_m2) / (im_res.risk_point_m2_yr / bus.area_sail_m2)
        r_star = d19.critical_derelict_radius_m(bus.r_bus_m, bus.r_sail_m, w_ratio)
        self.assertGreater(r_star, 0.130)
        self.assertLess(r_star, 0.140)

    def test_02_ao_ballistic_stoichiometry_bessel_and_passive_fuse(self) -> None:
        bus = d19.DragSailBus()
        fl_desc, er_um = d19.ao_ballistic_descent_erosion_um(bus, 650.0, 150.0)
        self.assertGreater(fl_desc, 8.0e24)
        self.assertGreater(er_um, 25.0)
        self.assertLess(er_um, 26.0)

        self.assertGreater(d19.king_hele_bessel_i0(1.5), 1.60)
        c_circ = d19.simulate_kerr_macdonald_deorbit(700.0, bus, eccentricity=0.0)
        c_ecc = d19.simulate_kerr_macdonald_deorbit(700.0, bus, eccentricity=0.015)
        self.assertLess(c_ecc.deorbit_time_yr, c_circ.deorbit_time_yr)

        phi_th = 1.167e25
        r_nostorm = d19.simulate_kerr_macdonald_deorbit(
            650.0, bus, 0.0, 1.50, lambda t, h, f, ao: (ao >= phi_th) or (t >= 8.0), cme_joule_storm=False
        )
        r_storm = d19.simulate_kerr_macdonald_deorbit(
            650.0, bus, 0.0, 1.50, lambda t, h, f, ao: (ao >= phi_th) or (t >= 8.0), cme_joule_storm=True
        )
        self.assertLess(6.0 * r_nostorm.risk_point_m2_yr, 2.08)
        self.assertLess(abs(r_nostorm.risk_point_m2_yr - r_storm.risk_point_m2_yr), 0.01)

    def test_03_may_wigner_tracy_widom_and_reactivity_trap_wedge(self) -> None:
        naive_085 = -1.0 + 2.0 * 0.22 * math.sqrt(24 * 0.85)
        tw_085 = d19.tracy_widom_goe_finite_s_edge(0.85, 24, 0.22)
        self.assertLess(tw_085, naive_085 - 0.15)
        self.assertAlmostEqual(tw_085, 0.8004, places=3)

        cr_pp, ca_pp, ratio_pp = d19.asymptotic_and_reactivity_thresholds(-2.0 / math.pi, 40, 0.22)
        self.assertGreater(ca_pp, 5.50 * cr_pp)
        self.assertAlmostEqual(ratio_pp, 2.0 / (1.0 - 2.0 / math.pi), places=9)

        cr_sym, ca_sym, ratio_sym = d19.asymptotic_and_reactivity_thresholds(1.0, 40, 0.22)
        self.assertAlmostEqual(cr_sym, ca_sym, places=12)
        self.assertAlmostEqual(ratio_sym, 1.0, places=12)

    def test_04_non_normal_reactivity_ensemble_vs_symmetric_zero_wedge(self) -> None:
        ens_neg = d19.sample_reactivity_wedge_ensemble(-0.5, s_species=40, sigma=0.22, trials=16, seed=20261208)
        ens_sym = d19.sample_reactivity_wedge_ensemble(1.0, s_species=40, sigma=0.22, trials=16, seed=20261208)
        self.assertGreater(ens_neg["trap_frac"], 0.75)
        self.assertGreater(ens_neg["mean_trap_gain"], 1.03)
        self.assertEqual(ens_sym["trap_frac"], 0.0)

    def test_05_oeis_a092243_witness_mod6_law_and_non_exchangeability(self) -> None:
        res = d19.audit_oeis_a092243(prime_limit=3_800_000, max_index=265_000)
        expected_20 = [0, 1, 1, 2, 1, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3, 3, 2, 3, 2, 1]
        self.assertEqual(res["a_1_to_20"], expected_20)
        self.assertEqual(res["zeros_le_70"], [1, 60, 64])
        self.assertEqual(res["mod6_balanced_violations"], 0)
        wit = res["witness_gt_250k"]
        self.assertIsNotNone(wit)
        if isinstance(wit, dict):
            self.assertEqual(wit["n"], 261150)
            self.assertEqual(wit["a_n"], 1)
            self.assertEqual(wit["p_next"], 3666581)
        self.assertLess(float(res["lag1_autocovariance"]), -1.0 / 3.0)

    def test_06_convexity_balanced_permutations_and_11_over_45_depletion(self) -> None:
        b_all, b_no3 = d19.enumerate_convexity_balanced_permutations(7)
        self.assertEqual(b_all, d19.CERTIFIED_B2DIFF_11[:7])
        self.assertEqual(b_no3, d19.CERTIFIED_BNO3AP_11[:7])
        for idx in [2, 4, 6, 8, 10]:
            self.assertEqual(d19.CERTIFIED_BNO3AP_11[idx], 0)

        expected_vars = {
            3: Fraction(2, 3),
            4: Fraction(5, 6),
            5: Fraction(29, 30),
            6: Fraction(7, 6),
            7: Fraction(289, 210),
            8: Fraction(45, 28),
            9: Fraction(691, 378),
            10: Fraction(31, 15),
            11: Fraction(379, 165),
        }
        for m_val, exp_v in expected_vars.items():
            self.assertEqual(d19.exact_second_diff_variance_sm(m_val), exp_v)

        slope = float((d19.exact_second_diff_variance_sm(46) - d19.exact_second_diff_variance_sm(26)) / 20)
        self.assertLess(abs(slope - (11.0 / 45.0)), 0.002)

    def test_07_sfss_hensel_gaussian_non_pythagorean_obstructions(self) -> None:
        cls = d19.classify_coprime_sfss_non_edges(20)
        self.assertEqual(cls["pythagorean_squares"], [(3, 4, 25), (5, 12, 169), (8, 15, 289)])
        expected_hensel = [
            (1, 7, 50),
            (1, 18, 325),
            (2, 11, 125),
            (6, 17, 325),
            (7, 17, 338),
            (8, 19, 425),
            (9, 13, 250),
            (13, 16, 425),
            (17, 19, 650),
        ]
        self.assertEqual(cls["non_pythagorean_hensel"], expected_hensel)
        self.assertEqual(len(cls["non_pythagorean_hensel"]), 3 * len(cls["pythagorean_squares"]))

    def test_08_sfss_parity_pruned_dp_and_even_bipartite_collapse(self) -> None:
        for n in range(1, 13):
            res = d19.count_sfss_parity_pruned_dp(n)
            self.assertEqual(res["a_sfss"], d19.CERTIFIED_A_SFSS_20[n - 1])
            self.assertEqual(res["p_sfss"], d19.CERTIFIED_P_SFSS_20[n - 1])
            self.assertEqual(res["h_sfss"], d19.CERTIFIED_H_SFSS_20[n - 1])
            self.assertEqual(res["u_sfss"], d19.CERTIFIED_U_SFSS_20[n - 1])
            self.assertEqual(res["a_bip_sfss"], d19.CERTIFIED_ABIP_SFSS_20[n - 1])
            self.assertEqual(res["even_cycle_diff"], 0)
        self.assertGreater(d19.CERTIFIED_A_SFSS_20[10], d19.CERTIFIED_A_SFSS_20[11])
        self.assertGreater(d19.CERTIFIED_A_SFSS_20[16], d19.CERTIFIED_A_SFSS_20[17])
        self.assertGreater(d19.CERTIFIED_U_SFSS_20[18], d19.CERTIFIED_U_SFSS_20[19])


if __name__ == "__main__":
    unittest.main()
