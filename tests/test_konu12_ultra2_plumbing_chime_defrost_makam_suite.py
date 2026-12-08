#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for KONU-12 Ultra-2 Dalga-20 (#61..#64) verification & discovery suite."""

from __future__ import annotations

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))
import konu12_ultra2_plumbing_chime_defrost_makam_suite as d20


class TestKonu12Ultra2Dalga20Suite(unittest.TestCase):
    def test_01_rossman_stagnant_diffusion_floor_and_ceiling(self) -> None:
        r20 = d20.rossman_effective_decay_per_day(0.020)
        self.assertAlmostEqual(r20["k_eff_kinetic_per_day"], 9.25, places=4)
        self.assertAlmostEqual(r20["k_eff_rossman_per_day"], 2.997, places=3)
        self.assertGreater(r20["kinetic_overprediction_ratio"], 3.08)
        self.assertAlmostEqual(r20["tau_c_kinetic_hours"], 5.974, places=2)
        self.assertGreater(r20["tau_c_rossman_hours"], 18.40)
        for diam in [0.010, 0.020, 0.050, 0.250, 1.000]:
            wl = d20.rossman_wall_loss_dimensionless(diam)
            self.assertLess(wl["wall_loss_rossman"], wl["diffusion_ceiling"])
        wl_large = d20.rossman_wall_loss_dimensionless(2.0)
        self.assertGreater(wl_large["wall_loss_kinetic"], 200.0 * wl_large["diffusion_ceiling"])

    def test_02_manifold_demand_splitting_reversal_and_serial_cure(self) -> None:
        mf = d20.evaluate_manifold_demand_splitting()
        self.assertAlmostEqual(mf["v_trunk_l"], 9.4248, places=3)
        self.assertAlmostEqual(mf["v_branch_l"], 1.0632, places=3)
        self.assertAlmostEqual(mf["p_crit_share"], 0.1128, places=3)
        self.assertEqual(int(mf["min_ports_for_guaranteed_reversal"]), 9)
        self.assertGreater(mf["minor_4pct_homerun_age_hours"], 2.8 * mf["trunk_age_hours"])
        self.assertLess(mf["serial_logic_plumbing_age_hours"], 4.30)

    def test_03_carbon_mass_conservation_and_r_strategist_suppression(self) -> None:
        ca = d20.audit_pasteurization_necromass_conservation()
        self.assertGreater(ca["pro11_bug_n_post_ug_l"], 248.0)
        self.assertGreater(ca["pro11_bug_n_post_ug_l"], 2.4 * ca["n_in_ug_l"])
        self.assertLessEqual(ca["mass_conserved_n_post_ug_l"], ca["n_in_ug_l"])
        self.assertAlmostEqual(ca["mass_conserved_n_post_ug_l"], 27.75, places=1)
        self.assertAlmostEqual(ca["pro11_bug_rebound_ratio"], 4.172, places=2)
        # True mass-conserving necromass suppresses Legionella peak below zero-necromass baseline!
        self.assertLess(ca["mass_conserved_rebound_ratio"], ca["zero_necromass_rebound_ratio"])
        self.assertAlmostEqual(ca["mass_conserved_rebound_ratio"], 3.120, places=2)

    def test_04_2d_bessel_chime_weld_defeat_and_g10_guard_inversion(self) -> None:
        bare = d20.solve_2d_chime_bessel_bottom_head(2.00)
        g10 = d20.solve_2d_chime_bessel_bottom_head(0.072)
        self.assertGreater(bare["t_1d_pad_c"], 50.8)
        self.assertLess(bare["t_center_c"], 39.0)
        self.assertLess(bare["t_rim_c"], 31.0)
        self.assertEqual(bare["refuge_floor_area_pct"], 100.0)
        # 15 mm G10 break flips Bessel amplitude negative (rim warmer than center, > 51.3 C everywhere!)
        self.assertLess(g10["bessel_amplitude_c"], 0.0)
        self.assertGreater(g10["t_rim_c"], g10["t_center_c"])
        self.assertGreater(g10["t_center_c"], 51.3)
        self.assertEqual(g10["refuge_floor_area_pct"], 0.0)

    def test_05_heatpump_subfreezing_invariance_and_sticky_melt_wedge(self) -> None:
        m5 = d20.simulate_heatpump_dr_bifurcation(-5.0, "physical_passive_melt")
        m2 = d20.simulate_heatpump_dr_bifurcation(-2.0, "physical_passive_melt")
        z0 = d20.simulate_heatpump_dr_bifurcation(0.0, "physical_passive_melt")
        p2 = d20.simulate_heatpump_dr_bifurcation(2.0, "physical_passive_melt")
        self.assertEqual(m5["overload_minutes_360"], 0.0)
        self.assertEqual(m2["overload_minutes_360"], 0.0)
        self.assertEqual(z0["overload_minutes_360"], 0.0)
        self.assertLess(z0["first_peak_kw"], 750.0)
        self.assertGreater(p2["first_peak_kw"], 1450.0)
        self.assertGreater(p2["overload_minutes_360"], 30.0)

    def test_06_heatpump_echo_slice_bug_and_haar_full_cycle_control(self) -> None:
        forced0 = d20.simulate_heatpump_dr_bifurcation(0.0, "forced_zero")
        self.assertAlmostEqual(forced0["first_peak_kw"], 1429.4, places=1)
        self.assertEqual(forced0["pro11_slice80_bug_kw"], forced0["first_peak_kw"])
        self.assertLess(forced0["true_second_echo_kw"], 1100.0)
        pro11_g0 = d20.simulate_heatpump_dr_bifurcation(0.0, "pro11_golden_subcycle")
        pro11_g2 = d20.simulate_heatpump_dr_bifurcation(2.0, "pro11_golden_subcycle")
        haar0 = d20.simulate_heatpump_dr_bifurcation(0.0, "haar_full_cycle")
        haar2 = d20.simulate_heatpump_dr_bifurcation(2.0, "haar_full_cycle")
        self.assertAlmostEqual(pro11_g0["overall_peak_kw"], 803.0, places=1)
        self.assertLess(haar0["first_peak_kw"], pro11_g0["overall_peak_kw"] - 60.0)
        self.assertLess(haar0["overall_peak_kw"], pro11_g0["overall_peak_kw"] - 25.0)
        self.assertLess(haar2["overall_peak_kw"], pro11_g2["overall_peak_kw"] - 55.0)
        self.assertLess(haar0["pickup_kw"], 560.0)
        self.assertEqual(haar0["overload_minutes_360"], 0.0)
        self.assertEqual(haar2["overload_minutes_360"], 0.0)

    def test_07_heptatonic_microtonal_impossibility_and_53tet_sharpness(self) -> None:
        for n_odd in [13, 17, 19, 23, 29, 31, 41, 43, 53]:
            max_sz, wit = d20.max_injective_1lipschitz_scale_to_12tet(n_odd)
            self.assertLessEqual(max_sz, 6)
            self.assertEqual(len(wit), max_sz)
            q_set = {d20.quantize_nm(x, n_odd, 12) for x in wit}
            self.assertEqual(len(q_set), max_sz)
        sz53, _ = d20.max_injective_1lipschitz_scale_to_12tet(53)
        self.assertEqual(sz53, 6)
        # Verify maximum dilation 53/12 attained at k = 11 -> 12
        self.assertEqual(d20.quantize_nm(11, 53, 12), 2)
        self.assertEqual(d20.quantize_nm(12, 53, 12), 3)

    def test_08_oeis_absent_sequences_match_closed_form_quasi_polynomials(self) -> None:
        enum = d20.enumerate_z2n1_zn_quantization_sequences(20)
        self.assertEqual(enum["alpha_lip"], [3] * 20)
        expected_edil = [0, 6, 9, 22, 28, 48, 57, 84, 96, 130, 145, 186, 204, 252, 273, 328, 352, 414, 441, 510]
        expected_llip = [8, 11, 25, 29, 53, 58, 94, 100, 150, 157, 223, 231, 315, 324, 428, 438, 564, 575, 725, 737]
        expected_iinj = [4, 6, 15, 18, 35, 39, 66, 71, 110, 116, 169, 176, 245, 253, 340, 349, 456, 466, 595, 606]
        self.assertEqual(enum["E_dil"], expected_edil)
        self.assertEqual(enum["L_lip"], expected_llip)
        self.assertEqual(enum["I_inj"], expected_iinj)
        for n in range(1, 21):
            ed, ll, ii = d20.closed_form_z2n1_zn_sequences(n)
            self.assertEqual(ed, enum["E_dil"][n - 1])
            self.assertEqual(ll, enum["L_lip"][n - 1])
            self.assertEqual(ii, enum["I_inj"][n - 1])

    def test_09_symbtr_bingol6_reproduction_and_48makam_rwts53_gain(self) -> None:
        res = d20.evaluate_symbtr_bingol6_and_48makam_benchmark()
        bp = res["bingol_pairs"]
        self.assertAlmostEqual(bp["arazbar_ussak"]["raw53"], 0.02303, places=4)
        self.assertAlmostEqual(bp["acem_bestenigar"]["raw53"], 0.03721, places=4)
        self.assertAlmostEqual(bp["acem_bestenigar"]["raw12"], 0.04324, places=4)
        self.assertAlmostEqual(bp["acemasiran_segah"]["raw53"], 0.10318, places=4)
        # Tonic alignment removes the 26-comma tritone confound on acemasiran-segah!
        self.assertLess(bp["acemasiran_segah"]["karar_aligned53"], 0.085)
        self.assertEqual(res["loo1nn_karar_pc12_cemd"][0], 22)
        self.assertEqual(res["loo1nn_karar_pc53_cemd"][0], 25)
        self.assertEqual(res["loo1nn_rwts12"][0], 33)
        self.assertEqual(res["loo1nn_rwts53"][0], 40)
        self.assertAlmostEqual(res["loo1nn_rwts53"][2], 83.33, places=2)


    def test_10_sturmian_transposition_shear_and_zero_voronoi_ties(self) -> None:
        for k in range(53):
            for m in range(12):
                self.assertNotEqual(24 * k, 53 * (2 * m + 1))
        # 7-comma Ussak neutral second shears between 2 semitones (at Dugah=40) and 1 semitone (at tau=3)
        self.assertEqual((d20.quantize_nm(47, 53, 12) - d20.quantize_nm(40, 53, 12)) % 12, 2)
        self.assertEqual((d20.quantize_nm(10, 53, 12) - d20.quantize_nm(3, 53, 12)) % 12, 1)

    def test_11_metamerism_excess_and_parity_jump_identities(self) -> None:
        for k in range(1, 25):
            ed_o, ll_o, ii_o = d20.closed_form_z2n1_zn_sequences(2 * k - 1)
            ed_e, ll_e, ii_e = d20.closed_form_z2n1_zn_sequences(2 * k)
            self.assertEqual(ll_o - ii_o, k * (k + 3))
            self.assertEqual(ll_e - ll_o, k + 2)
            self.assertEqual(ii_e - ii_o, k + 1)
            self.assertGreaterEqual(ed_e, ed_o)

    def test_12_full_dalga20_summary_json_serializable(self) -> None:
        summary = d20.run_dalga20_summary()
        self.assertIn("pillar1_rossman_20mm", summary)
        self.assertIn("pillar2_chime_g10_break", summary)
        self.assertIn("pillar3_haar_p2c", summary)
        self.assertIn("pillar4_symbtr", summary)


if __name__ == "__main__":
    unittest.main()
