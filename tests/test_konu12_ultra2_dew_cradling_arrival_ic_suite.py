#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
test_konu12_ultra2_dew_cradling_arrival_ic_suite.py
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Unit tests for KONU-12 Ultra-2 Dalga-17 standalone R&D and COI=0 audit suite.
Zero raw assert statements (unittest methods only; -O safe), zero chr(36).
"""

from __future__ import annotations

import math
import os
import random
import sys
import unittest
from fractions import Fraction

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(THIS_DIR)
TOOLS_DIR = os.path.join(ROOT_DIR, "tools")
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import konu12_ultra2_dew_cradling_arrival_ic_suite as d17  # noqa: E402


class TestKonu12Dalga17Suite(unittest.TestCase):
    def test_01_dew_closed_form_and_sub_half_cutoff(self) -> None:
        eng = d17.SpectralDewEngine()
        for emitter in (d17.BROADBAND_SPEC, d17.SELECTIVE_SPEC):
            for rh_pct in (30, 50, 75, 90):
                rh = rh_pct / 100.0
                cf = eng.closed_form_psychrometric_optimum(293.15, rh, emitter)
                h_gs, y_gs, h_crit = eng.golden_section_optimum(293.15, rh, emitter)
                self.assertGreater(h_crit, 0.0)
                self.assertLess(2.0 * cf["h_c_star_cf"], h_crit)
                self.assertLess(2.0 * h_gs, h_crit)
                rel_yield_diff = abs(cf["yield_cf_eval_g_m2_h"] - y_gs) / max(1e-9, y_gs)
                self.assertLess(rel_yield_diff, 0.025)
        # Windshield subcooling-vs-yield paradox at 20 C, RH 75% Broadband:
        res_shield = eng.solve_steady_state(293.15, 0.75, 1.2, d17.BROADBAND_SPEC)
        cf_75 = eng.closed_form_psychrometric_optimum(293.15, 0.75, d17.BROADBAND_SPEC)
        res_opt = eng.solve_steady_state(293.15, 0.75, cf_75["h_c_star_cf"], d17.BROADBAND_SPEC)
        self.assertGreater(res_shield["subambient_dt_k"], res_opt["subambient_dt_k"] + 2.5)
        self.assertLess(res_shield["yield_g_m2_h"], res_opt["yield_g_m2_h"] * 0.80)

    def test_02_water_film_spectral_poisoning_and_pontryagin_louver(self) -> None:
        eng = d17.SpectralDewEngine()
        poison = d17.simulate_water_film_spectral_poisoning(eng, "arid_desert")
        inv_h = poison["inverted_decoupled"]["harvested_g_m2"]
        shpho_h = poison["superhydrophobic_top"]["harvested_g_m2"]
        hydro_h = poison["hydrophilic_top"]["harvested_g_m2"]
        self.assertGreater(inv_h, shpho_h)
        self.assertGreater(shpho_h, hydro_h)
        self.assertLess(hydro_h, 0.50 * inv_h)
        pmp = d17.simulate_pontryagin_three_phase_louver(eng, "arid_desert")
        self.assertGreater(pmp["pontryagin_3phase"], pmp["steady_baffle"])
        self.assertGreater(pmp["gain_pct"], 2.5)

    def test_03_heritage_panel_cradling_duality_asymptotics(self) -> None:
        spec = d17.HeritagePanelSpec()
        tf_low = d17.panel_cradling_transfer_functions(8760.0, spec)
        tf_high = d17.panel_cradling_transfer_functions(6.0, spec)
        # Low-frequency wood back-skin relief approaches 4.0x (4^6 = 4096x fatigue):
        self.assertAlmostEqual(tf_low["skin_cradled_over_free"], 4.0, delta=0.03)
        # High-frequency front-face gesso bending jump exceeds 2.0x (asymptotic 9/4 = 2.25x):
        self.assertGreater(tf_high["gesso_free_over_pro11"], 2.05)
        self.assertLess(tf_high["gesso_free_over_pro11"], 2.30)

    def test_04_physical_relay_refutation_and_cascaded_bms_4axis_pareto(self) -> None:
        mat = d17.evaluate_cradling_and_hvac_matrix()
        unc = mat["uncontrolled"]
        fake = mat["open_loop_sine_bangbang"]
        rel = mat["physical_hysteresis_relay"]
        p11 = mat["single_pole_bms_2pct"]
        casc = mat["cascaded_curvature_bms_125pct"]

        # ASTM E1049-85 3-pt vs Amzallag 4-pt exact agreement:
        self.assertLess(unc["cradled_wood_skin_4pt_diff"], 1e-9)
        # Dominant failure mode flips from wood back-skin (cradled) to front gesso (uncradled):
        self.assertGreater(unc["cradled_wood_skin"], unc["cradled_gesso"])
        self.assertLess(unc["uncradled_wood_skin"], unc["uncradled_gesso"])
        # Physical hysteresis relay has >15x lower cradled fatigue than open-loop sine chatter:
        self.assertGreater(fake["cradled_total"] / rel["cradled_total"], 15.0)
        # Single-pole 2% BMS loses to physical relay on BOTH cradled and uncradled panels:
        self.assertGreater(p11["cradled_total"], rel["cradled_total"])
        self.assertGreater(p11["uncradled_total"], rel["uncradled_total"] * 5.0)
        # 2nd-order Cascaded BMS dominates physical relay on ALL 4 axes:
        self.assertLess(casc["cradled_total"], rel["cradled_total"] * 0.25)
        self.assertLess(casc["uncradled_total"], rel["uncradled_total"])
        self.assertLess(casc["energy_proxy"], rel["energy_proxy"])
        self.assertLess(casc["actuator_slew_pct_h"] * 1000.0, rel["actuator_slew_pct_h"])

    def test_05_oeis_absent_arrival_ic_sequences_dual_engine(self) -> None:
        expected_d = [1, 2, 3, 5, 7, 7, 9, 11, 11, 13, 15, 17, 17, 19, 21, 21, 23, 25, 27, 27]
        expected_w = [1, 2, 4, 8, 13, 15, 22, 30, 33, 43, 54, 66, 71, 85, 100, 106, 123, 141, 160, 168]
        expected_r = [1, 3, 5, 5, 6, 9, 10, 10, 13, 14, 15, 15, 18, 19, 20, 23, 23, 24, 25, 28]
        for n in range(1, 21):
            d_cf = d17.d_star_closed(n)
            w_cf = d17.w_star_closed(n)
            r_cf = d17.r_ic_star_closed(n)
            d_bf, w_bf, r_bf, rho_bf = d17.brute_force_arrival_ic_optimum(n)
            self.assertEqual(d_cf, expected_d[n - 1])
            self.assertEqual(w_cf, expected_w[n - 1])
            self.assertEqual(r_cf, expected_r[n - 1])
            self.assertEqual((d_cf, w_cf, r_cf), (d_bf, w_bf, r_bf))
            self.assertGreater(float(rho_bf), 1.0 - 1.0 / math.sqrt(2.0))
        self.assertEqual(Fraction(expected_w[19], 20 * expected_d[19]), Fraction(14, 45))

    def test_06_single_server_water_filling_and_bipartite_subset_dp(self) -> None:
        # Verify multi-rank water-filling repairs n=20 best-candidate rate (~0.3111) & slot uniformity (~1/27):
        rng = random.Random(12345)
        n = 20
        trials = 8000
        slot_hits = [0] * n
        best_hits = 0
        base = list(range(1, n + 1))
        for _ in range(trials):
            perm = base[:]
            rng.shuffle(perm)
            idx, val = d17.exact_single_server_water_filling_policy(perm, rng=rng)
            if idx is not None:
                slot_hits[idx] += 1
            if val == n:
                best_hits += 1
        best_rate = best_hits / float(trials)
        self.assertAlmostEqual(best_rate, 14.0 / 45.0, delta=0.022)
        for cnt in slot_hits:
            self.assertAlmostEqual(cnt / float(trials), 1.0 / 27.0, delta=0.016)

        # Exact Subset-DP over all 6! = 720 permutations on m=3, n=6, D*=7:
        dp_res = d17.exact_bipartite_subset_dp_audit(3, 6)
        self.assertEqual(dp_res["d_star"], 7)
        self.assertLess(dp_res["max_position_server_ic_error"], 1e-12)
        self.assertGreaterEqual(dp_res["competitive_ratio"], dp_res["theoretical_worst_case_lb"])

    def test_07_crowley_martin_three_equilibria_bistable_hysteresis(self) -> None:
        cm = d17.audit_crowley_martin_bistability()
        self.assertAlmostEqual(cm["vieta_root_sum"], 6.9, places=5)
        eqs = cm["equilibria"]
        self.assertEqual(len(eqs), 3)
        self.assertTrue(eqs[0]["stable"])
        self.assertFalse(eqs[1]["stable"])
        self.assertTrue(eqs[2]["stable"])
        self.assertGreater(cm["outbreak_pest_ratio"], 2.05)
        self.assertGreater(cm["overrelease_backfire_ratio"], 2.05)
        self.assertAlmostEqual(cm["corridor_release_1.4_4.75_attractor"][0], eqs[0]["x_star"], delta=0.01)
        self.assertAlmostEqual(cm["inoculative_release_1.4_1.5_attractor"][0], eqs[2]["x_star"], delta=0.01)
        self.assertAlmostEqual(cm["overrelease_rebound_1.4_5.2_attractor"][0], eqs[2]["x_star"], delta=0.01)


if __name__ == "__main__":
    unittest.main()
