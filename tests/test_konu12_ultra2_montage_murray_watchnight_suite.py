#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-12 Dalga 2 ultra-2 Montage, Murray-Katifori & WatchNight suite."""

from __future__ import annotations

from fractions import Fraction
import math
import pathlib
import sys
import unittest

_THIS_DIR = pathlib.Path(__file__).resolve().parent
_TOOLS_DIR = _THIS_DIR.parent / "tools" if (_THIS_DIR.parent / "tools").exists() else _THIS_DIR
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

import konu12_ultra2_montage_murray_watchnight_suite as mod


class TestKonu12Ultra2Dalga2Suite(unittest.TestCase):
    def test_01_bipolar_counts_match_oeis_a245079_and_k3_iff(self) -> None:
        counts = tuple(mod.count_bipolar_boolean_functions(k) for k in range(5))
        self.assertEqual(counts, mod.OEIS_A245079_PREFIX)
        k3 = mod.verify_bipolar_invariance_characterization_k3()
        self.assertEqual(k3["bipolar_count"], 104)
        self.assertEqual(k3["invariant_count"], 104)
        self.assertEqual(k3["mismatches"], 0)

    def test_02_k4_all_65536_boolean_functions_exact_characterization(self) -> None:
        k4 = mod.verify_bipolar_invariance_characterization_k4_dp()
        self.assertEqual(k4["bipolar_count"], 2170)
        self.assertEqual(k4["single_prior_invariant_count"], 2380)
        self.assertEqual(k4["global_invariant_count"], 2170)
        self.assertEqual(k4["mismatches"], 0)

    def test_03_nolan_nested_montage_unique_global_optimum_and_dead_air(self) -> None:
        res50 = mod.evaluate_all_6_two_thread_montages(alpha=0.50)
        vals50 = list(res50["scores"].values())
        self.assertLess(max(vals50) - min(vals50), 1e-14)
        self.assertAlmostEqual(res50["dead_air"]["ABAB"] * 2.0, res50["dead_air"]["AABB"], places=12)

        res35 = mod.evaluate_all_6_two_thread_montages(alpha=0.35)
        idx = res35["indices"]
        self.assertLess(idx["IA0"], idx["IB0"])
        self.assertLess(idx["IB0"], idx["IB1"])
        self.assertLess(idx["IB1"], idx["IA1"])
        self.assertEqual(res35["ranking"][0], "ABBA")
        for other in ("BABA", "BBAA", "ABAB", "BAAB", "AABB"):
            self.assertGreater(res35["scores"]["ABBA"], res35["scores"][other])

    def test_04_xor_twist_reversal_and_hitchcock_bomb_amplification(self) -> None:
        xor_asym = mod.evaluate_xor_twist_montage(0.40, 0.25, 0.70, 0.20)
        for other in ("ABBA", "BBAA", "ABAB", "BABA", "BAAB"):
            self.assertGreater(xor_asym["AABB"], xor_asym[other])
        self.assertGreater(xor_asym["ABBA"], xor_asym["ABAB"])

        xor_ambig = mod.evaluate_xor_twist_montage(0.48, 0.20, 0.52, 0.20)
        self.assertGreater(xor_ambig["ABAB"], xor_ambig["AABB"])

        hb = mod.hitchcock_bomb_dual_martingale(prior_blast=0.50, char_belief=0.0, ticks=16)
        self.assertAlmostEqual(hb["quadratic_variation_conserved"], 0.25, places=12)
        self.assertAlmostEqual(hb["amplification_ratio"], 4.0, places=12)
        self.assertAlmostEqual(hb["hitchcock_dramatic_irony_mean"], 8.0, places=12)

    def test_05_shakespeare_merchant_3003_counterfactual_census(self) -> None:
        sh = mod.benchmark_shakespeare_merchant_3003(alpha=0.35)
        self.assertEqual(sh["total_schedules"], 3003)
        self.assertAlmostEqual(sh["shakespeare_dead_air"], sh["theoretical_min_dead_air"], places=12)
        self.assertEqual(sh["shakespeare_adjacent_belmont"], 0)
        self.assertGreater(sh["shakespeare_jensen_gain_capture"], 0.92)
        self.assertGreater(sh["shakespeare_suspense"], sh["block_vb_suspense"])
        self.assertGreater(sh["block_vb_suspense"], sh["block_bv_suspense"])

    def test_06_murray_closed_form_cubic_threshold_and_extinction_wall(self) -> None:
        b1 = mod.exact_murray_gamma05_closed_form(1.0)
        expected_x = (46.0 + 6.0 * math.sqrt(37.0)) / 49.0
        self.assertAlmostEqual(b1["x_jump"], expected_x, places=12)
        self.assertAlmostEqual(b1["u_crit"], 0.819876483526, places=10)

        ind = mod.exact_murray_gamma05_independent_critical_beta()
        self.assertAlmostEqual(ind["s_root"] * ((ind["s_root"] + 2.0) ** 2), 1.0, places=14)
        self.assertAlmostEqual(ind["beta_crit"], 0.451423996934, places=11)
        self.assertAlmostEqual(
            mod.exact_murray_gamma05_closed_form(ind["beta_crit"])["u_crit"], 0.5, places=12
        )

        ext = mod.exact_murray_gamma05_closed_form(math.sqrt(8.0))
        self.assertEqual(ext["loop_extinct"], 1.0)
        self.assertEqual(ext["u_crit"], 1.0)
        self.assertTrue(math.isinf(ext["x_jump"]))

        gen = mod.exact_parametric_murray_general_gamma(0.5, 0.75)
        x = gen["x_jump"]
        direct = ((1.0 + 2.0 * x) / (2.0 * x)) * (
            1.0 - (1.0 + 0.5 * gen["beta"] * (x ** 0.75)) ** (-1.0 / 0.75)
        )
        self.assertAlmostEqual(gen["u_crit"], direct, places=12)

    def test_07_tt011_subquantum_repair_ks_invariance_and_crescendo(self) -> None:
        u = [Fraction(333334, 1_000_000), Fraction(2, 1)]
        d = [Fraction(1, 3), Fraction(1, 1)]
        sc = [Fraction(1, 1), Fraction(1, 1)]
        rep = mod.repaired_exact_nash_and_ks_leximin(u, d, sc)
        self.assertTrue(rep["has_positive_nash"])
        self.assertEqual(rep["nash_product_rational"], Fraction(1, 1_500_000))
        self.assertGreater(rep["post_product_scaled_int"], 0)

        cand_a = mod.repaired_exact_nash_and_ks_leximin(
            [Fraction(2, 1), Fraction(5, 1)], [Fraction(4, 1), Fraction(4, 1)], [Fraction(1, 1), Fraction(1, 1)]
        )
        cand_b = mod.repaired_exact_nash_and_ks_leximin(
            [Fraction(3, 1), Fraction(3, 1)], [Fraction(4, 1), Fraction(4, 1)], [Fraction(1, 1), Fraction(1, 1)]
        )
        cand_a_scaled = mod.repaired_exact_nash_and_ks_leximin(
            [Fraction(14, 1), Fraction(15, 1)], [Fraction(28, 1), Fraction(12, 1)], [Fraction(7, 1), Fraction(3, 1)]
        )
        cand_b_scaled = mod.repaired_exact_nash_and_ks_leximin(
            [Fraction(21, 1), Fraction(9, 1)], [Fraction(28, 1), Fraction(12, 1)], [Fraction(7, 1), Fraction(3, 1)]
        )
        self.assertEqual(
            cand_a["ks_normalized_leximin"] < cand_b["ks_normalized_leximin"],
            cand_a_scaled["ks_normalized_leximin"] < cand_b_scaled["ks_normalized_leximin"],
        )

        df = mod.optimize_double_feature_watchnight_order(
            Fraction(8, 10), Fraction(1, 5), Fraction(9, 10), Fraction(4, 5)
        )
        self.assertEqual(df["optimal_order"], (1, 2))
        self.assertGreater(df["crescendo_gain"], 0)

    def test_08_kural3_zero_chr36_and_zero_host_path(self) -> None:
        suite_path = pathlib.Path(mod.__file__).resolve()
        this_path = pathlib.Path(__file__).resolve()
        for p in (suite_path, this_path):
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            self.assertNotIn("/" + "home" + "/", txt)


if __name__ == "__main__":
    unittest.main()
