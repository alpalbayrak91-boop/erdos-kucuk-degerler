#!/usr/bin/env python3
"""Unit test suite for KONU-12 ultra-2 Dalga 3 (Recency Montage, Planar Leaf & Makam Duality)."""

from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1] / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import konu12_ultra2_recency_leaf_makam_suite as d3


class TestKonu12Ultra2RecencyLeafMakamSuite(unittest.TestCase):
    def test_01_three_phase_cinematic_grammar_exact_roots(self) -> None:
        th = d3.closed_form_three_phase_thresholds()
        g1 = th["gamma1_abba_to_baba"]
        g2 = th["gamma2_baba_to_bbaa"]
        self.assertAlmostEqual(g1, 0.9948719550, places=9)
        self.assertAlmostEqual(g2, 0.9837237619, places=9)

        # Exact equality at closed-form roots:
        self.assertAlmostEqual(
            d3.recency_montage_score("ABBA", gamma=g1),
            d3.recency_montage_score("BABA", gamma=g1),
            places=12,
        )
        self.assertAlmostEqual(
            d3.recency_montage_score("BABA", gamma=g2),
            d3.recency_montage_score("BBAA", gamma=g2),
            places=12,
        )

        # Strict unique global winners in each of the 3 regimes:
        scheds = ("AABB", "ABAB", "ABBA", "BAAB", "BABA", "BBAA")
        s_hi = {k: d3.recency_montage_score(k, gamma=0.999) for k in scheds}
        s_mid = {k: d3.recency_montage_score(k, gamma=0.990) for k in scheds}
        s_lo = {k: d3.recency_montage_score(k, gamma=0.970) for k in scheds}
        self.assertEqual(max(s_hi, key=s_hi.get), "ABBA")
        self.assertEqual(max(s_mid, key=s_mid.get), "BABA")
        self.assertEqual(max(s_lo, key=s_lo.get), "BBAA")

    def test_02_merchant_of_venice_3003_coactivation_and_sturmian_optimum(self) -> None:
        res = d3.merchant_coactivation_benchmark_3003(gamma=0.95, kappa=0.50)
        self.assertEqual(res["total_schedules"], 3003)
        self.assertEqual(res["top1_schedule"], d3.STURMIAN_2TO1_PRE_TRIAL)
        self.assertEqual(res["shakespeare_rank"], 70)
        self.assertGreater(float(res["shakespeare_percentile"]), 97.6)
        self.assertGreater(float(res["shakespeare_score"]), float(res["nested_v9b5v_score"]) * 1.28)

    def test_03_shakedracor_37_corpus_working_memory_census(self) -> None:
        corpus = d3.analyze_shakedracor_37_corpus()
        self.assertEqual(corpus["play_count"], 37)
        self.assertEqual(corpus["total_scenes"], 745)
        self.assertEqual(corpus["total_transitions"], 708)
        self.assertEqual(corpus["disjoint_doorway_cuts"], 343)
        self.assertEqual(corpus["total_returns"], 292)
        self.assertEqual(corpus["g1_griffith_count"], 191)
        self.assertEqual(corpus["g2_nolan_count"], 46)
        self.assertGreater(float(corpus["within_2scene_window_share"]), 0.81)
        self.assertLess(float(corpus["mean_observed_gap"]), float(corpus["mean_shuffled_null_gap"]) - 0.30)
        self.assertEqual(corpus["tightest_working_memory_play"], "pericles")
        self.assertEqual(corpus["macro_block_outlier_play"], "the-winters-tale")

    def test_04_planar_2loop_kirchhoff_cramer_equivalence(self) -> None:
        c1, c2, cb = 1.35, 0.72, 0.48
        r11, r22 = d3.planar_2loop_resistances(c1, c2, cb)
        det_l = (c1 + cb) * ((c2 + 2.0 * cb) * (c1 + cb) - cb * cb) - cb * cb * (c1 + cb)
        r11_cramer = ((c2 + 2.0 * cb) * (c1 + cb) - cb * cb) / det_l
        r22_cramer = ((c1 + cb) ** 2) / det_l
        self.assertAlmostEqual(r11, r11_cramer, places=13)
        self.assertAlmostEqual(r22, r22_cramer, places=13)

    def test_05_planar_leaf_dicot_2loop_beats_all_marginal_1loop_under_damage(self) -> None:
        cmp80 = d3.planar_leaf_1cut_damage_comparison(4, 5)
        self.assertAlmostEqual(cmp80["min_marginal_1loop_exact"], 22.05034457, places=6)
        self.assertEqual(cmp80["reticulate_2loop_witness_exact_num"], 17640227764334050)
        self.assertEqual(cmp80["reticulate_2loop_witness_exact_den"], 1184508879633387)
        self.assertLess(cmp80["reticulate_2loop_witness_float"], 14.90)
        self.assertGreater(cmp80["dissipation_reduction_pct"], 32.0)

    def test_06_hybrid_makam_register_inversion_duality(self) -> None:
        mk = d3.hybrid_makam_register_benchmark()
        self.assertAlmostEqual(float(mk["pure_harmonic_mad53"]), 2.69, delta=0.02)
        self.assertAlmostEqual(float(mk["pure_odd_mad53"]), 4.86, delta=0.02)
        self.assertLess(float(mk["hybrid_all_low_odd_high_mad53"]), float(mk["pure_harmonic_mad53"]) - 0.30)
        self.assertIn(498.0, mk["hybrid_all_low_odd_high_minima"])
        self.assertNotIn(386.5, mk["hybrid_all_low_odd_high_minima"])
        self.assertIn(702.0, mk["hybrid_odd_low_all_high_minima"])
        self.assertIn(386.5, mk["hybrid_odd_low_all_high_minima"])
        self.assertNotIn(498.0, mk["hybrid_odd_low_all_high_minima"])

    def test_07_reich_clapping_rational_vendi_vertex_and_valley(self) -> None:
        rc = d3.reich_clapping_rational_vendi()
        self.assertEqual(rc["unison_k0_tri"], "162/65")
        self.assertEqual(rc["valley_k6_tri"], "27/11")
        self.assertEqual(rc["peak_k3_tri"], "324/79")
        phases = rc["phases"]
        # Mirror symmetry around c* = 5: c=4 (k=1,6,11) and c=6 (k=3,5,7,9) both give beat VS_2 = 3/1
        for k in (1, 3, 5, 6, 7, 9, 11):
            self.assertEqual(phases[k]["beat_vs2_rat"], "3/1")
        for k in (2, 4, 8, 10):
            self.assertEqual(phases[k]["beat_vs2_rat"], "36/11")

    def test_08_zero_chr36_hygiene_across_dalga3_files(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            root / "formal" / "Konu12RecencyMontagePlanarLeafMakam.lean",
            root / "tools" / "konu12_ultra2_recency_leaf_makam_suite.py",
            pathlib.Path(__file__).resolve(),
        ]
        for p in targets:
            self.assertEqual(p.read_bytes().count(b"\x24"), 0, f"chr(36) found in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
