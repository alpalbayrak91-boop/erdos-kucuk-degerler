#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-12 Dalga-15 (ultra-2, COI=0) verification suite."""
from __future__ import annotations

import unittest

from tools import konu12_ultra2_pathcomp_sb126_gls_suite as suite


class TestKonu12Dalga15Suite(unittest.TestCase):
    def test_pillar1_strict_path_comparison_and_negative_weights(self) -> None:
        res = suite.run_pillar1_path_comparison_benchmark()
        flaw = res["baseline_flaw_audit"]
        self.assertTrue(flaw["zero_edges_pruned_bug"])
        self.assertEqual(flaw["neg_dag_true_dist_0_to_1"], 0.0)
        self.assertEqual(flaw["neg_dag_baseline_wrong_dist_0_to_1"], 1.0)

        rows = res["strict_blackbox_benchmarks"]
        self.assertEqual(len(rows), 6)
        for row in rows:
            self.assertTrue(row["exact_match"])
        k64 = rows[-1]
        self.assertEqual(k64["n"], 64)
        self.assertGreater(k64["comp_speedup_ratio"], 2.0)
        self.assertGreater(k64["extension_reduction_ratio"], 8.5)
        self.assertLess(k64["pruned_comps_over_nm"], 0.35)

        neg = res["general_negative_weight_test"]
        self.assertTrue(neg["exact_apsp_match"])
        self.assertGreater(neg["negative_edges"], 40)
        self.assertTrue(res["negative_cycle_detection_ok"])
        self.assertTrue(res["discounted_right_monotonicity_violation_witness"])

    def test_pillar2_openalex_126yr_metrology(self) -> None:
        res = suite.run_pillar2_openalex_century_metrology()
        self.assertEqual(res["total_openalex_works_1901_2026"], 295057353)
        self.assertGreater(res["global_post2012_corpus_share_pct"], 55.0)
        works = {w["openalex_id"]: w for w in res["works"]}
        self.assertEqual(len(works), 5)
        self.assertGreater(
            works["W4233194460"]["underestimation_factor_B_true_over_B_flat"], 15.0
        )
        self.assertGreater(
            works["W1986407511"]["underestimation_factor_B_true_over_B_flat"], 12.0
        )
        self.assertLess(
            works["W2064675550"]["underestimation_factor_B_true_over_B_flat"], 1.0
        )
        self.assertEqual(works["W4233194460"]["deflated_peak_year"], 2016)
        self.assertLess(works["W1980661496"]["ke_B_corpus_deflated"], 20.0)

    def test_pillar3_s3_weyl_burnside_voting_chambers(self) -> None:
        expected_n3 = [
            4, 12, 27, 52, 89, 141, 210, 299, 410, 546, 709, 902, 1127, 1387, 1684, 2021,
        ]
        expected_ord = [
            2, 6, 10, 18, 27, 41, 56, 78, 101, 132, 165, 207, 251, 306, 363, 432,
        ]
        expected_wall = [
            2, 6, 9, 16, 21, 31, 38, 51, 60, 76, 87, 106, 119, 141, 156, 181,
        ]
        for k in range(16):
            cf = suite.closed_form_voting_chambers(k)
            self.assertEqual(cf["N3_unordered"], expected_n3[k])
            self.assertEqual(cf["N3_ordered"], expected_ord[k])
            self.assertEqual(cf["C_wall"], expected_wall[k])
            self.assertEqual(
                6 * cf["N3_ordered"],
                cf["N3_unordered"] + 3 * cf["C_wall"] + 2 * cf["C_diag"],
            )
        for k in range(4):
            p_all, p_ord = suite.enumerate_3spec_polyhedral_rational(k)
            i_all, i_ord = suite.enumerate_3spec_chambers_int96(k)
            self.assertEqual(p_all, expected_n3[k])
            self.assertEqual(i_all, expected_n3[k])
            self.assertEqual(p_ord, expected_ord[k])
            self.assertEqual(i_ord, expected_ord[k])

    def test_pillar3_rght_deconvolution_and_5orbit_router(self) -> None:
        res = suite.run_pillar3_gls_burnside_and_rght_router(n_queries=18000, seed=20261208)
        split_info = res["split_3_2_orbit_collapse_discovery"]
        self.assertLess(split_info["deadlock_2_2_spec_tiebreak_naive_risk"], 0.36)
        self.assertGreater(split_info["clones_3_1_vs_spec_naive_risk"], 0.58)
        self.assertTrue(split_info["clones_3_1_vs_spec_gls_flips_for_free"])

        b20 = res["budget_020_tight_regime"]
        self.assertGreater(
            b20["rght_5orbit_fused_accuracy"], b20["pro11_4class_oracle_accuracy"]
        )
        self.assertLess(
            abs(b20["rght_r_in_bias"]), abs(b20["pro11_r_in_bias"])
        )
        b45 = res["budget_045_matched_regime"]
        self.assertGreater(
            b45["rght_5orbit_fused_accuracy"], b45["pro11_online_ht_accuracy"]
        )
        self.assertLess(abs(b45["rght_P_UW_bias"]), abs(b45["pro11_P_UW_bias"]))
        self.assertLess(abs(b45["rght_r_in_bias"]), abs(b45["pro11_r_in_bias"]))

        hi = res["high_competence_unanimous_fusion_guard"]
        self.assertGreater(hi["unanimous_panel_true_accuracy"], 0.93)
        self.assertGreater(hi["blind_audit_accuracy_loss_per_query"], 0.03)


if __name__ == "__main__":
    unittest.main()
