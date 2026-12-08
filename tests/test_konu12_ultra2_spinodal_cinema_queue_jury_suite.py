#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-12 Dalga-16 (ultra-2, COI=0) verification and discovery suite."""
from __future__ import annotations

import unittest

from tools import konu12_ultra2_spinodal_cinema_queue_jury_suite as suite


class TestKonu12Dalga16Suite(unittest.TestCase):
    def test_pillar1_four_zone_spinodal_phase_diagram(self) -> None:
        res = suite.run_pillar1_spinodal_cinema_and_chordal_suite()
        fz = res["four_zone_phase_diagram"]
        self.assertTrue(fz["zone1_spinodal_jitter_beats_metro"])
        self.assertTrue(fz["zone2_local_loses_and_nucleation_wins"])
        self.assertTrue(fz["zone3_all_144_equal_count_pairs_lose"])
        self.assertTrue(fz["zone3_asymmetric_multiflash_wins"])
        self.assertTrue(fz["erlang2_zone2_local_loses"])
        self.assertTrue(fz["erlang2_multiflash_beats_metro"])

    def test_pillar1_pyramidal_breathing_wave_and_oeis_sequences(self) -> None:
        res = suite.run_pillar1_spinodal_cinema_and_chordal_suite()
        pyr = res["pyramidal_breathing_wave_theorem"]
        for row in pyr["n2_to_n6_equivalence"]:
            self.assertTrue(row["exact_set_equality"])
            self.assertEqual(row["asym_pareto_count"], row["expected_2_pow_n_minus_2"])
            self.assertEqual(row["sym_undirected_pareto_count"], 1)
        self.assertGreater(pyr["time_arrow_determinant_fast_blink"], 0.0)
        self.assertTrue(pyr["pyramidal_sum_strictly_beats_sawtooth_sum"])
        self.assertTrue(pyr["gradual_beats_steep_under_positive_det"])
        self.assertTrue(pyr["crescendo_beats_causal_hawkes_by_9pct"])
        self.assertTrue(pyr["interior_breathing_wave_wins_globally_under_working_mem"])

        c12 = res["chordal_c12_oeis_absent_sequences"]
        self.assertEqual(c12["P12_undir_3_to_7"], [1, 3, 12, 15, 131])
        self.assertEqual(c12["L12_pareto_3_to_8"], [1, 3, 8, 5, 16, 8])
        self.assertEqual(c12["D12_distinct_3_to_8"], [1, 3, 8, 31, 171, 729])
        self.assertTrue(c12["dual_engine_p12_match_3_to_6"])
        self.assertTrue(c12["dual_engine_l12_match_3_to_8"])
        self.assertTrue(c12["dual_engine_d12_match_3_to_8"])
        self.assertTrue(c12["zerosum_antagonism"]["c4_2e1_plus_e2_const_22"])
        self.assertTrue(c12["zerosum_antagonism"]["c5_e1_plus_e2_const_35"])

    def test_pillar2_pk_lst_and_silent_human_crowding_out(self) -> None:
        res = suite.run_pillar2_asymmetric_queue_and_ast_gate_suite()
        gap = res["pk_lst_vs_naive_gap"]
        self.assertTrue(gap["strict_hierarchy_holds"])
        self.assertLess(gap["merged_precision_asym"], gap["merged_precision_sym_flawed"])
        self.assertTrue(res["cv15_gamma_lst_exceeds_pade"])

        crowd = res["silent_human_crowding_out_regime"]
        self.assertGreater(crowd["raw_rho"], 1.0)
        self.assertEqual(crowd["pro11_predicted_yg"], 0.0)
        self.assertGreater(crowd["true_des_yg_per_day"], 0.15)
        self.assertLess(crowd["true_des_human_stay_rate"], 0.60)
        self.assertLess(crowd["true_des_mean_virtual_wait_days"], 10.0)
        self.assertTrue(res["optimal_gate_shift"]["asym_shifts_threshold_upward"])

    def test_pillar2_hardened_ast_pr_gate_adversarial_closure(self) -> None:
        res = suite.run_pillar2_asymmetric_queue_and_ast_gate_suite()
        gate = res["pr_gate_adversarial_audit"]
        self.assertEqual(gate["adv_slop_bypassed_on_pro11_gate"], 4)
        self.assertGreaterEqual(gate["adv01_pro11_score"], 0.90)
        self.assertEqual(gate["hardened_genuine_pass_count"], 3)
        self.assertEqual(gate["hardened_slop_reject_count"], 7)
        self.assertTrue(gate["hardened_total_accuracy_10_of_10"])

    def test_pillar3_arxiv_2611_33639_effort_beats_scale_and_egc(self) -> None:
        res = suite.run_pillar3_arxiv_2611_33639_nested_jury_suite()
        drift = res["label_audit_drift_v12_to_v24"]
        self.assertEqual(drift["gross_label_churn_patches"], 16)
        self.assertEqual(drift["gross_label_churn_pct"], 17.78)

        tbs = res["thinking_effort_beats_scale"]
        self.assertTrue(tbs["haiku_high_pareto_dominates_opus_low_v12"])
        self.assertTrue(tbs["sonnet_low_strictly_4d_dominates_opus_low_v12"])
        self.assertTrue(tbs["haiku_high_exec_matches_opus_low_cell_for_cell_at_5_68x_lower_cost"])
        self.assertTrue(tbs["haiku_high_matches_sonnet_high_cell_for_cell_v24_at_6_06x_lower_cost"])
        self.assertGreater(tbs["haiku_adhoc_falsification_rate"], 2.0 * tbs["opus_high_adhoc_falsification_rate"])
        self.assertTrue(tbs["selective_egc_beats_opus_high_recall_and_f1_at_40_8pct_lower_cost_v12"])

    def test_pillar3_guttman_rasch_nesting_and_reverse_condorcet(self) -> None:
        res = suite.run_pillar3_arxiv_2611_33639_nested_jury_suite()
        gr = res["guttman_rasch_cross_family_nesting"]
        self.assertEqual(gr["exact_zero_exception_subset_pair_count"], 11)
        rc = gr["reverse_condorcet_solo_veto"]
        self.assertEqual(rc["solo_1_vs_4_shell_tp_fp"], [5, 1])
        self.assertAlmostEqual(rc["solo_1_vs_4_precision"], 0.8333, places=4)
        self.assertTrue(rc["quorum_degrades_both_precision_and_recall"])


if __name__ == "__main__":
    unittest.main()
