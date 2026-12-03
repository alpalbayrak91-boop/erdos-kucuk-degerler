"""Unit tests for Erdos #214, #232, and #210 Lean Target Selection & Deductive Reduction Verifier."""

from __future__ import annotations

import json
import unittest

from tools.erdos214_232_210_target_selector import (
    OEIS_A003035_EXACT,
    compute_erdos232_croft_and_hexagonal_bounds,
    erdos214_232_210_target_selection_gate_bps,
    evaluate_three_candidates,
    format_single_line_json_rows,
    verify_erdos210_ordinary_line_bounds,
    verify_erdos214_unit_square_and_reductions,
)


class TestErdos214_232_210TargetSelector(unittest.TestCase):
    """Verify quantitative invariants for Erdos #214, #232, and #210 target selection."""

    def test_erdos214_unit_square_and_reductions(self) -> None:
        res = verify_erdos214_unit_square_and_reductions()
        self.assertTrue(res["unit_square_injective"])
        self.assertEqual(res["unit_edge_count"], 4)
        self.assertEqual(res["diagonal_sq_dist_2_count"], 2)
        self.assertEqual(res["total_sorries"], 6)
        self.assertEqual(len(res["root_sorries"]), 2)
        self.assertEqual(len(res["follower_sorries"]), 4)

    def test_erdos232_croft_and_hexagonal_bounds(self) -> None:
        res = compute_erdos232_croft_and_hexagonal_bounds(grid_steps=10000)
        self.assertAlmostEqual(res["hexagonal_lower_bound"], 0.22672492, places=6)
        self.assertTrue(res["croft_exceeds_target"])
        self.assertGreater(res["croft_optimal_density"], 0.22936)
        self.assertLess(res["croft_optimal_density"], 0.22937)
        self.assertLess(res["croft_optimal_density"], res["acmvz_upper_bound"])
        self.assertLess(res["acmvz_upper_bound"], res["moser_upper_bound"])

    def test_erdos210_ordinary_line_bounds(self) -> None:
        res = verify_erdos210_ordinary_line_bounds()
        self.assertTrue(res["kelly_moser_all_valid"])
        self.assertTrue(res["kelly_moser_tight_at_n7"])
        self.assertTrue(res["csima_sawyer_all_valid"])
        self.assertTrue(res["csima_sawyer_tight_at_n13"])
        self.assertEqual(res["boroczky_even_half_attained_n"], [6, 8, 10, 12, 14])
        self.assertEqual(OEIS_A003035_EXACT[7], 3)
        self.assertEqual(OEIS_A003035_EXACT[13], 6)

    def test_candidate_ranking_and_single_line_json(self) -> None:
        candidates = evaluate_three_candidates()
        self.assertEqual(len(candidates), 3)
        self.assertEqual([c.problem_id for c in candidates], [214, 210, 232])
        self.assertGreater(candidates[0].priority_score_bps, candidates[1].priority_score_bps)
        self.assertGreater(candidates[1].priority_score_bps, candidates[2].priority_score_bps)

        rows = format_single_line_json_rows()
        self.assertEqual(len(rows), 3)
        for row in rows:
            self.assertNotIn("\n", row)
            parsed = json.loads(row)
            self.assertIn("problem_id", parsed)
            self.assertIn("priority_score_bps", parsed)

    def test_supermodular_gate_monotonicity(self) -> None:
        low = erdos214_232_210_target_selection_gate_bps(1, 1, 1, 0)
        mid = erdos214_232_210_target_selection_gate_bps(3, 2, 1, 1)
        high = erdos214_232_210_target_selection_gate_bps(5, 4, 1, 1)
        self.assertLess(low, mid)
        self.assertLess(mid, high)
        self.assertEqual(high, 10000)


if __name__ == "__main__":
    unittest.main()
