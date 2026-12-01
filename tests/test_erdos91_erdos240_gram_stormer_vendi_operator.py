#!/usr/bin/env python3
"""Unit tests for Erdos #91, Erdos #240, and Residual-Edit Vendi AST Operator."""

import unittest
from tools.erdos91_erdos240_gram_stormer_vendi_operator import (
    audit_erdos91_four_point_configurations,
    compute_p_smooth_gaps,
    evaluate_ast_operator_vendi_ablation,
    generate_p_smooth_sequence,
    regular_3_simplex_gram_det,
    run_all_verifications,
)


class TestErdos91Erdos240GramStormerVendiOperator(unittest.TestCase):
    def test_erdos91_gram_obstruction_and_unit_square_optimality(self) -> None:
        res = audit_erdos91_four_point_configurations()
        self.assertEqual(res["unit_square_card"], 4)
        self.assertEqual(res["unit_square_distinct_distances_count"], 2)
        self.assertEqual(res["diamond_distinct_distances_count"], 2)
        self.assertEqual(res["minimal_distinct_distances_r2_n4"], 2)
        self.assertLessEqual(float(res["planar_gram_det_unit_square"]), 1e-12)
        self.assertAlmostEqual(float(res["equilateral_4clique_gram_obstruction_r1"]), 2.0, places=9)
        self.assertAlmostEqual(regular_3_simplex_gram_det(2.0), 2.0 * (2.0 ** 6), places=7)

    def test_erdos240_singleton_prime_power_gaps(self) -> None:
        for p in (2, 3, 5):
            seq = generate_p_smooth_sequence([p], 10)
            self.assertEqual(seq, [p ** i for i in range(10)])
            info = compute_p_smooth_gaps([p], 8)
            self.assertEqual(info["first_16_gaps"], [(p ** i) * (p - 1) for i in range(8)])

    def test_erdos240_3smooth_oeis_a003586_and_a061987_stormer(self) -> None:
        info = compute_p_smooth_gaps([2, 3], 200)
        expected_a003586 = [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48]
        expected_a061987 = [1, 1, 1, 2, 2, 1, 3, 4, 2, 6, 3, 5, 4, 12, 6, 10]
        self.assertEqual(info["first_15_terms"], expected_a003586)
        self.assertEqual(info["first_16_gaps"], expected_a061987)
        # Stormer's theorem: last gap=1 in 3-smooth numbers is (8, 9); last gap=2 is (24, 27? no, 8-6=2, 18-16=2, 27-25 not 3-smooth -> (16, 18))
        self.assertEqual(info["last_gap_1_pair"], (8, 9))
        self.assertEqual(info["last_gap_2_pair"], (16, 18))
        self.assertGreater(int(info["min_gap_tail_quarter"]), 100)

    def test_erdos240_5smooth_stormer_bound(self) -> None:
        info = compute_p_smooth_gaps([2, 3, 5], 500)
        # Lehmer/Stormer: largest consecutive 5-smooth pair with difference 1 is (80, 81)
        self.assertEqual(info["last_gap_1_pair"], (80, 81))
        self.assertGreater(int(info["min_gap_tail_quarter"]), 50)

    def test_vendi_ast_operator_residual_centering_above_3(self) -> None:
        ab = evaluate_ast_operator_vendi_ablation()
        self.assertEqual(ab["operator_count"], 6)
        self.assertLess(float(ab["uncentered_wl2_vs1"]), 2.5)
        self.assertGreaterEqual(float(ab["residual_l2_centered_vs1"]), 3.0)
        self.assertGreaterEqual(float(ab["residual_l2_centered_vs2"]), 3.0)
        self.assertTrue(ab["passes_konu4_vendi_threshold_3_0"])

    def test_zero_ascii36_and_receipt_determinism(self) -> None:
        r1 = run_all_verifications()
        r2 = run_all_verifications()
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        with open("tools/erdos91_erdos240_gram_stormer_vendi_operator.py", "r", encoding="utf-8") as f:
            self.assertNotIn(chr(36), f.read())


if __name__ == "__main__":
    unittest.main()
