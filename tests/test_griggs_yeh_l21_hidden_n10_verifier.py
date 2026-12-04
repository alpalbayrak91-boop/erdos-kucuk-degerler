"""Unit tests for Griggs-Yeh (1992) L(2,1) Universal Greedy Verifier & n=10 Hidden Obstruction."""

from __future__ import annotations

import unittest

from tools.griggs_yeh_l21_hidden_n10_verifier import (
    T10_ADJ,
    color_tree_griggs_yeh,
    griggs_yeh_l21_type2_obstruction_gate_bps,
    is_valid_l21,
    verify_t10_hidden_obstruction,
)


class TestGriggsYehL21HiddenN10(unittest.TestCase):
    """Verify Griggs-Yeh upper bound construction and T_10 hidden obstruction."""

    def test_t10_hidden_obstruction_exact(self) -> None:
        res = verify_t10_hidden_obstruction()
        self.assertEqual(res["n"], 10)
        self.assertEqual(res["delta"], 3)
        self.assertEqual(res["majors"], [0, 2, 6])
        self.assertFalse(res["has_local_p3_major"])
        self.assertFalse(res["has_local_3_major_neighbors"])
        self.assertFalse(res["span4_feasible"])
        self.assertTrue(res["griggs_yeh_valid"])
        self.assertEqual(res["griggs_yeh_span"], 5)
        self.assertEqual(res["exact_lambda_t10"], 5)

    def test_griggs_yeh_greedy_on_diverse_trees(self) -> None:
        # Star K_{1,5} (Delta=5 -> span <= 7)
        star6 = [[1, 2, 3, 4, 5], [0], [0], [0], [0], [0]]
        cols, span = color_tree_griggs_yeh(star6, root=0)
        self.assertEqual(span, 7)
        self.assertTrue(is_valid_l21(star6, cols, span))

        # Complete binary tree of depth 3 (15 vertices, Delta=3 -> span <= 5)
        bin15 = [[] for _ in range(15)]
        for i in range(7):
            for ch in (2 * i + 1, 2 * i + 2):
                bin15[i].append(ch)
                bin15[ch].append(i)
        cols_b, span_b = color_tree_griggs_yeh(bin15, root=0)
        self.assertEqual(span_b, 5)
        self.assertTrue(is_valid_l21(bin15, cols_b, span_b))

        # T_10 rooted at every possible vertex 0..9
        for r in range(10):
            c_r, s_r = color_tree_griggs_yeh(T10_ADJ, root=r)
            self.assertEqual(s_r, 5)
            self.assertTrue(is_valid_l21(T10_ADJ, c_r, s_r))

    def test_supermodular_gate(self) -> None:
        self.assertEqual(griggs_yeh_l21_type2_obstruction_gate_bps(3, 3, 2, 1), 10000)
        self.assertLess(
            griggs_yeh_l21_type2_obstruction_gate_bps(3, 2, 1, 1),
            griggs_yeh_l21_type2_obstruction_gate_bps(3, 3, 2, 1),
        )
        self.assertEqual(griggs_yeh_l21_type2_obstruction_gate_bps(2, 0, 0, 0), 0)


if __name__ == "__main__":
    unittest.main()
