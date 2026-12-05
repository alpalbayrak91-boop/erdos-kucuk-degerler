"""Unit tests for tools/verify_erdos872_minimax.py."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.verify_erdos872_minimax import (
    ISSUE708_L_1_30,
    ISSUE708_S_1_30,
    build_divisibility_graph,
    build_graph_from_edges,
    check_general_graph_inequality,
    compute_erdos872_range,
    solve_minimax_raw,
    solve_minimax_reduced,
)


class TestErdos872Minimax(unittest.TestCase):
    def test_raw_vs_reduced_1_to_18(self) -> None:
        for n in range(1, 19):
            m, adj = build_divisibility_graph(n)
            self.assertEqual(
                solve_minimax_raw(m, adj),
                solve_minimax_reduced(m, adj),
                f"Raw vs reduced mismatch at n={n}",
            )

    def test_issue708_exact_1_to_35(self) -> None:
        res = compute_erdos872_range(max_n=35, raw_check_max_n=18)
        self.assertEqual(res["raw_mismatches"], [])
        self.assertTrue(res["issue708_L_1_30_match"])
        self.assertTrue(res["issue708_S_1_30_match"])
        self.assertEqual(res["L"][:30], ISSUE708_L_1_30)
        self.assertEqual(res["S"][:30], ISSUE708_S_1_30)
        self.assertEqual(res["L"][30:35], [14, 14, 14, 14, 15])
        self.assertEqual(res["S"][30:35], [12, 12, 12, 12, 12])

    def test_clique_component_is_one_move(self) -> None:
        for k in range(1, 9):
            edges = [(i, j) for i in range(k) for j in range(i + 1, k)]
            adj = build_graph_from_edges(k, edges)
            self.assertEqual(solve_minimax_raw(k, adj), (1, 1))
            self.assertEqual(solve_minimax_reduced(k, adj), (1, 1))

    def test_isolated_pair_plus_two_invariant(self) -> None:
        # Base graph: P_4 on 0-1-2-3 plus 2 isolated vertices 4, 5
        base_edges = [(0, 1), (1, 2), (2, 3)]
        base_adj = build_graph_from_edges(4, base_edges)
        ext_adj = build_graph_from_edges(6, base_edges)
        lb, sb = solve_minimax_raw(4, base_adj)
        le, se = solve_minimax_raw(6, ext_adj)
        self.assertEqual((le, se), (lb + 2, sb + 2))
        self.assertEqual(solve_minimax_reduced(6, ext_adj), (lb + 2, sb + 2))

    def test_c6_counterexample_to_L_ge_S(self) -> None:
        c6_edges = [(i, (i + 1) % 6) for i in range(6)]
        c6_adj = build_graph_from_edges(6, c6_edges)
        self.assertEqual(solve_minimax_raw(6, c6_adj), (2, 3))
        self.assertEqual(solve_minimax_reduced(6, c6_adj), (2, 3))

        gen = check_general_graph_inequality(max_vertices=6)
        for nv in range(1, 6):
            self.assertEqual(gen["counts_by_n"][nv]["L_lt_S"], 0)
        self.assertEqual(gen["counts_by_n"][6]["L_lt_S"], 60)
        self.assertEqual(gen["smallest_counterexample"]["L"], 2)
        self.assertEqual(gen["smallest_counterexample"]["S"], 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
