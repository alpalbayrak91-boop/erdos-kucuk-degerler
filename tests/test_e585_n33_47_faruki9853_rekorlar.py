#!/usr/bin/env python3
"""Unit tests for Erdos Problem 585 n in {33, 41, 42, 43, 47} witnesses (DALGA-E585-120317-faruki9853)."""
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))

from e585_n33_47_faruki9853_rekorlar import (
    CHAMPION_WITNESSES,
    INITIAL_LIVE_BASELINES,
    audit_skeleton_invariants,
    dec_graph6,
    four_regular_subgraph,
)


class TestErdos585Faruki9853Records(unittest.TestCase):
    def test_structural_invariants_and_gains(self) -> None:
        best_by_n = {}
        seen_g6 = set()
        for n_exp, m_exp, g6, _ in CHAMPION_WITNESSES:
            self.assertNotIn(g6, seen_g6)
            seen_g6.add(g6)
            info = audit_skeleton_invariants(n_exp, m_exp, g6)
            self.assertGreater(m_exp, INITIAL_LIVE_BASELINES[n_exp])
            self.assertGreaterEqual(info["girth_r_minus_w"], 5)
            best_by_n[n_exp] = max(best_by_n.get(n_exp, 0), m_exp)
        self.assertEqual(sorted(best_by_n.keys()), [33, 41, 42, 43, 47])
        self.assertEqual(best_by_n[33], 131)
        self.assertEqual(best_by_n[41], 169)
        self.assertEqual(best_by_n[42], 173)
        self.assertEqual(best_by_n[43], 176)
        self.assertEqual(best_by_n[47], 192)
        total_gain = sum(best_by_n[k] - INITIAL_LIVE_BASELINES[k] for k in best_by_n)
        self.assertEqual(total_gain, 14)

    def test_milp_self_test_and_n33_smoke(self) -> None:
        try:
            import scipy  # noqa: F401
        except ImportError:
            self.skipTest("scipy not installed")
        self.assertEqual(four_regular_subgraph(*dec_graph6("D~{")), [0, 1, 2, 3, 4])
        self.assertIsNone(four_regular_subgraph(*dec_graph6("D~w")))
        _, _, g6_33, _ = CHAMPION_WITNESSES[0]
        self.assertIsNone(four_regular_subgraph(*dec_graph6(g6_33)))


if __name__ == "__main__":
    unittest.main()
