#!/usr/bin/env python3
"""Unit tests for Erdos Problem 585 intermediate-n (54..62, 74..77) record witnesses."""
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))
sys.path.insert(0, os.path.dirname(__file__))

from e585_ara_n_54_62_74_77_rekorlar import (
    CHAMPION_WITNESSES,
    LIVE_TABLE_BASELINES,
    audit_skeleton_invariants,
    dec_graph6,
    verify_milp_four_regular,
)


class TestErdos585IntermediateRecords(unittest.TestCase):
    def test_all_13_targets_covered_and_beat_live_table(self) -> None:
        covered_ns = [row[0] for row in CHAMPION_WITNESSES]
        self.assertEqual(
            covered_ns,
            [54, 55, 56, 57, 58, 59, 60, 61, 62, 74, 75, 76, 77],
        )
        total_gain = 0
        for n_exp, m_exp, g6, _ in CHAMPION_WITNESSES:
            info = audit_skeleton_invariants(n_exp, m_exp, g6)
            self.assertGreater(m_exp, LIVE_TABLE_BASELINES[n_exp])
            self.assertGreaterEqual(info["girth_r_minus_w"], 5)
            total_gain += info["gain"]
        self.assertEqual(total_gain, 114)

    def test_milp_self_test_k5_and_k5_minus_edge(self) -> None:
        try:
            import scipy  # noqa: F401
        except ImportError:
            self.skipTest("scipy not installed in minimal test environment")
        n1, e1 = dec_graph6("D~{")
        self.assertEqual((n1, len(e1)), (5, 10))
        self.assertEqual(verify_milp_four_regular(n1, e1), [0, 1, 2, 3, 4])

        n2, e2 = dec_graph6("D~w")
        self.assertEqual((n2, len(e2)), (5, 9))
        self.assertIsNone(verify_milp_four_regular(n2, e2))


if __name__ == "__main__":
    unittest.main()
