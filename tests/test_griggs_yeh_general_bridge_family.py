"""Unit tests for the universal D >= 3 hidden bridge-obstruction tree family T_D (n = D^2 + 1)."""

from __future__ import annotations

import unittest

from tools.griggs_yeh_general_bridge_family import (
    build_td_hidden_tree,
    griggs_yeh_general_d_bridge_obstruction_gate_bps,
    verify_td_family,
)


class TestGriggsYehGeneralBridgeFamily(unittest.TestCase):
    """Verify T_D (n = D^2 + 1) hidden Type-2 tree family invariants for D = 3..10."""

    def test_td_family_invariants_d3_to_d10(self) -> None:
        rows = verify_td_family(3, 10)
        self.assertEqual(len(rows), 8)
        self.assertEqual([r["n"] for r in rows], [10, 17, 26, 37, 50, 65, 82, 101])
        for r in rows:
            D = r["D"]
            self.assertEqual(r["n"], D * D + 1)
            self.assertTrue(r["is_tree_edge_count"])
            self.assertEqual(r["delta"], D)
            self.assertEqual(r["major_count"], D)
            self.assertEqual(r["adjacent_major_pairs"], 0)
            self.assertEqual(r["max_major_neighbors_per_vertex"], 2)
            self.assertTrue(r["escapes_local_obstructions"])
            self.assertEqual(r["griggs_yeh_span"], D + 2)
            self.assertTrue(r["griggs_yeh_valid"])
        # Exhaustive span-(D+1) infeasibility verified for D=3 (T_10) and D=4 (T_17)
        self.assertFalse(rows[0]["span_D_plus_1_feasible_exhaustive"])
        self.assertFalse(rows[1]["span_D_plus_1_feasible_exhaustive"])

    def test_invalid_d_raises(self) -> None:
        with self.assertRaises(ValueError):
            build_td_hidden_tree(2)

    def test_general_d_gate_bps(self) -> None:
        self.assertEqual(griggs_yeh_general_d_bridge_obstruction_gate_bps(3, 2, 0, 1), 8000)
        self.assertEqual(griggs_yeh_general_d_bridge_obstruction_gate_bps(4, 3, 0, 1), 8500)
        self.assertEqual(griggs_yeh_general_d_bridge_obstruction_gate_bps(6, 6, 0, 1), 10000)
        self.assertEqual(griggs_yeh_general_d_bridge_obstruction_gate_bps(4, 2, 0, 1), 0)
        self.assertEqual(griggs_yeh_general_d_bridge_obstruction_gate_bps(4, 3, 1, 1), 0)


if __name__ == "__main__":
    unittest.main()
