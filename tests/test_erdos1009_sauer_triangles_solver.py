#!/usr/bin/env python3
"""Unit tests for Erdos Problem 1009 Sauer Graph Edge-Disjoint Triangle Packing."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import erdos1009_sauer_triangles_solver as solver


class TestErdos1009SauerSolver(unittest.TestCase):
    def test_edge_count_and_sharp_packings(self) -> None:
        rep = solver.build_report(12)
        for row in rep["sauer_table"]:
            self.assertEqual(row["edges"], row["formula_edges"])
            self.assertTrue(row["verified_edge_disjoint"])
            self.assertLessEqual(row["explicit_packing_size"], row["sauer_upper_bound"])
            if row["r"] >= 4:
                self.assertEqual(row["explicit_packing_size"], row["sauer_upper_bound"])


if __name__ == "__main__":
    unittest.main()
