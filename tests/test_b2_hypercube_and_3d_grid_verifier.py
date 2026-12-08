#!/usr/bin/env python3
"""Unit tests for hypercube Q_d and 3D grid 2-neighbor bootstrap burning verifier."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS_DIR))
import b2_hypercube_and_3d_grid_verifier as mod


class TestB2HypercubeAnd3DGrid(unittest.TestCase):
    def test_all_certified_witnesses_simulate_full_burn(self) -> None:
        rep = mod.verify_all_witnesses()
        self.assertEqual(rep["hypercubes"]["Q_5"]["rounds"], 7)
        self.assertEqual(rep["hypercubes"]["Q_6"]["rounds"], 8)
        self.assertEqual(rep["hypercubes"]["Q_7"]["rounds"], 9)
        self.assertEqual(rep["grid3d_p33n"]["P_3xP_3xP_3"]["rounds"], 7)
        self.assertEqual(rep["grid3d_p33n"]["P_3xP_3xP_4"]["rounds"], 7)
        self.assertEqual(rep["grid3d_p33n"]["P_3xP_3xP_5"]["rounds"], 8)

    def test_exact_unsat_lower_bounds_q1_to_q5_and_p333(self) -> None:
        for d, t_unsat in [(1, 1), (2, 2), (3, 3), (4, 4), (5, 6)]:
            adj = mod.hypercube_adj(d)
            sym2 = {(1 << w) - 1 for w in range(d + 1)}
            sat, _, _ = mod.solve_b2_sat(adj, t_unsat, {0}, sym2)
            self.assertFalse(sat, f"Expected Q_{d} T={t_unsat} UNSAT")
        adj333 = mod.grid3d_adj(3, 3, 3)
        sym333 = {(x * 3 + y) * 3 + z for x in range(2) for y in range(2) for z in range(2) if x <= y <= z}
        sat, _, _ = mod.solve_b2_sat(adj333, 6, sym333)
        self.assertFalse(sat, "Expected P_3xP_3xP_3 T=6 UNSAT")

    def test_zero_chr36_hygiene(self) -> None:
        src = Path(mod.__file__).read_bytes()
        self.assertEqual(src.count(bytes([36])), 0)


if __name__ == "__main__":
    unittest.main()
