#!/usr/bin/env python3
"""Unit test suite for `erdos_1070_1083_1097_dual_solver_20261220.py` (`python3 -O` safe, zero `assert` keyword)."""
from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from erdos_1070_1083_1097_dual_solver_20261220 import run_all_gundem01_solvers  # noqa: E402


class TestErdos1070_1083_1097(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rep = run_all_gundem01_solvers()

    def test_01_ast_hygiene_zero_assert_and_zero_currency_symbol(self) -> None:
        for p in (
            ROOT_DIR / "erdos_1070_1083_1097_dual_solver_20261220.py",
            pathlib.Path(__file__).resolve(),
        ):
            src = p.read_text(encoding="utf-8")
            tree = ast.parse(src)
            self.assertEqual(sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert)), 0)
            self.assertNotIn(chr(36), src)

    def test_02_erdos_1070_unit_distance_independence(self) -> None:
        r = self.rep["erdos_1070"]
        self.assertEqual(r["values"], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3])
        self.assertEqual(r["moser_spindle_n7_edges"], 11)
        self.assertTrue(r["n8_all_candidates_collision_refuted"])

    def test_03_erdos_1083_r3_distinct_distances(self) -> None:
        r = self.rep["erdos_1083"]
        self.assertEqual(r["values"], [0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4])
        self.assertEqual(r["einhorn_schoenberg_cayley_menger_proof"]["realizable_7pt_extensions"], 0)

    def test_04_erdos_1097_3ap_common_differences(self) -> None:
        r = self.rep["erdos_1097"]
        self.assertEqual(r["g_pos_values"], [0, 0, 1, 2, 3, 4, 6, 8])
        self.assertEqual(r["g_lean_nonzero_values"], [0, 0, 2, 4, 6, 8, 12, 16])
        self.assertGreaterEqual(r["n9_lower_bound_g_pos"], 10)


if __name__ == "__main__":
    unittest.main()
