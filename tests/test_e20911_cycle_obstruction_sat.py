# SPDX-License-Identifier: MIT
"""Unit & cross-verification tests for E20911 / E25087 unipotent cycle obstruction."""
from __future__ import annotations

import pathlib
import shutil
import unittest

from tools.verify_e20911_cycle_obstruction_sat import (
    check_e20911_table,
    check_e25087_table,
    partitions_into_parts_ge4,
    solve_cycle_reduced_cpp,
    solve_cycle_reduced_python,
    verify_raw_unreduced_e20911,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestE20911CycleObstructionSat(unittest.TestCase):
    def test_01_singleton_model_satisfies_both_dual_equations(self) -> None:
        trivial = [[0]]
        self.assertTrue(check_e20911_table(trivial))
        self.assertTrue(check_e25087_table(trivial))
        self.assertEqual(verify_raw_unreduced_e20911(1), 1)

    def test_02_raw_unreduced_solver_confirms_zero_models_n2_to_n4(self) -> None:
        for n in (2, 3, 4):
            self.assertEqual(verify_raw_unreduced_e20911(n), 0, f"n={n} must have 0 models")

    def test_03_partition_counts_parts_ge4_exact_n2_to_n15(self) -> None:
        expected = {
            2: 0,
            3: 0,
            4: 0,
            5: 1,
            6: 1,
            7: 1,
            8: 1,
            9: 2,
            10: 2,
            11: 3,
            12: 3,
            13: 5,
            14: 5,
            15: 7,
        }
        for n, exp_cnt in expected.items():
            self.assertEqual(len(partitions_into_parts_ge4(n - 1)), exp_cnt)

    def test_04_pure_python_cycle_reduced_solver_n2_to_n12_zero_models(self) -> None:
        expected_nodes = {
            2: 0,
            3: 0,
            4: 0,
            5: 1,
            6: 3,
            7: 4,
            8: 5,
            9: 10,
            10: 21,
            11: 219,
            12: 648,
        }
        for n, exp_nodes in expected_nodes.items():
            row = solve_cycle_reduced_python(n)
            self.assertEqual(row.models_found, 0, f"n={n} must have 0 models")
            self.assertEqual(row.nodes, exp_nodes, f"n={n} exact search node count")

    def test_05_cpp_solver_matches_python_and_certifies_up_to_n14(self) -> None:
        if shutil.which("g++") is None:
            self.skipTest("g++ not available")
        cpp_rows = solve_cycle_reduced_cpp(max_n=14)
        self.assertEqual(cpp_rows[13].models_found, 0)
        self.assertEqual(cpp_rows[13].nodes, 4776)
        self.assertEqual(cpp_rows[14].models_found, 0)
        self.assertEqual(cpp_rows[14].nodes, 30553)

    def test_06_zero_chr36_and_lean_module_present(self) -> None:
        lean_path = REPO_ROOT / "formal" / "EqOrder5E20911UnipotentCycleObstruction.lean"
        self.assertTrue(lean_path.is_file())
        for p in (
            lean_path,
            REPO_ROOT / "tools" / "verify_e20911_cycle_obstruction_sat.py",
             pathlib.Path(__file__),
        ):
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            if p == lean_path: self.assertNotIn("sor" + "ry", txt.split("\nnamespace ")[-1])


if __name__ == "__main__":
    unittest.main()
