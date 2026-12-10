#!/usr/bin/env python3
import ast
import unittest
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import erdos97_cut_matrix_extremal_and_lrat_verifier as v

class TestErdos97CutMatrixAndLean(unittest.TestCase):
    def test_12_matrix_acute_basis_and_omitted_5(self) -> None:
        basis = v.minimal_1entry_acute_basis()
        self.assertEqual(len(basis), 12)
        agg7 = [v.S2, v.G_AGG, v.H_AGG, v.C_AGG, v.C1_AGG, v.C2_AGG, v.C3_AGG]
        omitted = [m for m in basis if not any(v.contains_pattern(m, p) for p in agg7)]
        self.assertEqual(len(omitted), 5)
        self.assertIn(v.J3_MINUS, omitted)

    def test_exact_counts_n1_to_n4_and_d7_breakaway(self) -> None:
        agg_pf = [v.S2, v.G_AGG, v.H_AGG, v.C_AGG, v.C1_AGG, v.C2_AGG, v.C3_AGG] + [
            v.make_staircase_s(k) for k in range(2, 5)
        ] + [v.make_staircase_t(k) for k in range(2, 5)]
        full_1ac = v.minimal_1entry_acute_basis() + [
            v.make_staircase_s(k) for k in range(2, 5)
        ] + [v.make_staircase_t(k) for k in range(2, 5)]
        self.assertEqual([v.count_avoiding_square(n, agg_pf) for n in range(1, 5)], [2, 15, 328, 16150])
        self.assertEqual([v.count_avoiding_square(n, full_1ac) for n in range(1, 5)], [2, 15, 327, 15804])
        self.assertEqual(v.verify_int_distance_like(v.D7_INT_WITNESS, 60), 19)

    def test_cut20_witness_and_pure_rup_lrat_engine(self) -> None:
        m10 = tuple(tuple(int(ch) for ch in row) for row in v.CUT20_10X10_WITNESS)
        for r in range(10):
            self.assertEqual(sum(m10[r]), 3)
            self.assertEqual(sum(m10[i][r] for i in range(10)), 3)
        full_1ac_10 = v.minimal_1entry_acute_basis() + [v.make_staircase_s(3), v.make_staircase_t(3), v.make_staircase_s(4), v.make_staircase_t(4)]
        for p in full_1ac_10:
            self.assertFalse(v.contains_pattern(m10, p))
        cls = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        lrat = ["5 2 0 1 2 0", "6 0 3 4 5 0"]
        self.assertEqual(v.verify_pure_rup_lrat(cls, lrat), 2)

    def test_zero_assert_and_zero_chr36_hygiene(self) -> None:
        ver_path = ROOT / "tools" / "erdos97_cut_matrix_extremal_and_lrat_verifier.py"
        src = ver_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0)

if __name__ == "__main__":
    unittest.main()
