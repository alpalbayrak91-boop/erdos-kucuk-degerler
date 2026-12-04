"""Unit tests for KONU-12 Sachs(4k+1) Generalized Petersen Bipolar Ribbon-Winding."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.konu12_sachs_gp_bipolar_winding import (
    EXPECTED_K_MIN_J1_TO_20,
    build_verification_report,
    lift_quotient_coloring_to_sachs,
    petersen_sachs21_tree_profile,
    solve_quotient_backtrack,
    solve_ribbon_dp,
    verify_concrete_gp_embedding,
    verify_sachs_self_complementary,
)


class TestKonu12SachsGpBipolarWinding(unittest.TestCase):
    def test_sachs_self_complementary_k1_to_6(self) -> None:
        for k in range(1, 7):
            self.assertTrue(verify_sachs_self_complementary(k))

    def test_petersen_sachs21_tree_exhaustion_1106_nodes(self) -> None:
        layers, total = petersen_sachs21_tree_profile()
        self.assertEqual(layers, [5, 12, 28, 64, 72, 162, 338, 328, 96, 0])
        self.assertEqual(total, 1106)

    def test_dual_solver_parity_and_non_monotonic_drop_m9_to_m11(self) -> None:
        for j, m in enumerate((3, 5, 7, 9, 11, 13, 15), start=1):
            k_bt, col = solve_quotient_backtrack(m, 2)
            k_dp = solve_ribbon_dp(m)
            self.assertEqual(k_bt, k_dp)
            self.assertEqual(k_bt, EXPECTED_K_MIN_J1_TO_20[j - 1])
            emb = lift_quotient_coloring_to_sachs(col, k_bt)
            self.assertTrue(verify_concrete_gp_embedding(m, 2, k_bt, emb))
        self.assertEqual(EXPECTED_K_MIN_J1_TO_20[3], 9)
        self.assertEqual(EXPECTED_K_MIN_J1_TO_20[4], 6)

    def test_full_j1_to_12_report_and_kural3_clean(self) -> None:
        rep = build_verification_report(12)
        self.assertEqual(
            tuple(rep["k_min_gp_2j_plus_1_2"]),
            EXPECTED_K_MIN_J1_TO_20[:12],
        )
        for rel in (
            "tools/konu12_sachs_gp_bipolar_winding.py",
            "tests/test_konu12_sachs_gp_bipolar_winding.py",
        ):
            raw = (ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0)


if __name__ == "__main__":
    unittest.main()
