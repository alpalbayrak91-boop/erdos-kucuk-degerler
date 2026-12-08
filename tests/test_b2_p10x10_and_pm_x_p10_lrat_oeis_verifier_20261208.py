#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for b2_p10x10_and_pm_x_p10_lrat_oeis_verifier_20261208.py (chr(36)==0, ast.Assert==0)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import b2_p10x10_and_pm_x_p10_lrat_oeis_verifier_20261208 as ver  # noqa: E402


class TestB2P10x10AndPmXP10LratOeisVerifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = ver.run_all_verifications(write_json=True, full_p10_lrat=False)

    def test_all_verified_and_zero_chr36(self) -> None:
        self.assertTrue(self.report["all_verified"])
        for info in self.report["hygiene_and_sha256"].values():
            self.assertEqual(info["chr36_count"], 0)
            self.assertEqual(info["ast_assert_count"], 0)

    def test_p10xp10_exact14_and_three_d4_witnesses(self) -> None:
        p10 = self.report["p10xp10_closure"]
        self.assertEqual(p10["exact_b2"], 14)
        self.assertEqual(p10["t13_unsat_pure_rup_lrat"]["rat_steps"], 0)
        self.assertEqual(p10["t13_unsat_pure_rup_lrat"]["add_steps"], 123681)
        self.assertEqual(len(p10["t14_nonisomorphic_d4_witnesses"]), 3)

    def test_pm_x_p10_exact_m1_to_7_pure_rup_lrat_and_bands(self) -> None:
        col = self.report["pm_x_p10_column_m1_to_10"]
        expected_exact = {1: 6, 2: 8, 3: 9, 4: 10, 5: 11, 6: 11, 7: 12, 10: 14}
        for m, val in expected_exact.items():
            self.assertEqual(col[f"P_{m}xP_10"]["exact_b2"], val)
            self.assertEqual(col[f"P_{m}xP_10"]["pure_rup_lrat_certificate"]["rat_steps"], 0)
        self.assertEqual(col["P_8xP_10"]["proved_band"], [12, 13])
        self.assertEqual(col["P_9xP_10"]["proved_band"], [13, 14])

    def test_oeis_isolation_a080036_and_novel_column(self) -> None:
        oeis = self.report["oeis_audit"]
        self.assertEqual(oeis["square_diagonal_b2_Pn_x_Pn_n1_to_10"]["exact_terms"], [1, 3, 5, 6, 8, 9, 10, 12, 13, 14])
        self.assertEqual(oeis["square_diagonal_b2_Pn_x_Pn_n1_to_10"]["unique_match"], "A080036")
        self.assertEqual(oeis["column_series_b2_Pm_x_P10"]["m1_to_7_prefix_6_8_9_10_11_11_12_matches_count"], 0)


if __name__ == "__main__":
    unittest.main()
