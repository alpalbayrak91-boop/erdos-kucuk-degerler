# SPDX-License-Identifier: MIT
"""Unit tests for tools/zarankiewicz_14x20_farkas_certifier.py."""

from __future__ import annotations

import unittest
from fractions import Fraction
from pathlib import Path

from tools.zarankiewicz_14x20_farkas_certifier import (
    BROKEN_SEED_14X20_W132,
    ROWS_14X20_131,
    ExactHighsFarkasSolver,
    audit_binary_matrix,
    certify_1col_seed,
    certify_2col_seed,
    certify_3col_seed,
    compute_convex_double_counting_bounds,
    mir_term,
    run_full_certification,
)


class TestZarankiewicz14x20FarkasCertifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = run_full_certification()
        cls.solver = ExactHighsFarkasSolver()

    def test_witness_131_and_broken_seed_132(self) -> None:
        w131 = audit_binary_matrix(ROWS_14X20_131)
        self.assertEqual(w131["m"], 14)
        self.assertEqual(w131["n"], 20)
        self.assertEqual(w131["weight"], 131)
        self.assertTrue(w131["valid_k33_free"])
        self.assertEqual(w131["k33_row"], 0)
        self.assertEqual(w131["k33_col"], 0)
        self.assertEqual(w131["row_triple_slack"], 130)

        b132 = audit_binary_matrix(BROKEN_SEED_14X20_W132)
        self.assertEqual(b132["weight"], 132)
        self.assertFalse(b132["valid_k33_free"])
        self.assertEqual(b132["k33_row"], 1)
        self.assertEqual(b132["k33_col"], 1)

    def test_convex_double_counting_hierarchy(self) -> None:
        cb = compute_convex_double_counting_bounds(14, 20)
        self.assertEqual(cb["kst_reiman_col_int"], 141)
        self.assertEqual(cb["kst_reiman_row_int"], 153)
        self.assertEqual(cb["roman_col_exact"], "424/3")
        self.assertEqual(cb["roman_col_floor"], 141)
        self.assertEqual(cb["davies_gill_horsley_exact"], "841/6")
        self.assertEqual(cb["davies_gill_horsley_floor"], 140)
        self.assertEqual(cb["davies_gill_horsley_max_cols_deg_ge_7"], 17)

    def test_mir_term_soundness_small_grid(self) -> None:
        for u in range(2, 9):
            for cap in range(1, 35):
                alpha = cap % u
                if alpha == 0:
                    continue
                q = cap // u
                rhs = q * (u - alpha)
                for x1 in range(cap + 1):
                    for x2 in range(cap - x1 + 1):
                        x3 = cap - x1 - x2
                        lhs = (
                            mir_term(u, alpha, x1)
                            + mir_term(u, alpha, x2)
                            + mir_term(u, alpha, x3)
                        )
                        self.assertLessEqual(lhs, rhs)

    def test_unconditional_1col_and_2col_bounds(self) -> None:
        f1 = self.report["farkas_1col"]
        self.assertEqual(f1["unconditional_exact_ub"], "5922/43")
        self.assertEqual(f1["unconditional_int_ub"], 137)
        self.assertEqual(f1["by_d1"][9]["exact_ub"], "137")
        self.assertEqual(f1["by_d1"][10]["floor_ub"], 135)
        self.assertEqual(f1["by_d1"][14]["exact_ub"], "5894/47")

        f2 = self.report["farkas_2col"]
        self.assertEqual(f2["total_seeds_d2_ge_7"], 120)
        self.assertEqual(f2["unconditional_exact_ub"], "5273084/38409")
        self.assertEqual(f2["unconditional_int_ub"], 137)
        self.assertEqual(f2["unconditional_dmax_at_w_ge_131"], 11)
        self.assertEqual(f2["by_d1"][12]["max_floor_ub"], 130)
        self.assertEqual(f2["by_d1"][13]["max_floor_ub"], 127)
        self.assertEqual(f2["by_d1"][14]["max_floor_ub"], 125)

    def test_3col_dmax10_and_w137_separation(self) -> None:
        f3 = self.report["farkas_3col"]
        self.assertEqual(f3["unconditional_dmax_at_w_ge_132"], 10)
        self.assertEqual(f3["targets"]["(11,7,4)"]["max_exact_ub"], "1444/11")
        self.assertEqual(f3["targets"]["(11,7,4)"]["max_floor_ub"], 131)
        self.assertEqual(f3["targets"]["(11,7,5)"]["max_exact_ub"], "16839/128")
        self.assertEqual(f3["targets"]["(11,7,5)"]["max_floor_ub"], 131)
        self.assertLess(
            Fraction(f3["targets"]["(8,8,4)"]["max_exact_ub"]),
            Fraction(5273084, 38409),
        )

        sep = f3["w137_profile_separation"]
        self.assertEqual(sep["total_dgh_mir_profiles"], 171)
        self.assertEqual(sep["surviving_2col_canonical"], 5)
        self.assertEqual(sep["surviving_3col_canonical"], 3)
        self.assertEqual(sep["eliminated_by_farkas"], 168)

    def test_neighbor_bounds_and_w132_w131_constraints(self) -> None:
        nb = self.report["neighbor_unconditional_improvements"]
        self.assertEqual(nb["14x19"]["floor_ub"], 132)
        self.assertEqual(nb["13x20"]["floor_ub"], 129)

        fc = self.report["frontier_deletion_and_w132_w131_constraints"]
        self.assertEqual(fc["conditional_deletion_chain_ub"], 136)
        self.assertEqual(
            fc["unconditional_row_degree_envelope_w132"]["feasible_rmax_range"],
            [10, 15],
        )
        self.assertEqual(fc["w132_column_profile_funnel"]["kst_profiles"], 5104)
        self.assertEqual(fc["w132_column_profile_funnel"]["dgh_mir_profiles"], 4705)
        self.assertEqual(fc["w132_column_profile_funnel"]["farkas_dmax_profiles"], 4117)
        self.assertEqual(
            fc["w132_column_profile_funnel"]["deletion_chain_profiles"], 1132
        )
        self.assertEqual(
            fc["w132_column_profile_funnel"]["row_triple_slack_range"], [0, 148]
        )
        self.assertEqual(
            fc["w131_column_profile_funnel"]["deletion_chain_profiles"], 2623
        )
        self.assertEqual(
            fc["w131_column_profile_funnel"]["row_triple_slack_range"], [0, 163]
        )

    def test_guardrails_and_zero_dollar_hygiene(self) -> None:
        mg = self.report["methodology_guardrails"]
        self.assertFalse(mg["big_m_milp_used"])
        self.assertFalse(mg["local_lns_k_le_10_used"])
        self.assertFalse(mg["broken_w132_kr1_seed_extended"])
        self.assertTrue(mg["exact_rational_fraction_verified"])

        root = Path(__file__).resolve().parents[1]
        targets = [
            root / "tools" / "zarankiewicz_14x20_farkas_certifier.py",
            root / "tests" / "test_zarankiewicz_14x20_farkas_certifier.py",
        ]
        lean_path = root / "formal" / "Zarankiewicz14x20FarkasUpperBoundSoundness.lean"
        if lean_path.exists():
            targets.append(lean_path)
        for p in targets:
            text = p.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"ASCII-36 found in {p}")
            self.assertIn("SPDX-License-Identifier: MIT", text)

    def test_single_seed_spot_checks(self) -> None:
        c8 = certify_1col_seed(self.solver, 14, 20, 8)
        self.assertEqual(c8["exact_ub"], "5922/43")
        c12 = certify_2col_seed(self.solver, 14, 20, 12, 7, 5)
        self.assertIsNotNone(c12)
        assert c12 is not None
        self.assertEqual(c12["exact_ub"], "2224/17")
        c3 = certify_3col_seed(self.solver, 14, 20, 11, 7, 5, 7, 2, 3, 2, 0)
        self.assertIsNotNone(c3)
        assert c3 is not None
        self.assertEqual(c3["exact_ub"], "16839/128")


if __name__ == "__main__":
    unittest.main()
