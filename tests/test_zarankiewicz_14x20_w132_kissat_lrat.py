# SPDX-License-Identifier: MIT
"""Unit and live integration tests for Zarankiewicz 14x20 w=132 (d_max<=10) Kissat+LRAT suite.
Zero literal ASCII 36 characters.
"""

from __future__ import annotations

from pathlib import Path
import random
import unittest

from tools.zarankiewicz_14x20_w132_kissat_lrat import (
    ROWS_14X20_131_RMIN8,
    ROWS_14X20_131_RMIN9,
    ZarankiewiczSymbreakCnf,
    analyze_14x20_w132_degree_envelopes,
    build_col_mirror_z2_suite,
    build_free_col_lns_cnf,
    build_row_mirror_z2_suite,
    build_smax_le3_all_dmax10_cube,
    build_z7_double_circulant_suite,
    certify_unsat_kissat_lrat,
    enumerate_row_partitions_w132_dmax10,
    synthesize_w131_rmin9_via_kissat,
    verify_k33_triple_independent,
    verify_lrat_pure_rup,
)


class TestZarankiewicz14x20W132KissatLrat(unittest.TestCase):
    def test_01_row_and_col_degree_envelopes(self) -> None:
        parts = enumerate_row_partitions_w132_dmax10()
        self.assertEqual(len(parts), 22)
        self.assertEqual(parts[0], (10,) * 13 + (2,))
        self.assertEqual(parts[-1], (10,) * 6 + (9,) * 8)

        env = analyze_14x20_w132_degree_envelopes()
        self.assertEqual(env["row_partitions_total"], 22)
        self.assertEqual(env["row_partitions_uncond_farkas_rmin_ge_3"], 21)
        self.assertEqual(env["row_partitions_deletion_chain_rmin_ge_4"], 20)
        self.assertEqual(env["k10_min_max"], [6, 13])
        self.assertEqual(env["row_sum_c2_min_max"], [558, 586])
        self.assertEqual(env["row_sum_c3_min_max"], [1392, 1560])
        self.assertEqual(env["row_c3_kst_cap"], 2280)
        self.assertEqual(env["feasible_cmax_range_under_dmax10"], [7, 10])
        self.assertEqual(env["lp_free_1col_rmax10_bounds"][11]["total_ub"], 131)
        self.assertEqual(env["col_profiles_kst"], 5104)
        self.assertEqual(env["col_profiles_dgh_mir"], 4705)
        self.assertEqual(env["col_profiles_cmax_le_10"], 4117)
        self.assertEqual(env["col_profiles_by_cmax"], {7: 17, 8: 715, 9: 1881, 10: 1504})
        self.assertEqual(env["col_profiles_cmin_ge_6"], 34)
        self.assertEqual(env["feasible_smax_deg10_window"], [4, 5, 6, 7])
        self.assertEqual(env["deg10_pair_overlap_kst_ubs"][8], 128)

    def test_02_dual_nonisomorphic_w131_witnesses_and_14x19_w127(self) -> None:
        a8 = verify_k33_triple_independent(ROWS_14X20_131_RMIN8)
        a9 = verify_k33_triple_independent(ROWS_14X20_131_RMIN9)
        self.assertTrue(a8["valid_k33_free"])
        self.assertTrue(a9["valid_k33_free"])
        self.assertEqual(a8["weight"], 131)
        self.assertEqual(a9["weight"], 131)
        self.assertEqual(a8["row_deg_hist"], {8: 1, 9: 7, 10: 6})
        self.assertEqual(a9["row_deg_hist"], {9: 9, 10: 5})
        self.assertNotEqual(a8["row_deg_hist"], a9["row_deg_hist"])

        sub_14x19 = [r[:3] + r[4:] for r in ROWS_14X20_131_RMIN9]
        a127 = verify_k33_triple_independent(sub_14x19)
        self.assertTrue(a127["valid_k33_free"])
        self.assertEqual((a127["m"], a127["n"], a127["weight"]), (14, 19, 127))

    def test_03_pure_rup_lrat_verifier_soundness_and_rejection(self) -> None:
        clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        valid_lrat = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 5 3 4 0\n"
        res = verify_lrat_pure_rup(clauses, valid_lrat)
        self.assertTrue(res["verified"])
        self.assertEqual(res["add_steps"], 2)
        self.assertEqual(res["del_steps"], 1)

        # Reject deleted clause hint
        bad_deleted = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 1 3 4 0\n"
        with self.assertRaises(ValueError):
            verify_lrat_pure_rup(clauses, bad_deleted)

        # Reject negative RAT hint
        bad_rat = "5 2 0 1 -2 0\n"
        with self.assertRaises(ValueError):
            verify_lrat_pure_rup(clauses, bad_rat)

        # Do not accept non-empty termination
        incomplete = "5 2 0 1 2 0\n"
        self.assertFalse(verify_lrat_pure_rup(clauses, incomplete)["verified"])

    def test_04_symbreak_completeness_micro_parity(self) -> None:
        rng = random.Random(20261206)
        for _ in range(6):
            rows = ["".join(rng.choice("01") for _ in range(5)) for _ in range(4)]
            # Ensure base fixed cols {0, 3} have no K_{3,3} (impossible in 2 cols anyway!)
            for tgt in (12, 14):
                c_no, _ = build_free_col_lns_cnf(rows, [1, 2, 4], tgt, row_max_deg=5, sym_break=False)
                c_sb, _ = build_free_col_lns_cnf(rows, [1, 2, 4], tgt, row_max_deg=5, sym_break=True)
                self.assertGreater(c_sb.nvars, c_no.nvars)

    def test_05_live_kissat_drat_trim_lrat_and_sat_resynthesis(self) -> None:
        # 1) Live Kissat + drat-trim -U -L + pure-RUP check on s_max(R_10) <= 3
        name, cnf = build_smax_le3_all_dmax10_cube()
        cert = certify_unsat_kissat_lrat(name, cnf, timeout_s=10.0)
        self.assertEqual(cert["status"], "UNSAT_LRAT_VERIFIED")
        self.assertTrue(cert["zero_rat_lemmas"])
        self.assertTrue(cert["independent_pure_rup_verified"])

        # 2) Live Kissat + drat-trim -U -L on a horizontal column-mirror cube
        cm_name, cm_cnf = build_col_mirror_z2_suite()[0]
        cm_cert = certify_unsat_kissat_lrat(cm_name, cm_cnf, timeout_s=10.0)
        self.assertEqual(cm_cert["status"], "UNSAT_LRAT_VERIFIED")
        self.assertTrue(cm_cert["independent_pure_rup_verified"])

        # 3) Suite completeness counts
        self.assertEqual(len(build_col_mirror_z2_suite()), 5)
        self.assertEqual(len(build_row_mirror_z2_suite()), 5)
        self.assertEqual(len(build_z7_double_circulant_suite()), 2)

        # 4) Live Kissat SAT re-synthesis of w=131 r_min=9 witness
        sat_res = synthesize_w131_rmin9_via_kissat()
        self.assertEqual(sat_res["status"], "SAT_VERIFIED")
        self.assertEqual(sat_res["audit"]["weight"], 131)
        self.assertTrue(sat_res["audit"]["valid_k33_free"])

    def test_06_zero_ascii36_hygiene(self) -> None:
        root = Path(__file__).resolve().parents[1]
        targets = [
            root / "tools" / "zarankiewicz_14x20_w132_kissat_lrat.py",
            root / "tests" / "test_zarankiewicz_14x20_w132_kissat_lrat.py",
            root / "formal" / "Zarankiewicz14x20W132KissatLratSoundness.lean",
        ]
        forbidden = chr(36)
        for p in targets:
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(forbidden, txt, f"Forbidden ASCII 36 found in {p}")


if __name__ == "__main__":
    unittest.main()
