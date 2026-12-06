#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for Zarankiewicz 14x20 w=132 Asymmetric & w=136 S_in in {89,90}
Kissat + drat-trim (-U -L, 0 RAT) + Pure-RUP Python LRAT Verifier.
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

from zarankiewicz_14x20_w132_asym_and_w136_s90_lrat import (
    analyze_asym_w132_and_w136_envelopes,
    enumerate_k32_inner_col_profiles,
    run_full_asym_and_w136_closure,
    verify_k32_free_matrix,
)
from zarankiewicz_14x20_w132_kissat_lrat import verify_lrat_pure_rup


class TestZarankiewicz14x20AsymAndW136S90Lrat(unittest.TestCase):
    report: dict

    @classmethod
    def setUpClass(cls) -> None:
        cls.report = run_full_asym_and_w136_closure(max_workers=8)

    def test_zero_ascii36_across_deliverables(self) -> None:
        paths = [
            ROOT / "tools" / "zarankiewicz_14x20_w132_asym_and_w136_s90_lrat.py",
            ROOT / "tests" / "test_zarankiewicz_14x20_w132_asym_and_w136_s90_lrat.py",
            ROOT / "formal" / "Zarankiewicz14x20W132AsymAndW136S90Soundness.lean",
        ]
        for p in paths:
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Found ASCII-36 byte in {p}")

    def test_exact_profile_counts_and_envelopes(self) -> None:
        self.assertEqual(len(enumerate_k32_inner_col_profiles(11, 91)), 0)
        self.assertEqual(len(enumerate_k32_inner_col_profiles(11, 90)), 3)
        self.assertEqual(len(enumerate_k32_inner_col_profiles(11, 89)), 11)
        self.assertEqual(len(enumerate_k32_inner_col_profiles(10, 84)), 0)
        self.assertEqual(len(enumerate_k32_inner_col_profiles(10, 83)), 1)
        self.assertEqual(len(enumerate_k32_inner_col_profiles(10, 82)), 7)

        env = analyze_asym_w132_and_w136_envelopes()
        w136_env = env["w136_c11_inner_11x19_k32_envelopes"]
        self.assertEqual(w136_env["post_lrat_s_in_window"], [85, 88])
        self.assertEqual(w136_env["post_lrat_s_out_window"], [37, 40])

        w132_env = env["w132_dmax10_asymmetric_core_envelopes"]
        self.assertEqual(w132_env["post_lrat_cmax_window"], [7, 9])
        self.assertEqual(w132_env["row_partitions_k10_ge_7_forcing_smax_ge_5"], 21)
        self.assertEqual(w132_env["unique_k10_eq_6_profile"], [10] * 6 + [9] * 8)

    def test_w136_c11_s90_and_s89_complete_14_lrat_unsat(self) -> None:
        sw = self.report["w136_c11_s90_s89_sweep"]
        self.assertEqual(sw["total_profiles"], 14)
        self.assertEqual(sw["unsat_lrat_verified"], 14)
        self.assertEqual(sw["sat_witnesses_found"], 0)
        self.assertTrue(sw["zero_rat_all"])
        for cert in sw["certificates"]:
            self.assertEqual(cert["status"], "UNSAT_LRAT_VERIFIED")
            self.assertTrue(cert["zero_rat_lemmas"])
            self.assertTrue(cert["independent_pure_rup_verified"])
            self.assertGreater(cert["pure_rup_add_steps"], 0)

    def test_w132_asymmetric_core_9_disjoint_lrat_unsat(self) -> None:
        sw = self.report["w132_dmax10_asymmetric_sweep"]
        self.assertEqual(sw["total_cubes"], 9)
        self.assertEqual(sw["unsat_lrat_verified"], 9)
        self.assertEqual(sw["cmax10_cubes_verified"], 8)
        self.assertEqual(sw["smax_boundary_cubes_verified"], 1)
        self.assertTrue(sw["zero_rat_all"])
        for cert in sw["certificates"]:
            self.assertEqual(cert["status"], "UNSAT_LRAT_VERIFIED")
            self.assertTrue(cert["zero_rat_lemmas"])
            self.assertTrue(cert["independent_pure_rup_verified"])
            self.assertGreater(cert["pure_rup_add_steps"], 0)

    def test_non_duplication_with_baseline_16_cubes(self) -> None:
        nd = self.report["non_duplication_audit"]
        self.assertEqual(nd["baseline_16_cubes"], 16)
        self.assertEqual(nd["new_cubes_total"], 23)
        self.assertEqual(nd["duplicate_names"], 0)
        self.assertEqual(nd["duplicate_cnf_sha256"], 0)
        self.assertEqual(nd["unique_new_cnf_sha256"], 23)

    def test_pure_rup_verifier_and_k32_checker_soundness(self) -> None:
        clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        good_lrat = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 5 3 4 0\n"
        res = verify_lrat_pure_rup(clauses, good_lrat)
        self.assertTrue(res["verified"])
        with self.assertRaises(ValueError):
            verify_lrat_pure_rup(clauses, "5 2 0 -1 2 0\n")

        bad_k32 = ["11", "11", "11"]
        self.assertFalse(verify_k32_free_matrix(bad_k32)["valid_k32_free"])
        good_k32 = ["11", "11", "10"]
        self.assertTrue(verify_k32_free_matrix(good_k32)["valid_k32_free"])


if __name__ == "__main__":
    unittest.main()
