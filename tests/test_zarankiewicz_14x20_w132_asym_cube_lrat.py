#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for tools/zarankiewicz_14x20_w132_asym_cube_lrat.py."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT_DIR = Path(__file__).resolve().parents[1]
TOOLS_DIR = ROOT_DIR / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import zarankiewicz_14x20_w132_asym_cube_lrat as mod  # noqa: E402


class TestZarankiewicz14x20AsymCubeLrat(unittest.TestCase):
    def test_zero_ascii36_in_tool_and_test(self) -> None:
        tool_src = (TOOLS_DIR / "zarankiewicz_14x20_w132_asym_cube_lrat.py").read_text(
            encoding="utf-8"
        )
        self_src = Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), tool_src)
        self.assertNotIn(chr(36), self_src)

    def test_witness_10x19_k32_w79_dual_axis(self) -> None:
        res = mod.verify_k32_dual_axis(mod.WITNESS_10X19_K32_W79_COL_MASKS, 10, 19)
        self.assertTrue(res["valid_k32_free"])
        self.assertEqual(res["m"], 10)
        self.assertEqual(res["n"], 19)
        self.assertEqual(res["weight"], 79)
        self.assertEqual(res["k32_col_pair_violations"], 0)
        self.assertEqual(res["k32_row_triple_violations"], 0)
        self.assertEqual(res["max_col_pair_intersection"], 2)
        self.assertEqual(res["col_degs_sorted"], [5] * 4 + [4] * 14 + [3])

    def test_witness_12x13_k33_w86_triple_independent(self) -> None:
        res = mod.verify_k33_triple_independent(mod.ROWS_12X13_K33_W86)
        self.assertTrue(res["valid_k33_free"])
        self.assertEqual(res["m"], 12)
        self.assertEqual(res["n"], 13)
        self.assertEqual(res["weight"], 86)
        self.assertEqual(res["k33_sets"], 0)
        self.assertEqual(res["k33_row_mask"], 0)
        self.assertEqual(res["k33_col_mask"], 0)
        self.assertEqual(res["col_degs_sorted"], [8] + [7] * 6 + [6] * 6)
        self.assertEqual(res["row_degs_sorted"], [8] * 3 + [7] * 8 + [6])

    def test_exact_73_designs_2_6_3_4_and_4_s6_orbits(self) -> None:
        info = mod.enumerate_2_6_3_4_designs_and_s6_orbits()
        self.assertEqual(info["labeled_count"], 73)
        self.assertEqual(info["orbit_count"], 4)
        self.assertEqual(info["orbit_sizes"], [12, 30, 30, 1])
        self.assertEqual(sum(info["orbit_sizes"]), 73)

    def test_kst_profile_counts_and_dgh_funnel(self) -> None:
        p80 = mod.enumerate_kst_col_profiles(10, 19, 80, triple_mult=1)
        p87 = mod.enumerate_kst_col_profiles(12, 13, 87, triple_mult=2)
        p88 = mod.enumerate_kst_col_profiles(12, 13, 88, triple_mult=2)
        self.assertEqual(len(p80), 42)
        self.assertEqual(len(p87), 63)
        self.assertEqual(len(p88), 22)

        funnel = mod.analyze_w132_dgh_col_profile_funnel()
        self.assertEqual(funnel["dgh_cmax_le_10"], 4117)
        self.assertEqual(funnel["dgh_eliminated_at_cmax10"], 1504)
        self.assertEqual(funnel["dgh_surviving_cmax_7_to_9"], 2613)
        self.assertEqual(funnel["dgh_surviving_cmax_7_to_9_and_n9_le_2"], 1932)

    def test_127_cubes_disjoint_and_pure_rup_kernel(self) -> None:
        audit = mod.analyze_structural_envelopes_and_witnesses()
        manifest = audit["cube_suite_manifest"]
        self.assertEqual(manifest["total_new_cubes"], 127)
        self.assertEqual(manifest["unique_cnf_sha256"], 127)
        self.assertEqual(manifest["baseline_16_name_overlap"], 0)
        self.assertEqual(
            manifest["by_family"],
            {
                "z10x19_k32_s80_complete": 42,
                "z12x13_k33_w87_complete": 63,
                "w132_smax4_complete": 18,
                "w132_g6_r10_topology": 4,
            },
        )

        clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        valid_lrat = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 5 3 4 0\n"
        ok = mod.verify_lrat_pure_rup(clauses, valid_lrat)
        self.assertTrue(ok["verified"])
        self.assertEqual(ok["add_steps"], 2)
        self.assertEqual(ok["del_steps"], 1)

        with self.assertRaises(ValueError):
            mod.verify_lrat_pure_rup(clauses, "5 2 0 -1 2 0\n")
        with self.assertRaises(ValueError):
            mod.verify_lrat_pure_rup(clauses, "5 0 1 2 0\n")


if __name__ == "__main__":
    unittest.main()
