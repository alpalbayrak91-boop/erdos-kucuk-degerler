#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit Tests for Zarankiewicz 14x20 w = 134 Unconditional c_max <= 8 Verifier,
Strict 5-Guard Venn/Box-Farkas & Reconstructed-CNF Pure-RUP LRAT Replay,
Lean 4.36.0 (--trust=0, 0 decide) Soundness Module, and w = 135 n_8 = 0 Status Audit.

Zero assert statements (uses unittest.TestCase methods exclusively) and zero ASCII-36 bytes.
"""

from __future__ import annotations

import ast
import hashlib
import pathlib
import re
import subprocess
import sys
from typing import Any
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import tools.zar14x20_w134_cmax8_lrat_verifier_20261208 as ver  # noqa: E402

LEAN_BIN = "/home/alp/.elan/bin/lean"
LEAN_FILE = ROOT / "formal" / "Zar14x20W134Cmax8Soundness20261208.lean"
VERIFIER_FILE = ROOT / "tools" / "zar14x20_w134_cmax8_lrat_verifier_20261208.py"
TEST_FILE = pathlib.Path(__file__).resolve()


class TestZar14x20W134Cmax8LratVerifier20261208(unittest.TestCase):
    report: dict[str, Any] = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.report = ver.verify_all(include_w135_audit=True)

    def test_01_hygiene_zero_chr36_and_zero_ast_assert(self) -> None:
        for p in (VERIFIER_FILE, TEST_FILE, LEAN_FILE):
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f"ASCII-36 byte found in {p}")
        for py_p in (VERIFIER_FILE, TEST_FILE):
            tree = ast.parse(py_p.read_text(encoding="utf-8"))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert forbidden in {py_p}")

    def test_02_full_w134_cmax_le_8_closure_accounting(self) -> None:
        rep = self.report
        self.assertEqual(rep["status"], "PASS_W134_UNCONDITIONAL_CMAX_LE_8_VERIFIED_AND_W135_N8EQ0_AUDITED")
        self.assertEqual(rep["chr36_count"], 0)
        self.assertTrue(rep["bundle"]["xz_under_25mb"])
        c8 = rep["w134_cmax_le_8_closure"]
        self.assertEqual(c8["total_kst_profiles"], 1857)
        self.assertEqual(c8["kst_by_cmax"], {"12": 3, "11": 119, "10": 500, "9": 822, "8": 402, "7": 11})
        self.assertEqual(c8["cmax_ge_9_total"], 1444)
        self.assertEqual(c8["cmax_ge_9_verified_closed"], 1444)
        self.assertEqual(c8["cmax_ge_9_open"], 0)
        self.assertEqual(c8["remaining_cmax_le_8_profiles"], 413)
        self.assertTrue(c8["unconditional_cmax_le_8_proved"])
        self.assertEqual(c8["cmax_ge_10_dual_comp_dp"]["eliminated_1col_dp"], 621)
        self.assertEqual(c8["cmax_ge_10_dual_comp_dp"]["a10_8_6_exact"], 2)

    def test_03_cpp17_slicer_under_25mb_and_21_pure_rup_lrat_proofs(self) -> None:
        c8 = self.report["w134_cmax_le_8_closure"]
        sl = c8["cpp17_9row_core_slicer"]
        self.assertTrue(sl["under_25mb"])
        self.assertLess(sl["vm_hwm_kb"], 25 * 1024)
        self.assertEqual(sl["canonical_cores_verified_s9_isomorphic"], 11)
        self.assertEqual(sl["counts_by_k5_k4"], {"0_18": 1, "0_17": 1, "0_16": 7, "2_13": 0, "2_12": 1, "2_11": 1})

        lrat = c8["pure_rup_lrat_summary"]
        self.assertEqual(lrat["total_proofs_reconstructed_and_replayed"], 21)
        self.assertEqual(lrat["total_rat_steps"], 0)
        self.assertGreater(lrat["total_rup_add_steps"], 35000)
        self.assertEqual(sorted(c8["cores_4_9_10_submatrix_sat_witnesses"].keys()), ["10", "4", "9"])

    def test_04_strict_5_domain_guards_reject_forged_venn_tags(self) -> None:
        # Cells for 2 fixed columns of degree 7 with overlap 3: cell 0=(m=3,sz=3), 1=(m=1,sz=4), 2=(m=2,sz=4), 3=(m=0,sz=3)
        cells = [(3, 3), (1, 4), (2, 4), (0, 3)]
        cols = [(1, 2, 2, 2)]
        degs = [7]
        tail = {7: 18}
        fixed_degs = [7, 7]
        ov_fixed = [[0, 3], [3, 0]]
        col_cells = [[0, 1], [0, 2]]

        # Guard 1: ic2 on cell 2 (m=2, outside col 0) for q=0 must fail
        with self.assertRaisesRegex(ValueError, "Guard 1"):
            ver.eval_venn_tag_strict(["ic2", 2, 0, 1], cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells, ver.S_IN_98, ver.S_OUT_72)
        # Guard 2: oc2 on cell 1 (m=1, inside col 0) for q=0 must fail
        with self.assertRaisesRegex(ValueError, "Guard 2"):
            ver.eval_venn_tag_strict(["oc2", 1, 0, 1], cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells, ver.S_IN_98, ver.S_OUT_72)
        # Guard 3: icm2 on pair (0, 2) where cell 2 is outside col 0 must fail
        with self.assertRaisesRegex(ValueError, "Guard 3"):
            ver.eval_venn_tag_strict(["icm2", 0, 2, 0], cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells, ver.S_IN_98, ver.S_OUT_72)
        # Guard 4: ocov on pair (1, 2) where cell 2 is outside col 0 must fail
        with self.assertRaisesRegex(ValueError, "Guard 4"):
            ver.eval_venn_tag_strict(["ocov", 1, 2, 0], cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells, ver.S_IN_98, ver.S_OUT_72)
        # Guard 5: ocm2 on pair (1, 3) where cell 1 is inside col 0 must fail
        with self.assertRaisesRegex(ValueError, "Guard 5"):
            ver.eval_venn_tag_strict(["ocm2", 1, 3, 0], cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells, ver.S_IN_98, ver.S_OUT_72)

    def test_05_pure_rup_lrat_rejects_rat_and_missing_empty_clause(self) -> None:
        clauses = [(1, 2), (-1, 2), (1, -2), (-1, -2)]
        ok_lrat = "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n"
        res = ver.verify_pure_rup_lrat(clauses, ok_lrat)
        self.assertEqual(res["add_steps"], 3)
        self.assertEqual(res["rat_steps"], 0)

        with self.assertRaisesRegex(ValueError, "RAT"):
            ver.verify_pure_rup_lrat(clauses, "5 2 0 -1 1 2 0\n6 0 5 0\n")
        with self.assertRaisesRegex(ValueError, "empty clause"):
            ver.verify_pure_rup_lrat(clauses, "5 2 0 1 2 0\n")

    def test_06_w135_n8_eq0_audit_diagnosis(self) -> None:
        w135 = self.report["w135_n8_eq_0_audit"]
        self.assertIsNotNone(w135)
        self.assertFalse(w135["unconditional_closure_achieved"])
        self.assertEqual(w135["top_3blk_aut_orders"], [6, 24, 4])
        self.assertEqual(w135["case_b_verified_closed_mbf"], 394)
        self.assertEqual(w135["case_b_open_lp_survivors"], 114)
        p16 = w135["profiles"]["7:16,6:3,5:1"]
        p15 = w135["profiles"]["7:15,6:5"]
        self.assertTrue(p16["caseb_20261208_mask_pool_valid"])
        self.assertEqual(p16["case_b_open_lp_survivors"], 38)
        self.assertFalse(p15["caseb_20261208_mask_pool_valid"])
        self.assertEqual(p15["case_b_open_lp_survivors"], 76)
        self.assertEqual(p15["orbit0_true_mask_count"], 1480)
        self.assertEqual(p15["orbit0_drop_4210_mask_count"], 1412)
        self.assertEqual(p15["caseb_20261208_recorded_orbit0_masks"], 1412)

    def test_07_lean4_trust0_zero_decide_soundness_module(self) -> None:
        lean_txt = LEAN_FILE.read_text(encoding="utf-8")
        # Strip comments and verify zero occurrences of decide / native_decide / sorry tokens:
        no_block = re.sub(r"/-[\s\S]*?-/", " ", lean_txt)
        no_comments = re.sub(r"--.*", " ", no_block)
        tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", no_comments))
        self.assertNotIn("decide", tokens)
        self.assertNotIn("native_decide", tokens)
        self.assertNotIn("sorry", tokens)

        proc = subprocess.run(
            [LEAN_BIN, "--trust=0", "-DwarningAsError=true", str(LEAN_FILE)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"Lean failed: {proc.stderr}\n{proc.stdout}")
        self.assertEqual(proc.stderr.strip(), "")
        self.assertNotIn("sorryAx", proc.stdout)
        self.assertGreaterEqual(proc.stdout.count("depends on axioms:"), 14)
        _ = hashlib.sha256(LEAN_FILE.read_bytes()).hexdigest()


if __name__ == "__main__":
    unittest.main()
