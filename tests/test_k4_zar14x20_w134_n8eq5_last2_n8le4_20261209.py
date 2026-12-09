#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for Zarankiewicz 14x20 w = 134 Final 2 n_8 = 5 Profiles (n_8 <= 4 Closure).

Verifies under python3 -O -W error (zero ast.Assert, zero ASCII-36, 0.0000 USD):
  1. AST / ASCII-36 / Lean 4 hygiene across verifier, test, and Pure-Init Lean 4 proof.
  2. Disjoint 5 + 2 = 7 closure partition against commit 7a4217d4c093 bundle
     (data/k4_zar14x20_w134_n8eq5_5closed_20261209.json.xz), closing all 9/9 n_8 = 5
     profiles and raising certified closed KST profiles to 1,792 / 1,857 (n_8 <= 4).
  3. Full Stage-2+3 Venn Farkas (45 certs), exact integer MBF (86 certs), and Pure-RUP
     LRAT (9 proofs, 157,806 RUP steps, RAT = 0) replay.
  4. Negative tamper rejection on Pure-RUP LRAT and 3-column Venn Farkas.

Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
"""
from __future__ import annotations

import ast
import json
import lzma
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import tools.k4_zar14x20_w134_n8eq5_last2_verifier_20261209 as zv  # noqa: E402

LEAN_PATH = ROOT / "formal" / "Zar14x20W134N8Le4ClosureSoundness20261209.lean"
PREV5_BUNDLE = ROOT / "data" / "k4_zar14x20_w134_n8eq5_5closed_20261209.json.xz"


class TestZar14x20W134N8Eq5Last2Closure(unittest.TestCase):
    def test_01_ast_ascii36_and_lean_hygiene(self) -> None:
        for p in (Path(__file__).resolve(), zv.HERE, LEAN_PATH):
            raw = p.read_bytes()
            if 36 in raw:
                self.fail(f"Forbidden ASCII-36 byte in {p}")
            if p.suffix == ".py":
                tree = ast.parse(raw.decode("utf-8"))
                n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
                self.assertEqual(n_assert, 0)
            elif p.suffix == ".lean":
                code_lines = [
                    ln for ln in raw.decode("utf-8").splitlines()
                    if not ln.strip().startswith(("-", "/", "*"))
                ]
                code_body = chr(10).join(code_lines)
                for bad in ("sorry", "admit", "axiom ", "decide", "native_decide", "set_option"):
                    self.assertNotIn(bad, code_body)

    def test_02_disjoint_partition_with_previous_five_n8eq5_closures(self) -> None:
        self.assertTrue(PREV5_BUNDLE.is_file())
        with lzma.open(PREV5_BUNDLE, "rt", encoding="utf-8") as f:
            prev5 = json.load(f)
        prev5_keys = set(prev5["profiles"].keys())
        last2_keys = set(zv.TARGET_2_PROFILES)
        self.assertEqual(len(prev5_keys), 5)
        self.assertEqual(len(last2_keys), 2)
        self.assertEqual(prev5_keys & last2_keys, set())
        self.assertEqual(last2_keys, {"8:5,7:4,6:11", "8:5,7:5,6:9,5:1"})

    def test_03_full_n8le4_compact_closure_verification(self) -> None:
        rep = zv.verify_all()
        self.assertEqual(rep["status"], "PASS_UNCONDITIONAL_IN_REPO_N8_LE_4_COMPACT")
        t = rep["totals"]
        self.assertEqual(t["newly_closed_in_repo_n8eq5_profiles"], 2)
        self.assertEqual(t["stage2_venn_farkas_certs"], 45)
        self.assertEqual(t["exact_integer_mbf_certs"], 86)
        self.assertEqual(t["pure_rup_lrat_certs"], 9)
        self.assertEqual(t["total_pure_rup_add_steps"], 157806)
        self.assertEqual(t["total_rat_steps"], 0)
        self.assertEqual(t["aut_s5_orb0_order"], 1024)
        self.assertEqual(t["in_repo_n8_ge_5_open"], 0)
        self.assertEqual(t["closed_up_to_n8_le_4"], 1792)
        self.assertEqual(t["total_kst_profiles"], 1857)
        self.assertLess(rep["bundle"]["xz_bytes"], 20_000_000)

    def test_04_negative_tamper_rejection(self) -> None:
        with self.assertRaises(RuntimeError):
            zv.verify_pure_rup_lrat(2, [[1, 2], [-1, 2]], b"3 0 -1 0" + bytes([10]))
        bad_cert = {"kind": "farkas", "rhs_num": 5, "terms": [[["cnt_ub", 6], 1]]}
        with self.assertRaises(RuntimeError):
            zv._verify_3col_venn_farkas(
                {8: 5, 7: 4, 6: 11},
                [8, 8, 8],
                [(3, 4), (5, 4), (6, 2), (2, 2), (4, 2)],
                bad_cert,
                {(6, 8): {1, 2, 3, 4}, (7, 8): {2, 3, 4}, (8, 8): {2, 3, 4}},
            )


if __name__ == "__main__":
    unittest.main()
