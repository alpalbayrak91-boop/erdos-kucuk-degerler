#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for SAAT-fsporkulubu9-202612092205 (KONU-4-ONCU-ARGE-VITRIN):
  1. Zarankiewicz 14x20 w = 134 final 2 in-repo n_8 = 5 closures (unconditional n_8 <= 4).
  2. Rectangular Grid b_2(P_m x P_n): 12 new exact closures + 8 m+n=26 barriers.
  3. AST / ASCII-36 / Pure-Init Lean 4 hygiene gates (python3 -O safe).

Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477. Cost: 0.0000 USD.
"""
from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import tools.k4_b2_r345_n25_29_and_diag26_verifier_20261209 as b2v  # noqa: E402
import tools.k4_zar14x20_w134_n8eq5_last2_verifier_20261209 as zv  # noqa: E402

LEAN_PATH = ROOT / "formal" / "Zar14x20N8Le4CompactAndB2Diag26Soundness20261209.lean"


class TestSaat2205Zar134AndB2Diag26(unittest.TestCase):
    def test_01_ast_and_ascii36_hygiene(self) -> None:
        for p in (Path(__file__).resolve(), zv.HERE, b2v.HERE, LEAN_PATH):
            raw = p.read_bytes()
            if 36 in raw:
                self.fail(f"Forbidden ASCII-36 byte in {p}")
            if p.suffix == ".py":
                tree = ast.parse(raw.decode("utf-8"))
                n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
                self.assertEqual(n_assert, 0)
            elif p.suffix == ".lean":
                txt = raw.decode("utf-8")
                for bad in ("sorry", "admit", "axiom ", "decide", "native_decide", "set_option"):
                    self.assertNotIn(bad, txt)

    def test_02_zarankiewicz_n8le4_compact_closure(self) -> None:
        rep = zv.verify_all()
        self.assertEqual(rep["status"], "PASS_UNCONDITIONAL_IN_REPO_N8_LE_4_COMPACT")
        t = rep["totals"]
        self.assertEqual(t["newly_closed_in_repo_n8eq5_profiles"], 2)
        self.assertEqual(t["exact_integer_mbf_certs"], 86)
        self.assertEqual(t["pure_rup_lrat_certs"], 9)
        self.assertEqual(t["total_rat_steps"], 0)
        self.assertEqual(t["aut_s5_orb0_order"], 1024)
        self.assertEqual(t["closed_up_to_n8_le_4"], 1792)
        self.assertLess(rep["bundle"]["xz_bytes"], 20_000_000)

    def test_03_b2_r345_exact_and_diag26_barriers(self) -> None:
        rep = b2v.verify_all(force_python_lrat_count=4)
        self.assertEqual(rep["status"], "PASS_12_EXACT_GRIDS_AND_8_DIAG26_PURE_RUP_LRAT")
        t = rep["totals"]
        self.assertEqual(t["exact_closures_verified"], 12)
        self.assertEqual(t["diag26_barriers_verified"], 8)
        self.assertEqual(t["total_lrat_proofs"], 20)
        self.assertEqual(t["total_rat_steps"], 0)
        self.assertEqual(t["witnesses_3engine_verified"], 18)
        self.assertEqual(rep["new_exact_closures"]["P_3xP_28"], 18)
        self.assertEqual(rep["new_exact_closures"]["P_4xP_28"], 19)
        self.assertEqual(rep["new_exact_closures"]["P_5xP_29"], 20)

    def test_04_negative_tamper_rejection(self) -> None:
        with self.assertRaises(RuntimeError):
            zv.verify_pure_rup_lrat(2, [[1, 2], [-1, 2]], b"3 0 -1 0\n")
        with self.assertRaises(RuntimeError):
            b2v.verify_pure_rup_lrat_stdlib(2, [[1, 2], [-1, 2]], b"3 0 1 2 0\n")


if __name__ == "__main__":
    unittest.main()
