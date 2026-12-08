#!/usr/bin/env python3
"""Unit tests for STRAT-4AA0B76925 v23 (alchengtang7) live Colab L4 GPU
Shannon C_7^5 (Z_5 + 14-class Z_7) and Ramsey R(3,10;40) (Z_10 + Z_8 CEGAR + 2-swap PT)
witnesses, notebooks, SHA-256 sidecars, and Lean 4 formal witness file.
"""
from __future__ import annotations

import json
import pathlib
import unittest

from tools.verify_shannon_ramsey_v23_alchengtang7 import run_all

REPO = pathlib.Path(__file__).resolve().parents[1]


class TestShannonRamseyV23Alchengtang7(unittest.TestCase):
    def test_notebooks_valid_json(self) -> None:
        for name in (
            "colab_shannon_c7_5_z5_z7_quotients_v23_alchengtang7.ipynb",
            "colab_ramsey_r3_10_z10_z8_cegar_v23_alchengtang7.ipynb",
        ):
            p = REPO / "notebooks" / name
            self.assertTrue(p.exists(), f"Missing notebook: {p}")
            nb = json.loads(p.read_text(encoding="utf-8"))
            self.assertEqual(nb.get("nbformat"), 4)
            self.assertGreaterEqual(len(nb.get("cells", [])), 3)

    def test_zero_trust_verifier(self) -> None:
        res = run_all()
        self.assertTrue(res["ok"])
        self.assertEqual(res["z5_verified"]["conflicts"], 0)
        self.assertEqual(res["z5_verified"]["clique_violations"], 0)
        self.assertEqual(res["z7_verified"]["conflicts"], 0)
        self.assertEqual(res["z7_verified"]["clique_violations"], 0)
        self.assertEqual(res["ramsey_verified"]["n"], 40)
        self.assertEqual(res["ramsey_verified"]["triangles"], 0)
        self.assertGreaterEqual(res["ramsey_verified"]["min_deg"], 4)
        self.assertLessEqual(res["ramsey_verified"]["max_deg"], 9)

    def test_lean_witness_file_present_and_sorry_free(self) -> None:
        lp = REPO / "formal" / "ShannonZ5Z7AndRamseyZ8Z10Witness_v23.lean"
        self.assertTrue(lp.exists(), f"Missing Lean file: {lp}")
        txt = lp.read_text(encoding="utf-8")
        self.assertNotIn("sorry", txt)
        self.assertIn("theorem rot5_preserves_nonAdjC7", txt)
        self.assertIn("theorem ramsey_n40_deg_lower_bound", txt)
        self.assertIn("theorem shannon_v23_valid", txt)
        self.assertIn("theorem ramsey_v23_n40_valid", txt)


if __name__ == "__main__":
    unittest.main()
