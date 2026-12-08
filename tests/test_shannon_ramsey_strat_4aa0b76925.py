#!/usr/bin/env python3
"""Unit tests for STRAT-4AA0B76925 v22 Live Colab L4 GPU Shannon C_7^5 & Ramsey R(3,10;40) artifacts."""
from __future__ import annotations

import ast
import json
import pathlib
import sys
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))

import verify_shannon_ramsey_strat_4aa0b76925 as v4aa0


class TestStrat4aa0b76925ShannonRamsey(unittest.TestCase):
    def test_01_zero_trust_verifier_passes(self) -> None:
        res = v4aa0.run_all()
        self.assertTrue(res["ok"])
        self.assertGreaterEqual(res["shannon_verified"]["size"], 367)
        self.assertEqual(res["shannon_verified"]["conflicts"], 0)
        self.assertEqual(res["shannon_verified"]["clique_violations"], 0)
        self.assertEqual(res["ramsey_verified"]["n"], 40)
        self.assertEqual(res["ramsey_verified"]["triangles"], 0)
        self.assertLessEqual(res["ramsey_verified"]["max_deg"], 9)
        self.assertGreaterEqual(res["ramsey_verified"]["min_deg"], 5)
        self.assertLessEqual(res["ramsey_verified"]["exact_I10"], 21)

    def test_02_colab_notebooks_valid_json_and_python_syntax(self) -> None:
        nb_paths = [
            REPO / "notebooks" / "colab_shannon_c7_5_368_gpu_cpsat_tabu_strat_4aa0b76925.ipynb",
            REPO / "notebooks" / "colab_ramsey_r3_10_40_gpu_pt_cpsat_strat_4aa0b76925.ipynb",
        ]
        for p in nb_paths:
            self.assertTrue(p.exists(), f"Missing notebook: {p}")
            nb = json.loads(p.read_text(encoding="utf-8"))
            self.assertEqual(nb.get("nbformat"), 4)
            code_cells = [c for c in nb.get("cells", []) if c.get("cell_type") == "code"]
            self.assertGreaterEqual(len(code_cells), 2)
            for idx, cell in enumerate(code_cells):
                src = "".join(cell.get("source", []))
                # Strip Colab shell/magic lines starting with ! or %
                py_lines = [ln for ln in src.splitlines() if not ln.lstrip().startswith(("!", "%"))]
                ast.parse("\n".join(py_lines), filename=f"{p.name}#cell{idx}")

    def test_03_lean_witness_file_exists_and_zero_sorry(self) -> None:
        lean_path = REPO / "formal" / "ShannonC75AndRamseyR310Witness_4aa0b76925.lean"
        self.assertTrue(lean_path.exists(), f"Missing Lean file: {lean_path}")
        text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", text)
        self.assertIn("theorem", text)

    def test_04_colab_telemetry_logged(self) -> None:
        sh = json.loads(v4aa0.SH_JSON.read_text(encoding="utf-8"))
        rm = json.loads(v4aa0.RM_JSON.read_text(encoding="utf-8"))
        for bundle in (sh, rm):
            self.assertIn("colab_telemetry", bundle)
            tel = bundle["colab_telemetry"]
            self.assertIn("cu_balance_before", tel)
            self.assertIn("cu_balance_after", tel)
            self.assertGreaterEqual(tel["cu_balance_before"], tel["cu_balance_after"])
            self.assertEqual(tel["external_spend_usd"], 0.0)


if __name__ == "__main__":
    unittest.main()
