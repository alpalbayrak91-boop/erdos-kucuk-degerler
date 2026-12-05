"""Unit tests for ATIL-MATEMATI-12040150 Zarankiewicz z(m,n;3,3) witnesses & Colab notebook."""

from __future__ import annotations

import ast
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import zarankiewicz_k33_cpsat_tabu_lns as zar

ARTIFACT_PATH = ROOT / "results" / "zarankiewicz_k33_cpsat_tabu_lns_atil_12040150.json"
NOTEBOOK_PATH = ROOT / "notebooks" / "colab_zarankiewicz_k33_cpsat_tabu_lns_v1.ipynb"


class TestZarankiewiczK33CpsatTabuLns(unittest.TestCase):
    def test_all_seven_witnesses_dual_axis_k33_free(self) -> None:
        self.assertTrue(ARTIFACT_PATH.exists(), f"Missing {ARTIFACT_PATH}")
        verified = zar.verify_artifact_json(ARTIFACT_PATH)
        expected_weights = {
            "13x19": 120,
            "14x19": 127,
            "16x18": 137,
            "14x20": 131,
            "16x19": 141,
            "24x25": 244,
            "25x25": 251,
        }
        self.assertEqual(set(verified.keys()), set(expected_weights.keys()))
        for key, exp_w in expected_weights.items():
            self.assertEqual(verified[key]["ones"], exp_w)
            self.assertEqual(verified[key]["k33_row_triples"], 0)
            self.assertEqual(verified[key]["k33_col_triples"], 0)

    def test_verifier_catches_injected_k33_violation(self) -> None:
        bad = ["1110", "1110", "1110", "0000"]
        mat = zar.parse_matrix_rows(bad)
        ones, k33 = zar.exact_count_k33(mat)
        self.assertEqual(ones, 9)
        self.assertEqual(k33, 1)
        with self.assertRaises(AssertionError):
            zar.verify_witness_dual_axis(bad, 4, 4, 9)

    def test_improvements_over_arxiv_2608_26603_and_honest_negatives(self) -> None:
        data = json.loads(ARTIFACT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["cost_usd"], 0.0)
        self.assertFalse(data["bot_cdp_used"])
        for key in ["13x19", "14x19", "16x18", "14x20", "16x19"]:
            entry = data["verified_witnesses"][key]
            self.assertGreater(entry["improvement"], 0)
        neg = data["negative_findings"]
        self.assertFalse(neg["23x24_w231_tabu"]["k33_zero_found"])
        self.assertEqual(neg["23x24_w231_tabu"]["new_min_k33"], 3)

    def test_colab_notebook_structure_and_valid_python_cells(self) -> None:
        self.assertTrue(NOTEBOOK_PATH.exists(), f"Missing {NOTEBOOK_PATH}")
        nb = json.loads(NOTEBOOK_PATH.read_text(encoding="utf-8"))
        self.assertEqual(nb.get("nbformat"), 4)
        code_cells = [c for c in nb.get("cells", []) if c.get("cell_type") == "code"]
        self.assertGreaterEqual(len(code_cells), 3)
        for idx, cell in enumerate(code_cells):
            src = "".join(cell.get("source", []))
            ast.parse(src, filename=f"cell_{idx}.py")


if __name__ == "__main__":
    unittest.main()
