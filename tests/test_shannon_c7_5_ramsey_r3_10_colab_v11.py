#!/usr/bin/env python3
"""Unit tests for AlpLab KONU-4 v11 (STRAT-97D56D3B84): Shannon C_7^5 & Ramsey R(3,10; 40)."""
from __future__ import annotations

import ast
import json
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_colab_v11 as v11


class TestShannonC75RamseyR310V11(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.v10_path = (
            REPO_ROOT
            / "data"
            / "verified_witnesses"
            / "strat_579767b764_v10_verified_witnesses_and_bicirculant_cert.json"
        )
        cls.v11_path = (
            REPO_ROOT
            / "data"
            / "verified_witnesses"
            / "strat_97d56d3b84_v11_plateau_closure_and_bicirculant_deg7_cert.json"
        )
        cls.nb_path = (
            REPO_ROOT
            / "notebooks"
            / "colab_shannon_c7_5_368_and_ramsey_r3_10_v11.ipynb"
        )
        cls.v10_data = json.loads(cls.v10_path.read_text(encoding="utf-8"))
        cls.v11_data = json.loads(cls.v11_path.read_text(encoding="utf-8"))

    def test_01_c7_5_base_367_witness_and_s0_2swap_audit(self) -> None:
        cw = self.v10_data["shannon_c7_5_v10"]["codewords"]
        ver = v11.verify_c7_5_independent_set(cw)
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["size"], 367)
        self.assertEqual(ver["conflicts"], 0)
        self.assertEqual(
            ver["sha256"],
            self.v11_data["shannon_c7_5_v11_2swap_closure_cert"]["base_witness_sha256"],
        )
        audit = v11.certify_c7_5_single_state_swaps(cw)
        self.assertEqual(audit["size"], 367)
        self.assertEqual(audit["plateau_1for1_options"], 10)
        self.assertEqual(audit["hits_1for2"], 0)
        self.assertEqual(audit["two_tight_active_pairs"], 250)
        self.assertEqual(audit["genuine_2for2_moves"], 0)
        self.assertEqual(audit["hits_2for3"], 0)
        self.assertEqual(
            audit["tightness_histogram"],
            self.v11_data["shannon_c7_5_v11_2swap_closure_cert"]["s0_tightness_histogram"],
        )

    def test_02_ramsey_v10_baselines_exact_verification(self) -> None:
        gen_masks = self.v10_data["ramsey_r3_10_n40_near_witnesses_v10"]["best_tf_general"]["adj_masks"]
        deg9_masks = self.v10_data["ramsey_r3_10_n40_near_witnesses_v10"]["best_deg9_valid"]["adj_masks"]
        gen_ver = v11.verify_ramsey_r3_k_masks(gen_masks, k=10)
        deg9_ver = v11.verify_ramsey_r3_k_masks(deg9_masks, k=10)
        self.assertEqual(gen_ver["triangles"], 0)
        self.assertEqual(gen_ver["exact_Ik"], 19)
        self.assertEqual(gen_ver["deg_max"], 10)
        self.assertEqual(deg9_ver["triangles"], 0)
        self.assertEqual(deg9_ver["exact_Ik"], 21)
        self.assertEqual(deg9_ver["deg_max"], 9)
        self.assertTrue(deg9_ver["degree_valid_le_k_minus_1"])
        self.assertTrue(v11.has_i10_fast(deg9_masks))

    def test_03_z20x2_deg7_boundary_subset_and_cert_totals(self) -> None:
        tf_circs = v11.enumerate_tf_circulants_z20()
        self.assertEqual(len(tf_circs), 106)
        sub = v11.certify_z20x2_bicirculant_deg7_boundary(max_pairs=25)
        self.assertGreater(sub["total_deg7_boundary_checked"], 0)
        self.assertEqual(sub["r3_10_witnesses_found"], 0)
        cert = self.v11_data["ramsey_r3_10_n40_bicirculant_z20x2_deg7_boundary_cert"]
        self.assertEqual(cert["deg7_boundary_canonical_graphs_checked"], 198923)
        self.assertEqual(
            cert["deg7_single_block_alpha_ge_10_shortcut"]
            + cert["deg7_full_40v_exact_i10_certified"],
            cert["deg7_boundary_canonical_graphs_checked"],
        )
        self.assertEqual(
            cert["deg7_boundary_canonical_graphs_checked"]
            + cert["combined_with_v10_deg_8_9_graphs"],
            cert["total_z20x2_deg_7_to_9_canonical_graphs_certified"],
        )

    def test_04_colab_v11_notebook_integrity_and_policy(self) -> None:
        raw = self.nb_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw)
        nb = json.loads(raw)
        self.assertEqual(nb["nbformat"], 4)
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        self.assertGreaterEqual(len(code_cells), 4)
        for idx, cell in enumerate(code_cells):
            src = "".join(cell["source"])
            ast.parse(src, filename=f"cell_{idx}.py")
            self.assertNotIn("playwright", src.lower())
            self.assertNotIn("selenium", src.lower())

    def test_05_embedded_cpp17_source_and_zero_ascii36(self) -> None:
        cpp = v11.generate_ramsey_r3_10_cpp17_source()
        self.assertIn("delta_i10_flip", cpp)
        self.assertIn("__builtin_popcountll", cpp)
        self.assertNotIn(chr(36), cpp)
        cert_raw = self.v11_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), cert_raw)


if __name__ == "__main__":
    unittest.main()
