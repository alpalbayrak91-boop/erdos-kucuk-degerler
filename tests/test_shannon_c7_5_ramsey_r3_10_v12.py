#!/usr/bin/env python3
"""Unit tests for AlpLab KONU-4 v12 (STRAT-362B657E4D): Shannon C_7^5 non-PS modular/quotient audit
and Ramsey R(3,10; 40) exhaustive non-Abelian 2-orbit D_10 x 2 bi-Cayley certification."""
from __future__ import annotations

import ast
import json
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_v12 as v12


class TestShannonC75RamseyR310V12(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cert_path = (
            REPO_ROOT
            / "data"
            / "verified_witnesses"
            / "strat_362b657e4d_v12_non_ps_mod_codes_and_d10x2_cert.json"
        )
        cls.nb_shannon = (
            REPO_ROOT
            / "notebooks"
            / "colab_shannon_c7_5_368_non_ps_quotient_lns_v12.ipynb"
        )
        cls.nb_ramsey = (
            REPO_ROOT
            / "notebooks"
            / "colab_ramsey_r3_10_40_d10x2_and_bls_cpsat_v12.ipynb"
        )
        cls.cert = json.loads(cls.cert_path.read_text(encoding="utf-8"))

    def test_01_z7_shift_quotient_classes_and_degrees(self) -> None:
        shifts = v12.enumerate_canonical_z7_shifts()
        self.assertEqual(len(shifts), 14)
        self.assertEqual(shifts[0], ((0, 0, 0, 1, 2), 188))
        self.assertEqual(
            len(shifts),
            self.cert["shannon_c7_5_v12_non_ps_quotient_and_modular_cert"]["z7_shift_quotient_classes_total"],
        )

    def test_02_modular_32distinct_outlier_m44_exact_mis(self) -> None:
        ws44 = v12.find_32distinct_weights(44)
        self.assertEqual(len(ws44), 234)
        ps_res = v12.eval_exact_modular_code_single_weight(44, (1, 5, 7, 9, 19))
        self.assertEqual(ps_res["raw_size"], 382)
        self.assertEqual(ps_res["conflict_edges"], 38)
        self.assertEqual(ps_res["exact_mis"], 357)
        ru_res = v12.eval_exact_modular_code_single_weight(44, (1, 2, 5, 9, 19))
        self.assertEqual(ru_res["raw_size"], 382)
        self.assertEqual(ru_res["conflict_edges"], 156)
        self.assertEqual(ru_res["exact_mis"], 283)
        self.assertEqual(ps_res["exact_mis"] - ru_res["exact_mis"], 74)

    def test_03_d10_group_axioms_and_subset_certification(self) -> None:
        for x in range(20):
            self.assertEqual(v12.D10_MUL[x][v12.D10_INV[x]], 0)
            self.assertEqual(v12.D10_MUL[v12.D10_INV[x]][x], 0)
        self.assertNotEqual(v12.D10_MUL[1][10], v12.D10_MUL[10][1])
        sub = v12.certify_d10x2_deg7_9_subset(max_canonical_A=2, verify_tf_samples=40)
        self.assertEqual(sub["canonical_A_total"], 44)
        self.assertGreater(sub["graphs_certified"], 0)
        self.assertEqual(sub["r3_10_witnesses_found"], 0)
        d10_cert = self.cert["ramsey_r3_10_n40_d10x2_nonabelian_bicayley_cert"]
        self.assertEqual(d10_cert["canonical_d10x2_graphs_certified"], 466249)
        self.assertEqual(
            d10_cert["combined_2orbit_bicayley_deg_7_to_9_total"]["z20x2_abelian_v10_v11"]
            + d10_cert["combined_2orbit_bicayley_deg_7_to_9_total"]["d10x2_nonabelian_v12"],
            958140,
        )

    def test_04_both_colab_v12_notebooks_ast_and_policy(self) -> None:
        for nb_path in (self.nb_shannon, self.nb_ramsey):
            raw = nb_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, f"Forbidden ASCII 36 found in {nb_path.name}")
            nb = json.loads(raw)
            self.assertEqual(nb["nbformat"], 4)
            code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
            self.assertGreaterEqual(len(code_cells), 4)
            for idx, cell in enumerate(code_cells):
                src = "".join(cell["source"])
                ast.parse(src, filename=f"{nb_path.name}_cell_{idx}.py")
                self.assertNotIn("playwright", src.lower())
                self.assertNotIn("selenium", src.lower())

    def test_05_cert_json_zero_ascii36(self) -> None:
        raw = self.cert_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw)


if __name__ == "__main__":
    unittest.main()
