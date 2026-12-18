#!/usr/bin/env python3
"""Unit tests for STRAT-5C8A487F8E v39 (veira8897) Colab witnesses, notebooks, verifier, and Lean file."""

import ast
import json
import pathlib
import re
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import verify_shannon_ramsey_v39_veira8897_strat_5c8a487f8e as v39_verifier


class TestV39Veira8897Strat5C8A(unittest.TestCase):
    def test_independent_verifier_passes_with_negative_self_tests(self) -> None:
        report = v39_verifier.verify_all()
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(report["shannon_verified"]["size"], 367)
        self.assertEqual(report["shannon_verified"]["conflicts"], 0)
        self.assertEqual(report["shannon_verified"]["clique_violations_out_of_16807"], 0)
        self.assertEqual(report["shannon_stage1_proven_below_368"], 6)
        self.assertEqual(report["shannon_stage2_infeasible"], 6)
        self.assertEqual(report["ramsey_verified"]["best_deg9"]["triangles"], 0)
        self.assertEqual(report["ramsey_verified"]["best_deg9"]["exact_I10"], 20)
        self.assertEqual(report["ramsey_verified"]["best_unrestricted"]["triangles"], 0)
        self.assertEqual(report["ramsey_verified"]["best_unrestricted"]["exact_I10"], 17)
        self.assertEqual(report["ramsey_cayley_families_exhausted"], 2)
        for key in (
            "neg_1_shannon_conflict",
            "neg_2_shannon_duplicate",
            "neg_3_ramsey_triangle",
            "neg_4_ramsey_falsified_i10",
        ):
            self.assertEqual(report["negative_self_tests"][key], "REJECTED_OK")

    def test_acik_hata_kaydi_and_zero_raporda_kaldi_records(self) -> None:
        hata_path = REPO_ROOT / "logs" / "strat_5c8a487f8e_v39_veira8897_acik_hata_kaydi.json"
        data = json.loads(hata_path.read_text(encoding="utf-8"))
        self.assertIn("records", data)
        self.assertEqual(data["total_error_records"], len(data["records"]))
        self.assertGreaterEqual(len(data["records"]), 3)
        for rec in data["records"]:
            self.assertNotEqual(rec.get("status"), "RAPORDA_KALDI")
            self.assertNotEqual(rec.get("error_type"), "RAPORDA_KALDI")

    def test_notebooks_valid_nbformat_45(self) -> None:
        for name in (
            "colab_shannon_c7_5_v39_veira8897_strat_5c8a487f8e.ipynb",
            "colab_ramsey_r3_10_v39_veira8897_strat_5c8a487f8e.ipynb",
        ):
            nb_path = REPO_ROOT / "notebooks" / name
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            self.assertEqual(nb["nbformat"], 4)
            self.assertEqual(nb["nbformat_minor"], 5)
            self.assertGreaterEqual(len(nb["cells"]), 4)

    def test_lean_file_zero_sorry_zero_decide_in_code(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ShannonV39QuotientAndRamseyQ8Z5Obstruction20261218.lean"
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        code_only = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        self.assertNotIn("sorry", code_only)
        self.assertNotIn("decide", code_only)
        self.assertIn("theorem vt40_i10_eq_four_mul_i9", code_only)
        self.assertIn("theorem ramsey_r3_10_n40_degree_window", code_only)

    def test_zero_assert_in_v39_python_tools(self) -> None:
        for name in (
            "shannon_c7_5_v39_veira8897_strat_5c8a487f8e.py",
            "ramsey_r3_10_v39_veira8897_strat_5c8a487f8e.py",
            "run_colab_v39_veira8897_strat_5c8a487f8e.py",
            "verify_shannon_ramsey_v39_veira8897_strat_5c8a487f8e.py",
            "build_colab_notebooks_v39_veira8897_strat_5c8a487f8e.py",
        ):
            p = REPO_ROOT / "tools" / name
            src = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"KURAL-3 violation in {name}")
            tree = ast.parse(src)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {name}")


if __name__ == "__main__":
    unittest.main()
