#!/usr/bin/env python3
"""Unit tests for STRAT-1861AEE429 (v31) Shannon C7^5 & Ramsey R(3,10;40) Colab High-RAM artifacts."""

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import verify_shannon_ramsey_strat_1861aee429 as verifier


class TestShannonRamseyStrat1861AEE429(unittest.TestCase):
    def test_01_verifier_negative_self_tests(self):
        self.assertTrue(verifier.run_self_tests())

    def test_02_live_witness_json_and_sha256(self):
        res = verifier.verify_live_files()
        self.assertTrue(res["shannon_sha256_ok"], res["shannon_sha_msg"])
        self.assertTrue(res["ramsey_sha256_ok"], res["ramsey_sha_msg"])
        self.assertTrue(res["all_checks_passed"], json.dumps(res, indent=2))

    def test_03_shannon_v31_z5_and_oblique_lns(self):
        sh_data = json.loads(verifier.SHANNON_JSON.read_text(encoding="utf-8"))
        self.assertIn(sh_data["status"], ("ACIK", "KANITLI"))
        self.assertEqual(sh_data["stage1_z5_cyclic_quotient_cpsat"]["self_independent_5orbits"], 3262)
        self.assertTrue(sh_data["stage1_z5_cyclic_quotient_cpsat"]["verified_ok"])
        self.assertGreaterEqual(sh_data["stage2_oblique_hyperplane_lns_cpsat"]["slices_tested"], 4)
        self.assertGreaterEqual(sh_data["best_witness_verification"]["size"], 367)
        self.assertEqual(sh_data["best_witness_verification"]["conflicts"], 0)
        self.assertEqual(sh_data["best_witness_verification"]["clique_violations_out_of_16807"], 0)

    def test_04_ramsey_v31_1vertex_audit_and_tabu(self):
        rm_data = json.loads(verifier.RAMSEY_JSON.read_text(encoding="utf-8"))
        self.assertIn(rm_data["status"], ("ACIK", "KANITLI"))
        self.assertEqual(rm_data["stage1a_1vertex_exact_rewire_audit"]["deg9_seed"]["vertices_checked"], 40)
        self.assertEqual(rm_data["stage1a_1vertex_exact_rewire_audit"]["unrestricted_seed"]["vertices_checked"], 40)
        s2 = rm_data["stage2_cpp_adaptive_tabu_3path"]
        self.assertTrue(s2["self_test_100_i10_tri_passed"])
        self.assertGreater(s2["evaluations"], 100000)
        self.assertEqual(rm_data["best_deg9_verification"]["triangles"], 0)
        self.assertLessEqual(rm_data["best_deg9_verification"]["max_deg"], 9)

    def test_05_colab_notebooks_valid_nbformat_v4(self):
        for rel in (
            "notebooks/colab_shannon_c7_5_v31_strat_1861aee429.ipynb",
            "notebooks/colab_ramsey_r3_10_v31_strat_1861aee429.ipynb",
        ):
            nb_path = ROOT / rel
            self.assertTrue(nb_path.exists(), f"Missing notebook: {nb_path}")
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            self.assertEqual(nb.get("nbformat"), 4)
            self.assertGreaterEqual(len(nb.get("cells", [])), 3)


if __name__ == "__main__":
    unittest.main()
