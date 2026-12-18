#!/usr/bin/env python3
"""Unit tests for STRAT-1861AEE429 (v32, Carbon COI=0) Shannon C7^5 & Ramsey R(3,10;40) Colab artifacts."""

import importlib.util
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
_SPEC = importlib.util.spec_from_file_location(
    "verify_shannon_ramsey_v32_strat_1861aee429",
    ROOT / "tools" / "verify_shannon_ramsey_v32_strat_1861aee429.py",
)
if _SPEC is None or _SPEC.loader is None:
    raise RuntimeError("Failed to load verify_shannon_ramsey_v32_strat_1861aee429.py")
verifier = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(verifier)


class TestShannonRamseyV32Strat1861AEE429(unittest.TestCase):
    def test_01_verifier_negative_and_algebraic_self_tests(self):
        self.assertTrue(verifier.run_self_tests())

    def test_02_live_v32_witness_json_sha256_and_hygiene(self):
        res = verifier.verify_live_files()
        self.assertTrue(res["shannon_sha256_ok"], res["shannon_sha_msg"])
        self.assertTrue(res["ramsey_sha256_ok"], res["ramsey_sha_msg"])
        self.assertTrue(res["hygiene_ok"]["ok"], str(res["hygiene_ok"]))
        self.assertTrue(res["all_checks_passed"], json.dumps(res, indent=2))

    def test_03_shannon_v32_twisted35_quotients_and_multibasin_lns(self):
        sh_data = json.loads(verifier.SHANNON_V32_JSON.read_text(encoding="utf-8"))
        self.assertEqual(sh_data["version"], "v32")
        self.assertEqual(sh_data["model"], "Carbon")
        self.assertIn(sh_data["status"], ("ACIK", "KANITLI"))
        tw = sh_data["stage1a_twisted_order35_cyclic_quotients"]
        self.assertEqual(len(tw), 3)
        for item in tw:
            self.assertEqual(item["total_orbits"], 481)
            self.assertEqual(item["self_independent_orbits"], 0)
            self.assertTrue(item["proven_optimal"])
            self.assertEqual(item["best_symmetric_size"], 0)
        s1b = sh_data["stage1b_order8_and_dihedral_d5_quotients"]
        self.assertEqual(s1b["order8_hyperoctahedral"]["total_orbits"], 2104)
        self.assertEqual(s1b["dihedral_D5"]["total_orbits"], 1855)
        self.assertIn("klein_V4_rev_neg", s1b)
        self.assertGreaterEqual(sh_data["stage2_cpp_multibasin_gls_harvester"]["harvested_basins_count"], 2)
        self.assertGreaterEqual(sh_data["stage3b_multibasin_oblique_3slab_cpsat"]["slabs_tested"], 7)
        self.assertEqual(sh_data["best_witness_verification"]["conflicts"], 0)
        self.assertEqual(sh_data["best_witness_verification"]["clique_violations_out_of_16807"], 0)
        self.assertGreaterEqual(sh_data["best_witness_verification"]["size"], 367)

    def test_04_ramsey_v32_all780_2vertex_closure_5v_cegar_and_tabu(self):
        rm_data = json.loads(verifier.RAMSEY_V32_JSON.read_text(encoding="utf-8"))
        self.assertEqual(rm_data["version"], "v32")
        self.assertEqual(rm_data["model"], "Carbon")
        self.assertIn(rm_data["status"], ("ACIK", "KANITLI"))
        s1a = rm_data["stage1a_all_780_pairs_zero_i10_closure"]
        self.assertEqual(s1a["deg9_seed"]["total_pairs_checked"], 780)
        self.assertEqual(s1a["unrestricted_seed"]["total_pairs_checked"], 780)
        self.assertTrue(s1a["deg9_seed"]["all_780_pairs_zero_i10_impossible_certified"])
        self.assertTrue(s1a["unrestricted_seed"]["all_780_pairs_zero_i10_impossible_certified"])
        s2 = rm_data["stage2_cpp_guided_tabu_kempe4"]
        self.assertTrue(s2["self_test_100_i10_tri_passed"])
        self.assertGreater(s2["evaluations"], 100000)
        self.assertEqual(rm_data["best_deg9_verification"]["triangles"], 0)
        self.assertLessEqual(rm_data["best_deg9_verification"]["max_deg"], 9)
        self.assertEqual(rm_data["best_unrestricted_verification"]["triangles"], 0)

    def test_05_v32_notebooks_and_lean_file_exist(self):
        for rel in (
            "notebooks/colab_shannon_c7_5_v32_strat_1861aee429.ipynb",
            "notebooks/colab_ramsey_r3_10_v32_strat_1861aee429.ipynb",
        ):
            nb_path = ROOT / rel
            self.assertTrue(nb_path.exists(), f"Missing notebook: {nb_path}")
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            self.assertEqual(nb.get("nbformat"), 4)
            self.assertGreaterEqual(len(nb.get("cells", [])), 5)
        lean_p = ROOT / "formal" / "ShannonC75Order8Twisted35AndRamsey2VertexObstruction20261217.lean"
        self.assertTrue(lean_p.exists())


if __name__ == "__main__":
    unittest.main()
