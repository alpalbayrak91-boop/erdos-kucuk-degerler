#!/usr/bin/env python3
"""CI-safe unit tests for STRAT-17F1EA1D9F Shannon C7^5 & Ramsey R(3,10) Colab v6 package."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_colab_v6 as v6


class TestShannonRamseyColabV6(unittest.TestCase):
    def test_verified_c7_5_witnesses_exact_reverification(self) -> None:
        p = REPO_ROOT / "data" / "verified_witnesses" / "strat_17f1ea1d9f_verified_witnesses.json"
        self.assertTrue(p.exists(), f"Missing verified witness file: {p}")
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(data["currency"], "USD")
        self.assertTrue(data["all_verified_independent_sets"])
        self.assertFalse(data["target_c7_5_ge_368_reached"])

        c331 = data["shannon_c7_5_verified_codes"]["c7_5_full_lns_331"]
        v331 = v6.independent_verify_c7_code(c331["codewords"], 5)
        self.assertTrue(v331["valid"])
        self.assertEqual(v331["size"], 331)

        c287 = data["shannon_c7_5_verified_codes"]["c7_5_quotient_287"]
        v287 = v6.independent_verify_c7_code(c287["codewords"], 5)
        self.assertTrue(v287["valid"])
        self.assertEqual(v287["size"], 287)

    def test_candidate_aday_separation_and_ramsey_n40_i10_19(self) -> None:
        p = REPO_ROOT / "adaylar" / "STRAT-17F1EA1D9F" / "aday_arama_ve_dogrulama_logu.json"
        self.assertTrue(p.exists(), f"Missing candidate log: {p}")
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(data["classification"], "ADAY")
        rc = data["ramsey_r3_10_n40_candidate"]
        self.assertFalse(rc["valid_r3_10_witness"])
        ver = v6.independent_verify_ramsey_graph(rc["adj_masks"], 10)
        self.assertTrue(ver["symmetric_loopless"])
        self.assertEqual(ver["triangles"], 0)
        self.assertEqual(ver["edges"], 189)
        self.assertEqual(ver["exact_Ik"], 19)
        self.assertEqual(ver["deg_k_neighborhood_Ik"], 18)
        self.assertEqual(ver["non_neighborhood_Ik"], 1)
        self.assertFalse(ver["valid_r3_k_witness"])

    def test_colab_v6_notebook_structure(self) -> None:
        nb_path = REPO_ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_40_v6.ipynb"
        self.assertTrue(nb_path.exists())
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 5)
        full_src = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
        self.assertIn("solve_c7_5_quotient_cpsat", full_src)
        self.assertIn("solve_c7_5_full_lns_cpsat", full_src)
        self.assertIn("run_ramsey_c99_delta_tabu", full_src)
        self.assertIn("independent_verify_c7_code", full_src)
        self.assertIn("independent_verify_ramsey_graph", full_src)
        self.assertIn("route_witness_artifact", full_src)

    def test_optional_ortools_quotient_smoke(self) -> None:
        if v6.get_ortools_version() is None:
            self.skipTest("ortools not installed in bare CI environment")
        res = v6.solve_c7_5_quotient_cpsat(time_limit_sec=2.0, workers=2, seed=42)
        self.assertTrue(res["verified"])
        self.assertGreaterEqual(res["size"], 7)


if __name__ == "__main__":
    unittest.main()
