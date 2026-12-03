#!/usr/bin/env python3
"""CI-safe unit tests for STRAT-3ECA3601CF Shannon C7^5 & Ramsey R(3,10) Colab v5 package."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_colab_v5 as v5


class TestShannonRamseyColabV5(unittest.TestCase):
    def test_verified_witnesses_file_and_exact_reverification(self) -> None:
        p = REPO_ROOT / "data" / "verified_witnesses" / "strat_3eca3601cf_verified_witnesses.json"
        self.assertTrue(p.exists(), f"Missing verified witness file: {p}")
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertTrue(data["all_verified"])
        self.assertEqual(data["currency"], "USD")

        c7_2 = data["shannon_verified_witnesses"]["c7_2_optimal_10"]
        self.assertEqual(c7_2["size"], 10)
        self.assertTrue(v5.verify_c7_code(c7_2["codewords"], 2))

        c7_3 = data["shannon_verified_witnesses"]["c7_3_optimal_33"]
        self.assertEqual(c7_3["size"], 33)
        self.assertTrue(v5.verify_c7_code(c7_3["codewords"], 3))

        for key in ("r3_4_n8_circulant", "r3_5_n13_circulant"):
            w = data["ramsey_verified_witnesses"][key]
            ver = v5.verify_ramsey_witness(w["adj_masks"], w["k"])
            self.assertTrue(ver["valid_ramsey_witness"], f"Invalid witness {key}: {ver}")
            self.assertEqual(ver["triangles"], 0)
            self.assertEqual(ver["exact_Ik"], 0)

    def test_unverified_folder_separation_and_telemetry(self) -> None:
        p = REPO_ROOT / "unverified" / "STRAT-3ECA3601CF" / "unverified_search_log.json"
        self.assertTrue(p.exists(), f"Missing unverified log: {p}")
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertFalse(data["verified_target_reached"])
        self.assertEqual(data["ramsey_r3_10_n40_tabu_2opt"]["best_triangles"], 0)
        self.assertGreater(data["ramsey_r3_10_n40_tabu_2opt"]["best_I10"], 0)
        self.assertEqual(data["compute_telemetry"]["colab_cu_consumed_this_turn"], 0.0)

    def test_colab_v5_notebook_structure(self) -> None:
        nb_path = REPO_ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_40_v5.ipynb"
        self.assertTrue(nb_path.exists())
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 5)
        full_src = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
        self.assertIn("ortools", full_src)
        self.assertIn("estimate_colab_cu", full_src)
        self.assertIn("route_and_save_result", full_src)

    def test_cu_estimator(self) -> None:
        self.assertAlmostEqual(v5.estimate_colab_cu(3600.0, "tpu_96core"), 1.76, places=5)
        self.assertAlmostEqual(v5.estimate_colab_cu(0.0, "a100_gpu"), 0.0, places=5)

    def test_optional_ortools_cpsat_smoke(self) -> None:
        if v5.get_ortools_version() is None:
            self.skipTest("ortools not installed in bare CI environment")
        r2 = v5.solve_c7_box_cpsat(2, time_limit_sec=5.0, workers=2)
        self.assertEqual(r2["size"], 10)
        self.assertTrue(r2["verified"])
        r34 = v5.solve_ramsey_circulant_cpsat(8, 4, time_limit_sec=5.0)
        self.assertTrue(r34["verified"])


if __name__ == "__main__":
    unittest.main()
