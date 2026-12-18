#!/usr/bin/env python3
"""
Unit tests for STRAT-B148296860 (v34) Colab live witnesses, notebooks, and verifier.
Zero ast.Assert, zero ASCII 36, portable paths.
"""

from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import verify_shannon_ramsey_strat_b148296860 as verifier


class TestStratB148296860(unittest.TestCase):
    def test_01_verifier_negative_self_tests(self) -> None:
        res = verifier.run_self_tests()
        self.assertTrue(res["self_test_4_of_4_ok"])

    def test_02_live_artifacts_and_sha256(self) -> None:
        res = verifier.verify_live_artifacts()
        self.assertTrue(res["all_checks_passed"])
        self.assertGreaterEqual(res["shannon_size"], 367)
        self.assertLessEqual(res["ramsey_deg9_I10"], 20)
        self.assertLessEqual(res["ramsey_unrestricted_I10"], 17)

    def test_03_notebooks_valid_nbformat(self) -> None:
        for name in (
            "colab_shannon_c7_5_v34_strat_b148296860.ipynb",
            "colab_ramsey_r3_10_v34_strat_b148296860.ipynb",
        ):
            nb_path = ROOT / "notebooks" / name
            self.assertTrue(nb_path.exists(), f"Missing notebook {name}")
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            self.assertEqual(nb.get("nbformat"), 4)
            self.assertGreaterEqual(len(nb.get("cells", [])), 3)

    def test_04_combined_colab_tanik_schema(self) -> None:
        comb = json.loads((ROOT / "colab-tanik-20261218.json").read_text(encoding="utf-8"))
        self.assertEqual(comb["paket_kodu"], "STRAT-B148296860")
        self.assertEqual(comb["external_spend_usd"], 0.0)
        self.assertIn("shannon_c7_5", comb)
        self.assertIn("ramsey_r3_10_40", comb)
        self.assertIn("colab_quota_summary", comb)

    def test_05_no_ascii36_in_new_files(self) -> None:
        files = [
            ROOT / "tools" / "shannon_c7_5_v34_strat_b148296860.py",
            ROOT / "tools" / "ramsey_r3_10_v34_strat_b148296860.py",
            ROOT / "tools" / "build_notebooks_v34_strat_b148296860.py",
            ROOT / "tools" / "run_colab_v34_strat_b148296860.py",
            ROOT / "tools" / "verify_shannon_ramsey_strat_b148296860.py",
            ROOT / "tests" / "test_shannon_ramsey_strat_b148296860.py",
            ROOT / "colab-tanik-20261218.json",
        ]
        for fpath in files:
            raw = fpath.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, f"Forbidden ASCII 36 found in {fpath.name}")


if __name__ == "__main__":
    unittest.main()
