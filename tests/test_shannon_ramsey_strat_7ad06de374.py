#!/usr/bin/env python3
"""Unit tests for STRAT-7AD06DE374 v23 Shannon C7^5 and Ramsey R(3,10;40) Colab bundles."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))

import verify_shannon_ramsey_strat_7ad06de374 as verifier


class TestStrat7AD06DE374V23(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.out = verifier.verify_all()
        cls.sh_data = json.loads(verifier.SH_JSON.read_text(encoding="utf-8"))
        cls.rm_data = json.loads(verifier.RM_JSON.read_text(encoding="utf-8"))

    def test_overall_ok(self) -> None:
        self.assertTrue(self.out["ok"])

    def test_shannon_best_witness_valid(self) -> None:
        sb = self.out["shannon_best_overall"]
        self.assertGreaterEqual(sb["size"], 367)
        self.assertEqual(sb["conflicts"], 0)
        self.assertEqual(sb["clique_violations"], 0)

    def test_shannon_bls368_executed_live(self) -> None:
        st = self.sh_data["cpp_stage_bls368"]
        self.assertGreater(st["total_steps"], 0)
        self.assertGreaterEqual(st["threads"], 2)

    def test_ramsey_best_witness_valid(self) -> None:
        rb = self.out["ramsey_best_overall"]
        self.assertEqual(rb["n"], 40)
        self.assertEqual(rb["triangles"], 0)
        self.assertGreaterEqual(rb["min_deg"], 5)
        self.assertLessEqual(rb["max_deg"], 9)
        self.assertLessEqual(rb["exact_I10"], 21)

    def test_ramsey_incremental_selftest_passed(self) -> None:
        st = self.rm_data["cpp_stage_exact_delta_i10"]
        self.assertTrue(st["self_test_passed"])
        self.assertGreater(st["total_exact_delta_i10_evals"], 0)

    def test_notebook_valid_json(self) -> None:
        nb_path = REPO / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v23_strat_7ad06de374.ipynb"
        self.assertTrue(nb_path.exists())
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
        self.assertEqual(nb.get("nbformat"), 4)
        self.assertGreaterEqual(len(nb.get("cells", [])), 4)


if __name__ == "__main__":
    unittest.main()
