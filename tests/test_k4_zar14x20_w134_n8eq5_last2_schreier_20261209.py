#!/usr/bin/env python3
"""Unittest suite for Zarankiewicz 14x20 w=134 final two n_8=5 closures (unconditional n_8<=4)."""

from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import k4_zar14x20_w134_n8eq5_last2_schreier_verifier_20261209 as ver  # noqa: E402


class TestZar14x20W134N8Eq5LastTwoClosed(unittest.TestCase):
    def test_zero_assert_and_zero_ascii36_in_artifacts(self) -> None:
        py_files = [
            ROOT / "tools" / "k4_zar14x20_w134_n8eq5_last2_schreier_verifier_20261209.py",
            ROOT / "tests" / "test_k4_zar14x20_w134_n8eq5_last2_schreier_20261209.py",
        ]
        for p in py_files:
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden ASCII-36 byte in {p}")
            tree = ast.parse(raw.decode("utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert forbidden in {p}")
        lean_file = ROOT / "formal" / "Zar14x20W134N8Le4UnconditionalSoundness20261209.lean"
        if lean_file.exists():
            self.assertNotIn(36, lean_file.read_bytes())
        bundle = ROOT / "data" / "k4_zar14x20_w134_n8eq5_last2_closed_20261209.json.xz"
        self.assertLess(bundle.stat().st_size, 20 * 1024 * 1024)

    def test_pure_rup_lrat_rejects_rat_hint(self) -> None:
        dimacs = b"p cnf 1 2\n1 0\n-1 0\n"
        bad_lrat = b"3 0 -1 2 0\n"
        with self.assertRaises(RuntimeError):
            ver.verify_pure_rup_lrat(dimacs, bad_lrat)

    def test_pure_rup_lrat_accepts_minimal_unsat(self) -> None:
        dimacs = b"p cnf 1 2\n1 0\n-1 0\n"
        good_lrat = b"3 0 1 2 0\n"
        rep = ver.verify_pure_rup_lrat(dimacs, good_lrat)
        self.assertTrue(rep["derived_empty"])
        self.assertEqual(rep["rat_steps"], 0)
        self.assertEqual(rep["add_steps"], 1)

    def test_full_unconditional_n8_le_4_closure(self) -> None:
        rep = ver.verify_all()
        self.assertEqual(rep["status"], "PASS_ALL_N8EQ5_CLOSED_N8_LE_4_UNCONDITIONAL")
        tot = rep["totals"]
        self.assertEqual(tot["newly_closed_profiles"], 2)
        self.assertEqual(tot["closed_before_on_7a4217d4c093"], 1790)
        self.assertEqual(tot["closed_after_on_7a4217d4c093"], 1792)
        self.assertEqual(tot["open_after_on_7a4217d4c093"], 65)
        self.assertEqual(tot["open_n8_ge_6"], 0)
        self.assertEqual(tot["open_n8_eq_5"], 0)
        self.assertEqual(tot["unconditional_upper_bound_n8"], 4)
        self.assertEqual(tot["exact_integer_mbf_certs"], 258)
        self.assertEqual(tot["pure_rup_lrat_certs"], 32)
        self.assertEqual(tot["total_pure_rup_add_steps"], 193087)
        self.assertEqual(tot["total_rat_steps"], 0)
        p1 = rep["per_profile"]["8:5,7:5,6:9,5:1"]
        self.assertEqual(p1["mbf_branches"], 50)
        self.assertEqual(p1["lrat_branches"], 6)
        self.assertEqual(p1["pure_rup_steps"], 71620)
        p2 = rep["per_profile"]["8:5,7:4,6:11"]
        self.assertEqual(p2["mbf_branches"], 208)
        self.assertEqual(p2["lrat_branches"], 26)
        self.assertEqual(p2["pure_rup_steps"], 121467)


if __name__ == "__main__":
    unittest.main()
