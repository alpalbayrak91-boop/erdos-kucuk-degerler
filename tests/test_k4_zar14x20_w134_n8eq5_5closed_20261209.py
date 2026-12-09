#!/usr/bin/env python3
"""Unittest suite for Zarankiewicz 14x20 w=134 five new n_8=5 closures."""

from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import k4_zar14x20_w134_n8eq5_5closed_verifier_20261209 as ver  # noqa: E402


class TestZar14x20W134N8Eq5FiveClosed(unittest.TestCase):
    def test_zero_assert_and_zero_ascii36_in_artifacts(self) -> None:
        py_files = [
            ROOT / "tools" / "k4_zar14x20_w134_n8eq5_5closed_verifier_20261209.py",
            ROOT / "tests" / "test_k4_zar14x20_w134_n8eq5_5closed_20261209.py",
        ]
        for p in py_files:
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden ASCII-36 byte in {p}")
            tree = ast.parse(raw.decode("utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert forbidden in {p}")
        lean_file = ROOT / "formal" / "Zar14x20W134N8Eq5FiveClosedSoundness20261209.lean"
        if lean_file.exists():
            self.assertNotIn(36, lean_file.read_bytes())
        bundle = ROOT / "data" / "k4_zar14x20_w134_n8eq5_5closed_20261209.json.xz"
        self.assertLess(bundle.stat().st_size, 25 * 1024 * 1024)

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

    def test_full_end_to_end_verification(self) -> None:
        rep = ver.verify_all()
        self.assertEqual(rep["status"], "PASS_5_NEW_N8EQ5_CLOSURES_N7_LE_5")
        tot = rep["totals"]
        self.assertEqual(tot["newly_closed_profiles"], 5)
        self.assertEqual(tot["closed_before"], 1785)
        self.assertEqual(tot["closed_after"], 1790)
        self.assertEqual(tot["open_after"], 67)
        self.assertEqual(tot["open_n8_ge_6"], 0)
        self.assertEqual(tot["open_n8_eq_5"], 2)
        self.assertEqual(tot["exact_integer_mbf_certs"], 60)
        self.assertEqual(tot["pure_rup_lrat_certs"], 11)
        self.assertEqual(tot["total_pure_rup_add_steps"], 42990)
        self.assertEqual(tot["total_rat_steps"], 0)


if __name__ == "__main__":
    unittest.main()
