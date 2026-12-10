#!/usr/bin/env python3
"""Unit tests for b2_grid_r3_n36_r4_n33_lrat_verifier_20261210.py (python3 -O safe)."""

from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import b2_grid_r3_n36_r4_n33_lrat_verifier_20261210 as ver


class TestB2GridR3N36R4N33Verifier(unittest.TestCase):
    def test_all_15_witnesses_dual_engine(self) -> None:
        res = ver.verify_all(check_host_certs=True)
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["witness_count"], 15)
        self.assertEqual(res["exact_closure_count"], 12)
        self.assertEqual(res["total_pure_rup_steps"], 74585)
        self.assertEqual(res["total_rat_steps"], 0)

    def test_exact_closures_match_witness_upper_bounds(self) -> None:
        by_grid = {w["grid"]: w for w in ver.WITNESSES}
        for cert in ver.EXPECTED_LRAT_CERTS:
            grid = f"P_{cert['m']}xP_{cert['n']}"
            self.assertIn(grid, by_grid)
            self.assertEqual(by_grid[grid]["T"], cert["exact_b2"])
            self.assertEqual(cert["T_unsat"] + 1, cert["exact_b2"])

    def test_hygiene_zero_chr36_and_zero_ast_assert(self) -> None:
        py_files = [
            REPO_ROOT / "tools" / "b2_grid_r3_n36_r4_n33_lrat_verifier_20261210.py",
            REPO_ROOT / "tests" / "test_b2_grid_r3_n36_r4_n33_lrat_verifier_20261210.py",
        ]
        lean_file = REPO_ROOT / "formal" / "GridB2Row3To36Row4To33GenuineRupSoundness.lean"
        for p in py_files:
            src = p.read_text(encoding="utf-8")
            self.assertEqual(src.count(chr(36)), 0, f"Found ASCII-36 in {p}")
            tree = ast.parse(src)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"Found ast.Assert in {p}")
        lean_src = lean_file.read_text(encoding="utf-8")
        self.assertEqual(lean_src.count(chr(36)), 0)
        code_lines = []
        in_block = False
        for ln in lean_src.splitlines():
            s = ln.strip()
            if s.startswith("/-!") or s.startswith("/-"):
                in_block = True
            if in_block:
                if "-/" in s:
                    in_block = False
                continue
            if s.startswith("--"):
                continue
            code_lines.append(ln)
        code_body = chr(10).join(code_lines)
        for forbidden in ("sorry", "axiom ", "native_decide", "set_option"):
            self.assertNotIn(forbidden, code_body)


if __name__ == "__main__":
    unittest.main()
