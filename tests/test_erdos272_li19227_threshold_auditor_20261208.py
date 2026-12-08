#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for tools/erdos272_li19227_threshold_auditor_20261208.py (pure stdlib, chr(36) == 0)."""
from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from tools import erdos272_li19227_threshold_auditor_20261208 as mod


class TestErdos272Li19227Auditor(unittest.TestCase):
    def test_audit_thresholds_and_gap(self) -> None:
        rep = mod.run_audit()
        self.assertTrue(rep["all_verified"])
        self.assertEqual(rep["main_commit"], "0067ba85cd7c26d0223f75a233de1a2c328f627d")
        th = rep["threshold_audit"]
        self.assertEqual(th["B_values"]["13"], 82)
        self.assertEqual(th["B_values"]["14"], 95)
        self.assertEqual(th["bridge_m42_barrier"]["min_N_for_m42_rate443"], 19628)
        self.assertTrue(th["bridge_m42_barrier"]["fails_at_19227"])
        self.assertEqual(th["literature_gap_summary"]["open_unformalized_finite_gap"], [15, 19226])

    def test_hygiene_zero_chr36_and_zero_assert(self) -> None:
        for p in (Path(mod.__file__).resolve(), Path(__file__).resolve()):
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0)
            tree = ast.parse(txt, filename=str(p))
            self.assertEqual(sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert)), 0)


if __name__ == "__main__":
    unittest.main()
