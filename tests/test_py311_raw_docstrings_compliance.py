#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""Repository-wide Python 3.11+ invalid escape sequence & raw docstring regression gate."""
from __future__ import annotations

import ast
import pathlib
import unittest
import warnings

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestPy311RawDocstringsCompliance(unittest.TestCase):
    def test_zero_invalid_escape_warnings_across_all_python_files(self) -> None:
        offenders: list[str] = []
        py_files = sorted(
            p for p in REPO_ROOT.rglob("*.py") if ".git" not in p.parts and "__pycache__" not in p.parts
        )
        self.assertGreaterEqual(len(py_files), 15)
        for pf in py_files:
            src = pf.read_text(encoding="utf-8")
            with warnings.catch_warnings(record=True) as caught:
                warnings.simplefilter("always", DeprecationWarning)
                warnings.simplefilter("always", SyntaxWarning)
                ast.parse(src, filename=str(pf.relative_to(REPO_ROOT)))
            for w in caught:
                msg = str(w.message)
                if "invalid escape sequence" in msg:
                    offenders.append(f"{pf.relative_to(REPO_ROOT)}:{w.lineno}: {msg}")
        self.assertEqual(offenders, [], f"Invalid backslash escapes detected: {offenders}")

    def test_target_tools_use_raw_module_docstrings(self) -> None:
        e585_src = (REPO_ROOT / "tools" / "e585_n33_47_faruki9853_rekorlar.py").read_text(encoding="utf-8")
        k10_src = (REPO_ROOT / "tools" / "k10_mostar_braess_trees.py").read_text(encoding="utf-8")
        self.assertIn('r"""Erdos Problem 585', e585_src)
        self.assertTrue(k10_src.startswith('r"""KONU-10: Mostar-Braess'))


if __name__ == "__main__":
    unittest.main()
