# SPDX-License-Identifier: MIT
"""Unit tests for tools/eq677_issue1517_verifier.py (teorth/equational_theories Issue #1517)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import eq677_issue1517_verifier as mod


class TestEq677Issue1517Verifier(unittest.TestCase):
    def test_small_orders_have_no_linear_e677(self) -> None:
        for n in (2, 3, 4):
            found = [
                (a, b)
                for a in range(n)
                for b in range(n)
                if mod.is_linear_e677(n, a, b)
            ]
            self.assertEqual(found, [])

    def test_commuting_model_mod_7(self) -> None:
        m = mod.verify_linear_model(7, 4, 1)
        self.assertTrue(m.left_comm)
        self.assertTrue(m.conj_closed)
        self.assertTrue(m.e255)
        self.assertTrue(m.faithful_left)
        self.assertTrue(m.quandle_idemp)
        self.assertTrue(m.quandle_ldist)
        self.assertEqual(m.fixer_count, 7)

    def test_non_commuting_models_mod_5_and_7(self) -> None:
        for n, a, b in ((5, 2, 4), (7, 4, 3)):
            m = mod.verify_linear_model(n, a, b)
            self.assertFalse(m.left_comm)
            self.assertTrue(m.conj_closed)
            self.assertTrue(m.e255)
            self.assertTrue(m.faithful_left)
            self.assertTrue(m.quandle_idemp)
            self.assertTrue(m.quandle_ldist)
            self.assertEqual(m.fixer_count, n)

    def test_scan_up_to_25_all_satisfy_theorems(self) -> None:
        models = mod.scan_linear_e677(25)
        self.assertGreaterEqual(len(models), 10)
        self.assertTrue(all(m.conj_closed for m in models))
        self.assertTrue(all(m.e255 for m in models))
        self.assertTrue(all(m.faithful_left for m in models))
        self.assertTrue(all(m.quandle_idemp for m in models))
        self.assertTrue(all(m.quandle_ldist for m in models))
        self.assertTrue(any(m.left_comm for m in models))
        self.assertTrue(any(not m.left_comm for m in models))

    def test_zero_chr36_in_artifacts(self) -> None:
        for rel in (
            "formal/Eq677Issue1517ConjClosureReduction.lean",
            "tools/eq677_issue1517_verifier.py",
            "tests/test_eq677_issue1517_verifier.py",
        ):
            text = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)


if __name__ == "__main__":
    unittest.main()
