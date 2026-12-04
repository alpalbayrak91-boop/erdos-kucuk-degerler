#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Erdos Problem 585 n=31..38 verified record witnesses (DALGA-E585-120401-gugilokan7)."""
from __future__ import annotations

import pathlib
import sys
import unittest

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_TOOLS_DIR = _REPO_ROOT / "tools"
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

import e585_n31_38_gugilokan7_rekorlar as mod


class TestE585N31To38Gugilokan7Rekorlar(unittest.TestCase):
    def test_01_all_14_witnesses_decode_roundtrip_and_beat_baseline(self) -> None:
        best_by_n = {}
        for n_exp, m_exp, g6, _desc in mod.CHAMPION_WITNESSES_31_38:
            info = mod.audit_witness(n_exp, m_exp, g6)
            self.assertEqual(info["n"], n_exp)
            self.assertEqual(info["m"], m_exp)
            self.assertGreater(info["gain"], 0)
            best_by_n[n_exp] = max(best_by_n.get(n_exp, 0), m_exp)
        self.assertEqual(sorted(best_by_n.keys()), list(range(31, 39)))
        self.assertEqual(
            sum(best_by_n[k] - mod.INITIAL_LIVE_BASELINES_31_38[k] for k in best_by_n),
            8,
        )

    def test_02_kural3_zero_chr36(self) -> None:
        src = (_TOOLS_DIR / "e585_n31_38_gugilokan7_rekorlar.py").read_bytes()
        self.assertEqual(src.count(36), 0)

    def test_03_milp_self_test_and_sample_witness(self) -> None:
        if not mod.HAS_SCIPY:
            self.skipTest("scipy not available")
        self.assertIsNotNone(mod.four_regular_subgraph(*mod.dec_graph6("D~{")))
        self.assertIsNone(mod.four_regular_subgraph(*mod.dec_graph6("D~w")))
        # Verify W31_123_A (fastest witness) with exact HiGHS MILP
        n, edges = mod.dec_graph6(mod.CHAMPION_WITNESSES_31_38[0][2])
        self.assertIsNone(mod.four_regular_subgraph(n, edges))


if __name__ == "__main__":
    unittest.main()
