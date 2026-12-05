#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Erdos Problem 585 non-GP(m,2) girth-7/8 witnesses (DALGA-E585-120503-mahokardas)."""
from __future__ import annotations
import pathlib
import sys
import unittest

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_TOOLS_DIR = _REPO_ROOT / "tools"
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

import e585_120503_mahokardas_girth8_rekorlar as mod

class TestE585Mahokardas120503Girth8Rekorlar(unittest.TestCase):
    def test_01_all_witnesses_roundtrip_and_beat_live(self) -> None:
        self.assertGreaterEqual(len(mod.CHAMPION_WITNESSES), 9)
        for n_exp, m_exp, lp, g6, _desc in mod.CHAMPION_WITNESSES:
            info = mod.audit_witness(n_exp, m_exp, lp, g6)
            self.assertEqual(info["n"], n_exp)
            self.assertEqual(info["m"], m_exp)
            self.assertGreater(info["gain"], 0)

    def test_02_kural3_zero_chr36(self) -> None:
        src = (_TOOLS_DIR / "e585_120503_mahokardas_girth8_rekorlar.py").read_bytes()
        self.assertEqual(src.count(36), 0)

    def test_03_milp_selftest(self) -> None:
        self.assertIsNotNone(mod.four_regular_subgraph(*mod.dec_graph6("D~{")))
        self.assertIsNone(mod.four_regular_subgraph(*mod.dec_graph6("D~w")))

if __name__ == "__main__":
    unittest.main()
