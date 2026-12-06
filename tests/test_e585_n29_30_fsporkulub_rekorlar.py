#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Erdos Problem 585 n=29..30 verified non-isomorphic record witnesses
(DALGA-E585-120605-fsporkulub, Cost: 0.0000 USD, 0 chr(36))."""
from __future__ import annotations

import pathlib
import sys
import unittest

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_TOOLS_DIR = _REPO_ROOT / "tools"
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

import e585_n29_30_fsporkulub_rekorlar as mod


class TestE585N29To30FsporkulubRekorlar(unittest.TestCase):
    def test_01_all_7_witnesses_anatomy_roundtrip_and_gain(self) -> None:
        best_by_n = {}
        for n_exp, m_exp, g6, _desc in mod.CHAMPION_WITNESSES_29_30:
            info = mod.audit_witness(n_exp, m_exp, g6)
            self.assertEqual(info["n"], n_exp)
            self.assertEqual(info["m"], m_exp)
            self.assertEqual(info["gain"], 1)
            self.assertEqual(info["a_card"], 13)
            self.assertLessEqual(info["max_deg_a_in_b"], 3)
            self.assertGreaterEqual(info["girth_b"], 5)
            best_by_n[n_exp] = max(best_by_n.get(n_exp, 0), m_exp)
        self.assertEqual(best_by_n, {29: 113, 30: 118})

    def test_02_pairwise_non_isomorphic_and_positive_isomorphism_control(self) -> None:
        counts = mod.verify_pairwise_non_isomorphic()
        self.assertEqual(counts, {29: 3, 30: 4})
        # Positive control: relabeling vertices 0 <-> 1 on W29_113_A MUST be detected as isomorphic
        n, edges = mod.dec_graph6(mod.CHAMPION_WITNESSES_29_30[0][2])
        perm = list(range(n))
        perm[0], perm[1] = perm[1], perm[0]
        relabeled = [(min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in edges]
        self.assertTrue(mod.are_isomorphic_exact(n, edges, relabeled))

    def test_03_kural3_zero_chr36_across_deliverables(self) -> None:
        paths = [
            _TOOLS_DIR / "e585_n29_30_fsporkulub_rekorlar.py",
            _REPO_ROOT / "tests" / "test_e585_n29_30_fsporkulub_rekorlar.py",
            _REPO_ROOT / "formal" / "Erdos585TwinApexDeficitAndSubgraphDescent.lean",
        ]
        for p in paths:
            self.assertEqual(p.read_bytes().count(36), 0, f"Found chr(36) in {p}")

    def test_04_milp_self_test_and_sample_witness(self) -> None:
        if not mod.HAS_SCIPY:
            self.skipTest("scipy not available")
        self.assertIsNotNone(mod.four_regular_subgraph(*mod.dec_graph6("D~{")))
        self.assertIsNone(mod.four_regular_subgraph(*mod.dec_graph6("D~w")))
        n, edges = mod.dec_graph6(mod.CHAMPION_WITNESSES_29_30[0][2])
        self.assertIsNone(mod.four_regular_subgraph(n, edges))


if __name__ == "__main__":
    unittest.main()
