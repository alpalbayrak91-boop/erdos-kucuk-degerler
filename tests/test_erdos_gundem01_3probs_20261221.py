#!/usr/bin/env python3
"""Unit tests for IS-GUNDEM-01 (Erdos #1080, #490, #1017) dual-engine verifier."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import erdos_gundem01_3probs_20261221 as mod


class TestErdosGundem01ThreeProblems(unittest.TestCase):
    def test_erdos_1080_dual_engine_n1_to_12(self) -> None:
        expected_f = [1, 2, 4, 5, 6, 8, 9, 12, 13, 14, 15, 18]
        expected_g = [0, 1, 2, 4, 6, 7, 9, 10, 12, 14, 16, 18]
        got_f = []
        got_g = []
        for n in range(1, 13):
            m = mod.floor_n_two_thirds(n)
            fa, _ = mod.erdos_1080_engine_a(n, m, forbid_c4=True, forbid_c6=True)
            fb = mod.erdos_1080_engine_b_independent(n, m, forbid_c4=True, forbid_c6=True)
            self.assertEqual(fa, fb)
            got_f.append(fa)

            ga, _ = mod.erdos_1080_engine_a(n - m, m, forbid_c4=False, forbid_c6=True)
            gb = mod.erdos_1080_engine_b_independent(n - m, m, forbid_c4=False, forbid_c6=True)
            self.assertEqual(ga, gb)
            got_g.append(ga)
        self.assertEqual(got_f, expected_f)
        self.assertEqual(got_g, expected_g)

    def test_erdos_490_dual_engine_n1_to_10_and_ratios_to_14(self) -> None:
        expected = [1, 2, 4, 6, 9, 12, 16, 20, 25, 28, 35, 40, 48, 50]
        got = []
        for N in range(1, 15):
            vb, ab, bb = mod.erdos_490_engine_b_ratios(N)
            self.assertEqual(mod.verify_490_witness(N, ab, bb), vb)
            if N <= 10:
                va, aa, ba = mod.erdos_490_engine_a_products(N)
                self.assertEqual(va, vb)
                self.assertEqual(mod.verify_490_witness(N, aa, ba), va)
            got.append(vb)
        self.assertEqual(got, expected)

    def test_erdos_1017_dual_engine_n1_to_6(self) -> None:
        expected = {
            1: [0],
            2: [0, 1],
            3: [0, 1, 2, 1],
            4: [0, 1, 2, 3, 4, 3, 1],
            5: [0, 1, 2, 3, 4, 5, 6, 5, 4, 4, 1],
            6: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 7, 6, 5, 5, 1],
        }
        for n in range(1, 7):
            row_b = mod.erdos_1017_row_noniso(n)
            self.assertEqual(row_b, expected[n])
            if n <= 5:
                row_a = mod.erdos_1017_row_bruteforce(n)
                self.assertEqual(row_a, expected[n])

    def test_tool_source_hygiene(self) -> None:
        src = (TOOLS_DIR / "erdos_gundem01_3probs_20261221.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)
        self.assertNotIn(chr(36), src)


if __name__ == "__main__":
    unittest.main()
