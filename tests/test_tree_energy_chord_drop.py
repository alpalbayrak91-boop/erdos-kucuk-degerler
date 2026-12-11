#!/usr/bin/env python3
"""CI-safe unit tests for tree adjacency-energy chord drop & unicyclic dual solvers."""
from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.tree_energy_chord_drop import (  # noqa: E402
    HAS_NUMPY,
    TREE_DROP_N3_17,
    UNICYCLIC_GAIN_N3_15,
    compute_tree_drop_engine_a,
    compute_tree_drop_engine_b_prufer,
    compute_tree_drop_engine_c_mod4,
    compute_unicyclic_gain_mod4_necklace,
    compute_unicyclic_gain_sn,
)


class TestTreeEnergyChordDrop(unittest.TestCase):
    def test_zero_ast_assert_and_zero_dollar_char(self) -> None:
        for rel in (
            "tools/tree_energy_chord_drop.py",
            "tests/test_tree_energy_chord_drop.py",
            "formal/TreeEnergyChordFilter.lean",
        ):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)
            if rel.endswith(".py"):
                tree = ast.parse(text)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(asserts), 0)

    def test_stdlib_only_three_engines_on_trees(self) -> None:
        seq_b = compute_tree_drop_engine_b_prufer(6)
        seq_a = compute_tree_drop_engine_a(8, use_numpy=False)
        seq_c, non_c4 = compute_tree_drop_engine_c_mod4(9, use_numpy=False)
        self.assertEqual(seq_b, [0, 1, 0, 2])
        self.assertEqual(seq_a, TREE_DROP_N3_17[:6])
        self.assertEqual(seq_c, TREE_DROP_N3_17[:7])
        self.assertEqual(non_c4, 0)
        if HAS_NUMPY:
            seq_c_np, non_c4_np = compute_tree_drop_engine_c_mod4(13, use_numpy=True)
            self.assertEqual(seq_c_np, TREE_DROP_N3_17[:11])
            self.assertEqual(non_c4_np, 0)

    def test_stdlib_only_unicyclic_dual_engines(self) -> None:
        u_sn = compute_unicyclic_gain_sn(6)
        u_m4 = compute_unicyclic_gain_mod4_necklace(8, use_numpy=False)
        self.assertEqual(u_sn, [0, 1, 0, 1])
        self.assertEqual(u_m4, UNICYCLIC_GAIN_N3_15[:6])
        self.assertEqual(u_sn, u_m4[:4])
        if HAS_NUMPY:
            u_m4_np = compute_unicyclic_gain_mod4_necklace(11, use_numpy=True)
            self.assertEqual(u_m4_np, UNICYCLIC_GAIN_N3_15[:9])


if __name__ == "__main__":
    unittest.main()
