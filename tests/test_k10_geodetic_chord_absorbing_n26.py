#!/usr/bin/env python3
"""
Zero-Assert Unit Test Suite for k10_geodetic_chord_absorbing_n26.py (IS-BLG-95FD2ED1).
Python -O compliant: zero ast.Assert nodes, zero chr(36) symbols.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import k10_geodetic_chord_absorbing_n26 as mod


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _require_eq(actual: object, expected: object, label: str) -> None:
    if actual != expected:
        raise ValueError(f"{label}: actual={actual!r} != expected={expected!r}")


class TestK10GeodeticChordAbsorbingN26(unittest.TestCase):
    def test_01_ast_and_forbidden_char_hygiene(self) -> None:
        targets = [
            TOOLS_DIR / "k10_geodetic_chord_absorbing_n26.py",
            Path(__file__).resolve(),
        ]
        for path in targets:
            raw = path.read_bytes()
            _require(36 not in raw, f"Forbidden byte 36 found in {path.name}")
            tree = ast.parse(raw.decode("utf-8"), filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    raise ValueError(f"Forbidden ast.Assert found in {path.name} at line {node.lineno}")

    def test_02_otter_a000081_and_a000055_n26(self) -> None:
        a81, a55 = mod.otter_a000081_a000055(26)
        _require_eq(a81[1:11], [1, 1, 2, 4, 9, 20, 48, 115, 286, 719], "A000081(1..10)")
        _require_eq(a55[21], 2144505, "A000055(21)")
        _require_eq(a55[26], 279793450, "A000055(26)")
        _require_eq(sum(a55[3:27]), 447672594, "sum A000055(3..26)")

    def test_03_p5_and_equilateral_spider_witnesses(self) -> None:
        p5 = [[1], [0, 2], [1, 3], [2, 4], [3]]
        _require_eq(mod.geodetic_number_bfs_setcover(p5), 2, "g(P_5)")
        _require_eq(mod.min_delta_g_all_chords_adj(p5), 0, "min_delta_g(P_5)")
        _require(mod.is_path_or_equilateral_spider_adj(p5), "P_5 NoDrop")

        s_113 = [[1, 2, 3], [0], [0], [0, 4], [3, 5], [4]]
        _require_eq(mod.min_delta_g_all_chords_adj(s_113), -1, "min_delta_g(S(1,1,3))")
        _require(not mod.is_path_or_equilateral_spider_adj(s_113), "S(1,1,3) unequal")

        s_222 = [[1, 3, 5], [0, 2], [1], [0, 4], [3], [0, 6], [5]]
        _require_eq(mod.min_delta_g_all_chords_adj(s_222), 0, "min_delta_g(S(2,2,2))")
        _require(mod.is_path_or_equilateral_spider_adj(s_222), "S(2,2,2) NoDrop")

    def test_04_full_absorbing_census_n3_to_n26_and_crosschecks(self) -> None:
        res = mod.run_absorbing_census(max_n=26, raw_crosscheck_max_n=16, bf_max_n=9, adj_max_n=12)
        _require_eq(res["bf_chords_checked"], 2049, "bf_chords_checked")
        _require_eq(res["total_free_trees_classified"], 447672594, "total_free_trees_classified")
        _require_eq(tuple(res["D_2_3_max"]), mod.EXPECTED_D2_3_26, "D_2(3..26)")
        _require_eq(tuple(res["D_1_only_3_max"]), mod.EXPECTED_D1_ONLY_3_26, "D_1_only(3..26)")
        _require_eq(tuple(res["NoDrop_3_max"]), mod.EXPECTED_NODROP_3_26, "NoDrop(3..26)")


if __name__ == "__main__":
    unittest.main()
