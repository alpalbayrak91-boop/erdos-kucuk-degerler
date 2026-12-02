#!/usr/bin/env python3
"""Unit tests for Erdos 895, 932, and 1206 small values and post-Jan-2026 OEIS audit."""
from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from erdos_895_932_1206_small_values import (  # noqa: E402
    EXPECTED_C895_1_TO_18,
    EXPECTED_E895_FULL_1_TO_17,
    OEIS_A387863_PREFIX_12,
    OEIS_A387864_PREFIX_12,
    OEIS_A401479_1_TO_72,
    is_cube_sidon,
    is_valid_895,
    solve_1206_bruteforce,
    solve_1206_combination_search,
    solve_1206_kernelized,
    solve_895_bruteforce,
    solve_895_edge_backtrack,
    solve_895_vertex_extension,
    verify_932,
)


class TestErdos8959321206SmallValues(unittest.TestCase):
    def test_erdos_895_complete_support_and_dual_methods(self) -> None:
        res = solve_895_vertex_extension(18)
        e_seq = res["e_seq"]
        c_seq = res["c_seq"]
        witnesses = res["witnesses"]

        self.assertEqual(tuple(e_seq), EXPECTED_E895_FULL_1_TO_17)
        self.assertEqual(tuple(c_seq), EXPECTED_C895_1_TO_18)
        self.assertEqual(res["total_positive_graphs"], 959397)
        self.assertEqual(c_seq[17], 0)

        for n_val in range(1, 18):
            wit = witnesses[n_val]
            self.assertEqual(len(wit), e_seq[n_val - 1])
            self.assertTrue(is_valid_895(n_val, wit))

        for n_val in range(1, 7):
            self.assertEqual(solve_895_bruteforce(n_val), (e_seq[n_val - 1], c_seq[n_val - 1]))

        for n_val in range(7, 10):
            e_bt, c_bt, wit_bt = solve_895_edge_backtrack(n_val, count_all=True)
            self.assertEqual((e_bt, c_bt), (e_seq[n_val - 1], c_seq[n_val - 1]))
            self.assertIsNotNone(wit_bt)
            self.assertTrue(is_valid_895(n_val, wit_bt or []))

    def test_erdos_932_dual_sieve_and_oeis_crossrefs(self) -> None:
        res = verify_932(2000)
        self.assertEqual(
            res["a_932_1_to_60"][:30],
            [
                0, 0, 0, 2, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 2,
                1, 0, 1, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 5,
            ],
        )
        self.assertEqual(
            res["p_ge1_1_to_30"][:15],
            [7, 13, 23, 31, 47, 53, 61, 73, 79, 89, 113, 127, 131, 139, 157],
        )
        self.assertEqual(
            res["r_ge1_1_to_30"][:15],
            [4, 6, 9, 11, 15, 16, 18, 21, 22, 24, 30, 31, 32, 34, 37],
        )
        self.assertEqual(tuple(res["p_ge2_first_12"]), OEIS_A387863_PREFIX_12)
        self.assertEqual(tuple(res["r_ge2_first_12"]), OEIS_A387864_PREFIX_12)

    def test_erdos_1206_a401479_parity_and_drop_indices(self) -> None:
        res = solve_1206_kernelized(120)
        s_seq = res["s_seq"]
        drops = res["drop_indices"]
        dropped_by_n = res["dropped_by_n"]

        self.assertEqual(tuple(s_seq[:72]), OEIS_A401479_1_TO_72)
        self.assertEqual(s_seq[:45], solve_1206_combination_search(45))
        for n_val in range(1, 13):
            self.assertEqual(solve_1206_bruteforce(n_val), s_seq[n_val - 1])

        self.assertEqual(
            drops,
            [12, 24, 32, 34, 39, 51, 53, 55, 60, 68, 69, 80, 82, 84, 96, 99, 102, 108, 109, 113],
        )
        kept34 = [x for x in range(1, 35) if x not in set(dropped_by_n[34])]
        self.assertEqual(len(kept34), 30)
        self.assertTrue(is_cube_sidon(kept34))

    def test_lean_soundness_file_hygiene(self) -> None:
        lean_path = ROOT / "formal" / "Erdos895_932_1206_SmallValuesSoundness.lean"
        self.assertTrue(lean_path.is_file())
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        self.assertIn("set_option autoImplicit false", src)
        no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        no_comments = re.sub(r"--.*$", "", no_block, flags=re.MULTILINE)
        self.assertIsNone(re.search(r"\bsorry\b", no_comments))
        self.assertIsNone(re.search(r"\baxiom\b", no_comments))
        self.assertIsNone(re.search(r"\bnative_decide\b", no_comments))
        declared = re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", no_comments, flags=re.MULTILINE)
        printed = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_']+)", no_comments, flags=re.MULTILINE)
        self.assertEqual(declared, printed)
        self.assertEqual(len(declared), 13)


if __name__ == "__main__":
    unittest.main()
