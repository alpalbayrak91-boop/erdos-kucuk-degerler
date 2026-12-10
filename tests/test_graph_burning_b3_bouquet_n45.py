# SPDX-License-Identifier: MIT
"""Unit tests for IS-BLG-B13F29A5 / STRAT-A93240B57C graph burning b(T)=3 extension."""

from __future__ import annotations

import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import graph_burning_b3_a395528_verifier as verifier  # noqa: E402


class TestGraphBurningB3BouquetExtension(unittest.TestCase):
    def test_pure_python_a395528_and_a000055_conservation_n13(self) -> None:
        rows = verifier.pure_python_census(12)
        for n in range(1, 13):
            self.assertEqual(sum(rows[n]), verifier.A000055_1_TO_23[n - 1])
            self.assertEqual(rows[n], verifier.A395528_ROWS_1_TO_23[n - 1])

    def test_multi_bouquet_twin_leaf_invariance_small_trees(self) -> None:
        checked = verifier.verify_bouquet_invariance_small_trees(6)
        self.assertGreaterEqual(checked, 44)

    def test_cpp_bouquet_solver_matches_a395528_and_new_terms_n26(self) -> None:
        out = verifier.run_cpp_bouquet_solver(26)
        b2 = tuple(int(x) for x in out["b2"])
        b3 = tuple(int(x) for x in out["b3_from_5"])
        self.assertEqual(b2[:4], (1, 1, 2, 2))
        self.assertTrue(all(x == 2 for x in b2[2:]))
        self.assertEqual(b3, verifier.VERIFIED_B3_N5_TO_N45[:22])
        # Check boundary with A395528 b-file (n=22, 23) and first new terms (n=24, 25, 26)
        self.assertEqual(b3[17], 50721)
        self.assertEqual(b3[18], 71243)
        self.assertEqual(b3[19], 98875)
        self.assertEqual(b3[20], 135743)
        self.assertEqual(b3[21], 184564)

    def test_berlekamp_massey_single_euler_quotient_nonrational(self) -> None:
        order_l = verifier.berlekamp_massey_euler_quotient_order()
        self.assertGreaterEqual(order_l, 22)
        self.assertEqual(len(verifier.VERIFIED_B3_N5_TO_N45), 41)
        self.assertEqual(verifier.VERIFIED_B3_N5_TO_N45[-1], 20777122)

    def test_kural3_and_path_hygiene(self) -> None:
        rel_paths = [
            "formal/GraphBurningBouquetInvariance.lean",
            "tools/graph_burning_b3_bouquet_n45_solver.cpp",
            "tools/graph_burning_b3_a395528_verifier.py",
            "docs/oeis/OEIS_50929_6A78E1_A395528_SUBMISSION_PACKET.md",
            "tests/test_graph_burning_b3_bouquet_n45.py",
        ]
        for rel in rel_paths:
            content = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), content, f"Dollar sign found in {rel}")
            self.assertNotIn("/" + "home/", content, f"Host path leak in {rel}")
        lean_text = (REPO_ROOT / "formal/GraphBurningBouquetInvariance.lean").read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_text.lower())


if __name__ == "__main__":
    unittest.main()
