#!/usr/bin/env python3
"""Unit tests for Erdos Problem 21 Barat-Wanless B_1 f(5) <= 13 witness and Pure-Init Lean 4 proof.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
"""
from __future__ import annotations

import itertools
from pathlib import Path
import unittest


BARAT_WANLESS_B1 = (
    (0, 1, 2, 3, 4),
    (0, 1, 5, 6, 7),
    (0, 2, 8, 9, 10),
    (0, 5, 8, 11, 12),
    (2, 5, 13, 14, 15),
    (3, 6, 8, 13, 16),
    (4, 5, 9, 10, 13),
    (2, 4, 6, 11, 12),
    (4, 7, 8, 14, 16),
    (3, 7, 9, 11, 15),
    (1, 10, 12, 15, 16),
    (1, 6, 9, 11, 14),
    (3, 7, 10, 12, 14),
)


class TestErdos21BaratWanlessF5(unittest.TestCase):
    def test_hypergraph_uniformity_and_degree_spectrum(self) -> None:
        self.assertEqual(len(BARAT_WANLESS_B1), 13)
        self.assertEqual(len(set(BARAT_WANLESS_B1)), 13)
        degrees = [0] * 17
        for edge in BARAT_WANLESS_B1:
            self.assertEqual(len(edge), 5)
            self.assertEqual(tuple(sorted(set(edge))), edge)
            for v in edge:
                self.assertGreaterEqual(v, 0)
                self.assertLess(v, 17)
                degrees[v] += 1
        deg3 = [v for v, d in enumerate(degrees) if d == 3]
        deg4 = [v for v, d in enumerate(degrees) if d == 4]
        self.assertEqual(deg3, [13, 15, 16])
        self.assertEqual(len(deg4), 14)

    def test_pairwise_intersections_and_exact_transversal_five(self) -> None:
        masks = [sum(1 << v for v in edge) for edge in BARAT_WANLESS_B1]
        size1 = 0
        size2 = 0
        for i in range(13):
            for j in range(i + 1, 13):
                inter = (masks[i] & masks[j]).bit_count()
                self.assertGreaterEqual(inter, 1)
                if inter == 1:
                    size1 += 1
                elif inter == 2:
                    size2 += 1
        self.assertEqual(size1, 63)
        self.assertEqual(size2, 15)
        self.assertEqual(size1 + size2, 78)

        covers_4 = 0
        for quad in itertools.combinations(range(17), 4):
            qmask = sum(1 << v for v in quad)
            if all((m & qmask) != 0 for m in masks):
                covers_4 += 1
        self.assertEqual(covers_4, 0)

        covers_5 = 0
        for quint in itertools.combinations(range(17), 5):
            qmask = sum(1 << v for v in quint)
            if all((m & qmask) != 0 for m in masks):
                covers_5 += 1
        self.assertEqual(covers_5, 366)

    def test_pure_init_lean_file_present_and_clean(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        lean_file = repo_root / "formal" / "Erdos21BaratWanlessF5Upper.lean"
        self.assertTrue(lean_file.is_file())
        raw = lean_file.read_bytes()
        self.assertNotIn(36, raw)
        text = raw.decode("utf-8")
        self.assertIn("theorem baratWanlessB1_no_cover_le_four", text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("axiom ", text)


if __name__ == "__main__":
    unittest.main()
