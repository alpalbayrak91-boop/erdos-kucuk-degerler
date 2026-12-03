#!/usr/bin/env python3
"""Unit tests for Erdos 670 Separated Distances Diameter and Erdos-Turan Sidon Solver."""

import math
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import erdos670_separated_distances_diameter_solver as solver


class TestErdos670SeparatedDistancesSolver(unittest.TestCase):
    def test_golomb_separated_distances_and_choose_two_bound(self) -> None:
        summary = solver.build_erdos670_summary()
        for row in summary["erdos670_table"]:
            n = row["n"]
            self.assertTrue(row["has_separated_distances"])
            self.assertTrue(row["is_sidon"])
            if n != 2:
                self.assertGreaterEqual(row["golomb_1d_min_diam"], math.comb(n, 2))

    def test_n2_exception_half_distance(self) -> None:
        # For n = 2, two points at distance 0.5 vacuously have separated distances with diam = 0.5 < C(2,2) = 1
        pts = [0.0, 0.5]
        self.assertTrue(solver.has_separated_distances_1d(pts))
        self.assertLess(pts[1] - pts[0], math.comb(2, 2))

    def test_erdos_turan_quadratic_sidon_for_odd_primes(self) -> None:
        for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
            s = solver.erdos_turan_quadratic_sidon(p)
            self.assertEqual(len(s), p)
            self.assertEqual(max(s), 2 * p * p - 2 * p + 2)
            self.assertTrue(solver.is_sidon_set(s))

    def test_vendi_score_exceeds_three(self) -> None:
        marks_8 = [float(x) for x in solver.GOLOMB_MIN_DIAMETER_1D[8]]
        vs1 = solver.distance_vendi_score(marks_8, scale=8.0)
        self.assertGreaterEqual(vs1, 3.0)


if __name__ == "__main__":
    unittest.main()
