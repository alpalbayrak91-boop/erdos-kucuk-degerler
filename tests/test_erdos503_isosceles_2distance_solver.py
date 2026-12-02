#!/usr/bin/env python3
"""Unit tests for Erdos 503 Regular-Simplex Hyperplane Isometry and Circumcenter Solver."""

import math
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import erdos503_isosceles_2distance_solver as solver


class TestErdos503Isosceles2DistanceSolver(unittest.TestCase):
    def test_schlafli_quadratic_identity(self) -> None:
        for n in range(1, 25):
            err = solver.verify_schlafli_quadratic(n)
            self.assertLess(err, 1e-12, f"Quadratic identity failed for n={n}")

    def test_alweiss_and_weisenberg_isosceles_configurations(self) -> None:
        for n in range(1, 8):
            info = solver.verify_isosceles_and_distances(n, include_circumcenter=(n >= 2))
            self.assertEqual(info["alweiss_card"], math.comb(n + 1, 2))
            if n >= 2:
                self.assertEqual(info["weisenberg_card"], math.comb(n + 1, 2) + 1)
            if n >= 3:
                self.assertEqual(info["alweiss_sq_distances"], [2.0, 4.0])
            elif n == 2:
                self.assertEqual(info["alweiss_sq_distances"], [2.0])
            self.assertLess(info["max_circumradius_sq_err"], 1e-11)
            self.assertTrue(info["all_triples_isosceles"])

    def test_vendi_score_threshold(self) -> None:
        # For n >= 3, C(n+1, 2) >= 6 and Vendi diversity score VS_1 exceeds 3.0
        for n in range(3, 15):
            vs1 = solver.johnson_vendi_score(n)
            self.assertGreaterEqual(vs1, 3.0)

    def test_erdos482_upstream_counterexample(self) -> None:
        # At t = 1, a(k) = 0 for all k >= 1, so u(m) = 1 + m and LHS = -2*n*g + 2*g - 1 != 0
        c2 = solver.audit_erdos482_stoll_explicit_counterexample(2, 1)
        self.assertEqual(c2["lhs_value"], -1)
        self.assertNotEqual(c2["lhs_value"], c2["expected_rhs"])
        c10 = solver.audit_erdos482_stoll_explicit_counterexample(10, 7)
        self.assertEqual(c10["lhs_value"], -129)
        self.assertNotEqual(c10["lhs_value"], c10["expected_rhs"])


if __name__ == "__main__":
    unittest.main()
