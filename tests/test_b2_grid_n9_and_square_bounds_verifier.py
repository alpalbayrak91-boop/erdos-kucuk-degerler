#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for b_2(P_m x P_9) (m=1..9) and square diagonal n=9..12 bounds."""
from __future__ import annotations

import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from b2_grid_n8_and_perimeter_verifier import (  # noqa: E402
    sim_2d_with_perimeter,
    sim_bitmask,
    verify_unsat_dual_solver,
)
from b2_grid_n9_and_square_bounds_verifier import (  # noqa: E402
    N9_AND_SQUARE_WITNESSES,
)


class TestB2GridN9AndSquareBounds(unittest.TestCase):
    def test_all_12_witnesses_dual_sim_and_perimeter(self) -> None:
        self.assertEqual(len(N9_AND_SQUARE_WITNESSES), 12)
        for key, rec in N9_AND_SQUARE_WITNESSES.items():
            r = int(rec["rows"])
            c = int(rec["cols"])
            ub = int(rec["upper_bound"])
            seeds = rec["seeds"]
            t2d, perims = sim_2d_with_perimeter(r, c, seeds)
            tbm = sim_bitmask(r, c, seeds)
            self.assertEqual(t2d, ub, f"2D sim mismatch for {key}")
            self.assertEqual(tbm, ub, f"Bitmask sim mismatch for {key}")
            self.assertEqual(perims[-1], 2 * (r + c))
            self.assertGreaterEqual(2 * ub, r + c)

    def test_exact_p1x9_and_p2x9_dual_solver_drat(self) -> None:
        c1 = verify_unsat_dual_solver(1, 9, 5)
        self.assertTrue(c1["kissat_unsat"])
        self.assertTrue(c1["drat_trim_verified"])
        self.assertTrue(c1["cadical_unsat"])
        c2 = verify_unsat_dual_solver(2, 9, 6)
        self.assertTrue(c2["kissat_unsat"])
        self.assertTrue(c2["drat_trim_verified"])
        self.assertTrue(c2["cadical_unsat"])

    def test_zero_chr36_in_artifacts(self) -> None:
        for rel in (
            "tools/b2_grid_n9_and_square_bounds_verifier.py",
            "tests/test_b2_grid_n9_and_square_bounds_verifier.py",
            "formal/Grid2BurningN9AndSquareBounds.lean",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"Found ASCII-36 in {rel}")


if __name__ == "__main__":
    unittest.main()
