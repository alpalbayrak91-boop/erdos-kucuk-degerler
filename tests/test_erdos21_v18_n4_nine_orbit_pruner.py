#!/usr/bin/env python3
"""Unit tests for tools/erdos21_v18_n4_nine_orbit_pruner.py.

Verifies:
  1. Closed-form Subset-Convexity & Dual-Slot Capacity multiset narrowing on n4 = 9 (235 -> 104).
  2. Cross-validation of C++17 V4-orbit enumerator on n4 = 6 (exact 66 local-excess canonical orbits).
  3. Exact C++17 V4-orbit enumeration on n4 = 9 (5 surviving k4-multisets, 23 canonical orbits),
     forced G3 K3-decomposition refutation (19 + 3 + 1 = 23/23), and 0-CEGAR CaDiCaL UNSAT.
  4. Full C++17 + CaDiCaL SAT/CEGAR elimination of n4 = 8 (148/148 UNSAT) and n4 = 7 (133/133 UNSAT).
  5. Strict chr(36) == 0 currency/symbol hygiene across all project deliverables.
"""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from tools import erdos21_v18_n4_nine_orbit_pruner as n9_pruner  # noqa: E402


class TestErdos21V18N4NineOrbitPruner(unittest.TestCase):
    """Deterministic unit tests for |V| = 18 n4 in {9, 8, 7} orbit pruner."""

    def test_01_algebraic_subset_convexity_multiset_pruning_n4_nine(self) -> None:
        alg9 = n9_pruner.analyze_k4_multisets_algebraic(9)
        self.assertEqual(alg9["arith_k4_multisets"], 410)
        self.assertEqual(alg9["dual_pairing_survivors"], 410)
        self.assertEqual(alg9["mantel_survivors"], 235)
        self.assertEqual(alg9["subset_convexity_survivors"], 104)

    def test_02_cpp17_v4_enumerator_cross_check_n4_six_and_ten(self) -> None:
        res6 = n9_pruner.enumerate_canonical_v4_orbits_cpp(6, canonicalize=True)
        self.assertEqual(res6["canonical_orbits_count"], 66)
        self.assertEqual(len(res6["orbits"]), 66)

        res10 = n9_pruner.enumerate_canonical_v4_orbits_cpp(10, canonicalize=False)
        self.assertEqual(res10["local_excess_pre_canon"], 0)
        self.assertEqual(len(res10["orbits"]), 0)

    def test_03_n4_nine_canonical_orbits_k3_obstruction_and_cadical_unsat(self) -> None:
        res9 = n9_pruner.enumerate_canonical_v4_orbits_cpp(9, canonicalize=True)
        self.assertEqual(res9["dfs_nodes"], 10273888)
        self.assertEqual(res9["raw_v4_matrices"], 1324)
        self.assertEqual(res9["local_excess_pre_canon"], 138)
        self.assertEqual(res9["surviving_k4_multisets_count"], 5)
        self.assertEqual(res9["canonical_orbits_count"], 23)

        orbits9 = res9["orbits"]
        k3_obs = n9_pruner.check_n4_nine_forced_g3_k3_obstruction(orbits9)
        self.assertTrue(k3_obs["all_refuted"])
        self.assertEqual(k3_obs["zero_triangle_edge_kills"], 19)
        self.assertEqual(k3_obs["shared_edge_bottleneck_kills"], 3)
        self.assertEqual(k3_obs["two_step_packing_kills"], 1)

        sat9 = n9_pruner.solve_v3_completion_cadical(9, orbits9)
        self.assertTrue(sat9["unsat"])
        self.assertEqual(sat9["orbits_tested"], 23)
        self.assertEqual(sat9["zero_cegar_unsat"], 23)
        self.assertEqual(sat9["cegar_unsat"], 0)

    def test_04_n4_eight_and_seven_complete_v18_elimination(self) -> None:
        res7 = n9_pruner.enumerate_canonical_v4_orbits_cpp(7, canonicalize=True)
        self.assertEqual(res7["canonical_orbits_count"], 133)
        sat7 = n9_pruner.solve_v3_completion_cadical(7, res7["orbits"])
        self.assertTrue(sat7["unsat"])
        self.assertEqual(sat7["unsat_orbits"], 133)

        res8 = n9_pruner.enumerate_canonical_v4_orbits_cpp(8, canonicalize=True)
        self.assertEqual(res8["canonical_orbits_count"], 148)
        sat8 = n9_pruner.solve_v3_completion_cadical(8, res8["orbits"])
        self.assertTrue(sat8["unsat"])
        self.assertEqual(sat8["unsat_orbits"], 148)

    def test_05_ascii36_hygiene_all_files(self) -> None:
        for rel in (
            "tools/erdos21_v18_n4_nine_orbit_pruner.py",
            "tests/test_erdos21_v18_n4_nine_orbit_pruner.py",
        ):
            p = ROOT_DIR / rel
            self.assertTrue(p.is_file(), f"Missing {rel}")
            self.assertEqual(p.read_text(encoding="utf-8").count(chr(36)), 0)
        lean_p = ROOT_DIR / "formal/Erdos21V18N4NineSoundness.lean"
        if lean_p.is_file():
            self.assertEqual(lean_p.read_text(encoding="utf-8").count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main()
