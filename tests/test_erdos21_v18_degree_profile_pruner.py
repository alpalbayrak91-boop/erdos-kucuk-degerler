#!/usr/bin/env python3
"""Unit tests for tools/erdos21_v18_degree_profile_pruner.py.

Covers:
  - General degree-sum partition reduction at |V| = 18, 19, 20 (sum d * n_d = 60).
  - Diophantine profile enumeration across 15 <= |V| <= 21 and 15 <= |V| <= 18.
  - Closed-form Quadratic Mantel Barrier elimination of n4 = 12 and n4 = 11.
  - Edge-intersection triangle-inequality OR-Tools CP-SAT checks.
  - CaDiCaL SAT+CEGAR UNSAT verification for n4 = 12, n4 = 11, and S_6 x S_12
    canonical V4-orbit + V3 completion UNSAT verification for n4 = 6 (107/107 orbits).
  - Zero ASCII-36 symbol hygiene across Python, test, and Lean 4.36.0 deliverables.
"""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from tools import erdos21_v18_degree_profile_pruner as pruner  # noqa: E402


class TestErdos21V18DegreeProfilePruner(unittest.TestCase):
    """Deterministic test suite for |V| = 18 degree-profile pruning."""

    def test_01_general_degree_partition_reduction_v18(self) -> None:
        stats18 = pruner.count_general_degree_partitions(vertex_count=18, edge_sum=60, max_deg=12)
        self.assertEqual(stats18["vertex_count"], 18)
        self.assertEqual(stats18["raw_partitions_d1_to_d12"], 22304)
        self.assertEqual(stats18["after_deg_ge_2"], 1185)
        self.assertEqual(stats18["after_deg_le_4"], 7)
        self.assertEqual(stats18["after_pair_double_count"], 7)

        stats19 = pruner.count_general_degree_partitions(vertex_count=19, edge_sum=60, max_deg=12)
        self.assertEqual(stats19["raw_partitions_d1_to_d12"], 20419)
        self.assertEqual(stats19["after_deg_ge_2"], 803)
        self.assertEqual(stats19["after_deg_le_4"], 9)
        self.assertEqual(stats19["after_pair_double_count"], 9)

        stats20 = pruner.count_general_degree_partitions(vertex_count=20, edge_sum=60, max_deg=12)
        self.assertEqual(stats20["after_deg_le_4"], 11)
        self.assertEqual(stats20["after_pair_double_count"], 5)

    def test_02_diophantine_profile_counts_and_v18_closed_forms(self) -> None:
        all_15_21 = pruner.enumerate_diophantine_profiles(15, 21, enforce_structural=False)
        surv_15_18 = pruner.enumerate_diophantine_profiles(15, 18, enforce_structural=True)
        v18 = pruner.enumerate_diophantine_profiles(18, 18, enforce_structural=True)

        self.assertEqual(len(all_15_21), 31)
        self.assertEqual(len(surv_15_18), 16)
        self.assertEqual(len(v18), 7)

        by_v = {v: [p for p in surv_15_18 if p.vertex_count == v] for v in range(15, 19)}
        self.assertEqual([len(by_v[v]) for v in (15, 16, 17, 18)], [1, 3, 5, 7])

        expected_cols = {
            6: (495, 220),
            7: (450, 210),
            8: (406, 200),
            9: (363, 190),
            10: (321, 180),
            11: (280, 170),
            12: (240, 160),
        }
        for prof in v18:
            self.assertEqual(prof.vertex_count, 18)
            self.assertEqual(prof.degree_sum, 60)
            self.assertEqual(prof.n2, prof.n4 - 6)
            self.assertEqual(prof.n3, 24 - 2 * prof.n4)
            self.assertEqual(prof.dual_star_edges, 2 * prof.n4 - 12)
            self.assertEqual(prof.v2_free_edges, 24 - 2 * prof.n4)
            self.assertEqual(prof.pair_incidence_v, 66 + prof.n4)
            self.assertEqual(prof.unordered_pair_excess, prof.n4)
            self.assertEqual(prof.ordered_pair_excess, 2 * prof.n4)
            self.assertEqual(prof.triple_incidence_v, 24 + 2 * prof.n4)
            self.assertEqual(prof.quad_incidence_v, prof.n4)
            self.assertEqual((prof.valid_v4_columns, prof.valid_v3_columns), expected_cols[prof.n4])

    def test_03_quadratic_mantel_barrier_eliminates_n4_11_and_12(self) -> None:
        for n4 in range(6, 11):
            self.assertTrue(pruner.quadratic_mantel_barrier_holds(n4))
        for n4 in (11, 12):
            self.assertFalse(pruner.quadratic_mantel_barrier_holds(n4))

        res12 = pruner.prune_v18_k4_multisets(12, run_triangle_cpsat=True)
        self.assertEqual(res12["arith_k4_multisets"], 1)
        self.assertEqual(res12["dual_pairing_survivors"], 1)
        self.assertEqual(res12["universal_mantel_survivors"], 0)
        self.assertEqual(res12["triangle_cpsat_survivors"], 0)

        res11 = pruner.prune_v18_k4_multisets(11, run_triangle_cpsat=True)
        self.assertEqual(res11["arith_k4_multisets"], 27)
        self.assertEqual(res11["universal_mantel_survivors"], 0)
        self.assertEqual(res11["triangle_cpsat_survivors"], 0)

    def test_04_edge_intersection_triangle_cpsat(self) -> None:
        if pruner._load_cp_model() is None:
            self.skipTest("ortools CP-SAT not installed")
        impossible_free = [5] + [1] * 11
        self.assertFalse(pruner.check_edge_intersection_triangle_cpsat(0, 6, [], impossible_free))

        balanced_free = [2] * 12
        self.assertTrue(pruner.check_edge_intersection_triangle_cpsat(0, 6, [], balanced_free))

    def test_05_seeded_sat_eliminates_n4_12_and_n4_11(self) -> None:
        if pruner.Solver is None:
            self.skipTest("pysat not installed")
        sat12 = pruner.solve_seeded_v18_sat(12)
        self.assertTrue(sat12["unsat"])
        sat11 = pruner.solve_seeded_v18_sat(11)
        self.assertTrue(sat11["unsat"])

    def test_06_n4_six_canonical_orbits_and_v3_completion_unsat(self) -> None:
        if pruner.np is None or pruner.Solver is None:
            self.skipTest("numpy or pysat not installed")
        orbits = pruner.enumerate_n4_six_canonical_v4_orbits()
        self.assertEqual(len(orbits), 107)
        res6 = pruner.solve_n4_six_v3_completion(orbits)
        self.assertTrue(res6["unsat"])
        self.assertEqual(res6["orbits_tested"], 107)
        self.assertEqual(res6["unsat_orbits"], 107)

    def test_07_summary_report_and_ascii36_hygiene(self) -> None:
        report = pruner.build_v18_summary_report(verify_sat=False)
        self.assertEqual(report["v18_initial_profiles"], 7)
        self.assertEqual(report["v18_eliminated_n4"], [11, 12])

        rel_paths = [
            "tools/erdos21_v18_degree_profile_pruner.py",
            "tests/test_erdos21_v18_degree_profile_pruner.py",
            "formal/Erdos21V18DegreeProfileSoundness.lean",
        ]
        for rel in rel_paths:
            path = ROOT_DIR / rel
            self.assertTrue(path.is_file(), f"Missing deliverable file: {rel}")
            text = path.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"ASCII-36 violation in {rel}")


if __name__ == "__main__":
    unittest.main()
