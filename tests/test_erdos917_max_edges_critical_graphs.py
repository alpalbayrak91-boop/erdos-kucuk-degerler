"""Unit tests for Erdos Problem #917 exact small-n critical graph tables."""

from __future__ import annotations

import pathlib
import unittest

from tools import erdos917_max_edges_critical_graphs as e917


class TestErdos917MaxEdgesCriticalGraphs(unittest.TestCase):
    """Verify dual-engine criticality, witnesses, and co-critical laws."""

    def test_exhaustive_small_n_ground_truth(self) -> None:
        self.assertEqual(e917.exhaustive_fk_small(4, 4), (6, 1))
        self.assertEqual(e917.exhaustive_fk_small(5, 4), (0, 0))
        self.assertEqual(e917.exhaustive_fk_small(6, 4), (10, 72))
        self.assertEqual(e917.exhaustive_fk_small(5, 5), (10, 1))
        self.assertEqual(e917.exhaustive_fk_small(6, 5), (0, 0))
        self.assertEqual(e917.exhaustive_fk_small(6, 6), (15, 1))

    def test_full_dual_engine_audit_and_55_cell_triangle(self) -> None:
        report = e917.run_full_audit()
        self.assertEqual(report["status"], "ALL_ERDOS_917_CHECKS_VERIFIED")
        self.assertEqual(tuple(report["f4_4_14"]), e917.F4_PROPER_4_14)
        self.assertEqual(tuple(report["f5_5_13"]), e917.F5_PROPER_5_13)
        self.assertEqual(tuple(report["f6_6_13"]), e917.F6_PROPER_6_13)
        self.assertEqual(report["triangle_entries"], 55)
        self.assertEqual(report["positive_cells_certified"], 46)
        self.assertEqual(report["impossible_k_plus_1_cells"], 9)

    def test_isolate_split_at_k_plus_one(self) -> None:
        self.assertEqual(e917.F4_PROPER_4_14[1], 0)
        self.assertEqual(e917.F4_EDGE_4_14[1], 6)
        self.assertEqual(e917.F5_PROPER_5_13[1], 0)
        self.assertEqual(e917.F5_EDGE_5_13[1], 10)
        self.assertEqual(e917.F6_PROPER_6_13[1], 0)
        self.assertEqual(e917.F6_EDGE_6_13[1], 15)
        k6_plus_isolate = e917.complete_graph_adj(6) + [0]
        self.assertEqual(e917.edge_count(k6_plus_isolate), 15)
        self.assertFalse(e917.verify_is_k_critical_dsatur(k6_plus_isolate, 6))
        self.assertFalse(e917.verify_is_k_critical_subset_dp(k6_plus_isolate, 6))

    def test_apex_free_breakouts_for_k5(self) -> None:
        # First breakout over coning f_4(n-1) + (n-1) occurs at n = 10
        for n in (7, 8, 9):
            coned = e917.F4_PROPER_4_14[n - 5] + (n - 1)
            self.assertEqual(e917.F5_PROPER_5_13[n - 5], coned)
        deltas = {
            n: e917.F5_PROPER_5_13[n - 5] - (e917.F4_PROPER_4_14[n - 5] + (n - 1))
            for n in (10, 11, 12, 13)
        }
        self.assertEqual(deltas, {10: 1, 11: 1, 12: 2, 13: 3})
        for n in (10, 11, 12, 13):
            adj = e917.decode_graph6(e917.F5_WITNESSES_G6[n])
            # Apex-free: no universal vertex of degree n - 1
            self.assertLess(max(e917.degree_profile(adj)), n - 1)

    def test_e8_weyl_coincidence_break_at_n13_and_9critical_join(self) -> None:
        nonzero_f6 = tuple(x for x in e917.F6_PROPER_6_13 if x > 0)
        e8_weyl_tail = (15, 23, 27, 35, 39, 47, 59)
        self.assertEqual(nonzero_f6[:6], e8_weyl_tail[:6])
        self.assertEqual(nonzero_f6[6], 51)
        self.assertNotEqual(nonzero_f6[6], e8_weyl_tail[6])

        # Three-fold odd cycle join C_5 + C_5 + C_5: n=15, k=9, e=90 (2/5 > 3/8)
        c5 = e917.odd_cycle_adj(5)
        j15 = e917.graph_join(e917.graph_join(c5, c5), c5)
        self.assertEqual(len(j15), 15)
        self.assertEqual(e917.edge_count(j15), 90)
        self.assertTrue(e917.verify_is_k_critical_dsatur(j15, 9))

    def test_cocritical_missing_edge_stabilization_laws(self) -> None:
        for k in range(4, 14):
            self.assertEqual(e917.missing_edges_defect(k, k), 0)
        for k in range(4, 12):
            self.assertEqual(e917.missing_edges_defect(k + 2, k), 5)
        for k in range(4, 11):
            self.assertEqual(e917.missing_edges_defect(k + 3, k), 9)
        d4 = tuple(e917.missing_edges_defect(k + 4, k) for k in range(4, 10))
        self.assertEqual(d4, (14, 14, 10, 10, 10, 10))
        d5 = tuple(e917.missing_edges_defect(k + 5, k) for k in range(4, 9))
        self.assertEqual(d5, (20, 19, 16, 14, 14))

    def test_opsec_and_lean_file_hygiene(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            repo_root / "formal" / "Erdos917MaxEdgesCriticalGraphsSoundness.lean",
            repo_root / "tools" / "erdos917_max_edges_critical_graphs.py",
            repo_root / "tests" / "test_erdos917_max_edges_critical_graphs.py",
        ]
        bad_tok = chr(115) + "orry"
        for path in targets:
            self.assertTrue(path.is_file(), f"Missing file: {path.name}")
            text = path.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"Dollar sign in {path.name}")
            if path.suffix == ".lean":
                self.assertEqual(text.lower().count(bad_tok), 0)
                self.assertNotIn("ofReduceBool", text)
                self.assertNotIn("decide (", text)


if __name__ == "__main__":
    unittest.main()
