#!/usr/bin/env python3
"""Unit tests for Erdos 585 Cascading Dense-Deletion & Degree-3 Extension Solver."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import e585_optimal_dense_deletion_20261207 as solver


class TestErdos585OptimalDenseDeletion(unittest.TestCase):
    def test_19_record_improvements_and_total_gain(self) -> None:
        res = solver.compute_all_improvements()
        self.assertEqual(res["beaten_count"], 19)
        self.assertEqual(res["total_edge_gain"], 41)
        by_n = {r["n"]: r for r in res["records"]}
        expected = {
            41: (166, 171),
            42: (169, 174),
            43: (172, 177),
            44: (178, 180),
            45: (183, 184),
            46: (186, 189),
            47: (190, 194),
            48: (197, 199),
            49: (203, 204),
            50: (209, 210),
            58: (242, 244),
            59: (248, 249),
            60: (254, 255),
            68: (287, 289),
            69: (293, 294),
            70: (299, 300),
            78: (332, 334),
            79: (338, 339),
            80: (344, 345),
        }
        for n_val, (old_m, new_m) in expected.items():
            self.assertIn(n_val, by_n)
            self.assertEqual(by_n[n_val]["old_m"], old_m)
            self.assertEqual(by_n[n_val]["new_m"], new_m)
            self.assertTrue(by_n[n_val]["certified"])
            n_dec, e_dec = solver.dec(by_n[n_val]["graph6"])
            self.assertEqual(n_dec, n_val)
            self.assertEqual(len(e_dec), new_m)

    def test_t24_base_construction(self) -> None:
        n83, e83 = solver.build_T_m(24)
        self.assertEqual(n83, 83)
        self.assertEqual(len(e83), 362)


if __name__ == "__main__":
    unittest.main()
