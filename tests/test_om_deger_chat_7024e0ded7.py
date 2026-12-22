#!/usr/bin/env python3
"""Unit test suite for OM-DEGER-chat-7024e0ded7 (ERDOS-1052)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import om_deger_chat_7024e0ded7_verify as v


class TestOmDegerChat7024e0ded7(unittest.TestCase):
    def test_01_known_five_upns(self) -> None:
        rows = v.check_known_five_upns()
        self.assertEqual(len(rows), 5)
        self.assertEqual([r["a"] for r in rows], [1, 2, 1, 6, 18])
        self.assertEqual([r["unitary_divisors"] for r in rows], [4, 8, 8, 32, 4096])

    def test_02_v2_le_11_tree_exact_1186_nodes(self) -> None:
        res = v.reproduce_v2_le_11_tree()
        self.assertEqual(res["total_nodes"], 1186)
        self.assertEqual(res["node_counts"], [1, 13, 9, 7, 21, 23, 51, 45, 319, 55, 153, 489])
        self.assertEqual(res["solutions"], {"1": [6, 90], "2": [60], "6": [87360]})

    def test_03_omega_le_7_and_r5_tail(self) -> None:
        res = v.verify_omega_le_7_and_r5_tail()
        self.assertEqual(res["r5_partition_9_49"]["prime_gt_1539"], 32)
        self.assertEqual(res["r5_partition_9_49"]["union_gt_5"], 3)
        self.assertEqual(res["r5_partition_9_49"]["exceptional"], [9, 10, 11, 12, 14, 15])
        self.assertEqual(res["true_max_v2_le_1539"]["max_v2"], 8)
        self.assertEqual(res["omega_le_7_by_r"]["6"]["solutions"], [])

    def test_04_analytic_q2_gap_and_t4_saturation(self) -> None:
        res = v.verify_analytic_and_t4_saturation()
        self.assertTrue(res["q2_counterexample_documented"])
        self.assertEqual(res["t4_unique_surviving_tuple"], [3, 5, 7, 13])
        self.assertTrue(res["t4_forces_11_sq"])
        self.assertTrue(res["t4_excludes_a_6_mod_12_ge_18"])

    def test_05_p_smooth_p313_wall_rediscovery_and_oeis_sequences(self) -> None:
        p311 = v.classify_P_smooth_stratified(311)
        self.assertEqual(p311["found"], ["6", "60", "90", "87360"])
        p313 = v.classify_P_smooth_stratified(313)
        self.assertEqual(
            p313["found"],
            ["6", "60", "90", "87360", "146361946186458562560000"],
        )
        seqs = v.compute_p_smooth_primitive_und_sequences(11)
        self.assertEqual(
            seqs["cumulative_prime_n_smooth"],
            [0, 1, 3, 5, 17, 48, 115, 289, 859, 2399, 6868],
        )
        self.assertEqual(
            seqs["exact_gpf_prime_n"],
            [0, 1, 2, 2, 12, 31, 67, 174, 570, 1540, 4469],
        )


if __name__ == "__main__":
    unittest.main()
