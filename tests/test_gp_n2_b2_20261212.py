#!/usr/bin/env python3
"""Unit tests for GP(n, 2) 2-neighbor bootstrap burning exact verifier and Pure-RUP LRAT checker."""
import unittest
from tools import gp_n2_kissat_lrat_20261212 as m


class TestGPn2BootstrapBurning(unittest.TestCase):
    def test_gp_3_regular(self):
        for n in range(5, 25):
            N, adj = m.build_gp(n, 2)
            self.assertEqual(N, 2 * n)
            for v in range(N):
                self.assertEqual(len(adj[v]), 3)
                self.assertEqual(len(set(adj[v])), 3)
                for u in adj[v]:
                    self.assertIn(v, adj[u])

    def test_witnesses_n12_to_n20(self):
        witnesses = {
            12: [0, 15, 5, 10, 18, 8, 2, 14, 23],
            13: [13, 16, 2, 12, 19, 20, 10, 8, 22],
            14: [14, 3, 5, 20, 15, 10, 23, 12, 8, 27],
            15: [0, 17, 29, 3, 12, 5, 24, 23, 7, 9],
            16: [16, 31, 13, 26, 11, 8, 6, 18, 19, 3, 1],
            17: [17, 22, 23, 4, 8, 18, 10, 12, 14, 16, 32],
            18: [0, 19, 30, 11, 16, 31, 4, 6, 26, 25, 20, 3],
            19: [0, 28, 24, 6, 23, 20, 29, 17, 33, 13, 34, 30],
            20: [0, 12, 15, 6, 27, 33, 39, 38, 23, 9, 24, 30, 30],
        }
        for n, seeds in witnesses.items():
            T = n // 2 + 3
            self.assertEqual(len(seeds), T)
            ok, traj = m.verify_witness_cleanroom(n, 2, seeds)
            self.assertTrue(ok)
            self.assertEqual(traj[-1], 2 * n)
            loss, bcnt = m.compute_exact_loss(n, 2, seeds)
            self.assertEqual(bcnt, 2 * n)
            self.assertEqual(loss, 2 * T - n)

    def test_lrat_checker_rejects_rat_and_bad_hint(self):
        cnf = "p cnf 2 3\n1 2 0\n-1 2 0\n-2 0\n"
        good_lrat = "4 2 0 1 2 0\n5 0 4 3 0\n"
        res = m.verify_pure_rup_lrat_independent(cnf, good_lrat)
        self.assertTrue(res["verified"])
        self.assertEqual(res["rat_steps"], 0)
        with self.assertRaises(ValueError):
            m.verify_pure_rup_lrat_independent(cnf, "4 2 0 -1 2 0\n5 0 4 3 0\n")
        with self.assertRaises(ValueError):
            m.verify_pure_rup_lrat_independent(cnf, "4 2 0 1 2 0\n")


if __name__ == "__main__":
    unittest.main()
