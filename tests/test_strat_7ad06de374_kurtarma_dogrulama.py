#!/usr/bin/env python3
"""Unit and cross-verification tests for STRAT-7AD06DE374 recovery (KOMUTAN-KURTAR-841dae64e2)."""
from __future__ import annotations

import pathlib
import random
import sys
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))

import strat_7ad06de374_bagimsiz_dogrulayici as vd


def _brute_force_alpha(adj_masks: list[int], n: int) -> int:
    best = 0
    for mask in range(1, 1 << n):
        k = mask.bit_count()
        if k <= best:
            continue
        ok = True
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (adj_masks[v] & mask) != 0:
                ok = False
                break
            m ^= lsb
        if ok:
            best = k
    return best


class TestStrat7AD06DE374KurtarmaDogrulama(unittest.TestCase):
    def test_01_c7_5_linear_343_and_tamper(self) -> None:
        code_343 = [
            [x, y, z, (2 * x + 3 * y + 2 * z) % 7, (4 * x + y + 6 * z) % 7]
            for x in range(7)
            for y in range(7)
            for z in range(7)
        ]
        res_base = vd.verify_c7_5_codewords(code_343, min_required=343)
        self.assertTrue(res_base["valid"])
        self.assertEqual(res_base["codeword_count"], 343)
        self.assertEqual(res_base["checked_pairs"], 343 * 342 // 2)

        res_rec = vd.verify_c7_5_codewords(code_343, min_required=368)
        self.assertFalse(res_rec["valid"])
        self.assertTrue(res_rec["independent_verified"])

        res_bad = vd.verify_c7_5_codewords(code_343 + [[1, 1, 1, 1, 1]], min_required=343)
        self.assertFalse(res_bad["valid"])
        self.assertIn("ADJACENT_CONFLICT_PAIR", str(res_bad["reason"]))

    def test_02_ostergard_matches_bruteforce_on_80_random_graphs(self) -> None:
        rng = random.Random(20261208)
        for n in range(6, 14):
            for p in (0.2, 0.5):
                for _ in range(5):
                    adj = [0] * n
                    for u in range(n):
                        for v in range(u + 1, n):
                            if rng.random() < p:
                                adj[u] |= 1 << v
                                adj[v] |= 1 << u
                    bf = _brute_force_alpha(adj, n)
                    got = vd.exact_ostergard_max_independent_set(adj, n)
                    self.assertEqual(len(got), bf)
                    for i in range(len(got)):
                        for j in range(i + 1, len(got)):
                            self.assertEqual((adj[got[i]] >> got[j]) & 1, 0)

    def test_03_permuted_i10_harvester_varies_by_seed(self) -> None:
        empty_20 = [0] * 20
        s1 = set(vd.harvest_violated_10_indep_sets_permuted(empty_20, max_sets=16, seed=1))
        s2 = set(vd.harvest_violated_10_indep_sets_permuted(empty_20, max_sets=16, seed=2))
        self.assertEqual(len(s1), 16)
        self.assertEqual(len(s2), 16)
        self.assertNotEqual(s1, s2)
        for tup in s1 | s2:
            self.assertEqual(len(tup), 10)

    def test_04_live_v23_bundles_independent_crosscheck(self) -> None:
        if not (vd.LIVE_SHANNON_JSON.exists() and vd.LIVE_RAMSEY_JSON.exists()):
            self.skipTest("Live v23 witness bundles not present in this checkout")
        out = vd.verify_live_v23_bundles()
        self.assertTrue(out["shannon_best_at_367"]["valid"])
        self.assertEqual(out["shannon_best_at_367"]["checked_pairs"], 367 * 366 // 2)
        self.assertFalse(out["shannon_best_at_368"]["valid"])
        self.assertTrue(out["shannon_top3_all_valid_367"])
        self.assertEqual(out["shannon_top3_count"], 3)
        self.assertEqual(out["ramsey_best_verdict"]["reason"], "INDEPENDENT_SET_GE_10_DETECTED")
        self.assertEqual(out["ramsey_best_verdict"]["alpha"], 10)


if __name__ == "__main__":
    unittest.main()
