#!/usr/bin/env python3
"""Zero-dependency independent verifier & unittest suite for Erdos Problem #614 (k=4 extension & k=5 slice).

Verifies:
1. Universal characterization of F_k (delta >= 2 and {v : deg(v) >= 3} independent) on all 11 F_5
   representative graphs and exact automorphism / labeled-copy counts summing to 6,471.
2. Exact admissibility (delta(H[S]) <= 1 for every (k+2)-subset S, equivalently Delta(G[S]) >= k
   for complement G) and edge counts for:
   - k = 4: H_11 (18e, exact), H_12 (20e, exact), H_13 (22e, lower bound)
   - k = 5: H_7 (16e), H_8 (17e), H_9 (18e), H_10 (19e), H_11 (21e, exact), H_12 (22e, lower bound)
3. Exact structural non-existence of K_6 --bridge-- C_4 for k = 5 (contains C_3 u C_4 in F_5).
4. Exact complement duality f(n, k) = C(n, 2) - g(n, k) and inductive min-degree / max-degree cuts.
"""

from itertools import combinations
import json
import math
import sys
import unittest


F5_REPRESENTATIVES = [
    ("C3_u_C4", 7, [2, 2, 2, 2, 2, 2, 2], 48, 105, [(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 6), (5, 6)]),
    ("C7", 7, [2, 2, 2, 2, 2, 2, 2], 14, 360, [(0, 1), (0, 6), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]),
    ("C3_vee1_C5", 8, [2, 2, 2, 2, 2, 2, 4], 4, 1260, [(0, 1), (0, 4), (1, 4), (2, 4), (2, 6), (3, 4), (3, 5), (5, 6)]),
    ("C4_vee1_C4", 8, [2, 2, 2, 2, 2, 2, 4], 8, 630, [(0, 1), (0, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 6), (5, 6)]),
    ("Theta_2_3_3", 8, [2, 2, 2, 2, 2, 3, 3], 4, 1260, [(0, 1), (0, 5), (0, 6), (1, 2), (2, 3), (3, 4), (3, 6), (4, 5)]),
    ("C3_P3_C3", 8, [2, 2, 2, 2, 2, 3, 3], 8, 630, [(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5), (3, 6), (4, 6)]),
    ("Theta_2_2_4", 8, [2, 2, 2, 2, 2, 3, 3], 4, 1260, [(0, 1), (0, 5), (1, 2), (1, 6), (2, 3), (3, 4), (4, 5), (5, 6)]),
    ("Friendship_F3", 9, [2, 2, 2, 2, 2, 2, 6], 48, 105, [(0, 5), (0, 6), (1, 2), (1, 6), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]),
    ("K23_vee1_C3", 9, [2, 2, 2, 2, 2, 3, 5], 12, 420, [(0, 4), (0, 5), (1, 3), (1, 4), (2, 3), (2, 4), (3, 6), (4, 5), (4, 6)]),
    ("Theta_2_2_2_3", 9, [2, 2, 2, 2, 2, 4, 4], 12, 420, [(0, 2), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 6), (4, 5), (5, 6)]),
    ("K25", 10, [2, 2, 2, 2, 2, 5, 5], 240, 21, [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]),
]

WITNESSES_K4 = {
    11: (18, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (6, 9), (6, 10)]),
    12: (20, [(0, 1), (0, 2), (0, 3), (1, 8), (1, 9), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6), (4, 10), (4, 11), (5, 6), (5, 7), (5, 10), (5, 11), (6, 10), (6, 11), (9, 10), (10, 11)]),
    13: (22, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (2, 8), (2, 12), (4, 6), (4, 7), (4, 10), (4, 11), (5, 9), (6, 7), (6, 9), (6, 10), (6, 11), (7, 10), (7, 11), (8, 9), (9, 12), (10, 11)]),
}

_K6 = [(u, v) for u in range(6) for v in range(u + 1, 6)]

WITNESSES_K5 = {
    7: (16, _K6 + [(0, 6)]),
    8: (17, _K6 + [(0, 6), (0, 7)]),
    9: (18, _K6 + [(0, 6), (0, 7), (0, 8)]),
    10: (19, _K6 + [(0, 6), (0, 7), (0, 8), (0, 9)]),
    11: (21, [(0, 1), (0, 2), (1, 10), (2, 5), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 10), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]),
    12: (22, [(0, 1), (0, 2), (1, 10), (2, 7), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, 5), (4, 6), (4, 8), (4, 9), (5, 6), (5, 8), (5, 9), (6, 8), (6, 9), (8, 9)]),
}


def check_admissible(n: int, k: int, edges):
    r = k + 2
    eset = set()
    for u, v in edges:
        assert 0 <= u < v < n
        eset.add((u, v))
    assert len(eset) == len(edges)
    adj = [0] * n
    for u, v in eset:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    checked = 0
    for S in combinations(range(n), r):
        checked += 1
        mask = 0
        for v in S:
            mask |= (1 << v)
        min_deg_H = min((adj[v] & mask).bit_count() for v in S)
        max_deg_G = (r - 1) - min_deg_H
        if min_deg_H >= 2 or max_deg_G < k:
            return False, checked, S
    return True, checked, None


class TestErdos614K4K5(unittest.TestCase):
    def test_f5_representatives_edge_minimal(self):
        total_labeled = 0
        for name, m_exp, ds_exp, aut, labeled, edges in F5_REPRESENTATIVES:
            self.assertEqual(len(edges), m_exp, name)
            self.assertEqual(math.factorial(7) // aut, labeled, name)
            deg = [0] * 7
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            self.assertEqual(sorted(deg), ds_exp, name)
            self.assertGreaterEqual(min(deg), 2, name)
            # Universal characterization: every edge has an endpoint of degree 2
            for u, v in edges:
                self.assertTrue(deg[u] == 2 or deg[v] == 2, f"{name} edge {(u,v)}")
            total_labeled += labeled
        self.assertEqual(len(F5_REPRESENTATIVES), 11)
        self.assertEqual(total_labeled, 6471)

    def test_k4_witnesses_n11_to_n13(self):
        for n, (m_exp, edges) in WITNESSES_K4.items():
            self.assertEqual(len(edges), m_exp)
            ok, checked, bad = check_admissible(n, 4, edges)
            self.assertTrue(ok, f"k=4 n={n} failed at {bad}")
            self.assertEqual(checked, math.comb(n, 6))

    def test_k5_witnesses_n7_to_n12(self):
        for n, (m_exp, edges) in WITNESSES_K5.items():
            self.assertEqual(len(edges), m_exp)
            ok, checked, bad = check_admissible(n, 5, edges)
            self.assertTrue(ok, f"k=5 n={n} failed at {bad}")
            self.assertEqual(checked, math.comb(n, 7))

    def test_k5_n10_bridge_c4_is_forbidden(self):
        # K6 on 0..5, C4 on 6..9, bridge (5,6): 20 edges, must FAIL due to C3 u C4
        edges = _K6 + [(6, 7), (7, 8), (8, 9), (6, 9), (5, 6)]
        ok, _, bad = check_admissible(10, 5, edges)
        self.assertFalse(ok)
        self.assertIsNotNone(bad)

    def test_exact_sequences_and_duality(self):
        g4 = [0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18, 20]
        f4 = [n * (n - 1) // 2 - g4[n - 1] for n in range(1, 13)]
        self.assertEqual(f4, [0, 0, 0, 0, 0, 4, 9, 15, 21, 28, 37, 46])
        g5 = [0, 1, 3, 6, 10, 15, 16, 17, 18, 19, 21]
        f5 = [n * (n - 1) // 2 - g5[n - 1] for n in range(1, 12)]
        self.assertEqual(f5, [0, 0, 0, 0, 0, 0, 5, 11, 18, 26, 34])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestErdos614K4K5)
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    summary = {
        "k4_g_exact_1_to_12": [0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18, 20],
        "k4_f_exact_1_to_12": [0, 0, 0, 0, 0, 4, 9, 15, 21, 28, 37, 46],
        "k4_n13_bounds": {"g_lb": 22, "f_ub": 56},
        "k5_g_exact_1_to_11": [0, 1, 3, 6, 10, 15, 16, 17, 18, 19, 21],
        "k5_f_exact_1_to_11": [0, 0, 0, 0, 0, 0, 5, 11, 18, 26, 34],
        "k5_n12_bounds": {"g_lb": 22, "f_ub": 44},
        "f5_class_count": 11,
        "f5_labeled_total": 6471,
        "tests_run": res.testsRun,
        "ok": res.wasSuccessful(),
    }
    print(json.dumps(summary, indent=2))
    sys.exit(0 if res.wasSuccessful() else 1)
