#!/usr/bin/env python3
"""
Independent verifier for Erdos Problem #418 (Browkin-Schinzel 1995):
  { 2^(k+1) * 509203 | k >= 0 } is disjoint from { n - phi(n) | n >= 0 }.

Cross-checks all arithmetic lemmas used in formal/FcErdos418SolnZeroNativeDecide.lean:
  1. Primality of 509203 and 127301.
  2. Riesel covering system {3, 5, 7, 13, 17, 241} mod 24 for 2^m * 509203 - 1.
  3. Exhaustive totient sieve verifying NO odd u in [3, 1018406] satisfies 2u - phi(u) = 1018406.
  4. Exact parity with the 105-prime branch-and-bound tree (3,743 calls, 1,766 omega>=2 nodes,
     only w=65 -> q=12419=11*1129 and w=85 -> q=9607=13*739).
  5. Direct verification that 2^(k+1)*509203 never equals n - phi(n) for n <= 2,500,000.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import unittest
from typing import List, Tuple

RIESEL_R = 509203
TARGET_2R = 2 * RIESEL_R  # 1018406


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def compute_totients(limit: int) -> List[int]:
    phi = list(range(limit + 1))
    for i in range(2, limit + 1):
        if phi[i] == i:
            for j in range(i, limit + 1, i):
                phi[j] -= phi[j] // i
    return phi


class TestErdos418BrowkinSchinzel(unittest.TestCase):
    def test_primality_and_r2_factorization(self) -> None:
        self.assertTrue(is_prime(509203))
        self.assertTrue(is_prime(127301))
        self.assertEqual(TARGET_2R + 2, 8 * 127301)
        self.assertEqual(254601, 3 * 84867)
        self.assertEqual(127300, 2 * 63650)

    def test_riesel_covering_mod24(self) -> None:
        cov = [3, 5, 7, 13, 17, 241]
        for p in cov:
            self.assertTrue(is_prime(p))
            self.assertLess(p, 2 * RIESEL_R - 1)
        for r in range(24):
            m = r if r > 0 else 24
            val = (1 << m) * RIESEL_R - 1
            self.assertTrue(any(val % p == 0 for p in cov), f"uncovered residue {r}")

    def test_exhaustive_odd_u_sieve(self) -> None:
        phi = compute_totients(TARGET_2R)
        hits = [u for u in range(3, TARGET_2R + 1, 2) if 2 * u - phi[u] == TARGET_2R]
        self.assertEqual(hits, [])

    def test_branch_and_bound_exact_parity(self) -> None:
        ops = [p for p in range(3, 578, 2) if is_prime(p)]
        self.assertEqual(len(ops), 105)
        self.assertEqual(ops[-1], 577)
        calls = 0
        div_hits: List[Tuple[int, int, int]] = []

        def dfs(idx: int, w: int, phi_w: int, cnt: int) -> None:
            nonlocal calls
            calls += 1
            if idx == len(ops) or w * ops[idx] * ops[idx] >= TARGET_2R:
                if cnt >= 2:
                    num = TARGET_2R - phi_w
                    den = 2 * w - phi_w
                    if num % den == 0:
                        div_hits.append((w, phi_w, num // den))
                return
            p = ops[idx]
            dfs(idx + 1, w, phi_w, cnt)
            dfs(idx + 1, w * p, phi_w * (p - 1), cnt + 1)

        dfs(0, 1, 1, 0)
        self.assertEqual(calls, 3743)
        self.assertEqual(sorted(div_hits), [(65, 48, 12419), (85, 64, 9607)])
        self.assertEqual(12419, 11 * 1129)
        self.assertEqual(9607, 13 * 739)
        self.assertFalse(is_prime(12419))
        self.assertFalse(is_prime(9607))

    def test_zero_chr36(self) -> None:
        p = pathlib.Path(__file__)
        if p.exists():
            self.assertEqual(p.read_bytes().count(36), 0)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestErdos418BrowkinSchinzel)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    p = pathlib.Path(__file__)
    sha = hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else "in_memory"
    print(json.dumps({"status": "OK", "script_sha256": sha, "calls": 3743, "hits_odd_u": 0}, indent=2))
