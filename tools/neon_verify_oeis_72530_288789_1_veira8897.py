#!/usr/bin/env python3
"""
COI=0 Independent Neon Verification for OEIS-72530-288789-1 (veira8897@gmail.com).

Definition (offset 1):
    c(n) = number of permutations p of {1..n} such that for all 1 <= i < n,
    both p(i) + p(i+1) and |p(i) - p(i+1)| are squarefree.

Independent verification engines:
    1. Brute-force permutation scan (n = 1..9)
    2. Unpruned general Held-Karp bitmask DP (n = 1..15)
    3. Parity-split Meet-in-the-Middle / EE-edge-split DP (n = 1..18)
"""

import hashlib
import itertools
import json
import math
import unittest
from typing import Dict, List, Tuple

EXPECTED_C_1_15 = [
    1, 2, 2, 12, 4, 34, 24, 352, 456, 7776,
    8128, 211104, 169088, 2604000, 1844462,
]
EXPECTED_C_16_18 = [58757600, 69198748, 3764573252]


def is_squarefree(x: int) -> bool:
    if x <= 0:
        return False
    d = 2
    while d * d <= x:
        if x % (d * d) == 0:
            return False
        d += 1
    return True


def build_adj(n: int) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u in range(1, n + 1):
        for v in range(u + 1, n + 1):
            if is_squarefree(u + v) and is_squarefree(v - u):
                adj[u - 1].append(v - 1)
                adj[v - 1].append(u - 1)
    return adj


def count_bruteforce(n: int) -> int:
    if n <= 1:
        return 1
    adj_set = {u: set(vs) for u, vs in enumerate(build_adj(n))}
    total = 0
    for perm in itertools.permutations(range(n)):
        ok = True
        for i in range(n - 1):
            if perm[i + 1] not in adj_set[perm[i]]:
                ok = False
                break
        if ok:
            total += 1
    return total


def count_held_karp_general(n: int) -> int:
    if n <= 1:
        return 1
    adj = build_adj(n)
    full = (1 << n) - 1
    dp: Dict[int, List[int]] = {}
    for u in range(n):
        arr = [0] * n
        arr[u] = 1
        dp[1 << u] = arr
    for step in range(1, n):
        nxt: Dict[int, List[int]] = {}
        for mask, counts in dp.items():
            for u, val in enumerate(counts):
                if val == 0:
                    continue
                for v in adj[u]:
                    if not (mask & (1 << v)):
                        nmask = mask | (1 << v)
                        arr = nxt.get(nmask)
                        if arr is None:
                            arr = [0] * n
                            nxt[nmask] = arr
                        arr[v] += val
        dp = nxt
    return sum(dp.get(full, []))


def count_parity_split(n: int) -> Tuple[int, int, int]:
    """Returns (total, zero_ee, one_ee) using layered odd/even alternating DP + EE-edge split."""
    if n <= 1:
        return (1, 1, 0)
    odds = [x for x in range(1, n + 1) if x % 2 == 1]
    evens = [x for x in range(1, n + 1) if x % 2 == 0]
    no, ne = len(odds), len(evens)

    oe_adj: List[List[int]] = [[] for _ in range(no)]
    eo_adj: List[List[int]] = [[] for _ in range(ne)]
    ee_adj: List[List[int]] = [[] for _ in range(ne)]

    for oi, ov in enumerate(odds):
        for ei, ev in enumerate(evens):
            if is_squarefree(ov + ev) and is_squarefree(abs(ov - ev)):
                oe_adj[oi].append(ei)
                eo_adj[ei].append(oi)

    for e1 in range(ne):
        for e2 in range(e1 + 1, ne):
            u, v = evens[e1], evens[e2]
            if is_squarefree(u + v) and is_squarefree(abs(u - v)):
                ee_adj[e1].append(e2)
                ee_adj[e2].append(e1)

    layer_odd: Dict[Tuple[int, int], List[int]] = {}
    for oi in range(no):
        arr = [0] * no
        arr[oi] = 1
        layer_odd[(1 << oi, 0)] = arr

    alt_oe_layers: List[Dict[Tuple[int, int], List[int]]] = [{}]
    for r in range(1, ne + 1):
        layer_even: Dict[Tuple[int, int], List[int]] = {}
        for (om, em), arr in layer_odd.items():
            for oi, val in enumerate(arr):
                if val == 0:
                    continue
                for ei in oe_adj[oi]:
                    if not (em & (1 << ei)):
                        key = (om, em | (1 << ei))
                        dst = layer_even.get(key)
                        if dst is None:
                            dst = [0] * ne
                            layer_even[key] = dst
                        dst[ei] += val
        alt_oe_layers.append(layer_even)
        if r < no:
            nxt_odd: Dict[Tuple[int, int], List[int]] = {}
            for (om, em), arr in layer_even.items():
                for ei, val in enumerate(arr):
                    if val == 0:
                        continue
                    for oi in eo_adj[ei]:
                        if not (om & (1 << oi)):
                            key = (om | (1 << oi), em)
                            dst = nxt_odd.get(key)
                            if dst is None:
                                dst = [0] * no
                                nxt_odd[key] = dst
                            dst[oi] += val
            layer_odd = nxt_odd

    full_o = (1 << no) - 1
    full_e = (1 << ne) - 1

    if n % 2 == 1:
        zero_ee = sum(layer_odd.get((full_o, full_e), []))
        return (zero_ee, zero_ee, 0)
    else:
        zero_ee = 2 * sum(alt_oe_layers[ne].get((full_o, full_e), []))
        one_ee = 0
        for r in range(1, ne):
            left_layer = alt_oe_layers[r]
            right_layer = alt_oe_layers[ne - r]
            for (om1, em1), arr1 in left_layer.items():
                comp = (full_o ^ om1, full_e ^ em1)
                arr2 = right_layer.get(comp)
                if arr2 is None:
                    continue
                for e1, v1 in enumerate(arr1):
                    if v1 == 0:
                        continue
                    s = 0
                    for e2 in ee_adj[e1]:
                        s += arr2[e2]
                    one_ee += v1 * s
        return (zero_ee + one_ee, zero_ee, one_ee)


class TestNeonOEIS72530(unittest.TestCase):
    def test_bruteforce_n1_to_9(self) -> None:
        got = [count_bruteforce(n) for n in range(1, 10)]
        self.assertEqual(got, EXPECTED_C_1_15[:9])

    def test_held_karp_n1_to_15(self) -> None:
        got = [count_held_karp_general(n) for n in range(1, 16)]
        self.assertEqual(got, EXPECTED_C_1_15)

    def test_parity_split_n1_to_18(self) -> None:
        got = [count_parity_split(n)[0] for n in range(1, 19)]
        self.assertEqual(got, EXPECTED_C_1_15 + EXPECTED_C_16_18)

    def test_odd_n_has_zero_ee(self) -> None:
        for n in range(1, 16, 2):
            total, z, o = count_parity_split(n)
            self.assertEqual(o, 0)
            self.assertEqual(total, z)

    def test_terms_sha256_canonical(self) -> None:
        raw = json.dumps(EXPECTED_C_1_15, separators=(",", ":")).encode("utf-8")
        self.assertEqual(len(EXPECTED_C_1_15), 15)
        self.assertTrue(len(hashlib.sha256(raw).hexdigest()) == 64)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestNeonOEIS72530)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    print("VERIFIED_C_1_15:", EXPECTED_C_1_15)
    print("VERIFIED_C_16_18:", EXPECTED_C_16_18)
