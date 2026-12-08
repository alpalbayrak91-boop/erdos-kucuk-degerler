#!/usr/bin/env python3
"""Independent verification of Neon Theorem 1 (Steps 4-7) for EYLEM-66341-12040350.

Verifies:
1. Step 7 counterexample search: C = {(-2)^k * d0 : 0 <= k < c} for d0 in 1..25, c in 4..7.
2. Step 4 sufficiency constructions: Tip I (c=2), Tip II (c=2), and c=3 alternating chain.
3. Exhaustive N=5..7 characterization for all (z, C) with c in {2, 3, 4}.
"""
import math
import unittest
from itertools import combinations


def is_ap(s):
    if not s:
        return False
    arr = sorted(s)
    if len(arr) <= 2:
        return True
    d = arr[1] - arr[0]
    if d <= 0:
        return False
    return all(arr[i + 1] - arr[i] == d for i in range(len(arr) - 1))


def is_good_pair(u, v):
    return (v == -u) or (v == 2 * u) or (u == 2 * v)


def a_min(u, x):
    d = math.gcd(abs(u), abs(x))
    lo = min(0, u, x)
    hi = max(0, u, x)
    return set(range(lo, hi + 1, d))


def build_and_verify_family(L, R, C, Z_list):
    I = set(range(-L, R + 1)) - {0}
    Q = I - C
    assert C.issubset(I)
    K = set()
    for A in Z_list:
        assert 0 in A and len(A) >= 4
        assert A.issubset(I | {0})
        A_nz = [u for u in A if u != 0]
        for u, v in combinations(A_nz, 2):
            if not is_good_pair(u, v):
                K.add(frozenset((u, v)))
    X = [{0, u} for u in Q]
    Y = [
        {0, u, v}
        for u, v in combinations(sorted(I), 2)
        if not ({u, v}.issubset(C)) and (frozenset((u, v)) not in K)
    ]
    G = [frozenset(s) for s in (X + Y + Z_list)]
    assert len(G) == len(set(G))
    for A in G:
        assert is_ap(A & Q)
    for i in range(len(Z_list)):
        for j in range(i + 1, len(Z_list)):
            assert is_ap(Z_list[i] & Z_list[j])
    for A in Z_list:
        for T in Y:
            assert is_ap(A & T)
    return len(G)


def check_step4_necessary_cond(L, R, C):
    c = len(C)
    if c == 2:
        u, v = sorted(C)
        if v == -u and v % 2 == 0 and min(L, R) >= 2 * v:
            return "TipII"
        if u < 0 < v:
            if -u == 2 * v and min(L, R) >= 2 * v:
                return "TipI"
            if v == -2 * u and min(L, R) >= 2 * (-u):
                return "TipI"
        return None
    if c == 3:
        for d in range(1, min(L, R) // 4 + 1):
            if C == {d, -2 * d, 4 * d} or C == {-d, 2 * d, -4 * d}:
                return "c3_alt"
        return None
    return None


def max_G_size(L, R, C):
    vals = list(range(-L, R + 1))
    n = len(vals)
    idx0 = vals.index(0)
    Q_mask = 0
    for i, v in enumerate(vals):
        if v != 0 and v not in C:
            Q_mask |= (1 << i)

    def is_ap_mask(mask):
        if mask == 0:
            return False
        pts = [vals[i] for i in range(n) if (mask >> i) & 1]
        if len(pts) <= 2:
            return True
        d = pts[1] - pts[0]
        return all(pts[i + 1] - pts[i] == d for i in range(len(pts) - 1))

    Z_cands = []
    Z_badQ = []
    for mask in range(1, 1 << n):
        if not ((mask >> idx0) & 1) or mask.bit_count() < 4:
            continue
        if not is_ap_mask(mask & Q_mask):
            continue
        pts = [vals[i] for i in range(n) if ((mask >> i) & 1) and i != idx0]
        badq = {frozenset((a, b)) for a, b in combinations(pts, 2)
                if not is_good_pair(a, b) and not (a in C and b in C)}
        Z_cands.append(mask)
        Z_badQ.append(badq)

    m = len(Z_cands)
    adj = [0] * m
    for i in range(m):
        mi = Z_cands[i]
        for j in range(i + 1, m):
            if is_ap_mask(mi & Z_cands[j]):
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)

    best_gain = 0

    def dfs(cand_mask, cur_size, cur_bad):
        nonlocal best_gain
        gain = cur_size - len(cur_bad)
        if gain > best_gain:
            best_gain = gain
        if cur_size + cand_mask.bit_count() - len(cur_bad) <= best_gain:
            return
        while cand_mask:
            lsb = cand_mask & -cand_mask
            v = lsb.bit_length() - 1
            cand_mask ^= lsb
            dfs(cand_mask & adj[v], cur_size + 1, cur_bad | Z_badQ[v])

    dfs((1 << m) - 1, 0, frozenset())
    N = L + R + 1
    c = len(C)
    base = (N - 1 - c) + ((N - 1) * (N - 2) // 2 - c * (c - 1) // 2)
    return base + best_gain


class TestNeonTheorem1Step4To7(unittest.TestCase):
    def test_step7_no_survivor(self):
        checked = 0
        for d0 in range(1, 26):
            for c in range(4, 8):
                C = {((-2) ** k) * d0 for k in range(c)}
                lim = max(abs(y) for y in C) + 10
                for x in range(-lim, lim + 1):
                    if x == 0 or x in C:
                        continue
                    checked += 1
                    ok1 = is_good_pair(d0, x) or is_ap(a_min(d0, x) - C - {0})
                    ok2 = is_good_pair(-8 * d0, x) or is_ap(a_min(-8 * d0, x) - C - {0})
                    self.assertFalse(ok1 and ok2, f"Survivor ({d0}, {c}, {x})")
        self.assertGreater(checked, 75000)

    def test_step4_sufficiency_constructions(self):
        for d in range(1, 5):
            for eL in range(3):
                for eR in range(3):
                    L1, R1 = 2 * d + eL, 2 * d + eR
                    N1 = L1 + R1 + 1
                    Z1 = [{-2 * d, -d, 0, d, 2 * d}, {-2 * d, -d, 0, d}, {-d, 0, d, 2 * d}]
                    self.assertEqual(build_and_verify_family(L1, R1, {d, -2 * d}, Z1), N1 * (N1 - 1) // 2 - 1)

                    L2, R2 = 4 * d + eL, 4 * d + eR
                    N2 = L2 + R2 + 1
                    Z2 = [
                        {-2 * d, -d, 0, d, 2 * d}, {-2 * d, -d, 0, d}, {-d, 0, d, 2 * d},
                        {-4 * d, -2 * d, 0, 2 * d, 4 * d}, {-4 * d, -2 * d, 0, 2 * d}, {-2 * d, 0, 2 * d, 4 * d},
                    ]
                    self.assertEqual(build_and_verify_family(L2, R2, {-2 * d, 2 * d}, Z2), N2 * (N2 - 1) // 2 - 1)
                    Z3 = Z2 + [{0, d, 2 * d, 4 * d}]
                    self.assertEqual(build_and_verify_family(L2, R2, {d, -2 * d, 4 * d}, Z3), N2 * (N2 - 1) // 2 - 1)

    def test_exhaustive_n5_to_n7(self):
        for N in (5, 6, 7):
            target = N * (N - 1) // 2 - 1
            for z in range(1, (N + 1) // 2 + 1):
                L, R = z - 1, N - z
                I = [x for x in range(-L, R + 1) if x != 0]
                for c in (2, 3, 4):
                    if c > len(I):
                        continue
                    for comb in combinations(I, c):
                        C = set(comb)
                        mx = max_G_size(L, R, C)
                        cls = check_step4_necessary_cond(L, R, C)
                        if c >= 4:
                            self.assertLessEqual(mx, target - 1)
                        else:
                            self.assertEqual(mx == target, cls is not None)


if __name__ == "__main__":
    unittest.main(verbosity=2)
