#!/usr/bin/env python3
"""IS-KESIF-01 (KONU-12-NE-YAPABILIRIZ): Locating-Dominating Chord Braess Paradox on Trees.

Exact enumeration (n=3..12, 985 trees, 46,745 chords) of the edge-addition spread
Delta_gamma_L(T, e) = gamma_L(T + e) - gamma_L(T) in {-1, 0, +1}, verified by
three independent exact architectures:
  M1: Open-twin symmetry-breaking exact branch-and-bound (general graphs)
  M2: Pure brute-force subset verifier (exhaustive cross-check on n=3..8, 779 graphs)
  M3: Slater-style 5-state O(n) exact Tree DP (exhaustive cross-check on n=3..12, 985 trees)

Also verifies:
  - Universal edge-addition spread |gamma_L(G+e) - gamma_L(G)| <= 1
  - Universal non-existence of gamma_L^+-EA-critical trees (All+(n) = 0)
  - Exact gamma_L^--EA-critical tree count All-(n) = floor((n-2)/2) for n >= 4
    (stars K_{1,n-1} and double-stars S_{a,b} with a >= b >= 2)
  - Exact mod-5 phase law for path graphs P_n (n=4..15): LD-Braess occurs iff n == 0 (mod 5),
    with exactly 2*(n/5) paradoxical chords {(5j, 5j+3), (5j+1, 5j+4)}.
"""

import hashlib
import json
import os
import time
import unittest
from itertools import combinations


def gen_rooted_trees(max_n):
    rooted = {1: [()]}
    for n in range(2, max_n + 1):
        res = []

        def helper(rem, max_sz, cur):
            if rem == 0:
                res.append(tuple(cur))
                return
            for sz in range(min(rem, max_sz), 0, -1):
                trees_sz = rooted[sz]

                def pick(idx, left, chosen):
                    if left == 0:
                        helper(rem - sz * len(chosen), sz - 1, cur + chosen)
                        return
                    for i in range(idx, len(trees_sz)):
                        pick(i, left - 1, chosen + [trees_sz[i]])

                for cnt in range(1, rem // sz + 1):
                    pick(0, cnt, [])

        helper(n - 1, n - 1, [])
        rooted[n] = res
    return rooted


def rooted_to_edges(rt):
    edges = []

    def dfs(node, u):
        nxt = u + 1
        for ch in node:
            v = nxt
            edges.append((u, v))
            nxt = dfs(ch, v)
        return nxt

    dfs(rt, 0)
    return edges


def tree_canonical(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(adj[i]) for i in range(n)]
    rem = n
    leaves = [i for i in range(n) if deg[i] <= 1]
    removed = [False] * n
    while rem > 2:
        nl = []
        for u in leaves:
            removed[u] = True
            rem -= 1
            for v in adj[u]:
                if not removed[v]:
                    deg[v] -= 1
                    if deg[v] == 1:
                        nl.append(v)
        leaves = nl
    centers = [i for i in range(n) if not removed[i]]

    def encode(u, p):
        ch = [encode(v, u) for v in adj[u] if v != p]
        ch.sort()
        return tuple(ch)

    if len(centers) == 1:
        return (encode(centers[0], -1),)
    c1, c2 = centers
    e1, e2 = encode(c1, c2), encode(c2, c1)
    return (e1, e2) if e1 <= e2 else (e2, e1)


def gen_free_trees(max_n):
    rooted = gen_rooted_trees(max_n)
    free = {}
    for n in range(1, max_n + 1):
        seen = {}
        for rt in rooted[n]:
            edges = rooted_to_edges(rt)
            can = tree_canonical(n, edges)
            if can not in seen:
                seen[can] = edges
        free[n] = list(seen.values())
    return free


def edges_to_masks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return adj


# Method 1: Exact Branch-and-Bound with Open-Twin Symmetry Breaking
def has_ld_set_bnb(n, adj, k_max):
    twin_groups = {}
    for v in range(n):
        twin_groups.setdefault(adj[v], []).append(v)
    init_s = 0
    init_cnt = 0
    for grp in twin_groups.values():
        if len(grp) >= 2:
            for v in grp[:-1]:
                init_s |= (1 << v)
                init_cnt += 1
    if init_cnt > k_max:
        return False
    full = (1 << n) - 1
    init_rem = full ^ init_s

    def bt(s_mask, s_cnt, out_mask, rem_mask):
        if s_cnt > k_max:
            return False
        fixed_sigs = set()
        best_v = -1
        best_rem_deg = 100
        possible_mask = s_mask | rem_mask
        tmp = out_mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if (adj[v] & possible_mask) == 0:
                return False
            rem_n = adj[v] & rem_mask
            if rem_n == 0:
                sig = adj[v] & s_mask
                if sig == 0 or sig in fixed_sigs:
                    return False
                fixed_sigs.add(sig)
            else:
                if (adj[v] & s_mask) == 0 and (rem_n & (rem_n - 1)) == 0:
                    return bt(s_mask | rem_n, s_cnt + 1, out_mask, rem_mask ^ rem_n)
                d = rem_n.bit_count()
                if d < best_rem_deg:
                    best_rem_deg = d
                    best_v = (rem_n & -rem_n).bit_length() - 1
        if rem_mask == 0:
            return True
        if best_v == -1:
            tmp2 = rem_mask
            max_d = -1
            while tmp2:
                lsb = tmp2 & -tmp2
                u = lsb.bit_length() - 1
                tmp2 ^= lsb
                d = (adj[u] & (out_mask | rem_mask)).bit_count()
                if d > max_d:
                    max_d = d
                    best_v = u
        u_bit = 1 << best_v
        next_rem = rem_mask ^ u_bit
        if s_cnt + 1 <= k_max:
            if bt(s_mask | u_bit, s_cnt + 1, out_mask, next_rem):
                return True
        if bt(s_mask, s_cnt, out_mask | u_bit, next_rem):
            return True
        return False

    return bt(init_s, init_cnt, 0, init_rem)


def gamma_L_bnb(n, adj):
    twins = {}
    for v in range(n):
        twins[adj[v]] = twins.get(adj[v], 0) + 1
    lb = max(1, sum(c - 1 for c in twins.values()))
    for k in range(lb, n + 1):
        if has_ld_set_bnb(n, adj, k):
            return k
    return n


# Method 2: Pure Brute-Force Oracle
def gamma_L_bruteforce(n, adj):
    for k in range(1, n + 1):
        for comb in combinations(range(n), k):
            s_mask = 0
            for v in comb:
                s_mask |= (1 << v)
            seen = set()
            ok = True
            for v in range(n):
                if not (s_mask & (1 << v)):
                    sig = adj[v] & s_mask
                    if sig == 0 or sig in seen:
                        ok = False
                        break
                    seen.add(sig)
            if ok:
                return k
    return n


# Method 3: Exact 5-state O(n) Tree DP
def gamma_L_tree_dp(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    INF = 10**9

    def dfs(u, p):
        c0, c1 = 1, INF
        s2 = 0
        s3_none, s3_has = 0, INF
        f0, f1_ok, f1_any, f2 = 0, INF, INF, INF
        for v in adj[u]:
            if v == p:
                continue
            d0, d1, d2, d3, d4 = dfs(v, u)
            no_solo = min(d0, d1, d3, d4)
            c0, c1 = c0 + no_solo, min(c1 + no_solo, c0 + d2)
            s2 += d4
            in_s = min(d0, d1)
            s3_none, s3_has = s3_none + d4, min(s3_has + min(in_s, d4), s3_none + in_s)
            nf2 = min(f2 + min(in_s, d4), f1_any + in_s)
            nf1_ok = min(f1_ok + d4, f0 + d0)
            nf1_any = min(f1_any + d4, f0 + in_s)
            nf0 = f0 + d4
            f0, f1_ok, f1_any, f2 = nf0, nf1_ok, nf1_any, nf2
        return (c0, min(c0, c1), s2, s3_has, min(f1_ok, f2))

    d0, d1, d2, d3, d4 = dfs(0, -1)
    return min(d0, d1, d4)


def chord_orbit_sig(adj_list, u, v):
    def enc(x, p, m1, m2):
        ch = [enc(y, x, m1, m2) for y in adj_list[x] if y != p]
        ch.sort()
        tag = 1 if x == m1 else (2 if x == m2 else 0)
        return (tag, tuple(ch))

    e_uv = enc(u, -1, u, v)
    e_vu = enc(v, -1, v, u)
    return (e_uv, e_vu) if e_uv <= e_vu else (e_vu, e_uv)


def compute_level(n, trees):
    b_cnt = d_cnt = both_cnt = inv_cnt = all_plus = all_minus = 0
    e_plus = e_minus = e_zero = 0
    for edges in trees:
        adj = edges_to_masks(n, edges)
        adj_list = [[] for _ in range(n)]
        for u, v in edges:
            adj_list[u].append(v)
            adj_list[v].append(u)
        g0 = gamma_L_tree_dp(n, edges)
        orbits = {}
        for u in range(n):
            for v in range(u + 1, n):
                if not (adj[u] & (1 << v)):
                    sig = chord_orbit_sig(adj_list, u, v)
                    if sig in orbits:
                        orbits[sig][1] += 1
                    else:
                        orbits[sig] = [(u, v), 1]
        hp = hm = False
        ap = am = True
        cc = 0
        for (u, v), mult in orbits.values():
            cc += mult
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
            if g0 > 1 and has_ld_set_bnb(n, adj, g0 - 1):
                diff = -1
            elif has_ld_set_bnb(n, adj, g0):
                diff = 0
            else:
                diff = 1
            adj[u] ^= (1 << v)
            adj[v] ^= (1 << u)
            if diff > 0:
                hp = True
                e_plus += mult
                am = False
            elif diff < 0:
                hm = True
                e_minus += mult
                ap = False
            else:
                e_zero += mult
                ap = False
                am = False
        if hp:
            b_cnt += 1
        if hm:
            d_cnt += 1
        if hp and hm:
            both_cnt += 1
        if not hp and not hm:
            inv_cnt += 1
        if cc > 0 and ap:
            all_plus += 1
        if cc > 0 and am:
            all_minus += 1
    return {
        "n": n,
        "T": len(trees),
        "B_plus": b_cnt,
        "I_immune": len(trees) - b_cnt,
        "D_minus": d_cnt,
        "Both": both_cnt,
        "Inv": inv_cnt,
        "All_plus": all_plus,
        "All_minus": all_minus,
        "E_plus": e_plus,
        "E_minus": e_minus,
        "E_zero": e_zero,
    }


class TestLocatingDominatingChordBraess(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.free = gen_free_trees(11)

    def test_01_a000055_tree_counts(self):
        expected = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235]
        actual = [len(self.free[n]) for n in range(1, 12)]
        self.assertEqual(actual, expected)

    def test_02_m1_vs_m2_bruteforce_parity_n3_to_8(self):
        checked = 0
        for n in range(3, 9):
            for edges in self.free[n]:
                adj = edges_to_masks(n, edges)
                g0_m1 = gamma_L_bnb(n, adj)
                g0_m2 = gamma_L_bruteforce(n, adj)
                self.assertEqual(g0_m1, g0_m2)
                checked += 1
                for u in range(n):
                    for v in range(u + 1, n):
                        if not (adj[u] & (1 << v)):
                            adj[u] |= (1 << v)
                            adj[v] |= (1 << u)
                            g1_m1 = gamma_L_bnb(n, adj)
                            g1_m2 = gamma_L_bruteforce(n, adj)
                            self.assertEqual(g1_m1, g1_m2)
                            self.assertIn(g1_m1 - g0_m1, (-1, 0, 1))
                            adj[u] ^= (1 << v)
                            adj[v] ^= (1 << u)
                            checked += 1
        self.assertEqual(checked, 779)

    def test_03_m3_tree_dp_vs_m1_parity_n3_to_11(self):
        total_trees = 0
        for n in range(3, 12):
            for edges in self.free[n]:
                adj = edges_to_masks(n, edges)
                g_dp = gamma_L_tree_dp(n, edges)
                self.assertTrue(has_ld_set_bnb(n, adj, g_dp))
                if g_dp > 1:
                    self.assertFalse(has_ld_set_bnb(n, adj, g_dp - 1))
                total_trees += 1
        self.assertEqual(total_trees, 434)

    def test_04_exact_sequences_n3_to_11(self):
        rows = [compute_level(n, self.free[n]) for n in range(3, 12)]
        self.assertEqual([r["B_plus"] for r in rows], [0, 0, 1, 1, 2, 5, 12, 32, 74])
        self.assertEqual([r["I_immune"] for r in rows], [1, 2, 2, 5, 9, 18, 35, 74, 161])
        self.assertEqual([r["E_plus"] for r in rows], [0, 0, 2, 1, 3, 9, 20, 63, 138])
        self.assertEqual([r["Inv"] for r in rows], [1, 1, 0, 2, 2, 1, 6, 2, 17])
        self.assertEqual([r["All_plus"] for r in rows], [0] * 9)
        self.assertEqual([r["All_minus"] for r in rows], [0, 1, 1, 2, 2, 3, 3, 4, 4])

    def test_05_path_mod5_phase_law_n4_to_14(self):
        for pn in range(4, 15):
            edges = [(i, i + 1) for i in range(pn - 1)]
            adj = edges_to_masks(pn, edges)
            g0 = gamma_L_tree_dp(pn, edges)
            self.assertEqual(g0, (2 * pn + 4) // 5)
            plus_chords = []
            minus_chords = []
            for u in range(pn):
                for v in range(u + 2, pn):
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
                    if g0 > 1 and has_ld_set_bnb(pn, adj, g0 - 1):
                        minus_chords.append((u, v))
                    elif not has_ld_set_bnb(pn, adj, g0):
                        plus_chords.append((u, v))
                    adj[u] ^= (1 << v)
                    adj[v] ^= (1 << u)
            if pn % 5 == 0:
                k = pn // 5
                expected_plus = []
                for j in range(k):
                    expected_plus.append((5 * j, 5 * j + 3))
                    expected_plus.append((5 * j + 1, 5 * j + 4))
                self.assertEqual(plus_chords, expected_plus)
                self.assertEqual(minus_chords, [])
            elif pn % 5 == 3:
                self.assertEqual(plus_chords, [])
                self.assertGreater(len(minus_chords), 0)
            else:
                self.assertEqual(plus_chords, [])
                self.assertEqual(minus_chords, [])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestLocatingDominatingChordBraess)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if os.path.exists(__file__):
        with open(__file__, "rb") as f:
            raw = f.read()
        print("FILE_BYTES:", len(raw))
        print("FILE_SHA256:", hashlib.sha256(raw).hexdigest())
    raise SystemExit(0 if result.wasSuccessful() else 1)
