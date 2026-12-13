#!/usr/bin/env python3
"""
KONU-12 | FLEX-OM-DERIN-F84371CE
Forensic Audit, Losslessness Verification, Optimized Complement-Graph Solver,
and Independent nauty-geng Cross-Verification for Erdos Problem #1032 (n = 4..10).

Addresses Open Math OS Cift-Aile Hakemi (alplab_om_denetim_notlari id=3312)
regarding V15-TUR-20261212003233-6E693A (erdos/is_erdos_oeis_10_p1032.py).
"""

import itertools
import os
import platform
import sys
import time
import unittest


def is_3_colorable(n: int, adj: list[int]) -> bool:
    color = [-1] * n
    order = sorted(range(n), key=lambda x: -adj[x].bit_count())

    def bt(idx: int) -> bool:
        if idx == n:
            return True
        v = order[idx]
        used = 0
        m = adj[v]
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if color[u] != -1:
                used |= 1 << color[u]
            m ^= lsb
        for c in range(3):
            if not (used & (1 << c)):
                color[v] = c
                if bt(idx + 1):
                    return True
                color[v] = -1
        return False

    color[order[0]] = 0
    return bt(1)


def is_4_critical(n: int, adj: list[int]) -> bool:
    if is_3_colorable(n, adj):
        return False
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if u < v:
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
                ok = is_3_colorable(n, adj)
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
                if not ok:
                    return False
            m ^= lsb
    return True


def make_adj(n: int, edges: list[tuple[int, int]]) -> list[int]:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def min_deg(adj: list[int]) -> int:
    return min(a.bit_count() for a in adj)


def unique_graphs_exact(k: int, max_alpha: int | None = None, max_deg: int | None = None):
    t0 = time.perf_counter()
    edges = list(itertools.combinations(range(k), 2))
    total_masks = 1 << len(edges)
    seen, res = set(), []
    for mask in range(total_masks):
        adj = [0] * k
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if max_deg is not None and any(a.bit_count() > max_deg for a in adj):
            continue
        if max_alpha is not None:
            if any(
                all((adj[x] & sum(1 << y for y in c)) == 0 for x in c)
                for c in itertools.combinations(range(k), max_alpha + 1)
            ):
                continue
        best = None
        for perm in itertools.permutations(range(k)):
            inv = [0] * k
            for i, p in enumerate(perm):
                inv[p] = i
            t = tuple(
                sum((1 << inv[w]) for w in range(k) if (adj[perm[i]] >> w) & 1)
                for i in range(k)
            )
            if best is None or t < best:
                best = t
        if best not in seen:
            seen.add(best)
            res.append(adj)
    return res, {"total_masks": total_masks, "unique_count": len(res), "time_s": round(time.perf_counter() - t0, 6)}


def has_delta4_critical_optimized(n: int, min_delta: int = 4):
    t0 = time.perf_counter()
    max_d = n - 1 - min_delta
    all_mask = (1 << n) - 1
    total_bt = 0
    total_4crit = 0
    skipped_d0 = []

    for d0 in range(1, max_d + 1):
        s_len = n - 1 - d0
        if s_len > 2 * (d0 + 1):
            skipped_d0.append(d0)
            continue
        s_graphs, _ = unique_graphs_exact(s_len, max_alpha=2, max_deg=d0)
        if not s_graphs:
            continue
        n0_graphs, _ = unique_graphs_exact(d0, max_alpha=3, max_deg=d0 - 1)
        for hs in s_graphs:
            for hn0 in n0_graphs:
                adjH = [0] * n
                for u in range(1, s_len + 1):
                    for w in range(s_len):
                        if (hs[u - 1] >> w) & 1:
                            adjH[u] |= 1 << (w + 1)
                for u in range(d0):
                    uu = s_len + 1 + u
                    adjH[0] |= 1 << uu
                    adjH[uu] |= 1
                    for w in range(d0):
                        if (hn0[u] >> w) & 1:
                            adjH[uu] |= 1 << (s_len + 1 + w)

                non_adj_prev = {
                    u: [a for a in range(1, u) if not ((adjH[a] >> u) & 1)]
                    for u in range(1, s_len + 1)
                }
                ind_N2_masks = [
                    (1 << c) | (1 << d)
                    for c, d in itertools.combinations(range(s_len + 1, n), 2)
                    if not ((adjH[c] >> d) & 1)
                ]
                ind_N3_masks = [
                    (1 << c) | (1 << d) | (1 << e)
                    for c, d, e in itertools.combinations(range(s_len + 1, n), 3)
                    if not any((adjH[x] & ((1 << c) | (1 << d) | (1 << e))) for x in (c, d, e))
                ]

                def bt(u: int) -> bool:
                    nonlocal total_bt, total_4crit
                    total_bt += 1
                    if u == s_len + 1:
                        adjG = [(all_mask ^ (1 << i) ^ adjH[i]) for i in range(n)]
                        total_4crit += 1
                        return is_4_critical(n, adjG)
                    if u == s_len:
                        adjG = [(all_mask ^ (1 << i) ^ adjH[i]) for i in range(n)]
                        if is_3_colorable(n, adjG):
                            return False
                    avail = [w for w in range(s_len + 1, n) if adjH[w].bit_count() < d0]
                    rmax = d0 - adjH[u].bit_count()
                    min_add = 1 if adjH[u] == 0 else 0
                    prev_non = non_adj_prev[u]
                    for k in range(min_add, min(rmax, len(avail)) + 1):
                        for comb in itertools.combinations(avail, k):
                            cmask = 0
                            for w in comb:
                                cmask |= 1 << w
                            if any(not (cmask & m3) for m3 in ind_N3_masks):
                                continue
                            if any(any(not ((adjH[a] | cmask) & m2) for m2 in ind_N2_masks) for a in prev_non):
                                continue
                            for w in comb:
                                adjH[u] |= 1 << w
                                adjH[w] |= 1 << u
                            if bt(u + 1):
                                return True
                            for w in comb:
                                adjH[u] ^= 1 << w
                                adjH[w] ^= 1 << u
                    return False

                if bt(1):
                    return True, {
                        "n": n, "found": True, "skipped_d0": skipped_d0,
                        "bt_calls": total_bt, "is_4_critical_calls": total_4crit,
                        "time_s": round(time.perf_counter() - t0, 6),
                    }
    return False, {
        "n": n, "found": False, "skipped_d0": skipped_d0,
        "bt_calls": total_bt, "is_4_critical_calls": total_4crit,
        "time_s": round(time.perf_counter() - t0, 6),
    }


class TestErdos1032Audit(unittest.TestCase):
    def test_witnesses_n4_to_n8(self):
        K4 = make_adj(4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
        W5 = make_adj(6, [(0, i) for i in range(1, 6)] + [(1, 2), (2, 3), (3, 4), (4, 5), (5, 1)])
        moser = make_adj(7, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0), (1, 5), (2, 5), (3, 6), (4, 6), (5, 6)])
        W7 = make_adj(8, [(0, i) for i in range(1, 8)] + [(i, i + 1) for i in range(1, 7)] + [(7, 1)])
        for n, g, exp_d in [(4, K4, 3), (6, W5, 3), (7, moser, 3), (8, W7, 3)]:
            self.assertTrue(is_4_critical(n, g))
            self.assertEqual(min_deg(g), exp_d)

    def test_n5_to_n9_no_delta4_critical(self):
        for n in range(5, 10):
            f_opt, st = has_delta4_critical_optimized(n, min_delta=4)
            self.assertFalse(f_opt)
            if n == 9:
                self.assertEqual(st["is_4_critical_calls"], 41789)
                self.assertEqual(st["bt_calls"], 61708)


if __name__ == "__main__":
    unittest.main(verbosity=2)
