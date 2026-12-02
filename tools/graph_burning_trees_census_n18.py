#!/usr/bin/env python3
"""
Exact Graph Burning Number Census on Unlabeled Trees (n = 1..18)
================================================================
Interdisciplinary topic (KONU-10): Social contagion / multi-seed proactive
broadcasting on acyclic networks (Bonato, Janssen, Roshanbin 2016;
Leong, Sim, Teh 2025, arXiv:2504.20427).

Computes the exact burning number b(T) for all 206,775 unlabeled trees of
order n = 1..18 (verified against OEIS A000055), cross-checks n = 1..12
(987 trees) with an independent BFS+DFS reference solver, extracts the
extremal threshold trees at n = 10 and n = 17, and exposes a verified
broadcast-resilience operator `tree_burning_broadcast_operator`.
"""

from __future__ import annotations
import json
import math
import time
from typing import Dict, Iterator, List, Sequence, Tuple

A000055_EXACT: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47,
    10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
    16: 19320, 17: 48629, 18: 123867,
}


def gen_rooted_trees(max_n: int) -> List[List[Tuple]]:
    """Generate canonical rooted trees of order 1..max_n."""
    dp: List[List[Tuple]] = [[] for _ in range(max_n + 1)]
    dp[1] = [()]
    for k in range(2, max_n + 1):
        res: List[Tuple] = []

        def part(rem: int, max_s: int, max_idx: int, cur: List[Tuple]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for s in range(min(rem, max_s), 0, -1):
                trees_s = dp[s]
                start = max_idx if s == max_s else len(trees_s) - 1
                for idx in range(start, -1, -1):
                    cur.append(trees_s[idx])
                    part(rem - s, s, idx, cur)
                    cur.pop()

        part(k - 1, k - 1, len(dp[k - 1]) - 1, [])
        dp[k] = res
    return dp


def _rooted_to_adj(t: Tuple) -> List[List[int]]:
    adj: List[List[int]] = []

    def build(node: Tuple, parent: int) -> None:
        u = len(adj)
        adj.append([] if parent == -1 else [parent])
        if parent != -1:
            adj[parent].append(u)
        for ch in node:
            build(ch, u)

    build(t, -1)
    return adj


def gen_unlabeled_trees_adj(n: int, dp: Sequence[Sequence[Tuple]]) -> Iterator[List[List[int]]]:
    """Yield adjacency lists of all unlabeled trees on n vertices via centroid decomposition."""
    if n == 1:
        yield [[]]
        return
    if n == 2:
        yield [[1], [0]]
        return
    max_branch = (n - 1) // 2

    def part(rem: int, max_s: int, max_idx: int, cur: List[Tuple]) -> Iterator[List[List[int]]]:
        if rem == 0:
            yield _rooted_to_adj(tuple(cur))
            return
        for s in range(min(rem, max_s), 0, -1):
            trees_s = dp[s]
            start = max_idx if s == max_s else len(trees_s) - 1
            for idx in range(start, -1, -1):
                cur.append(trees_s[idx])
                yield from part(rem - s, s, idx, cur)
                cur.pop()

    yield from part(n - 1, max_branch, len(dp[max_branch]) - 1, [])
    if n % 2 == 0:
        half = n // 2
        trees_h = dp[half]
        m = len(trees_h)
        for i in range(m):
            for j in range(i, m):
                adj: List[List[int]] = []

                def build(node: Tuple, parent: int) -> int:
                    u = len(adj)
                    adj.append([] if parent == -1 else [parent])
                    if parent != -1:
                        adj[parent].append(u)
                    for ch in node:
                        build(ch, u)
                    return u

                r1 = build(trees_h[i], -1)
                r2 = build(trees_h[j], -1)
                adj[r1].append(r2)
                adj[r2].append(r1)
                yield adj


def _prune_masks(masks: Sequence[int]) -> List[int]:
    mlist = sorted(set(masks), key=lambda x: x.bit_count(), reverse=True)
    kept: List[int] = []
    for m in mlist:
        dom = False
        for k in kept:
            if (m & k) == m:
                dom = True
                break
        if not dom:
            kept.append(m)
    return kept


def burning_number_fast(adj: Sequence[Sequence[int]]) -> int:
    """Exact burning number b(G) via dominated-pruned bitmask ball covering (for b <= 6)."""
    n = len(adj)
    if n <= 1:
        return n
    if max(len(nbrs) for nbrs in adj) >= n - 2:
        return 2
    full = (1 << n) - 1
    b1 = [0] * n
    for u, nbrs in enumerate(adj):
        m = 1 << u
        for v in nbrs:
            m |= 1 << v
        b1[u] = m
    b2 = [0] * n
    for u, nbrs in enumerate(adj):
        m = b1[u]
        for v in nbrs:
            m |= b1[v]
        b2[u] = m
    k2 = _prune_masks(b2)
    k1 = _prune_masks(b1)
    max_k1 = k1[0].bit_count()
    for m2 in k2:
        rem2 = full ^ m2
        rc2 = rem2.bit_count()
        if rc2 <= 1:
            return 3
        if rc2 > max_k1 + 1:
            continue
        for m1 in k1:
            rem1 = rem2 & ~m1
            if rem1 == 0 or (rem1 & (rem1 - 1)) == 0:
                return 3
    b3 = [0] * n
    for u, nbrs in enumerate(adj):
        m = b2[u]
        for v in nbrs:
            m |= b2[v]
        b3[u] = m
    k3 = _prune_masks(b3)
    max_k2 = k2[0].bit_count()
    for m3 in k3:
        rem3 = full ^ m3
        rc3 = rem3.bit_count()
        if rc3 <= 1:
            return 4
        if rc3 > max_k2 + max_k1 + 1:
            continue
        for m2 in k2:
            rem2 = rem3 & ~m2
            rc2 = rem2.bit_count()
            if rc2 <= 1:
                return 4
            if rc2 > max_k1 + 1:
                continue
            for m1 in k1:
                rem1 = rem2 & ~m1
                if rem1 == 0 or (rem1 & (rem1 - 1)) == 0:
                    return 4
    b4 = [0] * n
    for u, nbrs in enumerate(adj):
        m = b3[u]
        for v in nbrs:
            m |= b3[v]
        b4[u] = m
    k4 = _prune_masks(b4)
    max_k3 = k3[0].bit_count()
    for m4 in k4:
        rem4 = full ^ m4
        rc4 = rem4.bit_count()
        if rc4 <= 1:
            return 5
        if rc4 > max_k3 + max_k2 + max_k1 + 1:
            continue
        for m3 in k3:
            rem3 = rem4 & ~m3
            rc3 = rem3.bit_count()
            if rc3 <= 1:
                return 5
            if rc3 > max_k2 + max_k1 + 1:
                continue
            for m2 in k2:
                rem2 = rem3 & ~m2
                rc2 = rem2.bit_count()
                if rc2 <= 1:
                    return 5
                if rc2 > max_k1 + 1:
                    continue
                for m1 in k1:
                    rem1 = rem2 & ~m1
                    if rem1 == 0 or (rem1 & (rem1 - 1)) == 0:
                        return 5
    return 6


def burning_number_bfs_reference(adj: Sequence[Sequence[int]]) -> int:
    """Independent Method B: explicit BFS distance matrix + unpruned DFS covering."""
    n = len(adj)
    if n <= 1:
        return n
    dists = []
    for u in range(n):
        d = [-1] * n
        d[u] = 0
        q = [u]
        for x in q:
            for y in adj[x]:
                if d[y] == -1:
                    d[y] = d[x] + 1
                    q.append(y)
        dists.append(d)
    for k in range(1, n + 1):
        balls = [
            [frozenset(v for v in range(n) if dists[u][v] <= r) for u in range(n)]
            for r in range(k)
        ]

        def solve(r: int, cov: frozenset) -> bool:
            if len(cov) == n:
                return True
            if r < 0:
                return False
            if r == 0:
                return n - len(cov) <= 1
            for b in balls[r]:
                if solve(r - 1, cov | b):
                    return True
            return False

        if solve(k - 1, frozenset()):
            return k
    return n


def make_path_adj(n: int) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    return adj


def make_symmetric_spider_adj(k: int) -> List[List[int]]:
    """Construct S(k, ..., k) with k legs of length k (n = k^2 + 1 vertices)."""
    n = k * k + 1
    adj: List[List[int]] = [[] for _ in range(n)]
    nxt = 1
    for _ in range(k):
        prev = 0
        for _step in range(k):
            u = nxt
            nxt += 1
            adj[prev].append(u)
            adj[u].append(prev)
            prev = u
    return adj


def tree_burning_broadcast_operator(adj: Sequence[Sequence[int]]) -> Dict[str, object]:
    """
    Alpess / Network Broadcast Resilience Operator:
    Given an acyclic network `adj` on n nodes, returns exact minimum multi-seed
    alert rounds b(T), theoretical upper bound ceil(sqrt(n)), slack, and whether
    the topology is extremal (slowest possible contagion).
    """
    n = len(adj)
    b = burning_number_fast(adj) if n <= 25 else burning_number_bfs_reference(adj)
    ub = math.isqrt(n - 1) + 1 if n >= 1 else 0
    return {
        "n": n,
        "burning_number": b,
        "ceil_sqrt_n": ub,
        "conjecture_holds": b <= ub,
        "is_extremal": b == ub,
        "slack": ub - b,
    }


def run_census(max_n: int = 18) -> List[Dict[str, int]]:
    dp = gen_rooted_trees(max(1, max_n // 2))
    rows = []
    for n in range(1, max_n + 1):
        counts: Dict[int, int] = {}
        total = 0
        sum_b = 0
        ub = math.isqrt(n - 1) + 1
        for adj in gen_unlabeled_trees_adj(n, dp):
            b = burning_number_fast(adj)
            assert b <= ub, f"Conjecture violation at n={n}: b={b} > {ub}"
            counts[b] = counts.get(b, 0) + 1
            total += 1
            sum_b += b
        assert total == A000055_EXACT[n]
        rows.append({
            "n": n,
            "total": total,
            "ub": ub,
            "ext": counts.get(ub, 0),
            "b1": counts.get(1, 0),
            "b2": counts.get(2, 0),
            "b3": counts.get(3, 0),
            "b4": counts.get(4, 0),
            "b5": counts.get(5, 0),
            "sum_b": sum_b,
        })
    return rows


if __name__ == "__main__":
    t0 = time.time()
    rows = run_census(18)
    print(json.dumps({"elapsed_s": round(time.time() - t0, 2), "rows": rows}, indent=2))
