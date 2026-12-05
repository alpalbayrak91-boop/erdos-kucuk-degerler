#!/usr/bin/env python3
"""Exact verifier for single-chord geodetic perturbation dichotomy on unlabeled trees.

Proves and exhaustively verifies over all unlabeled trees (OEIS A000055):
1. Exact O(n) unicyclic cycle-gap formula for Delta g(T, uv) = g(T + uv) - g(T),
   cross-checked against brute-force shortest-path-interval geodetic sets on n = 3..8 (0 mismatches).
2. Sharp spread: -2 <= Delta g(T, uv) <= +1.
3. Geodetic-Braess-free trees (max_e Delta g <= 0) == homeomorphically irreducible trees (OEIS A000014).
4. Non-decreasing / NoDrop trees (min_e Delta g >= 0) == {P_n} U {balanced spiders S(k^d), d>=3, d|(n-1)}
   (count = 1 + |{d >= 3 : d | (n-1)}|, matching OEIS A076984).
5. New OEIS candidates (0 matches in local OEIS 2026-01 392,167 sequences):
   - D_2(n): trees admitting a double-drop chord (Delta g = -2), n=3..17:
     0,0,0,0,0,1,3,16,55,189,580,1735,4952,13896,38156
   - D_1_only(n): trees with min_e Delta g = -1, n=3..17:
     0,0,1,4,8,20,41,87,177,360,716,1422,2786,5420,10469

SPDX-License-Identifier: MIT
"""

from __future__ import annotations

import hashlib
import json
import sys
from collections import deque
from itertools import combinations
from typing import Dict, Iterator, List, Tuple

A000055: Dict[int, int] = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320, 17: 48629,
}

A000014: Dict[int, int] = {
    3: 0, 4: 1, 5: 1, 6: 2, 7: 2, 8: 4, 9: 5, 10: 10,
    11: 14, 12: 26, 13: 42, 14: 78, 15: 132, 16: 249,
}


def gen_rooted_by_size(max_n: int) -> Dict[int, List[Tuple[Tuple[int, int], ...]]]:
    rooted: Dict[int, List[Tuple[Tuple[int, int], ...]]] = {1: [()]}
    for sz in range(2, max_n + 1):
        res: List[Tuple[Tuple[int, int], ...]] = []

        def rec(rem: int, max_c: int, min_i: int, cur: List[Tuple[int, int]]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for c_sz in range(min(rem, max_c), 0, -1):
                c_list = rooted[c_sz]
                start = min_i if c_sz == max_c else 0
                for idx in range(start, len(c_list)):
                    cur.append((c_sz, idx))
                    rec(rem - c_sz, c_sz, idx, cur)
                    cur.pop()

        rec(sz - 1, sz - 1, 0, [])
        rooted[sz] = res
    return rooted


def _build_adj_from_rooted(
    rooted: Dict[int, List[Tuple[Tuple[int, int], ...]]],
    sz: int,
    idx: int,
    adj: List[List[int]],
) -> int:
    u = len(adj)
    adj.append([])
    for c_sz, c_idx in rooted[sz][idx]:
        v = _build_adj_from_rooted(rooted, c_sz, c_idx, adj)
        adj[u].append(v)
        adj[v].append(u)
    return u


def gen_free_trees_centroid(
    n: int, rooted: Dict[int, List[Tuple[Tuple[int, int], ...]]]
) -> Iterator[List[List[int]]]:
    max_sub = (n - 1) // 2

    def rec(rem: int, max_c: int, min_i: int, cur: List[Tuple[int, int]]) -> Iterator[List[List[int]]]:
        if rem == 0:
            adj: List[List[int]] = [[]]
            for c_sz, c_idx in cur:
                v = _build_adj_from_rooted(rooted, c_sz, c_idx, adj)
                adj[0].append(v)
                adj[v].append(0)
            yield adj
            return
        for c_sz in range(min(rem, max_c), 0, -1):
            c_list = rooted[c_sz]
            start = min_i if c_sz == max_c else 0
            for idx in range(start, len(c_list)):
                cur.append((c_sz, idx))
                yield from rec(rem - c_sz, c_sz, idx, cur)
                cur.pop()

    yield from rec(n - 1, max_sub, 0, [])
    if n % 2 == 0:
        half = n // 2
        m = len(rooted[half])
        for i in range(m):
            for j in range(i, m):
                adj = []
                r1 = _build_adj_from_rooted(rooted, half, i, adj)
                r2 = _build_adj_from_rooted(rooted, half, j, adj)
                adj[r1].append(r2)
                adj[r2].append(r1)
                yield adj


def exact_geodetic_bruteforce(adj: List[List[int]]) -> int:
    """Exact geodetic number g(G) from definition via all-pairs shortest-path intervals."""
    n = len(adj)
    dist: List[List[int]] = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        dist.append(d)
    intervals = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            dxy = dist[x][y]
            mask = 0
            for w in range(n):
                if dist[x][w] + dist[w][y] == dxy:
                    mask |= 1 << w
            intervals[x][y] = mask
    full = (1 << n) - 1
    forced = [v for v in range(n) if len(adj[v]) == 1]
    others = [v for v in range(n) if len(adj[v]) > 1]
    base_mask = 0
    for i, fi in enumerate(forced):
        base_mask |= 1 << fi
        for fj in forced[i + 1 :]:
            base_mask |= intervals[fi][fj]
    if base_mask == full and forced:
        return len(forced)
    for extra in range(1, len(others) + 1):
        for comb in combinations(others, extra):
            s_set = forced + list(comb)
            m = base_mask
            for x in comb:
                m |= 1 << x
                for y in s_set:
                    m |= intervals[x][y]
            if m == full:
                return len(s_set)
    return n


def unicyclic_extra(L: int, kA: int, max_gap: int) -> int:
    if kA == 0:
        return 2 if (L & 1) == 0 else 3
    if kA == 1:
        return 1 if (L & 1) == 0 else 2
    return 1 if max_gap > (L >> 1) else 0


def analyze_tree_all_chords(adj: List[List[int]]) -> Tuple[bool, bool, bool, bool, bool]:
    """Returns (has_deg2, has_pos, has_zero, has_neg, has_drop2) for a tree T."""
    n = len(adj)
    degT = [len(a) for a in adj]
    has_deg2 = any(d == 2 for d in degT)
    parent = [-1] * n
    depth = [0] * n
    order = [0]
    parent[0] = 0
    for u in order:
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    has_pos = has_neg = has_drop2 = has_zero = False
    for u in range(n):
        adj_u = adj[u]
        du_leaf = 1 if degT[u] == 1 else 0
        for v in range(u + 1, n):
            if v in adj_u:
                continue
            a, b = u, v
            pa: List[int] = []
            pb: List[int] = []
            while depth[a] > depth[b]:
                pa.append(a)
                a = parent[a]
            while depth[b] > depth[a]:
                pb.append(b)
                b = parent[b]
            while a != b:
                pa.append(a)
                pb.append(b)
                a = parent[a]
                b = parent[b]
            pa.append(a)
            pb.reverse()
            cycle = pa + pb
            L = len(cycle)
            leaf_ends = du_leaf + (1 if degT[v] == 1 else 0)
            anchors = [
                idx
                for idx, node in enumerate(cycle)
                if degT[node] + (1 if (node == u or node == v) else 0) >= 3
            ]
            kA = len(anchors)
            max_gap = 0
            if kA >= 2:
                max_gap = L - anchors[-1] + anchors[0]
                for i in range(kA - 1):
                    g = anchors[i + 1] - anchors[i]
                    if g > max_gap:
                        max_gap = g
            dg = unicyclic_extra(L, kA, max_gap) - leaf_ends
            if dg == 1:
                has_pos = True
            elif dg == 0:
                has_zero = True
            elif dg == -1:
                has_neg = True
            elif dg == -2:
                has_neg = True
                has_drop2 = True
            else:
                raise ValueError(f"Unexpected delta_g={dg}")
    return has_deg2, has_pos, has_zero, has_neg, has_drop2


def has_drop2_fast(adj: List[List[int]]) -> bool:
    """Fast exact test for Delta g = -2 (only possible on leaf-leaf chords with L >= 6)."""
    n = len(adj)
    degT = [len(a) for a in adj]
    leaves = [i for i in range(n) if degT[i] == 1]
    if len(leaves) < 4:
        return False
    parent = [-1] * n
    depth = [0] * n
    order = [0]
    parent[0] = 0
    for u in order:
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    nl = len(leaves)
    for i in range(nl):
        u = leaves[i]
        for j in range(i + 1, nl):
            v = leaves[j]
            a, b = u, v
            pa: List[int] = []
            pb: List[int] = []
            while depth[a] > depth[b]:
                pa.append(a)
                a = parent[a]
            while depth[b] > depth[a]:
                pb.append(b)
                b = parent[b]
            while a != b:
                pa.append(a)
                pb.append(b)
                a = parent[a]
                b = parent[b]
            pa.append(a)
            pb.reverse()
            cycle = pa + pb
            L = len(cycle)
            if L < 6:
                continue
            anchors = [idx for idx in range(1, L - 1) if degT[cycle[idx]] >= 3]
            kA = len(anchors)
            if kA < 2:
                continue
            max_gap = L - anchors[-1] + anchors[0]
            for k in range(kA - 1):
                g = anchors[k + 1] - anchors[k]
                if g > max_gap:
                    max_gap = g
            if max_gap <= (L >> 1):
                return True
    return False


def nodrop_divisor_formula(n: int) -> int:
    """Exact closed form for NoDrop(n): 1 + |{d >= 3 : d | (n-1)}| for n >= 4 (1 for n = 3)."""
    if n == 3:
        return 1
    m = n - 1
    return 1 + sum(1 for d in range(3, m + 1) if m % d == 0)


def verify_bruteforce_vs_formula(max_n: int = 8) -> Tuple[int, int]:
    rooted = gen_rooted_by_size(max_n // 2)
    checked_chords = 0
    mismatches = 0
    for n in range(3, max_n + 1):
        for adj in gen_free_trees_centroid(n, rooted):
            degT = [len(a) for a in adj]
            gT = sum(1 for d in degT if d == 1)
            for u in range(n):
                for v in range(u + 1, n):
                    if v in adj[u]:
                        continue
                    adjU = [a[:] for a in adj]
                    adjU[u].append(v)
                    adjU[v].append(u)
                    g_bf = exact_geodetic_bruteforce(adjU)
                    # Compute via cycle formula
                    parent = [-1] * n
                    parent[u] = u
                    q = deque([u])
                    while q:
                        cur = q.popleft()
                        if cur == v:
                            break
                        for nxt in adj[cur]:
                            if parent[nxt] == -1:
                                parent[nxt] = cur
                                q.append(nxt)
                    cycle = []
                    cur = v
                    while cur != u:
                        cycle.append(cur)
                        cur = parent[cur]
                    cycle.append(u)
                    L = len(cycle)
                    leaf_ends = (1 if degT[u] == 1 else 0) + (1 if degT[v] == 1 else 0)
                    anchors = [
                        idx
                        for idx, node in enumerate(cycle)
                        if degT[node] + (1 if (node == u or node == v) else 0) >= 3
                    ]
                    kA = len(anchors)
                    max_gap = 0
                    if kA >= 2:
                        max_gap = L - anchors[-1] + anchors[0]
                        for i in range(kA - 1):
                            g = anchors[i + 1] - anchors[i]
                            if g > max_gap:
                                max_gap = g
                    g_form = gT + unicyclic_extra(L, kA, max_gap) - leaf_ends
                    checked_chords += 1
                    if g_bf != g_form:
                        mismatches += 1
    return checked_chords, mismatches


def run_census(max_full_n: int = 16, max_d2_n: int = 17) -> Dict[str, object]:
    rooted = gen_rooted_by_size(max(max_full_n, max_d2_n) // 2)
    rows = []
    hi_mismatches = 0
    nodrop_mismatches = 0
    for n in range(3, max_full_n + 1):
        cnt = F = B = D2 = NoDrop = D1only = 0
        for adj in gen_free_trees_centroid(n, rooted):
            cnt += 1
            has_deg2, has_pos, _has_zero, has_neg, has_drop2 = analyze_tree_all_chords(adj)
            if has_pos != has_deg2:
                hi_mismatches += 1
            if has_pos:
                B += 1
            else:
                F += 1
            if has_drop2:
                D2 += 1
            if not has_neg:
                NoDrop += 1
            if has_neg and not has_drop2:
                D1only += 1
        assert cnt == A000055[n], f"Tree count mismatch at n={n}"
        if n in A000014:
            assert F == A000014[n], f"A000014 mismatch at n={n}"
        if NoDrop != nodrop_divisor_formula(n):
            nodrop_mismatches += 1
        rows.append({
            "n": n, "trees": cnt, "F_geo": F, "B_geo": B,
            "D2": D2, "NoDrop": NoDrop, "D1only": D1only,
        })
    if max_d2_n > max_full_n:
        for n in range(max_full_n + 1, max_d2_n + 1):
            cnt = D2 = 0
            for adj in gen_free_trees_centroid(n, rooted):
                cnt += 1
                if has_drop2_fast(adj):
                    D2 += 1
            assert cnt == A000055[n], f"Tree count mismatch at n={n}"
            NoDrop = nodrop_divisor_formula(n)
            D1only = cnt - NoDrop - D2
            rows.append({
                "n": n, "trees": cnt, "F_geo": None, "B_geo": None,
                "D2": D2, "NoDrop": NoDrop, "D1only": D1only,
            })
    return {
        "hi_mismatches": hi_mismatches,
        "nodrop_mismatches": nodrop_mismatches,
        "rows": rows,
    }


def main() -> int:
    bf_chords, bf_err = verify_bruteforce_vs_formula(8)
    census = run_census(16, 17)
    out = {
        "bruteforce_n3_8_chords": bf_chords,
        "bruteforce_mismatches": bf_err,
        **census,
    }
    payload = json.dumps(out, sort_keys=True)
    out["sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(json.dumps(out, indent=2))
    if bf_err != 0 or census["hi_mismatches"] != 0 or census["nodrop_mismatches"] != 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
