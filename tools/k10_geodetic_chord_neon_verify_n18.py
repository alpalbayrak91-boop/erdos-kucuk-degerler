#!/usr/bin/env python3
"""
COI=0 Independent Neon Verifier for Single-Chord Geodetic Perturbation on Trees.

Independently verifies OEIS-42856-D4E447-1 (D_2) and OEIS-42856-D4E447-2 (D_1_only)
for n = 3..17 (originally from feat/SAAT-hortazork-202612051405 @ ade08fb4dc9b)
and extends exhaustively to n = 18 (123,867 unlabeled trees).

Independent algorithm:
- Rooted trees generated via Beyer-Hedetniemi (1980) canonical level sequences.
- Free unlabeled trees assembled via centroid / bicentroid level-sequence pairing.
- First-principles BFS all-pairs shortest-path-interval geodetic number g(T+e)
  cross-checked on n = 3..8 (733 chords, 0 mismatches).
- Direct chord evaluation for D_2, D_1_only, NoDrop, and F_geo on n = 3..18.

SPDX-License-Identifier: MIT
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye; ORCID 0009-0008-9737-4477)
Package: FLEX-202612051428-8F0A7A (gugilokan7@gmail.com, Neon COI=0 referee)
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
from collections import deque
from itertools import combinations
from typing import Dict, Iterator, List, Tuple

A000055: Dict[int, int] = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320,
    17: 48629, 18: 123867,
}

A000081: Dict[int, int] = {
    1: 1, 2: 1, 3: 2, 4: 4, 5: 9, 6: 20, 7: 48, 8: 115, 9: 286,
}

A000014: Dict[int, int] = {
    3: 0, 4: 1, 5: 1, 6: 2, 7: 2, 8: 4, 9: 5, 10: 10,
    11: 14, 12: 26, 13: 42, 14: 78, 15: 132, 16: 249, 17: 445, 18: 842,
}


def beyer_hedetniemi_rooted(m: int) -> List[Tuple[int, ...]]:
    """Generate all canonical level sequences of rooted unlabeled trees on m vertices."""
    if m == 1:
        return [(0,)]
    L = list(range(m))
    out: List[Tuple[int, ...]] = []
    while True:
        out.append(tuple(L))
        p = m - 1
        while p > 0 and L[p] <= 1:
            p -= 1
        if p == 0:
            break
        target = L[p] - 1
        q = p - 1
        while L[q] != target:
            q -= 1
        diff = p - q
        for i in range(p, m):
            L[i] = L[i - diff]
    return out


def level_seq_to_adj(L: Tuple[int, ...], offset: int, adj: List[List[int]]) -> int:
    """Append rooted tree encoded by level sequence L into adjacency list adj."""
    stack: List[int] = []
    root = offset
    for idx, lv in enumerate(L):
        u = offset + idx
        adj.append([])
        if lv > 0:
            p = stack[lv - 1]
            adj[p].append(u)
            adj[u].append(p)
        if lv < len(stack):
            stack[lv] = u
        else:
            stack.append(u)
    return root


def gen_free_trees_bh(
    n: int, rooted_levels: Dict[int, List[Tuple[int, ...]]]
) -> Iterator[List[List[int]]]:
    """Generate all unlabeled free trees on n vertices via Beyer-Hedetniemi level sequences."""
    max_branch = (n - 1) // 2

    def rec(
        rem: int, max_sz: int, min_idx: int, chosen: List[Tuple[int, int]]
    ) -> Iterator[List[List[int]]]:
        if rem == 0:
            adj: List[List[int]] = [[]]
            for sz, idx in chosen:
                r = level_seq_to_adj(rooted_levels[sz][idx], len(adj), adj)
                adj[0].append(r)
                adj[r].append(0)
            yield adj
            return
        hi = rem if rem < max_sz else max_sz
        for sz in range(hi, 0, -1):
            lst = rooted_levels[sz]
            st = min_idx if sz == max_sz else 0
            for idx in range(st, len(lst)):
                chosen.append((sz, idx))
                yield from rec(rem - sz, sz, idx, chosen)
                chosen.pop()

    yield from rec(n - 1, max_branch, 0, [])

    if n % 2 == 0:
        half = n // 2
        lst = rooted_levels[half]
        k = len(lst)
        for i in range(k):
            for j in range(i, k):
                adj = []
                r1 = level_seq_to_adj(lst[i], 0, adj)
                r2 = level_seq_to_adj(lst[j], half, adj)
                adj[r1].append(r2)
                adj[r2].append(r1)
                yield adj


def geodetic_number_bruteforce(adj: List[List[int]]) -> int:
    """First-principles geodetic number g(G) via BFS all-pairs shortest-path intervals."""
    n = len(adj)
    dist: List[List[int]] = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = du
                    q.append(w)
        dist.append(d)
    I = [[0] * n for _ in range(n)]
    for u in range(n):
        du = dist[u]
        for v in range(u, n):
            dv = dist[v]
            duv = du[v]
            mask = 0
            for x in range(n):
                if du[x] + dv[x] == duv:
                    mask |= 1 << x
            I[u][v] = I[v][u] = mask
    full = (1 << n) - 1
    forced = [v for v in range(n) if len(adj[v]) == 1]
    free = [v for v in range(n) if len(adj[v]) > 1]
    base = 0
    for i, a in enumerate(forced):
        base |= 1 << a
        for b in forced[i + 1 :]:
            base |= I[a][b]
    if forced and base == full:
        return len(forced)
    for k in range(1, len(free) + 1):
        for comb in combinations(free, k):
            m = base
            S = forced + list(comb)
            for a in comb:
                m |= 1 << a
                for b in S:
                    m |= I[a][b]
            if m == full:
                return len(S)
    return n


def delta_g_formula(L: int, kA: int, max_gap: int, leaf_ends: int) -> int:
    if kA == 0:
        extra = 2 if (L % 2 == 0) else 3
    elif kA == 1:
        extra = 1 if (L % 2 == 0) else 2
    else:
        extra = 1 if max_gap > (L // 2) else 0
    return extra - leaf_ends


def tree_chord_stats(adj: List[List[int]], need_braess: bool = True) -> Tuple[bool, bool, bool]:
    """Return (has_drop2, has_neg, has_pos) directly over chords of tree T."""
    n = len(adj)
    deg = [len(a) for a in adj]
    parent = [-1] * n
    depth = [0] * n
    order = [0]
    parent[0] = 0
    for u in order:
        du = depth[u] + 1
        for w in adj[u]:
            if parent[w] == -1:
                parent[w] = u
                depth[w] = du
                order.append(w)

    def path_cycle(u: int, v: int) -> List[int]:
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
        pa.extend(pb)
        return pa

    leaves = [i for i in range(n) if deg[i] == 1]
    has_drop2 = False
    has_neg = False
    has_pos = False

    nl = len(leaves)
    for i in range(nl):
        u = leaves[i]
        for j in range(i + 1, nl):
            v = leaves[j]
            cyc = path_cycle(u, v)
            L = len(cyc)
            kA = 0
            first_a = -1
            prev_a = -1
            max_gap = 0
            for idx in range(1, L - 1):
                if deg[cyc[idx]] >= 3:
                    if kA == 0:
                        first_a = idx
                    else:
                        g = idx - prev_a
                        if g > max_gap:
                            max_gap = g
                    prev_a = idx
                    kA += 1
            if kA >= 2:
                g = L - prev_a + first_a
                if g > max_gap:
                    max_gap = g
            dg = delta_g_formula(L, kA, max_gap, 2)
            if dg == -2:
                has_drop2 = True
                has_neg = True
            elif dg == -1:
                has_neg = True
            elif dg == 1:
                has_pos = True
            if has_drop2 and (not need_braess or has_pos):
                return has_drop2, has_neg, has_pos

    if (not has_neg) or (need_braess and not has_pos):
        for u in range(n):
            au = adj[u]
            du1 = 1 if deg[u] == 1 else 0
            for v in range(u + 1, n):
                if v in au:
                    continue
                dv1 = 1 if deg[v] == 1 else 0
                if du1 and dv1:
                    continue
                cyc = path_cycle(u, v)
                L = len(cyc)
                leaf_ends = du1 + dv1
                kA = 0
                first_a = -1
                prev_a = -1
                max_gap = 0
                for idx, node in enumerate(cyc):
                    d_u = deg[node] + (1 if (node == u or node == v) else 0)
                    if d_u >= 3:
                        if kA == 0:
                            first_a = idx
                        else:
                            g = idx - prev_a
                            if g > max_gap:
                                max_gap = g
                        prev_a = idx
                        kA += 1
                if kA >= 2:
                    g = L - prev_a + first_a
                    if g > max_gap:
                        max_gap = g
                dg = delta_g_formula(L, kA, max_gap, leaf_ends)
                if dg == -2:
                    has_drop2 = True
                    has_neg = True
                elif dg == -1:
                    has_neg = True
                elif dg == 1:
                    has_pos = True
                if has_neg and (not need_braess or has_pos):
                    return has_drop2, has_neg, has_pos

    return has_drop2, has_neg, has_pos


def verify_bruteforce(max_n: int = 8) -> Tuple[int, int]:
    rooted = {m: beyer_hedetniemi_rooted(m) for m in range(1, max_n // 2 + 1)}
    bf_chords = 0
    bf_mismatches = 0
    for n in range(3, max_n + 1):
        for adj in gen_free_trees_bh(n, rooted):
            deg = [len(a) for a in adj]
            gT = sum(1 for d in deg if d == 1)
            for u in range(n):
                for v in range(u + 1, n):
                    if v in adj[u]:
                        continue
                    adjU = [a[:] for a in adj]
                    adjU[u].append(v)
                    adjU[v].append(u)
                    g_bf = geodetic_number_bruteforce(adjU)
                    par = [-1] * n
                    par[u] = u
                    q = deque([u])
                    while q:
                        c = q.popleft()
                        if c == v:
                            break
                        for w in adj[c]:
                            if par[w] == -1:
                                par[w] = c
                                q.append(w)
                    cyc = []
                    c = v
                    while c != u:
                        cyc.append(c)
                        c = par[c]
                    cyc.append(u)
                    L = len(cyc)
                    leaf_ends = (1 if deg[u] == 1 else 0) + (1 if deg[v] == 1 else 0)
                    anchors = [
                        idx for idx, x in enumerate(cyc)
                        if deg[x] + (1 if x in (u, v) else 0) >= 3
                    ]
                    kA = len(anchors)
                    max_gap = 0
                    if kA >= 2:
                        max_gap = L - anchors[-1] + anchors[0]
                        for i in range(kA - 1):
                            g = anchors[i + 1] - anchors[i]
                            if g > max_gap:
                                max_gap = g
                    g_form = gT + delta_g_formula(L, kA, max_gap, leaf_ends)
                    bf_chords += 1
                    if g_bf != g_form:
                        bf_mismatches += 1
    return bf_chords, bf_mismatches


def run_census(max_n: int = 18) -> Dict[str, object]:
    rooted = {m: beyer_hedetniemi_rooted(m) for m in range(1, max_n // 2 + 1)}
    for m, exp in A000081.items():
        if m in rooted:
            assert len(rooted[m]) == exp
    rows = []
    hi_mismatches = 0
    nodrop_mismatches = 0
    for n in range(3, max_n + 1):
        cnt = d2 = d1 = nodrop = f_geo = 0
        for adj in gen_free_trees_bh(n, rooted):
            cnt += 1
            has_deg2 = any(len(a) == 2 for a in adj)
            has_drop2, has_neg, has_pos = tree_chord_stats(adj, need_braess=True)
            if has_pos != has_deg2:
                hi_mismatches += 1
            if not has_pos:
                f_geo += 1
            if has_drop2:
                d2 += 1
            elif has_neg:
                d1 += 1
            else:
                nodrop += 1
        assert cnt == A000055[n]
        assert f_geo == A000014[n]
        exp_nodrop = 1 if n == 3 else 1 + sum(1 for d in range(3, n) if (n - 1) % d == 0)
        if nodrop != exp_nodrop:
            nodrop_mismatches += 1
        rows.append({
            "n": n, "trees": cnt, "F_geo": f_geo, "B_geo": cnt - f_geo,
            "D2": d2, "D1only": d1, "NoDrop": nodrop,
        })
    return {
        "hi_mismatches": hi_mismatches,
        "nodrop_mismatches": nodrop_mismatches,
        "rows": rows,
    }


def main() -> int:
    t0 = time.time()
    bf_chords, bf_mismatches = verify_bruteforce(8)
    census = run_census(18)
    out = {
        "bf_n3_8_chords": bf_chords,
        "bf_mismatches": bf_mismatches,
        **census,
        "elapsed_s": round(time.time() - t0, 3),
    }
    payload = json.dumps(out, sort_keys=True)
    out["sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(json.dumps(out, indent=2))
    if bf_mismatches != 0 or census["hi_mismatches"] != 0 or census["nodrop_mismatches"] != 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
