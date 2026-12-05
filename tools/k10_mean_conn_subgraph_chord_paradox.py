"""Exact integer census of the Mean Connected Induced Subgraph Order
Single-Chord Paradox on unlabeled trees (n = 3..15).

100% Pure Python standard library (zero external dependencies, zero floats).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: SAAT-hortazork-202612051105 (KONU-10-DISIPLINLERARASI-BILIM)

Interdisciplinary Motivation:
- Biochemical Systems / Rule-Based Molecular Complexes (Lemons, Hu & Hlavacek, BMC Bioinformatics 2011)
- Extremal Graph Theory (Jamison 1983; Kroeker-Mol-Oellermann 2018; Vince 2021; Chen & Ma 2026, arXiv:2610.27553)
- Network / Corridor Cluster Dilution Paradox: adding a single shortcut edge e to a tree T
  can strictly DECREASE the mean order A(G) = sum_{U in C(G)} |U| / |C(G)| of connected induced subgraphs.
"""

from __future__ import annotations

import json
import time
from collections import deque


def classify_chord_mean_cluster_shift(n_orig: int, s_orig: int, delta_n: int, delta_s: int) -> int:
    """Pure-AST zero-global operator (__code__.co_names == ()).

    Returns:
      -1 if adding a chord with (delta_n, delta_s) strictly DECREASES A(G) (Paradox / Dilution)
       0 if adding the chord preserves A(G) exactly (Neutral chord)
      +1 if adding the chord strictly INCREASES A(G) (Monotone)
    """
    lhs = delta_s * n_orig
    rhs = s_orig * delta_n
    if lhs < rhs:
        return -1
    if lhs > rhs:
        return 1
    return 0


# ---------------------------------------------------------------------------
# Pure-Python exact unlabeled free-tree generator (Jordan centroid decomposition)
# ---------------------------------------------------------------------------

_ROOTED_CACHE: dict[int, list[tuple]] = {1: [()]}


def rooted_trees_of_size(n: int) -> list[tuple]:
    """Return all unlabeled rooted trees of size n as canonical sorted nested tuples."""
    if n in _ROOTED_CACHE:
        return _ROOTED_CACHE[n]
    for k in range(1, n):
        if k not in _ROOTED_CACHE:
            rooted_trees_of_size(k)
    res: list[tuple] = []

    def gen(rem: int, max_size: int, max_idx: int, acc: list[tuple]) -> None:
        if rem == 0:
            res.append(tuple(acc))
            return
        s_hi = min(rem, max_size)
        for s in range(s_hi, 0, -1):
            pool = _ROOTED_CACHE[s]
            hi = max_idx if s == max_size else len(pool) - 1
            for idx in range(hi, -1, -1):
                acc.append(pool[idx])
                gen(rem - s, s, idx, acc)
                acc.pop()

    gen(n - 1, n - 1, len(_ROOTED_CACHE[n - 1]) - 1, [])
    _ROOTED_CACHE[n] = res
    return res


def _rooted_tuple_to_adj(rt: tuple, offset: int = 0) -> tuple[list[tuple[int, int]], int]:
    edges: list[tuple[int, int]] = []
    root = offset
    nxt = offset + 1
    for child in rt:
        edges.append((root, nxt))
        ce, nxt = _rooted_tuple_to_adj(child, nxt)
        edges.extend(ce)
    return edges, nxt


def unlabeled_free_trees(n: int) -> list[list[list[int]]]:
    """Generate all unlabeled free trees on n vertices (OEIS A000055) as adjacency lists."""
    if n == 1:
        return [[[]]]
    if n == 2:
        return [[[1], [0]]]
    half = (n - 1) // 2
    for k in range(1, n // 2 + 1):
        rooted_trees_of_size(k)
    trees: list[list[list[int]]] = []

    # 1. Unicentroidal trees: root has all child subtrees of size <= (n-1)//2
    def gen_uni(rem: int, max_size: int, max_idx: int, acc: list[tuple]) -> None:
        if rem == 0:
            edges, total = _rooted_tuple_to_adj(tuple(acc), 0)
            assert total == n
            adj: list[list[int]] = [[] for _ in range(n)]
            for u, v in edges:
                adj[u].append(v)
                adj[v].append(u)
            trees.append(adj)
            return
        s_hi = min(rem, max_size)
        for s in range(s_hi, 0, -1):
            pool = _ROOTED_CACHE[s]
            hi = max_idx if s == max_size else len(pool) - 1
            for idx in range(hi, -1, -1):
                acc.append(pool[idx])
                gen_uni(rem - s, s, idx, acc)
                acc.pop()

    gen_uni(n - 1, half, len(_ROOTED_CACHE[half]) - 1, [])

    # 2. Bicentroidal trees (only when n is even): join two rooted trees of size n//2
    if n % 2 == 0:
        m = n // 2
        pool = _ROOTED_CACHE[m]
        k = len(pool)
        for i in range(k):
            e1, nxt1 = _rooted_tuple_to_adj(pool[i], 0)
            for j in range(i, k):
                e2, nxt2 = _rooted_tuple_to_adj(pool[j], nxt1)
                assert nxt2 == n
                adj = [[] for _ in range(n)]
                for u, v in e1:
                    adj[u].append(v)
                    adj[v].append(u)
                for u, v in e2:
                    adj[u].append(v)
                    adj[v].append(u)
                adj[0].append(nxt1)
                adj[nxt1].append(0)
                trees.append(adj)
    return trees


# ---------------------------------------------------------------------------
# Exact connected induced subgraph enumeration (Methods A, B, C)
# ---------------------------------------------------------------------------

def _is_induced_connected(adj: list[list[int]], mask: int) -> bool:
    lsb = mask & -mask
    start = lsb.bit_length() - 1
    visited = lsb
    q = [start]
    while q:
        u = q.pop()
        for v in adj[u]:
            bit = 1 << v
            if (mask & bit) and not (visited & bit):
                visited |= bit
                q.append(v)
    return visited == mask


def conn_subgraphs_bruteforce(adj: list[list[int]]) -> tuple[int, int]:
    """Method A: Exact 2^n brute-force subset enumeration (ground truth for small n)."""
    n = len(adj)
    cnt = 0
    tot = 0
    for mask in range(1, 1 << n):
        if _is_induced_connected(adj, mask):
            cnt += 1
            tot += mask.bit_count()
    return cnt, tot


def conn_subgraphs_tree_dp(adj: list[list[int]]) -> tuple[int, int]:
    """Exact O(n) bottom-up tree DP for (|C(T)|, sum |U|)."""
    n = len(adj)
    parent = [-1] * n
    order = [0]
    parent[0] = -2
    for u in order:
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                order.append(v)
    dp_c = [1] * n
    dp_s = [1] * n
    for u in reversed(order):
        p = parent[u]
        if p >= 0:
            cu = dp_c[u]
            su = dp_s[u]
            dp_s[p] = dp_s[p] * (1 + cu) + dp_c[p] * su
            dp_c[p] = dp_c[p] * (1 + cu)
    return sum(dp_c), sum(dp_s)


def _tree_path(adj: list[list[int]], u0: int, v0: int) -> list[int]:
    n = len(adj)
    prev = [-1] * n
    prev[u0] = -2
    q = deque([u0])
    while q:
        u = q.popleft()
        if u == v0:
            break
        for v in adj[u]:
            if prev[v] == -1:
                prev[v] = u
                q.append(v)
    path = []
    curr = v0
    while curr != -2:
        path.append(curr)
        curr = prev[curr]
    path.reverse()
    return path


def conn_subgraphs_unicyclic_full(adj: list[list[int]], u0: int, v0: int) -> tuple[int, int]:
    """Method B: Exact O(L^2 + n) unicyclic DP for T + (u0, v0)."""
    path = _tree_path(adj, u0, v0)
    L = len(path)
    cycle_set = set(path)
    out_cnt = 0
    out_sum = 0
    A = [0] * L
    B = [0] * L
    for idx, c in enumerate(path):
        parent = {c: -1}
        order = [c]
        for u in order:
            for v in adj[u]:
                if v not in parent and v not in cycle_set:
                    parent[v] = u
                    order.append(v)
        dp_c: dict[int, int] = {}
        dp_s: dict[int, int] = {}
        for u in reversed(order):
            cnt = 1
            tot = 1
            for v in adj[u]:
                if parent.get(v) == u:
                    cv = dp_c[v]
                    sv = dp_s[v]
                    tot = tot * (1 + cv) + cnt * sv
                    cnt = cnt * (1 + cv)
            dp_c[u] = cnt
            dp_s[u] = tot
            if u != c:
                out_cnt += cnt
                out_sum += tot
        A[idx] = dp_c[c]
        B[idx] = dp_s[c]
    total_cnt = out_cnt
    total_sum = out_sum
    fc_cnt = 1
    fc_sum = 0
    for i in range(L):
        fc_sum = fc_sum * A[i] + fc_cnt * B[i]
        fc_cnt = fc_cnt * A[i]
    total_cnt += fc_cnt
    total_sum += fc_sum
    for i in range(L):
        arc_cnt = 1
        arc_sum = 0
        for step in range(L - 1):
            j = (i + step) % L
            arc_sum = arc_sum * A[j] + arc_cnt * B[j]
            arc_cnt = arc_cnt * A[j]
            total_cnt += arc_cnt
            total_sum += arc_sum
    return total_cnt, total_sum


def analyze_tree_chords_fast(adj: list[list[int]]) -> tuple[int, int, int, int, int]:
    """Method C: Exact O(n) rerooting + O(L) per-chord Delta_N/Delta_S arc convolution.

    Returns (c0, s0, dec_chords, inc_chords, eq_chords).
    """
    n = len(adj)
    parent = [-1] * n
    depth = [0] * n
    order = [0]
    parent[0] = -2
    for u in order:
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    down_c = [1] * n
    down_s = [1] * n
    for u in reversed(order):
        p = parent[u]
        if p >= 0:
            cu = down_c[u]
            su = down_s[u]
            down_s[p] = down_s[p] * (1 + cu) + down_c[p] * su
            down_c[p] = down_c[p] * (1 + cu)
    c0 = sum(down_c)
    s0 = sum(down_s)
    up_c = [0] * n
    up_s = [0] * n
    for u in order:
        children = [v for v in adj[u] if parent[v] == u]
        k = len(children)
        if k == 0:
            continue
        pref_c = [1] * (k + 1)
        pref_s = [0] * (k + 1)
        for i, v in enumerate(children):
            cv, sv = down_c[v], down_s[v]
            pref_s[i + 1] = pref_s[i] * (1 + cv) + pref_c[i] * sv
            pref_c[i + 1] = pref_c[i] * (1 + cv)
        suff_c = [1] * (k + 1)
        suff_s = [0] * (k + 1)
        for i in range(k - 1, -1, -1):
            v = children[i]
            cv, sv = down_c[v], down_s[v]
            suff_s[i] = suff_s[i + 1] * (1 + cv) + suff_c[i + 1] * sv
            suff_c[i] = suff_c[i + 1] * (1 + cv)
        base_c = 1
        base_s = 1
        if parent[u] >= 0:
            uc, us = up_c[u], up_s[u]
            base_s = base_s * (1 + uc) + base_c * us
            base_c = base_c * (1 + uc)
        for i, v in enumerate(children):
            c1 = base_c * pref_c[i]
            s1 = base_s * pref_c[i] + base_c * pref_s[i]
            up_c[v] = c1 * suff_c[i + 1]
            up_s[v] = s1 * suff_c[i + 1] + c1 * suff_s[i + 1]
    side_c = [{} for _ in range(n)]
    side_s = [{} for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            if parent[v] == u:
                side_c[u][v] = down_c[v]
                side_s[u][v] = down_s[v]
            else:
                side_c[u][v] = up_c[u]
                side_s[u][v] = up_s[u]
    dec_chords = 0
    inc_chords = 0
    eq_chords = 0
    adj_set = [set(adj[i]) for i in range(n)]
    for u0 in range(n):
        for v0 in range(u0 + 1, n):
            if v0 in adj_set[u0]:
                continue
            a, b = u0, v0
            pa = [a]
            pb = [b]
            while a != b:
                if depth[a] > depth[b]:
                    a = parent[a]
                    pa.append(a)
                elif depth[b] > depth[a]:
                    b = parent[b]
                    pb.append(b)
                else:
                    a = parent[a]
                    b = parent[b]
                    pa.append(a)
                    pb.append(b)
            path = pa + pb[-2::-1]
            L = len(path)
            A = [0] * L
            B = [0] * L
            for i in range(L):
                c = path[i]
                nb1 = path[i - 1] if i > 0 else -1
                nb2 = path[i + 1] if i + 1 < L else -1
                ac = 1
                bs = 1
                sc = side_c[c]
                ss = side_s[c]
                for nb in adj[c]:
                    if nb != nb1 and nb != nb2:
                        cv = sc[nb]
                        sv = ss[nb]
                        bs = bs * (1 + cv) + ac * sv
                        ac = ac * (1 + cv)
                A[i] = ac
                B[i] = bs
            m = L - 2
            pc = [0] * m
            ps = [0] * m
            cc, cs = 1, 0
            for r in range(m):
                cs = cs * A[r] + cc * B[r]
                cc = cc * A[r]
                pc[r] = cc
                ps[r] = cs
            qc = [0] * m
            qs = [0] * m
            cc, cs = 1, 0
            for s in range(m):
                idx = L - 1 - s
                cs = cs * A[idx] + cc * B[idx]
                cc = cc * A[idx]
                qc[s] = cc
                qs[s] = cs
            qpc = [0] * m
            qps = [0] * m
            qpc[0] = qc[0]
            qps[0] = qs[0]
            for s in range(1, m):
                qpc[s] = qpc[s - 1] + qc[s]
                qps[s] = qps[s - 1] + qs[s]
            dn = 0
            ds = 0
            for r in range(m):
                lim = m - 1 - r
                dn += pc[r] * qpc[lim]
                ds += ps[r] * qpc[lim] + pc[r] * qps[lim]
            cls = classify_chord_mean_cluster_shift(c0, s0, dn, ds)
            if cls < 0:
                dec_chords += 1
            elif cls > 0:
                inc_chords += 1
            else:
                eq_chords += 1
    return c0, s0, dec_chords, inc_chords, eq_chords


def run_census(n_min: int = 3, n_max: int = 15) -> dict:
    t0 = time.time()
    rows = []
    for n in range(n_min, n_max + 1):
        tn = time.time()
        trees = unlabeled_free_trees(n)
        total_trees = len(trees)
        monotone_trees = 0
        strictly_anti_monotone = 0
        has_paradox_trees = 0
        has_neutral_trees = 0
        total_dec_chords = 0
        total_inc_chords = 0
        total_eq_chords = 0
        for adj in trees:
            _, _, dc, ic, ec = analyze_tree_chords_fast(adj)
            total_dec_chords += dc
            total_inc_chords += ic
            total_eq_chords += ec
            if dc == 0:
                monotone_trees += 1
            else:
                has_paradox_trees += 1
            if ic == 0 and ec == 0 and dc > 0:
                strictly_anti_monotone += 1
            if ec > 0:
                has_neutral_trees += 1
        rows.append({
            "n": n,
            "trees": total_trees,
            "monotone_trees": monotone_trees,
            "has_paradox_trees": has_paradox_trees,
            "strictly_anti_monotone": strictly_anti_monotone,
            "has_neutral_trees": has_neutral_trees,
            "total_dec_chords": total_dec_chords,
            "total_inc_chords": total_inc_chords,
            "total_eq_chords": total_eq_chords,
            "elapsed_s": round(time.time() - tn, 3),
        })
    return {
        "n_range": [n_min, n_max],
        "total_trees": sum(r["trees"] for r in rows),
        "total_chords": sum(r["total_dec_chords"] + r["total_inc_chords"] + r["total_eq_chords"] for r in rows),
        "strictly_anti_monotone_seq": [r["strictly_anti_monotone"] for r in rows],
        "monotone_seq": [r["monotone_trees"] for r in rows],
        "has_neutral_seq": [r["has_neutral_trees"] for r in rows],
        "total_dec_chords_seq": [r["total_dec_chords"] for r in rows],
        "elapsed_total_s": round(time.time() - t0, 3),
        "rows": rows,
    }


if __name__ == "__main__":
    res = run_census(3, 15)
    print(json.dumps(res, indent=2))
