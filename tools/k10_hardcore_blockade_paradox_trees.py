"""Exact integer census and algebraic verification of the Hard-Core Blockade Density Paradox on unlabeled trees.

For a finite graph G, the hard-core lattice-gas partition function at fugacity lambda = 1 is
the Merrifield-Simmons index Z(G) = I(G, 1), and the mean independent-set size (equilibrium
particle count) is avi(G) = Z'(G) / Z(G), where Z'(G) = sum_{I in I(G)} |I|.

Adding a repulsive blockade chord e = {u, v} (not in E(T)) forbids u and v from being
simultaneously occupied. A Hard-Core Blockade Density Paradox occurs iff
    avi(T + e) > avi(T)   <=>   Z'_{uv} * Z(T) < Z'(T) * Z_{uv}
where Z_{uv} and Z'_{uv} count independent sets of T containing both u and v.
"""
from __future__ import annotations

import json
import time
from typing import Dict, List, Sequence, Tuple

A000055: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47,
    10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
}


def gen_rooted(n_max: int) -> Dict[int, List[tuple]]:
    rooted: Dict[int, List[tuple]] = {1: [()]}
    for n in range(2, n_max + 1):
        res: List[tuple] = []

        def build(rem: int, max_sz: int, idx_limit: int, cur: List[tuple]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for sz in range(min(rem, max_sz), 0, -1):
                trees_sz = rooted[sz]
                start = idx_limit if sz == max_sz else len(trees_sz) - 1
                for i in range(start, -1, -1):
                    cur.append(trees_sz[i])
                    build(rem - sz, sz, i, cur)
                    cur.pop()

        build(n - 1, n - 1, len(rooted[n - 1]) - 1, [])
        rooted[n] = res
    return rooted


def rooted_to_adj(t: tuple) -> List[List[int]]:
    adj: List[List[int]] = []

    def dfs(node: tuple) -> int:
        u = len(adj)
        adj.append([])
        for ch in node:
            v = dfs(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u

    dfs(t)
    return adj


def canon_unrooted(adj: Sequence[Sequence[int]]) -> tuple:
    n = len(adj)
    if n == 1:
        return ()
    deg = [len(adj[i]) for i in range(n)]
    q = [i for i in range(n) if deg[i] <= 1]
    rem = n
    removed = [False] * n
    while rem > 2:
        rem -= len(q)
        nq: List[int] = []
        for u in q:
            removed[u] = True
            for v in adj[u]:
                if not removed[v]:
                    deg[v] -= 1
                    if deg[v] == 1:
                        nq.append(v)
        q = nq
    centers = q

    def enc(u: int, p: int) -> tuple:
        return tuple(sorted(enc(v, u) for v in adj[u] if v != p))

    if len(centers) == 1:
        return (0, enc(centers[0], -1))
    a, b = centers[0], centers[1]
    return (1, tuple(sorted((enc(a, b), enc(b, a)))))


def gen_unlabeled_trees(n_max: int) -> Dict[int, List[List[List[int]]]]:
    rooted = gen_rooted(n_max)
    unlabeled: Dict[int, List[List[List[int]]]] = {}
    for n in range(1, n_max + 1):
        seen = set()
        out: List[List[List[int]]] = []
        for rt in rooted[n]:
            adj = rooted_to_adj(rt)
            c = canon_unrooted(adj)
            if c not in seen:
                seen.add(c)
                out.append(adj)
        unlabeled[n] = out
    return unlabeled


def precompute_bfs(adj: Sequence[Sequence[int]]) -> Tuple[List[int], List[int]]:
    n = len(adj)
    parent = [-1] * n
    order = [0]
    parent[0] = -2
    for u in order:
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                order.append(v)
    return parent, list(reversed(order))


def tree_indep_dp_fast(
    n: int,
    parent: Sequence[int],
    rev_order: Sequence[int],
    forced_u: int = -1,
    forced_v: int = -1,
) -> Tuple[int, int]:
    c0 = [1] * n
    s0 = [0] * n
    c1 = [1] * n
    s1 = [1] * n
    if forced_u >= 0:
        c0[forced_u] = 0
        s0[forced_u] = 0
    if forced_v >= 0:
        c0[forced_v] = 0
        s0[forced_v] = 0
    for u in rev_order:
        p = parent[u]
        if p >= 0:
            tc = c0[u] + c1[u]
            ts = s0[u] + s1[u]
            cp0 = c0[p]
            s0[p] = s0[p] * tc + cp0 * ts
            c0[p] = cp0 * tc
            cp1 = c1[p]
            cu0 = c0[u]
            s1[p] = s1[p] * cu0 + cp1 * s0[u]
            c1[p] = cp1 * cu0
    return c0[0] + c1[0], s0[0] + s1[0]


def brute_indep(adj: Sequence[Sequence[int]], forbid_pair: Tuple[int, int] | None = None) -> Tuple[int, int]:
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    if forbid_pair is not None:
        edges.append(forbid_pair)
    Z = 0
    Zp = 0
    for mask in range(1 << n):
        ok = True
        for u, v in edges:
            if ((mask >> u) & 1) and ((mask >> v) & 1):
                ok = False
                break
        if ok:
            Z += 1
            Zp += mask.bit_count()
    return Z, Zp


def broom_graph(k: int) -> List[List[int]]:
    """Subdivided-arm star B_k on n = k + 2 vertices: hub 0, k-1 leaves 1..k-1, mid k, far leaf k+1."""
    n = k + 2
    adj: List[List[int]] = [[] for _ in range(n)]
    for leaf in range(1, k):
        adj[0].append(leaf)
        adj[leaf].append(0)
    adj[0].append(k)
    adj[k].append(0)
    adj[k].append(k + 1)
    adj[k + 1].append(k)
    return adj


def star_graph(m: int) -> List[List[int]]:
    """Star K_{1,m} on n = m + 1 vertices: center 0, leaves 1..m."""
    n = m + 1
    adj: List[List[int]] = [[] for _ in range(n)]
    for leaf in range(1, m + 1):
        adj[0].append(leaf)
        adj[leaf].append(0)
    return adj


def run_census(n_max: int = 15) -> dict:
    t0 = time.time()
    trees = gen_unlabeled_trees(n_max)
    for n in range(3, n_max + 1):
        if len(trees[n]) != A000055[n]:
            raise AssertionError(f"A000055 mismatch at n={n}: {len(trees[n])} != {A000055[n]}")

    brute_checks = 0
    for n in range(3, min(8, n_max) + 1):
        for adj in trees[n]:
            parent, rev_order = precompute_bfs(adj)
            Z, Zp = tree_indep_dp_fast(n, parent, rev_order)
            assert (Z, Zp) == brute_indep(adj)
            adj_sets = [set(adj[i]) for i in range(n)]
            for u in range(n):
                for v in range(u + 1, n):
                    if v in adj_sets[u]:
                        continue
                    Zuv, Zpuv = tree_indep_dp_fast(n, parent, rev_order, u, v)
                    assert (Z - Zuv, Zp - Zpuv) == brute_indep(adj, (u, v))
                    brute_checks += 1

    hcb_trees: List[int] = []
    hcb_free: List[int] = []
    hcb_chords: List[int] = []
    hcb_ties: List[int] = []
    for n in range(3, n_max + 1):
        pt = 0
        pc = 0
        tc = 0
        for adj in trees[n]:
            parent, rev_order = precompute_bfs(adj)
            Z, Zp = tree_indep_dp_fast(n, parent, rev_order)
            adj_sets = [set(adj[i]) for i in range(n)]
            has_p = False
            for u in range(n):
                au = adj_sets[u]
                for v in range(u + 1, n):
                    if v in au:
                        continue
                    Zuv, Zpuv = tree_indep_dp_fast(n, parent, rev_order, u, v)
                    lhs = Zpuv * Z
                    rhs = Zp * Zuv
                    if lhs < rhs:
                        pc += 1
                        has_p = True
                    elif lhs == rhs:
                        tc += 1
            if has_p:
                pt += 1
        hcb_trees.append(pt)
        hcb_free.append(len(trees[n]) - pt)
        hcb_chords.append(pc)
        hcb_ties.append(tc)

    return {
        "n_range": [3, n_max],
        "total_trees_a000055": [A000055[n] for n in range(3, n_max + 1)],
        "hcb_paradox_trees": hcb_trees,
        "hcb_paradox_free_trees": hcb_free,
        "hcb_paradox_chords": hcb_chords,
        "hcb_neutral_chords": hcb_ties,
        "brute_force_chord_checks_n3_8": brute_checks,
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    res = run_census(15)
    print(json.dumps(res, indent=2))
