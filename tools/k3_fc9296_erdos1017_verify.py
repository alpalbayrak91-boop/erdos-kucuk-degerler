#!/usr/bin/env python3
"""
Exact computation and verification for Erdos Problem #1017:
Sharp estimate for clique partition numbers cp(G) of graphs on n vertices
with k > floor(n^2 / 4) edges (google-deepmind/formal-conjectures PR #9296 / Issue #9007).
Zero external dependencies.
"""

from itertools import permutations
import unittest
from typing import Dict, List, Optional, Tuple


def turan_threshold(n: int) -> int:
    return (n * n) // 4


def canonical_adj_mask(n: int, edges: List[Tuple[int, int]]) -> int:
    adj = [[0] * n for _ in range(n)]
    deg = [0] * n
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1
        deg[u] += 1
        deg[v] += 1
    by_deg: Dict[int, List[int]] = {}
    for v in range(n):
        by_deg.setdefault(deg[v], []).append(v)
    groups = [by_deg[d] for d in sorted(by_deg.keys())]

    def gen_perms(idx: int) -> List[Tuple[int, ...]]:
        if idx == len(groups):
            return [()]
        rest = gen_perms(idx + 1)
        out = []
        for p in permutations(groups[idx]):
            for r in rest:
                out.append(p + r)
        return out

    best = None
    for perm in gen_perms(0):
        mask = 0
        bit = 0
        for i in range(n):
            row = adj[perm[i]]
            for j in range(i + 1, n):
                if row[perm[j]]:
                    mask |= 1 << bit
                bit += 1
        if best is None or mask < best:
            best = mask
    return best if best is not None else 0


def generate_nonisomorphic_graphs(max_n: int) -> Dict[int, List[List[Tuple[int, int]]]]:
    graphs_by_n: Dict[int, List[List[Tuple[int, int]]]] = {1: [[]]}
    for n in range(2, max_n + 1):
        seen = set()
        nxt: List[List[Tuple[int, int]]] = []
        for prev_edges in graphs_by_n[n - 1]:
            for subset_mask in range(1 << (n - 1)):
                new_edges = list(prev_edges)
                for u in range(n - 1):
                    if (subset_mask >> u) & 1:
                        new_edges.append((u, n - 1))
                canon = canonical_adj_mask(n, new_edges)
                if canon not in seen:
                    seen.add(canon)
                    nxt.append(new_edges)
        graphs_by_n[n] = nxt
    return graphs_by_n


def all_cliques_as_edge_masks(
    n: int, edges: List[Tuple[int, int]], max_clique_size: Optional[int] = None
) -> List[Tuple[int, int]]:
    edge_idx = {}
    adj_mask = [0] * n
    for idx, (u, v) in enumerate(edges):
        a, b = (u, v) if u < v else (v, u)
        edge_idx[(a, b)] = idx
        adj_mask[a] |= 1 << b
        adj_mask[b] |= 1 << a
    cliques: List[Tuple[int, int]] = []
    limit = n if max_clique_size is None else min(n, max_clique_size)

    def backtrack(current: List[int], candidates_mask: int) -> None:
        size = len(current)
        if size >= 2:
            emask = 0
            ecnt = 0
            for i in range(size):
                for j in range(i + 1, size):
                    emask |= 1 << edge_idx[(current[i], current[j])]
                    ecnt += 1
            cliques.append((emask, ecnt))
        if size == limit:
            return
        m = candidates_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            next_cands = candidates_mask & adj_mask[v] & (~((1 << (v + 1)) - 1))
            current.append(v)
            backtrack(current, next_cands)
            current.pop()

    for v in range(n):
        cands = adj_mask[v] & (~((1 << (v + 1)) - 1))
        backtrack([v], cands)
    cliques.sort(key=lambda x: -x[1])
    return cliques


def exact_clique_partition_number(
    n: int, edges: List[Tuple[int, int]], max_clique_size: Optional[int] = None
) -> int:
    m = len(edges)
    if m == 0:
        return 0
    cliques = all_cliques_as_edge_masks(n, edges, max_clique_size=max_clique_size)
    cliques_by_edge: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
    for cmask, ecnt in cliques:
        tmp = cmask
        while tmp:
            lsb = tmp & -tmp
            e = lsb.bit_length() - 1
            cliques_by_edge[e].append((cmask, ecnt))
            tmp ^= lsb
    best = m

    def dfs(rem_mask: int, used: int) -> None:
        nonlocal best
        if rem_mask == 0:
            if used < best:
                best = used
            return
        if used + 1 >= best:
            return
        rem_edges = rem_mask.bit_count()
        chosen_options: List[Tuple[int, int]] = []
        min_deg = 10**9
        max_usable_ecnt = 1
        tmp = rem_mask
        while tmp:
            lsb = tmp & -tmp
            e = lsb.bit_length() - 1
            tmp ^= lsb
            opts = []
            for cmask, ecnt in cliques_by_edge[e]:
                if (cmask & rem_mask) == cmask:
                    opts.append((cmask, ecnt))
                    if ecnt > max_usable_ecnt:
                        max_usable_ecnt = ecnt
            if len(opts) < min_deg:
                min_deg = len(opts)
                chosen_options = opts
        lb = (rem_edges + max_usable_ecnt - 1) // max_usable_ecnt
        if used + lb >= best:
            return
        for cmask, _ in chosen_options:
            dfs(rem_mask ^ cmask, used + 1)

    dfs((1 << m) - 1, 0)
    return best


def count_triangles(n: int, edges: List[Tuple[int, int]]) -> int:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return sum((adj[u] & adj[v]).bit_count() for u, v in edges) // 3


def greedy_mantel_triangle_packing_lb(n: int, k: int) -> int:
    thresh = turan_threshold(n)
    if k <= thresh:
        return 0
    return (k - thresh + 2) // 3


def moon_moser_triangle_lb(n: int, k: int) -> int:
    num = k * (4 * k - n * n)
    if num <= 0:
        return 0
    return (num + 3 * n - 1) // (3 * n)


def analyze_range(max_n: int = 6):
    graphs_by_n = generate_nonisomorphic_graphs(max_n)
    results = {}
    for n in range(3, max_n + 1):
        max_edges = n * (n - 1) // 2
        by_k: Dict[int, List[List[Tuple[int, int]]]] = {k: [] for k in range(max_edges + 1)}
        for g in graphs_by_n[n]:
            by_k[len(g)].append(g)
        n_summary = {}
        for k in range(max_edges + 1):
            max_cp = -1
            max_cp_tri = -1
            min_nu3 = 10**9
            min_tri = 10**9
            for g in by_k[k]:
                cp = exact_clique_partition_number(n, g)
                cp_tri = exact_clique_partition_number(n, g, max_clique_size=3)
                nu3 = (k - cp_tri) // 2
                tri = count_triangles(n, g)
                max_cp = max(max_cp, cp)
                max_cp_tri = max(max_cp_tri, cp_tri)
                min_nu3 = min(min_nu3, nu3)
                min_tri = min(min_tri, tri)
            t_greedy = greedy_mantel_triangle_packing_lb(n, k)
            n_summary[k] = {
                "num_graphs": len(by_k[k]),
                "f_nk": max_cp,
                "f_tri_nk": max_cp_tri,
                "egp_bound": turan_threshold(n),
                "t_exact": min_nu3,
                "t_greedy": t_greedy,
                "greedy_bound": k - 2 * t_greedy,
                "min_triangles": min_tri,
                "moon_moser_lb": moon_moser_triangle_lb(n, k),
            }
        results[n] = n_summary
    return graphs_by_n, results


class TestErdos1017PR9296(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.graphs_by_n, cls.results = analyze_range(6)

    def test_oeis_a000088_graph_counts(self) -> None:
        self.assertEqual(
            {n: len(self.graphs_by_n[n]) for n in range(1, 7)},
            {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156},
        )

    def test_egp_bound_all_graphs(self) -> None:
        for n, n_res in self.results.items():
            thresh = turan_threshold(n)
            for _, row in n_res.items():
                self.assertLessEqual(row["f_nk"], thresh)
                self.assertLessEqual(row["f_tri_nk"], thresh)
                self.assertLessEqual(row["f_nk"], row["f_tri_nk"])

    def test_turan_sharpness_and_supersaturation(self) -> None:
        for n, n_res in self.results.items():
            thresh = turan_threshold(n)
            self.assertEqual(n_res[thresh]["f_nk"], thresh)
            self.assertEqual(n_res[thresh]["min_triangles"], 0)
            for k, row in n_res.items():
                self.assertGreaterEqual(row["min_triangles"], row["moon_moser_lb"])
                if k > thresh:
                    self.assertLess(row["f_nk"], k)
                    self.assertGreaterEqual(row["t_exact"], row["t_greedy"])
                    self.assertLessEqual(row["f_nk"], row["greedy_bound"])
                    self.assertEqual(row["f_tri_nk"], k - 2 * row["t_exact"])

    def test_complete_graph_cp_one(self) -> None:
        for n, n_res in self.results.items():
            self.assertEqual(n_res[n * (n - 1) // 2]["f_nk"], 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
