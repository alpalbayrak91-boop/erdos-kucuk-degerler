#!/usr/bin/env python3
"""
Standalone Clean-Room Verification Suite for Written on the Wall II Conjecture 110
(FormalConjectures/WrittenOnTheWallII/GraphConjecture110.lean).

Wave: KOMUTAN-DALGA-20261217-20-fsporkulubu9 (KOL-6)
Account: fsporkulubu9@gmail.com
Date: 2026-12-17

Hygiene invariants:
  - Zero ASCII 36 characters in source and companion JSON.
  - Zero Python ast.Assert nodes (uses unittest.TestCase and raise AssertionError).
"""

import ast
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
import sys
import unittest


OEIS_A001349_N1_TO_N10 = [1, 1, 2, 6, 21, 112, 853, 11117, 261080, 11716571]
OEIS_A000055_N2_TO_N18 = [
    1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867
]

C110_N2_TO_N10 = [0, 0, 0, 0, 0, 0, 0, 0, 1]
TIGHT_EQ_N2_TO_N10 = [1, 1, 2, 4, 3, 10, 24, 113, 601]
FMS_EQ_CONNECTED_N1_TO_N10 = [1, 1, 2, 6, 18, 78, 449, 3781, 48099, 1032447]
FMS_EQ_TREES_N2_TO_N18 = [1, 1, 2, 2, 5, 5, 11, 11, 19, 21, 32, 36, 50, 57, 75, 85, 107]

EXTREMAL_RATIO_WITNESSES_N2_TO_N10 = [
    (2, "A_", 2, 4),
    (3, "BW", 6, 12),
    (4, "CV", 8, 15),
    (5, "DQo", 15, 24),
    (6, "E?qo", 24, 40),
    (7, "F?otW", 28, 40),
    (8, "G?BDaW", 40, 52),
    (9, "H?B@cXa", 45, 56),
    (10, "I?otYxnfo", 40, 48),
]

UPSTREAM_DOCSTRING_EDGES_N10 = [
    (0, 4), (0, 6), (0, 9),
    (1, 4), (1, 7), (1, 8),
    (2, 5), (2, 6), (2, 8),
    (3, 5), (3, 7), (3, 9),
    (4, 6), (4, 7), (4, 8), (4, 9),
    (5, 6), (5, 7), (5, 8), (5, 9),
    (6, 8), (6, 9),
    (7, 8), (7, 9),
]


def floor_div_exact(num: int, den: int) -> int:
    if den <= 0:
        raise ValueError("Denominator must be positive")
    return num // den


def parse_graph6(g6: str):
    if not g6:
        raise ValueError("Empty graph6 string")
    if ord(g6[0]) == 126:
        n = ((ord(g6[1]) - 63) << 12) | ((ord(g6[2]) - 63) << 6) | (ord(g6[3]) - 63)
        pos = 4
    else:
        n = ord(g6[0]) - 63
        pos = 1
    adj = [0] * n
    edges = []
    bit = 0
    cur = 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                cur = (ord(g6[pos]) - 63) if pos < len(g6) else 0
                pos += 1
                bit = 6
            bit -= 1
            if (cur >> bit) & 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
                edges.append((i, j))
    return n, adj, edges


def havel_hakimi_step_lean(seq):
    if not seq:
        return []
    d = seq[0]
    rest = seq[1:]
    to_dec = rest[:d]
    rem = rest[d:]
    dec = [x - 1 if x > 0 else 0 for x in to_dec]
    return sorted(dec + rem, reverse=True)


def residue_lean(degs):
    s = sorted(degs, reverse=True)
    while s:
        if s[0] == 0:
            return len(s)
        s = havel_hakimi_step_lean(s)
    return 0


def residue_fast_bucket(degs):
    if not degs:
        return 0
    max_d = max(degs)
    cnt = [0] * (max_d + 1)
    for x in degs:
        cnt[x] += 1
    cur = max_d
    rem_n = len(degs)
    while rem_n > 0:
        while cur > 0 and cnt[cur] == 0:
            cur -= 1
        if cur == 0:
            return cnt[0]
        d = cur
        cnt[d] -= 1
        rem_n -= 1
        need = d if d < rem_n else rem_n
        changes = []
        v = cur
        while need > 0 and v >= 0:
            if cnt[v] > 0:
                take = cnt[v] if cnt[v] < need else need
                cnt[v] -= take
                changes.append((v - 1 if v > 0 else 0, take))
                need -= take
            v -= 1
        for nv, tk in changes:
            cnt[nv] += tk
    return 0


def evaluate_bitmask_graph(n: int, adj_masks):
    lim = 1 << n
    dp = [0] * lim
    for m in range(1, lim):
        lsb = m & -m
        v = lsb.bit_length() - 1
        mw = m ^ lsb
        a = dp[mw]
        b = 1 + dp[mw & ~adj_masks[v]]
        dp[m] = a if a > b else b
    alpha = dp[lim - 1]
    lams = [dp[adj_masks[v]] for v in range(n)]
    sum_lam = sum(lams)
    degs = [adj_masks[v].bit_count() for v in range(n)]
    res = residue_lean(degs)
    lam_avg = Fraction(sum_lam, n)
    rhs_exact = Fraction(res + 1, 1) * lam_avg - Fraction(1, 1)
    rhs_floor = math.floor(rhs_exact)
    rhs_floor_int = floor_div_exact((res + 1) * sum_lam - n, n)
    if rhs_floor != rhs_floor_int:
        raise AssertionError("Floor arithmetic mismatch")
    violated_int = ((alpha + 1) * n > (res + 1) * sum_lam)
    if (alpha > rhs_floor) != violated_int:
        raise AssertionError("Inequality equivalence mismatch")
    return {
        "n": n,
        "edges": sum(degs) // 2,
        "degs": degs,
        "alpha": alpha,
        "residue": res,
        "lams": lams,
        "sum_lam": sum_lam,
        "lam_avg": lam_avg,
        "rhs_exact": rhs_exact,
        "rhs_floor": rhs_floor,
        "excess": alpha - rhs_floor,
        "violated": alpha > rhs_floor,
    }


def is_connected_bitmask(n: int, adj_masks) -> bool:
    if n <= 1:
        return True
    seen = 1
    frontier = 1
    while frontier:
        lsb = frontier & -frontier
        u = lsb.bit_length() - 1
        frontier ^= lsb
        nxt = adj_masks[u] & ~seen
        seen |= nxt
        frontier |= nxt
    return seen == (1 << n) - 1


def is_split_degree_seq(degs) -> bool:
    d = sorted(degs, reverse=True)
    m = 0
    for i, val in enumerate(d):
        if val >= i:
            m = i + 1
        else:
            break
    return sum(d[:m]) == m * (m - 1) + sum(d[m:])


def max_indep_adj_sets(verts, adj_sets) -> int:
    """
    Exact maximum independent set via maximum-degree pivot branch-and-bound with
    popcount upper-bound pruning and degree-0/1 reductions.
    """
    vlist = list(verts)
    if not vlist:
        return 0
    idx = {v: i for i, v in enumerate(vlist)}
    k = len(vlist)
    masks = [0] * k
    for i, v in enumerate(vlist):
        m = 0
        for u in adj_sets[v]:
            if u in idx:
                m |= (1 << idx[u])
        masks[i] = m

    best_found = [0]

    def bnb(mask: int, acc: int):
        while mask:
            rem = mask.bit_count()
            if acc + rem <= best_found[0]:
                return
            reduced = False
            max_d = -1
            piv = -1
            tmp = mask
            while tmp:
                lsb = tmp & -tmp
                i = lsb.bit_length() - 1
                tmp ^= lsb
                d = (masks[i] & mask).bit_count()
                if d <= 1:
                    acc += 1
                    mask = (mask ^ (1 << i)) & ~masks[i]
                    reduced = True
                    break
                if d > max_d:
                    max_d = d
                    piv = i
            if not reduced:
                without = mask ^ (1 << piv)
                bnb(without & ~masks[piv], acc + 1)
                bnb(without, acc)
                return
        if acc > best_found[0]:
            best_found[0] = acc

    bnb((1 << k) - 1, 0)
    return best_found[0]


def kirchhoff_spanning_trees(n: int, adj_masks) -> int:
    if n <= 1:
        return 1
    m = n - 1
    mat = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    for i in range(m):
        mat[i][i] = Fraction(adj_masks[i].bit_count())
        for j in range(m):
            if i != j and ((adj_masks[i] >> j) & 1):
                mat[i][j] = Fraction(-1)
    det = Fraction(1)
    for col in range(m):
        piv = col
        while piv < m and mat[piv][col] == 0:
            piv += 1
        if piv == m:
            return 0
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        pv = mat[col][col]
        det *= pv
        for r in range(col + 1, m):
            factor = mat[r][col] / pv
            if factor != 0:
                for c in range(col, m):
                    mat[r][c] -= factor * mat[col][c]
    return int(det)


def build_affine_plane_graph_Gq(q: int):
    if q in (2, 3, 5):
        elems = list(range(q))
        add = lambda x, y: (x + y) % q
        mul = lambda x, y: (x * y) % q
    elif q == 4:
        elems = [0, 1, 2, 3]
        add = lambda x, y: x ^ y
        mul_tbl = [
            [0, 0, 0, 0],
            [0, 1, 2, 3],
            [0, 2, 3, 1],
            [0, 3, 1, 2],
        ]
        mul = lambda x, y: mul_tbl[x][y]
    else:
        raise ValueError("Unsupported field order in explicit builder")

    points = [(x, y) for x in elems for y in elems]
    pt_idx = {pt: i for i, pt in enumerate(points)}
    neg = {}
    for e in elems:
        for f in elems:
            if add(e, f) == 0:
                neg[e] = f
                break

    classes = []
    for m in elems:
        buckets = {b: [] for b in elems}
        for x, y in points:
            b = add(y, neg[mul(m, x)])
            buckets[b].append(pt_idx[(x, y)])
        classes.append([buckets[b] for b in elems])
    vert_buckets = {c_val: [] for c_val in elems}
    for x, y in points:
        vert_buckets[x].append(pt_idx[(x, y)])
    classes.append([vert_buckets[c_val] for c_val in elems])

    c_size = q * (q + 1)
    s_size = q * q
    n = c_size + s_size
    adj = [set() for _ in range(n)]

    for p1 in range(q + 1):
        for i1 in range(q):
            u_line = p1 * q + i1
            for p2 in range(p1 + 1, q + 1):
                for i2 in range(q):
                    v_line = p2 * q + i2
                    adj[u_line].add(v_line)
                    adj[v_line].add(u_line)
            for pt_i in classes[p1][i1]:
                u_pt = c_size + pt_i
                adj[u_line].add(u_pt)
                adj[u_pt].add(u_line)
    return n, adj


def build_cocktail_party_clique_pack_Uaa(a: int):
    if a < 4 or a % 2 != 0:
        raise ValueError("a must be an even integer >= 4")
    c = a * a
    n = c + a
    adj = [set() for _ in range(n)]
    for u in range(c):
        for v in range(u + 1, c):
            if (u // 2) != (v // 2):
                adj[u].add(v)
                adj[v].add(u)
    for blk in range(a // 2):
        u0 = c + 2 * blk
        u1 = c + 2 * blk + 1
        for t in range(blk * a, (blk + 1) * a):
            w0 = 2 * t
            w1 = 2 * t + 1
            adj[u0].add(w0)
            adj[w0].add(u0)
            adj[u1].add(w1)
            adj[w1].add(u1)
    return n, adj


def build_four_layer_tree(r_root_leaves: int, b: int, c: int, q: int):
    edges = []
    nxt = 1
    for _ in range(r_root_leaves):
        edges.append((0, nxt))
        nxt += 1
    l1 = []
    for _ in range(b):
        l1.append(nxt)
        edges.append((0, nxt))
        nxt += 1
    l2 = []
    for u in l1:
        for _ in range(c):
            l2.append(nxt)
            edges.append((u, nxt))
            nxt += 1
    for u in l2:
        for _ in range(q):
            edges.append((u, nxt))
            nxt += 1
    n = nxt
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return n, adj, edges


def evaluate_tree_exact(n: int, adj_list):
    edge_twice = sum(len(nb) for nb in adj_list)
    if edge_twice != 2 * (n - 1):
        raise AssertionError("Not n-1 edges in tree")
    parent = [-1] * n
    order = [0]
    seen = [False] * n
    seen[0] = True
    for u in order:
        for v in adj_list[u]:
            if not seen[v]:
                seen[v] = True
                parent[v] = u
                order.append(v)
    if len(order) != n:
        raise AssertionError("Tree is not connected")
    adj_sets = [set(nb) for nb in adj_list]
    for u in range(n):
        nb = adj_list[u]
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                if nb[j] in adj_sets[nb[i]]:
                    raise AssertionError("Triangle detected in tree")
    dp0 = [0] * n
    dp1 = [1] * n
    for u in reversed(order):
        p = parent[u]
        if p != -1:
            dp0[p] += dp0[u] if dp0[u] > dp1[u] else dp1[u]
            dp1[p] += dp0[u]
    alpha = dp0[0] if dp0[0] > dp1[0] else dp1[0]
    degs = [len(nb) for nb in adj_list]
    res_lean = residue_lean(degs)
    res_fast = residue_fast_bucket(degs)
    if res_lean != res_fast:
        raise AssertionError("Bucket residue mismatch on tree")
    sum_lam = sum(degs)
    rhs_floor = floor_div_exact((res_lean + 1) * sum_lam - n, n)
    return {
        "n": n,
        "alpha": alpha,
        "residue": res_lean,
        "sum_lam": sum_lam,
        "rhs_floor": rhs_floor,
        "excess": alpha - rhs_floor,
    }


def canonical_tree_code_from_adj(n: int, adj_list) -> str:
    if n == 1:
        return "()"
    rem = set(range(n))
    deg = [len(adj_list[u]) for u in range(n)]
    leaves = [u for u in range(n) if deg[u] <= 1]
    while len(rem) > 2:
        new_leaves = []
        for u in leaves:
            rem.remove(u)
            for v in adj_list[u]:
                if v in rem:
                    deg[v] -= 1
                    if deg[v] == 1:
                        new_leaves.append(v)
        leaves = new_leaves
    centers = sorted(rem)

    def encode_rooted(u: int, p: int) -> str:
        child_codes = sorted(encode_rooted(v, u) for v in adj_list[u] if v != p)
        return "(" + "".join(child_codes) + ")"

    return min(encode_rooted(c, -1) for c in centers)


def generate_unlabeled_trees_pure_python(n: int):
    if n == 1:
        return [[]]
    if n == 2:
        return [[[1], [0]]]
    prev_trees = generate_unlabeled_trees_pure_python(n - 1)
    seen_codes = set()
    curr_trees = []
    for t_adj in prev_trees:
        for attach in range(n - 1):
            new_adj = [list(nb) for nb in t_adj] + [[attach]]
            new_adj[attach].append(n - 1)
            code = canonical_tree_code_from_adj(n, new_adj)
            if code not in seen_codes:
                seen_codes.add(code)
                curr_trees.append(new_adj)
    return curr_trees


def canonical_graph_signature_fast(n: int, adj):
    """
    Color-partitioned canonical adjacency bitmask for small graphs (n <= 6).
    Partitions vertices by 1-WL color (deg(v), sorted neighbor degrees) before
    permuting within color classes, cutting 6! = 720 down to ~2-8 permutations.
    """
    degs = [adj[v].bit_count() for v in range(n)]
    colors = []
    for v in range(n):
        nb_degs = tuple(sorted(degs[u] for u in range(n) if (adj[v] >> u) & 1))
        colors.append((degs[v], nb_degs))
    groups = {}
    for v, col in enumerate(colors):
        groups.setdefault(col, []).append(v)
    ordered_keys = sorted(groups.keys(), reverse=True)
    color_header = tuple((k, len(groups[k])) for k in ordered_keys)
    group_lists = [groups[k] for k in ordered_keys]

    best = -1
    for prod in itertools.product(*(itertools.permutations(g) for g in group_lists)):
        p = [v for tup in prod for v in tup]
        code = 0
        bit = 0
        for j in range(1, n):
            row = adj[p[j]]
            for i in range(j):
                if (row >> p[i]) & 1:
                    code |= (1 << bit)
                bit += 1
        if code > best:
            best = code
    return (color_header, best)


class TestWowiiConjecture110Palomar(unittest.TestCase):

    def test_01_hygiene_zero_chr36_zero_ast_assert(self):
        self_path = os.path.abspath(__file__)
        with open(self_path, "r", encoding="utf-8") as f:
            src = f.read()
        forbidden_char = chr(36)
        self.assertEqual(src.count(forbidden_char), 0)
        tree = ast.parse(src, filename=self_path)
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

        json_path = os.path.join(os.path.dirname(self_path), "wowii110_census_20261217.json")
        if os.path.exists(json_path):
            with open(json_path, "r", encoding="utf-8") as jf:
                jtxt = jf.read()
            self.assertEqual(jtxt.count(forbidden_char), 0)
            parsed = json.loads(jtxt)
            self.assertEqual(parsed["n_min"], 10)
            self.assertEqual(parsed["c_110_n2_to_n10"], C110_N2_TO_N10)

    def test_02_lean4_semantics_and_trivial_k1_exclusion(self):
        n1, adj1, _ = parse_graph6("@")
        ev1 = evaluate_bitmask_graph(n1, adj1)
        self.assertEqual(ev1["n"], 1)
        self.assertEqual(ev1["alpha"], 1)
        self.assertEqual(ev1["residue"], 1)
        self.assertEqual(ev1["sum_lam"], 0)
        self.assertEqual(ev1["rhs_floor"], -1)
        self.assertTrue(ev1["violated"])

        n2, adj2, _ = parse_graph6("A_")
        ev2 = evaluate_bitmask_graph(n2, adj2)
        self.assertEqual(ev2["alpha"], 1)
        self.assertEqual(ev2["residue"], 1)
        self.assertEqual(ev2["sum_lam"], 2)
        self.assertEqual(ev2["rhs_floor"], 1)
        self.assertFalse(ev2["violated"])

    def test_03_geng_free_connected_census_n1_to_n6(self):
        fms_counts = [1]
        c110_counts = []
        tight_counts = []
        conn_counts = [1]

        for n in range(2, 7):
            pairs = [(i, j) for j in range(1, n) for i in range(j)]
            m_pairs = len(pairs)
            seen_iso = set()
            c_tot = 0
            c_viol = 0
            c_tight = 0
            c_fms = 0

            for mask in range(1 << m_pairs):
                adj = [0] * n
                for b_idx, (u, v) in enumerate(pairs):
                    if (mask >> b_idx) & 1:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
                d0 = adj[0].bit_count()
                if d0 == 0:
                    continue
                if any(adj[v].bit_count() > d0 for v in range(1, n)):
                    continue
                if not is_connected_bitmask(n, adj):
                    continue
                sig = canonical_graph_signature_fast(n, adj)
                if sig in seen_iso:
                    continue
                seen_iso.add(sig)
                c_tot += 1
                ev = evaluate_bitmask_graph(n, adj)
                if ev["violated"]:
                    c_viol += 1
                if ev["excess"] == 0:
                    c_tight += 1
                if ev["alpha"] == ev["residue"]:
                    c_fms += 1

            conn_counts.append(c_tot)
            c110_counts.append(c_viol)
            tight_counts.append(c_tight)
            fms_counts.append(c_fms)

        self.assertEqual(conn_counts, OEIS_A001349_N1_TO_N10[:6])
        self.assertEqual(c110_counts, [0, 0, 0, 0, 0])
        self.assertEqual(tight_counts, TIGHT_EQ_N2_TO_N10[:5])
        self.assertEqual(fms_counts, FMS_EQ_CONNECTED_N1_TO_N10[:6])

    def test_04_geng_free_tree_census_n2_to_n9(self):
        tree_totals = []
        tree_c110 = []
        tree_fms = []
        for n in range(2, 10):
            trees = generate_unlabeled_trees_pure_python(n)
            tree_totals.append(len(trees))
            viol = 0
            fms = 0
            for t_adj in trees:
                ev = evaluate_tree_exact(n, t_adj)
                if ev["excess"] > 0:
                    viol += 1
                if ev["alpha"] == ev["residue"]:
                    fms += 1
                self.assertLessEqual(ev["alpha"], 2 * ev["residue"] - 1)
            tree_c110.append(viol)
            tree_fms.append(fms)

        self.assertEqual(tree_totals, OEIS_A000055_N2_TO_N18[:8])
        self.assertEqual(tree_c110, [0] * 8)
        self.assertEqual(tree_fms, FMS_EQ_TREES_N2_TO_N18[:8])

    def test_05_unique_n10_counterexample_I_otYxnfo_and_AG22(self):
        n, adj_g6, edges_g6 = parse_graph6("I?otYxnfo")
        self.assertEqual(n, 10)
        self.assertEqual(len(edges_g6), 24)
        self.assertEqual(sorted(edges_g6), sorted(UPSTREAM_DOCSTRING_EDGES_N10))

        ev = evaluate_bitmask_graph(n, adj_g6)
        self.assertEqual(ev["alpha"], 4)
        self.assertEqual(ev["residue"], 2)
        self.assertEqual(ev["sum_lam"], 16)
        self.assertEqual(ev["lam_avg"], Fraction(8, 5))
        self.assertEqual(ev["rhs_exact"], Fraction(19, 5))
        self.assertEqual(ev["rhs_floor"], 3)
        self.assertEqual(ev["excess"], 1)
        self.assertTrue(ev["violated"])
        self.assertEqual(sorted(ev["degs"]), [3, 3, 3, 3, 6, 6, 6, 6, 6, 6])
        self.assertEqual(sorted(ev["lams"]), [1, 1, 1, 1, 2, 2, 2, 2, 2, 2])
        self.assertFalse(is_split_degree_seq(ev["degs"]))

        d3 = [v for v in range(10) if ev["degs"][v] == 3]
        d6 = [v for v in range(10) if ev["degs"][v] == 6]
        aut_order = 0
        for p3 in itertools.permutations(d3):
            for p6 in itertools.permutations(d6):
                perm = [0] * 10
                for a, b in zip(d3, p3):
                    perm[a] = b
                for a, b in zip(d6, p6):
                    perm[a] = b
                ok = True
                for u in range(10):
                    for v in range(u + 1, 10):
                        if ((adj_g6[u] >> v) & 1) != ((adj_g6[perm[u]] >> perm[v]) & 1):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    aut_order += 1
        self.assertEqual(aut_order, 24)

        tau = kirchhoff_spanning_trees(10, adj_g6)
        self.assertEqual(tau, 131072)
        self.assertEqual(tau, 1 << 17)

        n_ag, adj_ag_sets = build_affine_plane_graph_Gq(2)
        self.assertEqual(n_ag, 10)
        adj_ag = [0] * 10
        for u in range(10):
            for v in adj_ag_sets[u]:
                adj_ag[u] |= (1 << v)
        ag_d3 = [v for v in range(10) if adj_ag[v].bit_count() == 3]
        ag_d6 = [v for v in range(10) if adj_ag[v].bit_count() == 6]
        found_iso = False
        for p3 in itertools.permutations(d3):
            if found_iso:
                break
            for p6 in itertools.permutations(d6):
                perm = [0] * 10
                for a, b in zip(ag_d3, p3):
                    perm[a] = b
                for a, b in zip(ag_d6, p6):
                    perm[a] = b
                if all(
                    ((adj_ag[u] >> v) & 1) == ((adj_g6[perm[u]] >> perm[v]) & 1)
                    for u in range(10)
                    for v in range(u + 1, 10)
                ):
                    found_iso = True
                    break
        self.assertTrue(found_iso)

    def test_06_split_graphs_exact_fms_equality_and_truth(self):
        checked_split = 0
        for n in range(1, 6):
            pairs = [(i, j) for j in range(1, n) for i in range(j)]
            for mask in range(1 << len(pairs)):
                adj = [0] * n
                for b_idx, (u, v) in enumerate(pairs):
                    if (mask >> b_idx) & 1:
                        adj[u] |= (1 << v)
                        adj[v] |= (1 << u)
                degs = sorted([x.bit_count() for x in adj], reverse=True)
                m = 0
                for idx_d, val in enumerate(degs):
                    if val >= idx_d:
                        m = idx_d + 1
                    else:
                        break
                if sum(degs[:m]) == m * (m - 1) + sum(degs[m:]):
                    checked_split += 1
                    ev = evaluate_bitmask_graph(n, adj)
                    expected_alpha = (n - m + 1) if degs[m - 1] == (m - 1) else (n - m)
                    self.assertEqual(ev["alpha"], expected_alpha)
                    self.assertEqual(ev["residue"], ev["alpha"])
                    if n >= 2 and is_connected_bitmask(n, adj):
                        self.assertFalse(ev["violated"])
        self.assertGreater(checked_split, 200)

        for c in range(1, 11):
            for s in range(1, 16):
                n = c + s
                degs = [c - 1 + s] * c + [c] * s
                res = residue_lean(degs)
                alpha = s
                sum_lam = c * s + s * 1
                rhs_floor = floor_div_exact((res + 1) * sum_lam - n, n)
                self.assertEqual(res, s)
                self.assertGreaterEqual(rhs_floor, alpha)

    def test_07_affine_plane_family_Gq_sharp_quarter_slope(self):
        for q in (2, 3, 4, 5):
            n, adj_sets = build_affine_plane_graph_Gq(q)
            self.assertEqual(n, 2 * q * q + q)
            edge_count = sum(len(nb) for nb in adj_sets) // 2
            self.assertEqual(edge_count, q * q * (q + 1) * (q + 2) // 2)

            alpha = max_indep_adj_sets(range(n), adj_sets)
            self.assertEqual(alpha, q * q)

            lams = [max_indep_adj_sets(adj_sets[v], adj_sets) for v in range(n)]
            c_size = q * (q + 1)
            self.assertEqual(set(lams[:c_size]), {q})
            self.assertEqual(set(lams[c_size:]), {1})

            sum_lam = sum(lams)
            self.assertEqual(sum_lam, q * q * (q + 2))

            degs = [len(adj_sets[v]) for v in range(n)]
            res = residue_lean(degs)
            self.assertEqual(res, q)

            rhs_floor = floor_div_exact((res + 1) * sum_lam - n, n)
            closed_rhs = (2 * q * q + 5 * q - 3) // 4
            self.assertEqual(rhs_floor, closed_rhs)
            self.assertGreater(alpha, rhs_floor)

            self.assertGreater((res + 1) * sum_lam, alpha * alpha)
            self.assertLessEqual(alpha - rhs_floor, n // 4 + 1)

        prime_powers = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 49, 64]
        for q in prime_powers:
            c_size = q * (q + 1)
            s_size = q * q
            n = c_size + s_size
            degs = [q * q + q] * c_size + [q + 1] * s_size
            res = residue_fast_bucket(degs)
            self.assertEqual(res, q)
            sum_lam = q * q * (q + 2)
            rhs_floor = floor_div_exact((res + 1) * sum_lam - n, n)
            self.assertEqual(rhs_floor, (2 * q * q + 5 * q - 3) // 4)
        q_last = 64
        n_last = 2 * q_last * q_last + q_last
        ex_last = q_last * q_last - ((2 * q_last * q_last + 5 * q_last - 3) // 4)
        self.assertGreater(Fraction(ex_last, n_last), Fraction(238, 1000))
        self.assertLess(Fraction(ex_last, n_last), Fraction(1, 4))

    def test_08_cocktail_party_family_Uaa_sharp_sqrt_ratio(self):
        for a in (4, 6, 8):
            n, adj_sets = build_cocktail_party_clique_pack_Uaa(a)
            self.assertEqual(n, a * (a + 1))
            edge_count = sum(len(nb) for nb in adj_sets) // 2
            self.assertEqual(edge_count, (a ** 4) // 2)

            alpha = max_indep_adj_sets(range(n), adj_sets)
            self.assertEqual(alpha, a)

            lams = [max_indep_adj_sets(adj_sets[v], adj_sets) for v in range(n)]
            self.assertEqual(set(lams[: a * a]), {3})
            self.assertEqual(set(lams[a * a :]), {1})
            sum_lam = sum(lams)
            self.assertEqual(sum_lam, 3 * a * a + a)

            res = residue_lean([len(adj_sets[v]) for v in range(n)])
            self.assertEqual(res, 2)
            rhs_floor = floor_div_exact((res + 1) * sum_lam - n, n)
            expected_rf = 6 if a == 4 else 7
            self.assertEqual(rhs_floor, expected_rf)
            if a >= 8:
                self.assertGreater(alpha, rhs_floor)

        for a in range(6, 52, 2):
            c = a * a
            n = c + a
            res = residue_fast_bucket([c - 1] * c + [a] * a)
            self.assertEqual(res, 2)
            sum_lam = 3 * a * a + a
            rhs_floor = floor_div_exact((res + 1) * sum_lam - n, n)
            self.assertEqual(rhs_floor, 7)
            ratio = (a * n) / ((res + 1) * sum_lam)
            self.assertLess(ratio, math.sqrt(n / 2.0))
        a50 = 50
        n50 = a50 * (a50 + 1)
        rat50 = (a50 * n50) / (3 * (3 * a50 * a50 + a50))
        self.assertAlmostEqual(rat50 / math.sqrt(n50), 1.0 / 9.0, delta=0.001)

    def test_09_cliques_complete_bipartite_and_tree_counterexamples(self):
        for n in range(2, 21):
            res = residue_lean([n - 1] * n)
            self.assertEqual(res, 1)
            rhs_floor = floor_div_exact((res + 1) * n - n, n)
            self.assertEqual(rhs_floor, 1)

        for a in range(1, 16):
            for b in range(a, 16):
                n = a + b
                res = residue_lean([b] * a + [a] * b)
                sum_lam = 2 * a * b
                rhs_floor = floor_div_exact((res + 1) * sum_lam - n, n)
                self.assertGreaterEqual(rhs_floor, b)

        n190, adj190, _ = build_four_layer_tree(0, 7, 2, 12)
        ev190 = evaluate_tree_exact(n190, adj190)
        self.assertEqual(ev190["n"], 190)
        self.assertEqual(ev190["alpha"], 175)
        self.assertEqual(ev190["residue"], 87)
        self.assertEqual(ev190["sum_lam"], 378)
        self.assertEqual(ev190["rhs_floor"], 174)
        self.assertEqual(ev190["excess"], 1)

        prev_ex = 0
        for m in range(5, 11):
            nm, adjm, _ = build_four_layer_tree(1, 2 * m, 2, 2 * m)
            evm = evaluate_tree_exact(nm, adjm)
            self.assertEqual(evm["n"], 8 * m * m + 6 * m + 2)
            self.assertEqual(evm["alpha"], 8 * m * m + 2 * m + 1)
            self.assertGreater(evm["excess"], 0)
            self.assertGreaterEqual(evm["excess"], prev_ex)
            prev_ex = evm["excess"]

    def test_10_recorded_n1_to_n10_and_trees_n2_to_n18_invariants(self):
        self.assertEqual(sum(OEIS_A001349_N1_TO_N10[1:9]), 273192)
        self.assertEqual(OEIS_A001349_N1_TO_N10[9], 11716571)
        self.assertEqual(sum(OEIS_A000055_N2_TO_N18), 205003)

        for n_exp, g6, p_exp, q_exp in EXTREMAL_RATIO_WITNESSES_N2_TO_N10:
            n_g, adj_g, _ = parse_graph6(g6)
            self.assertEqual(n_g, n_exp)
            self.assertTrue(is_connected_bitmask(n_g, adj_g))
            ev = evaluate_bitmask_graph(n_g, adj_g)
            p_got = ev["alpha"] * n_g
            q_got = (ev["residue"] + 1) * ev["sum_lam"]
            self.assertEqual(Fraction(p_got, q_got), Fraction(p_exp, q_exp))
            if n_exp <= 9:
                self.assertFalse(ev["violated"])
            else:
                self.assertTrue(ev["violated"])


def main():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowiiConjecture110Palomar)
    runner = unittest.TextTestRunner(stream=sys.stdout, verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        sys.exit(1)
    self_path = os.path.abspath(__file__)
    with open(self_path, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()
    print(f"ALL_10_TESTS=PASS SCRIPT_SHA256={digest}")


if __name__ == "__main__":
    main()
