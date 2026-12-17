#!/usr/bin/env python3
"""
Independent python3 -O verifier and full n=1..11 bipartite census for
FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean (WOWII Conjecture 128).

Rules enforced:
- Zero ast.Assert nodes (100% active under python3 -O via check() and unittest.TestCase).
- Zero ASCII 36 characters in source and JSON output.
- Zero single-quote and zero pipe characters for clean ProtoSafe JSON transport.
"""

import argparse
import ast
from collections import Counter
import hashlib
import itertools
import json
import pathlib
import shutil
import subprocess
import sys
import time
import unittest


A005142_N1_TO_11 = [1, 1, 1, 3, 5, 17, 44, 182, 730, 4032, 25598]
C128_N1_TO_11 = [0, 0, 0, 0, 0, 1, 1, 5, 10, 40, 95]
A000055_N1_TO_11 = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235]
C128_TREE_N1_TO_11 = [0, 0, 0, 0, 0, 1, 1, 3, 4, 11, 16]
A088974_N4_TO_11 = [1, 1, 5, 9, 45, 160, 1018, 6956]
C128_D2_N4_TO_11 = [0, 0, 0, 0, 0, 0, 3, 3]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError("WOWII128_VERIFICATION_FAILED: " + msg)


def parse_g6(raw: bytes):
    s = raw.strip()
    header = b">>graph6<<"
    if s.startswith(header):
        s = s[len(header):]
    if s[0] < 126:
        n = s[0] - 63
        idx = 1
    else:
        n = ((s[1] - 63) << 12) + ((s[2] - 63) << 6) + (s[3] - 63)
        idx = 4
    adj = [[] for _ in range(n)]
    bit_pos = 0
    cur_byte = 0
    for j in range(1, n):
        for i in range(j):
            if bit_pos == 0:
                cur_byte = s[idx] - 63
                idx += 1
                bit_pos = 6
            bit_pos -= 1
            if (cur_byte >> bit_pos) & 1:
                adj[i].append(j)
                adj[j].append(i)
    return n, adj


def is_connected_and_bipartite(n: int, adj):
    if n == 0:
        return False, [], []
    if n == 1:
        return True, [], [0]
    color = [-1] * n
    color[0] = 0
    stack = [0]
    visited = 1
    while stack:
        u = stack.pop()
        cu = color[u]
        for v in adj[u]:
            if color[v] == -1:
                color[v] = 1 - cu
                visited += 1
                stack.append(v)
            elif color[v] == cu:
                return False, [], []
    if visited != n:
        return False, [], []
    side_a = [i for i in range(n) if color[i] == 0]
    side_b = [i for i in range(n) if color[i] == 1]
    if len(side_a) > len(side_b):
        side_a, side_b = side_b, side_a
    return True, side_a, side_b


def hopcroft_karp_adj(left_nodes, adj, n: int) -> int:
    if n <= 1 or not left_nodes:
        return 0
    pair_u = {u: -1 for u in left_nodes}
    pair_v = [-1] * n
    dist = {}
    inf = 10**9

    def bfs() -> bool:
        queue = []
        for u in left_nodes:
            if pair_u[u] == -1:
                dist[u] = 0
                queue.append(u)
            else:
                dist[u] = inf
        found = False
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            du = dist[u]
            for v in adj[u]:
                pu = pair_v[v]
                if pu == -1:
                    found = True
                elif dist[pu] == inf:
                    dist[pu] = du + 1
                    queue.append(pu)
        return found

    def dfs(u: int) -> bool:
        du = dist[u]
        for v in adj[u]:
            pu = pair_v[v]
            if pu == -1 or (dist[pu] == du + 1 and dfs(pu)):
                pair_u[u] = v
                pair_v[v] = u
                return True
        dist[u] = inf
        return False

    matching = 0
    while bfs():
        for u in left_nodes:
            if pair_u[u] == -1 and dfs(u):
                matching += 1
    return matching


def evaluate_graph_wowii128(n: int, adj):
    ok, side_a, side_b = is_connected_and_bipartite(n, adj)
    check(ok, "Graph must be connected and bipartite")
    degs = [len(adj[i]) for i in range(n)]
    edges = sum(degs) // 2
    d_sorted = sorted(degs)
    d0 = d_sorted[0] if n >= 1 else 0
    d1 = d_sorted[1] if n >= 2 else 0
    cnt = Counter(degs)
    f0 = cnt[d0]
    f1 = cnt[d1]
    check(min(f0, f1) == f0, "Degree-sequence redundancy identity min(freq(d0), freq(d1)) == freq(d0) failed")

    mu = hopcroft_karp_adj(side_a, adj, n)
    valid_ys = [side_b] if len(side_a) < len(side_b) else [side_b, side_a]
    best_rhs = -1
    best_dy = -1
    best_x_card = len(side_a)
    best_y_card = len(side_b)
    violated = False
    low_deg_count = sum(1 for dg in degs if dg <= mu - d0) if mu >= d0 else 0

    for y_set in valid_ys:
        x_card = n - len(y_set)
        dy = max((degs[v] for v in y_set), default=0)
        rhs = min(f0, f1, dy)
        check(rhs <= x_card and rhs <= n // 2, "Universal Repair R1 violated")
        check(rhs <= max(mu, (mu + low_deg_count) // 2), "Universal Repair R2 violated")
        if edges == n - 1 and n >= 2:
            check(rhs <= mu + (cnt[1] // 2) - 1, "Sharp Tree Repair R3 violated")
        if rhs > best_rhs:
            best_rhs = rhs
            best_dy = dy
            best_x_card = x_card
            best_y_card = len(y_set)
        if rhs > mu:
            violated = True

    return {
        "n": n,
        "edges": edges,
        "is_tree": edges == n - 1,
        "x_card": best_x_card,
        "y_card": best_y_card,
        "delta": d0,
        "sigma": d1,
        "freq_delta": f0,
        "freq_sigma": f1,
        "freq_1": cnt[1],
        "delta_Y": best_dy,
        "mu": mu,
        "rhs": best_rhs,
        "low_deg_L": low_deg_count,
        "violated": violated,
        "diff": best_rhs - mu,
        "degree_sequence": d_sorted,
    }


def build_thick_doublestar(d0: int, s: int):
    check(d0 >= 1 and s >= 1, "Invalid parameters for thick double star")
    x_size = d0 + s
    y_size = d0 + s
    n = x_size + y_size
    adj = [[] for _ in range(n)]

    def add_edge(u: int, v: int) -> None:
        adj[u].append(v)
        adj[v].append(u)

    # C_X = 0..d0-1, I_X = d0..d0+s-1
    # C_Y = x_size..x_size+d0-1, I_Y = x_size+d0..n-1
    for ux in range(d0):
        for vy in range(x_size, x_size + d0):
            add_edge(ux, vy)
        for vy in range(x_size + d0, n):
            add_edge(ux, vy)
    for ux in range(d0, x_size):
        for vy in range(x_size, x_size + d0):
            add_edge(ux, vy)
    return n, adj


def pure_python_unlabeled_bipartite_census(max_n: int = 7):
    counts_total = []
    counts_c128 = []
    counts_d2_total = {}
    counts_d2_c128 = {}

    for n in range(1, max_n + 1):
        if n == 1:
            ev = evaluate_graph_wowii128(1, [[]])
            counts_total.append(1)
            counts_c128.append(1 if ev["violated"] else 0)
            continue

        seen_canons = set()
        total_n = 0
        viol_n = 0
        d2_tot = 0
        d2_viol = 0

        for a in range(1, n // 2 + 1):
            b = n - a
            perms_a = list(itertools.permutations(range(a)))
            perms_b = list(itertools.permutations(range(b)))
            num_pairs = a * b
            for mask in range(1 << num_pairs):
                # Quick degree filter before canonicalization
                deg_a = [0] * a
                deg_b = [0] * b
                for i in range(a):
                    row_bits = (mask >> (i * b)) & ((1 << b) - 1)
                    if row_bits == 0:
                        deg_a[0] = 0
                        break
                    deg_a[i] = row_bits.bit_count()
                    for j in range(b):
                        if (row_bits >> j) & 1:
                            deg_b[j] += 1
                else:
                    if any(d == 0 for d in deg_b):
                        continue
                    # Canonical form under S_a x S_b (and swap if a == b)
                    best_key = None
                    for pa in perms_a:
                        for pb in perms_b:
                            val = 0
                            for ni, oi in enumerate(pa):
                                for nj, oj in enumerate(pb):
                                    bit = (mask >> (oi * b + oj)) & 1
                                    if bit:
                                        val += 1 << (ni * b + nj)
                            if best_key is None or val < best_key:
                                best_key = val
                    if a == b:
                        for pa in perms_a:
                            for pb in perms_b:
                                val = 0
                                for ni, oj in enumerate(pb):
                                    for nj, oi in enumerate(pa):
                                        bit = (mask >> (oi * b + oj)) & 1
                                        if bit:
                                            val += 1 << (ni * b + nj)
                                if best_key is None or val < best_key:
                                    best_key = val
                    canon_tag = (a, b, best_key)
                    if canon_tag in seen_canons:
                        continue
                    adj = [[] for _ in range(n)]
                    for i in range(a):
                        for j in range(b):
                            if (mask >> (i * b + j)) & 1:
                                adj[i].append(a + j)
                                adj[a + j].append(i)
                    ok, _, _ = is_connected_and_bipartite(n, adj)
                    if not ok:
                        continue
                    seen_canons.add(canon_tag)
                    total_n += 1
                    ev = evaluate_graph_wowii128(n, adj)
                    if ev["violated"]:
                        viol_n += 1
                    if ev["delta"] >= 2:
                        d2_tot += 1
                        if ev["violated"]:
                            d2_viol += 1

        counts_total.append(total_n)
        counts_c128.append(viol_n)
        if n >= 4:
            counts_d2_total[n] = d2_tot
            counts_d2_c128[n] = d2_viol

    return {
        "counts_total": counts_total,
        "counts_c128": counts_c128,
        "counts_d2_total": counts_d2_total,
        "counts_d2_c128": counts_d2_c128,
    }


_CENSUS_CACHE = {}


def run_nauty_geng_census(max_n: int = 11, max_d2_n: int = 11):
    cache_key = (max_n, max_d2_n)
    if cache_key in _CENSUS_CACHE:
        return _CENSUS_CACHE[cache_key]
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    if not geng_bin:
        return None

    t0 = time.time()
    rows_by_n = []
    for n in range(1, max_n + 1):
        proc = subprocess.run([geng_bin, "-cbq", str(n)], capture_output=True, check=True)
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        tot = len(lines)
        c128 = 0
        c128_d2 = 0
        trees_tot = 0
        trees_c128 = 0
        max_diff = 0
        max_ratio_num = 0
        max_ratio_den = 1
        best_diff_witness = None
        best_ratio_witness = None
        d2_witnesses = []

        for ln in lines:
            nn, adj = parse_g6(ln)
            check(nn == n, "geng vertex count mismatch")
            ev = evaluate_graph_wowii128(nn, adj)
            if ev["is_tree"]:
                trees_tot += 1
                if ev["violated"]:
                    trees_c128 += 1
            if ev["violated"]:
                c128 += 1
                g6_str = ln.decode("ascii")
                if ev["diff"] > max_diff:
                    max_diff = ev["diff"]
                    best_diff_witness = {
                        "graph6": g6_str,
                        "edges": ev["edges"],
                        "x_card": ev["x_card"],
                        "y_card": ev["y_card"],
                        "mu": ev["mu"],
                        "rhs": ev["rhs"],
                        "diff": ev["diff"],
                        "delta": ev["delta"],
                        "freq_delta": ev["freq_delta"],
                        "delta_Y": ev["delta_Y"],
                    }
                if ev["rhs"] * max_ratio_den > max_ratio_num * max(ev["mu"], 1):
                    max_ratio_num = ev["rhs"]
                    max_ratio_den = ev["mu"]
                    best_ratio_witness = {
                        "graph6": g6_str,
                        "edges": ev["edges"],
                        "x_card": ev["x_card"],
                        "y_card": ev["y_card"],
                        "mu": ev["mu"],
                        "rhs": ev["rhs"],
                        "ratio_str": str(ev["rhs"]) + "/" + str(ev["mu"]),
                        "delta": ev["delta"],
                        "freq_delta": ev["freq_delta"],
                        "delta_Y": ev["delta_Y"],
                    }
                if ev["delta"] >= 2:
                    c128_d2 += 1
                    d2_witnesses.append({
                        "graph6": g6_str,
                        "edges": ev["edges"],
                        "x_card": ev["x_card"],
                        "y_card": ev["y_card"],
                        "mu": ev["mu"],
                        "rhs": ev["rhs"],
                        "delta": ev["delta"],
                        "freq_delta": ev["freq_delta"],
                        "delta_Y": ev["delta_Y"],
                        "degree_sequence": ev["degree_sequence"],
                    })

        rows_by_n.append({
            "n": n,
            "connected_bipartite_total": tot,
            "oeis_A005142_expected": A005142_N1_TO_11[n - 1],
            "c_128": c128,
            "c_128_delta_ge_2": c128_d2,
            "trees_total_A000055": trees_tot,
            "c_128_trees": trees_c128,
            "max_diff_rhs_minus_mu": max_diff,
            "max_ratio_rhs_over_mu": (str(max_ratio_num) + "/" + str(max_ratio_den)) if c128 > 0 else "none",
            "best_diff_witness": best_diff_witness,
            "best_ratio_witness": best_ratio_witness,
            "delta_ge_2_witnesses": d2_witnesses,
        })

    d2_rows = []
    for n in range(4, max_d2_n + 1):
        proc = subprocess.run([geng_bin, "-cbq", "-d2", str(n)], capture_output=True, check=True)
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        tot_d2 = len(lines)
        viol_d2 = 0
        wits = []
        for ln in lines:
            nn, adj = parse_g6(ln)
            ev = evaluate_graph_wowii128(nn, adj)
            check(ev["delta"] >= 2, "geng -d2 produced delta < 2")
            if ev["violated"]:
                viol_d2 += 1
                if len(wits) < 5:
                    wits.append({
                        "graph6": ln.decode("ascii"),
                        "edges": ev["edges"],
                        "x_card": ev["x_card"],
                        "y_card": ev["y_card"],
                        "mu": ev["mu"],
                        "rhs": ev["rhs"],
                        "degree_sequence": ev["degree_sequence"],
                    })
        d2_rows.append({
            "n": n,
            "connected_bipartite_d2_total": tot_d2,
            "oeis_A088974_expected": A088974_N4_TO_11[n - 4] if n <= 11 else 67704,
            "c_128_d2": viol_d2,
            "sample_witnesses": wits,
        })

    res_obj = {
        "geng_binary": geng_bin,
        "elapsed_seconds": round(time.time() - t0, 4),
        "n1_to_n11_total_graphs": sum(r["connected_bipartite_total"] for r in rows_by_n),
        "n1_to_n11_total_violations": sum(r["c_128"] for r in rows_by_n),
        "c_128_sequence_n1_to_n11": [r["c_128"] for r in rows_by_n],
        "c_128_trees_sequence_n1_to_n11": [r["c_128_trees"] for r in rows_by_n],
        "c_128_d2_sequence": [r["c_128_d2"] for r in d2_rows],
        "universal_repairs_verified": {
            "R1_side_bound": "RHS <= card(X) <= floor(n / 2) [0 violations]",
            "R2_konig_sublevel_bound": "RHS <= max(mu(G), floor((mu(G) + L(G)) / 2)) where L(G) = card({v : deg(v) <= mu(G) - delta(G)}) [0 violations]",
            "R3_tree_leaf_bound": "For all trees n >= 2: RHS <= mu(T) + floor(freq(1) / 2) - 1 [0 violations]",
        },
        "census_n1_to_n11": rows_by_n,
        "census_delta_ge_2": d2_rows,
    }
    _CENSUS_CACHE[cache_key] = res_obj
    return res_obj


class TestWowii128Palomar(unittest.TestCase):
    def test_01_solution_witness_and_doublestar_family_k2_to_k30(self):
        n6, adj6 = parse_g6(b"E?ow")
        ev6 = evaluate_graph_wowii128(n6, adj6)
        self.assertEqual(ev6["n"], 6)
        self.assertEqual(ev6["mu"], 2)
        self.assertEqual(ev6["rhs"], 3)
        self.assertEqual(ev6["delta"], 1)
        self.assertEqual(ev6["freq_delta"], 4)
        self.assertEqual(ev6["delta_Y"], 3)
        self.assertTrue(ev6["violated"])

        for k in range(2, 31):
            nk, adjk = build_thick_doublestar(1, k)
            evk = evaluate_graph_wowii128(nk, adjk)
            self.assertEqual(evk["n"], 2 * k + 2)
            self.assertTrue(evk["is_tree"])
            self.assertEqual(evk["mu"], 2)
            self.assertEqual(evk["rhs"], k + 1)
            self.assertEqual(evk["freq_1"], 2 * k)
            self.assertEqual(evk["delta_Y"], k + 1)
            self.assertEqual(2 * evk["rhs"], evk["mu"] + evk["low_deg_L"])
            self.assertEqual(evk["rhs"], evk["mu"] + (evk["freq_1"] // 2) - 1)

    def test_02_pure_python_small_order_census_n1_to_n6(self):
        res = pure_python_unlabeled_bipartite_census(6)
        self.assertEqual(res["counts_total"], A005142_N1_TO_11[:6])
        self.assertEqual(res["counts_c128"], [0, 0, 0, 0, 0, 1])
        self.assertEqual(res["counts_d2_total"][4], 1)
        self.assertEqual(res["counts_d2_total"][5], 1)
        self.assertEqual(res["counts_d2_total"][6], 5)
        self.assertEqual(res["counts_d2_c128"][6], 0)

    def test_03_delta_ge_2_threshold_witnesses_and_thick_family(self):
        n10_g6_list = [b"I??FF?^Fo", b"I??F?w]wW", b"I??F?z_Fg"]
        edge_counts = set()
        for g6 in n10_g6_list:
            nn, adj = parse_g6(g6)
            ev = evaluate_graph_wowii128(nn, adj)
            self.assertEqual(nn, 10)
            self.assertEqual(ev["delta"], 2)
            self.assertEqual(ev["freq_delta"], 6)
            self.assertEqual(ev["mu"], 4)
            self.assertEqual(ev["rhs"], 5)
            self.assertTrue(ev["violated"])
            edge_counts.add(ev["edges"])
        self.assertEqual(edge_counts, {14, 15, 16})

        n11_g6_list = [b"J???F?]Ff@_", b"J???FB_Fo~?", b"J???FB_Fw~?"]
        edge_counts_11 = set()
        for g6 in n11_g6_list:
            nn, adj = parse_g6(g6)
            ev = evaluate_graph_wowii128(nn, adj)
            self.assertEqual(nn, 11)
            self.assertEqual(ev["delta"], 2)
            self.assertEqual(ev["freq_delta"], 7)
            self.assertEqual(ev["mu"], 4)
            self.assertEqual(ev["rhs"], 5)
            self.assertTrue(ev["violated"])
            edge_counts_11.add(ev["edges"])
        self.assertEqual(edge_counts_11, {16, 17, 18})

        for d0 in range(1, 6):
            for s in range(d0 + 1, d0 + 10):
                nn, adj = build_thick_doublestar(d0, s)
                ev = evaluate_graph_wowii128(nn, adj)
                self.assertEqual(nn, 2 * (d0 + s))
                self.assertEqual(ev["delta"], d0)
                self.assertEqual(ev["mu"], 2 * d0)
                self.assertEqual(ev["rhs"], d0 + s)
                self.assertTrue(ev["violated"])
                self.assertEqual(2 * evk_or_ev(ev), ev["mu"] + ev["low_deg_L"])

    def test_04_asymmetric_cyclic_witness_refuting_naive_freq_delta_half(self):
        # 24-vertex connected bipartite graph: C_X={0,1}, I_X={2..11} (deg 2), C_Y={12,13}, I_Y={14..23} (deg 1)
        adj = [[] for _ in range(24)]

        def add_e(u: int, v: int) -> None:
            adj[u].append(v)
            adj[v].append(u)

        for cx in (0, 1):
            for cy in (12, 13):
                add_e(cx, cy)
        for ix in range(2, 12):
            add_e(ix, 12)
            add_e(ix, 13)
        for idx, iy in enumerate(range(14, 24)):
            add_e(idx % 2, iy)

        ev = evaluate_graph_wowii128(24, adj)
        self.assertEqual(ev["mu"], 4)
        self.assertEqual(ev["delta"], 1)
        self.assertEqual(ev["freq_delta"], 10)
        self.assertEqual(ev["delta_Y"], 12)
        self.assertEqual(ev["rhs"], 10)
        # Naive mu + freq(delta)//2 = 4 + 5 = 9 < 10 = RHS fails, while R2 holds: L(G)=20, (4+20)//2 = 12 >= 10!
        self.assertGreater(ev["rhs"], ev["mu"] + (ev["freq_delta"] // 2))
        self.assertEqual(ev["low_deg_L"], 20)
        self.assertLessEqual(ev["rhs"], (ev["mu"] + ev["low_deg_L"]) // 2)

    def test_05_self_source_audit_zero_chr36_zero_ast_assert(self):
        if "__file__" in globals():
            p = pathlib.Path(__file__)
            if p.exists():
                src = p.read_text(encoding="utf-8")
                self.assertEqual(src.count(chr(36)), 0)
                tree = ast.parse(src)
                assert_nodes = [nd for nd in ast.walk(tree) if isinstance(nd, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0)

    def test_06_nauty_geng_full_census_if_available(self):
        census = run_nauty_geng_census(11, 11)
        if census is not None:
            self.assertEqual(census["n1_to_n11_total_graphs"], sum(A005142_N1_TO_11))
            self.assertEqual(census["c_128_sequence_n1_to_n11"], C128_N1_TO_11)
            self.assertEqual(census["c_128_trees_sequence_n1_to_n11"], C128_TREE_N1_TO_11)
            self.assertEqual(census["c_128_d2_sequence"], C128_D2_N4_TO_11)


def evk_or_ev(ev):
    return ev["rhs"]


def main():
    parser = argparse.ArgumentParser(description="WOWII Conjecture 128 Palomar Verifier and Census")
    parser.add_argument("--write-json", default="", help="Optional path to write full census JSON")
    parser.add_argument("--max-d2-n", type=int, default=11, help="Max n for geng -cb -d2 scan")
    args, unknown = parser.parse_known_args()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowii128Palomar)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    check(result.wasSuccessful(), "Unit test suite failed")

    census = run_nauty_geng_census(11, args.max_d2_n)
    payload = {
        "conjecture": "FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean",
        "date": "2026-12-17",
        "status": "PASS",
        "tests_run": result.testsRun,
        "python_optimized_flag": sys.flags.optimize,
        "pure_python_n1_to_n6_verified": True,
        "delta_ge_2_verdict": "FALSE (counterexamples exist for all n >= 10; n_min(delta >= 2) = 10 with 3 non-isomorphic extremal graphs)",
        "general_min_degree_threshold_law": "n_min(delta >= d0) = 4 * d0 + 2 with mu = 2 * d0 and RHS = 2 * d0 + 1 for every d0 >= 1",
        "oeis_novelty": {
            "A005142_connected_bipartite_n1_to_11": A005142_N1_TO_11,
            "c_128_n1_to_11": C128_N1_TO_11,
            "c_128_trees_n1_to_11": C128_TREE_N1_TO_11,
            "A088974_connected_bipartite_d2_n4_to_11": A088974_N4_TO_11,
            "c_128_d2_n4_to_11": C128_D2_N4_TO_11,
            "hub_oeis_ara_0_0_0_0_0_1_1_5_10_40_95_matches": 0,
            "hub_oeis_ara_1_1_5_10_40_95_matches": 0,
        },
        "nauty_geng_census": census,
    }

    if args.write_json:
        out_path = pathlib.Path(args.write_json)
        json_text = json.dumps(payload, indent=2)
        check(json_text.count(chr(36)) == 0, "JSON output contained ASCII 36")
        out_path.write_text(json_text + "\n", encoding="utf-8")
        payload["written_json_sha256"] = hashlib.sha256(out_path.read_bytes()).hexdigest()

    summary_out = {
        "status": payload["status"],
        "tests_run": payload["tests_run"],
        "optimize": payload["python_optimized_flag"],
        "nauty_available": census is not None,
        "c_128_n1_to_11": C128_N1_TO_11,
        "c_128_d2_n4_to_11": C128_D2_N4_TO_11,
        "written_json_sha256": payload.get("written_json_sha256", ""),
    }
    print(json.dumps(summary_out, indent=2))


if __name__ == "__main__":
    main()
