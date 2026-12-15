#!/usr/bin/env python3
"""
Erdos 585 - IS-E585-ONSAV-KARSI-01-BIPARTITE & (u, d) Hub Phase Transition Audit
Package: FLEX-202612120515-387E05 (KONU-10-DISIPLINLERARASI-BILIM)

Zero-dependency pure-Python stdlib core + optional SciPy HiGHS MILP cross-check
(runs in < 1s in AlpLab hub_sandbox_python and full SciPy environments).
"""

from itertools import combinations
import json
import unittest

try:
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False


class SimpleGraph:
    def __init__(self, n: int = 0):
        self.n = n
        self.adj = [set() for _ in range(n)]

    def add_edge(self, u: int, v: int):
        if u != v:
            self.adj[u].add(v)
            self.adj[v].add(u)

    def edges(self):
        return [(u, v) for u in range(self.n) for v in sorted(self.adj[u]) if u < v]

    def degree(self, u: int) -> int:
        return len(self.adj[u])

    def has_edge(self, u: int, v: int) -> bool:
        return v in self.adj[u]

    def copy_without(self, removed):
        rem = set(removed)
        kept = [i for i in range(self.n) if i not in rem]
        mp = {old: new for new, old in enumerate(kept)}
        G2 = SimpleGraph(len(kept))
        for u in kept:
            for v in self.adj[u]:
                if v in mp and u < v:
                    G2.add_edge(mp[u], mp[v])
        return G2


def to_g6(G: SimpleGraph) -> str:
    n = G.n
    assert 0 <= n <= 62
    out = [chr(n + 63)]
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if G.has_edge(i, j) else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k : k + 6]:
            val = (val << 1) | b
        out.append(chr(val + 63))
    return "".join(out)


def is_c4_free_bipartite(G: SimpleGraph, a: int) -> bool:
    for u, v in G.edges():
        if not ((u < a and v >= a) or (u >= a and v < a)):
            return False
    seen = set()
    for b in range(a, G.n):
        nbrs = sorted(G.adj[b])
        for x, y in combinations(nbrs, 2):
            if (x, y) in seen:
                return False
            seen.add((x, y))
    return True


def join_hubs(H: SimpleGraph, u: int, clique: bool = True) -> SimpleGraph:
    G = SimpleGraph(H.n + u)
    for x, y in H.edges():
        G.add_edge(x, y)
    for h in range(H.n, H.n + u):
        for i in range(H.n):
            G.add_edge(h, i)
    if clique:
        for h1, h2 in combinations(range(H.n, H.n + u), 2):
            G.add_edge(h1, h2)
    return G


def verify_4reg_subgraph(G: SimpleGraph, sel_v, sel_e) -> bool:
    if len(sel_v) < 5:
        return False
    vset = set(sel_v)
    deg = {v: 0 for v in sel_v}
    seen_e = set()
    for u, v in sel_e:
        if u == v or u not in vset or v not in vset or not G.has_edge(u, v):
            return False
        key = (u, v) if u < v else (v, u)
        if key in seen_e:
            return False
        seen_e.add(key)
        deg[u] += 1
        deg[v] += 1
    return all(d == 4 for d in deg.values())


def has_4reg_highs(G: SimpleGraph):
    if not HAS_SCIPY:
        return "NO_SCIPY"
    edges = G.edges()
    n, m = G.n, len(edges)
    if n < 5 or m < 10:
        return None
    nvars = n + m
    nrows = 1 + n + 2 * m
    M = lil_matrix((nrows, nvars))
    lb = np.zeros(nrows)
    ub = np.zeros(nrows)
    for i in range(n):
        M[0, i] = 1.0
    lb[0], ub[0] = 5.0, float(n)
    for e_i, (u, v) in enumerate(edges):
        M[1 + u, n + e_i] = 1.0
        M[1 + v, n + e_i] = 1.0
    for i in range(n):
        M[1 + i, i] = -4.0
    r = 1 + n
    for e_i, (u, v) in enumerate(edges):
        M[r, n + e_i] = 1.0; M[r, u] = -1.0; lb[r] = -1.0; ub[r] = 0.0; r += 1
        M[r, n + e_i] = 1.0; M[r, v] = -1.0; lb[r] = -1.0; ub[r] = 0.0; r += 1
    c = np.zeros(nvars)
    c[:n] = 1.0
    res = milp(
        c=c, integrality=np.ones(nvars), bounds=Bounds(0, 1),
        constraints=LinearConstraint(M.tocsc(), lb, ub),
    )
    if res.status == 0 and res.x is not None:
        sel_v = [i for i in range(n) if res.x[i] > 0.5]
        sel_e = [edges[e_i] for e_i in range(m) if res.x[n + e_i] > 0.5]
        assert verify_4reg_subgraph(G, sel_v, sel_e)
        return sel_v, sel_e
    return None


def has_4reg_backtrack(G: SimpleGraph):
    """Independent pure-Python exact branch-and-bound solver (zero external libs)."""
    active = set(range(G.n))
    while True:
        low = [v for v in active if sum(1 for u in G.adj[v] if u in active) < 4]
        if not low:
            break
        active.difference_update(low)
    if len(active) < 5:
        return None
    nodes = sorted(active)
    edges = [(u, v) for u in nodes for v in sorted(G.adj[u]) if u < v and v in active]
    deg_rem = {v: sum(1 for u in G.adj[v] if u in active) for v in nodes}
    if all(d == 4 for d in deg_rem.values()):
        assert verify_4reg_subgraph(G, nodes, edges)
        return nodes, edges
    deg_cur = {v: 0 for v in nodes}
    chosen = []
    m = len(edges)

    def dfs(e_idx: int):
        if e_idx == m:
            act = [v for v in nodes if deg_cur[v] > 0]
            if len(act) >= 5 and all(deg_cur[v] == 4 for v in act):
                return act, list(chosen)
            return None
        u, v = edges[e_idx]
        deg_rem[u] -= 1
        deg_rem[v] -= 1
        if deg_cur[u] < 4 and deg_cur[v] < 4:
            deg_cur[u] += 1
            deg_cur[v] += 1
            chosen.append((u, v))
            if deg_cur[u] + deg_rem[u] >= 4 and deg_cur[v] + deg_rem[v] >= 4:
                res = dfs(e_idx + 1)
                if res is not None:
                    return res
            chosen.pop()
            deg_cur[u] -= 1
            deg_cur[v] -= 1
        ok_u = (deg_cur[u] == 0) or (deg_cur[u] + deg_rem[u] >= 4)
        ok_v = (deg_cur[v] == 0) or (deg_cur[v] + deg_rem[v] >= 4)
        if ok_u and ok_v:
            res = dfs(e_idx + 1)
            if res is not None:
                return res
        deg_rem[u] += 1
        deg_rem[v] += 1
        return None

    res = dfs(0)
    if res is not None:
        assert verify_4reg_subgraph(G, res[0], res[1])
    return res


def cycle_graph(k: int) -> SimpleGraph:
    G = SimpleGraph(k)
    for i in range(k):
        G.add_edge(i, (i + 1) % k)
    return G


def complete_bipartite(a: int, b: int) -> SimpleGraph:
    G = SimpleGraph(a + b)
    for i in range(a):
        for j in range(b):
            G.add_edge(i, a + j)
    return G


def build_pg23() -> SimpleGraph:
    pts, seen = [], set()
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if (x, y, z) == (0, 0, 0):
                    continue
                for c in (x, y, z):
                    if c != 0:
                        inv = 1 if c == 1 else 2
                        p = ((x * inv) % 3, (y * inv) % 3, (z * inv) % 3)
                        break
                if p not in seen:
                    seen.add(p)
                    pts.append(p)
    G = SimpleGraph(26)
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % 3 == 0:
                G.add_edge(i, 13 + j)
    return G


def build_sts7() -> SimpleGraph:
    triples = [
        (0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6),
        (4, 5, 0), (5, 6, 1), (6, 0, 2),
    ]
    G = SimpleGraph(14)
    for j, t in enumerate(triples):
        for i in t:
            G.add_edge(i, 7 + j)
    return G


def build_ag23() -> SimpleGraph:
    pts = [(x, y) for x in range(3) for y in range(3)]
    pt_idx = {p: i for i, p in enumerate(pts)}
    lines = [[(c, y) for y in range(3)] for c in range(3)]
    for m in range(3):
        for b in range(3):
            lines.append([(x, (m * x + b) % 3) for x in range(3)])
    G = SimpleGraph(21)
    for j, ln in enumerate(lines):
        for p in ln:
            G.add_edge(pt_idx[p], 9 + j)
    return G


def construct_spanning_4reg_from_pg23_deletion(H: SimpleGraph, u: int) -> tuple:
    J = join_hubs(H, u, clique=True) if u > 0 else H
    sel_v = list(range(J.n))
    sel_e = list(H.edges())
    deficits = [4 - H.degree(i) for i in range(H.n)]
    if u == 0:
        assert all(d == 0 for d in deficits)
    elif u == 1:
        hub = H.n
        for i, d in enumerate(deficits):
            assert d in (0, 1)
            if d == 1:
                sel_e.append((i, hub))
    elif u == 2:
        h0, h1 = H.n, H.n + 1
        d_h0, d_h1 = 0, 0
        for i, d in enumerate(deficits):
            if d == 2:
                sel_e.append((i, h0)); sel_e.append((i, h1))
                d_h0 += 1; d_h1 += 1
        for i, d in enumerate(deficits):
            if d == 1:
                if d_h0 < 4:
                    sel_e.append((i, h0)); d_h0 += 1
                else:
                    sel_e.append((i, h1)); d_h1 += 1
        if d_h0 == 3 and d_h1 == 3:
            sel_e.append((h0, h1))
    assert verify_4reg_subgraph(J, sel_v, sel_e)
    return J, sel_v, sel_e


def find_2k2_in_graph(H: SimpleGraph):
    edges = H.edges()
    for i, (u1, v1) in enumerate(edges):
        for u2, v2 in edges[i + 1 :]:
            if len({u1, v1, u2, v2}) == 4:
                return (u1, v1, u2, v2)
    return None


def enumerate_maximal_sts_packings(a: int):
    triples = list(combinations(range(a), 3))
    results, used = [], set()

    def dfs(idx, chosen):
        extended = False
        for i in range(idx, len(triples)):
            t = triples[i]
            p1, p2, p3 = (t[0], t[1]), (t[0], t[2]), (t[1], t[2])
            if p1 not in used and p2 not in used and p3 not in used:
                extended = True
                used.add(p1); used.add(p2); used.add(p3)
                chosen.append(t)
                dfs(i + 1, chosen)
                chosen.pop()
                used.remove(p1); used.remove(p2); used.remove(p3)
        if not extended:
            for t in triples:
                if (t[0], t[1]) not in used and (t[0], t[2]) not in used and (t[1], t[2]) not in used:
                    return
            blocks = list(chosen) + [(x, y) for x, y in combinations(range(a), 2) if (x, y) not in used]
            results.append(blocks)

    dfs(0, [])
    seen_sigs, graphs = set(), []
    for blocks in results:
        G = SimpleGraph(a + len(blocks))
        for j, blk in enumerate(blocks):
            for i in blk:
                G.add_edge(i, a + j)
        sig = (tuple(sorted(G.degree(i) for i in range(a))),
               tuple(sorted(G.degree(a + j) for j in range(len(blocks)))))
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            graphs.append(G)
    return graphs


def run_full_audit():
    report = {
        "has_scipy": HAS_SCIPY,
        "dd501e_cycles": [],
        "dd501e_k2r": [],
        "bipartite_scan": [],
        "phase_witnesses": [],
    }

    for k in range(4, 8):
        J = join_hubs(cycle_graph(k), 2, clique=True)
        r_bt = has_4reg_backtrack(J)
        r_hi = has_4reg_highs(J)
        report["dd501e_cycles"].append({
            "k": k, "N": J.n, "M": len(J.edges()), "J_g6": to_g6(J),
            "bt_4reg_n": None if r_bt is None else len(r_bt[0]),
            "highs_4reg_n": r_hi if isinstance(r_hi, str) else (None if r_hi is None else len(r_hi[0])),
        })

    for r in range(2, 6):
        H = complete_bipartite(2, r)
        J = join_hubs(H, 2, clique=True)
        r_bt = has_4reg_backtrack(J)
        r_hi = has_4reg_highs(J)
        report["dd501e_k2r"].append({
            "r": r, "N": J.n, "M": len(J.edges()), "H_g6": to_g6(H), "J_g6": to_g6(J),
            "bt_4reg_n": None if r_bt is None else len(r_bt[0]),
            "highs_4reg_n": r_hi if isinstance(r_hi, str) else (None if r_hi is None else len(r_hi[0])),
        })

    for a in range(3, 5):
        graphs = enumerate_maximal_sts_packings(a)
        k2_hits = sum(1 for H in graphs if has_4reg_backtrack(join_hubs(H, 2, clique=True)) is not None)
        i3_hits = sum(1 for H in graphs if find_2k2_in_graph(H) is not None)
        report["bipartite_scan"].append({
            "family": f"exhaustive_maximal_C4free_degB<=3_A={a}",
            "num_classes": len(graphs),
            "K2_join_4reg_hits_bt": k2_hits,
            "I3_join_2K2_hits": i3_hits,
        })

    for name, a_sz, builder in [("STS(7)_Fano", 7, build_sts7), ("AG(2,3)_STS(9)", 9, build_ag23)]:
        H = builder()
        assert is_c4_free_bipartite(H, a_sz)
        m2 = find_2k2_in_graph(H)
        assert m2 is not None
        J3i = join_hubs(H, 3, clique=False)
        h0, h1, h2 = H.n, H.n + 1, H.n + 2
        u1, v1, u2, v2 = m2
        sel_v = [u1, v1, u2, v2, h0, h1, h2]
        sel_e = [(u1, v1), (u2, v2)] + [(x, h) for x in (u1, v1, u2, v2) for h in (h0, h1, h2)]
        assert verify_4reg_subgraph(J3i, sel_v, sel_e)
        report["bipartite_scan"].append({
            "family": name, "a": a_sz, "b": H.n - a_sz, "H_g6": to_g6(H),
            "I3_join_4reg_n": 7, "I3_join_g6": to_g6(J3i),
        })

    PG = build_pg23()
    assert is_c4_free_bipartite(PG, 13)
    H_1pt = PG.copy_without([0])
    H_1ln = PG.copy_without([13])
    inc_lines = sorted(PG.adj[0])
    H_w1 = PG.copy_without([0, inc_lines[0], inc_lines[1]])
    inc_pts = sorted(PG.adj[13])
    H_w2 = PG.copy_without([13, inc_pts[0], inc_pts[1]])

    for label, u, d, H in [
        ("u0_d4_PG23", 0, 4, PG),
        ("u1_d4_PG23_minus_1pt", 1, 4, H_1pt),
        ("u1_d4_PG23_minus_1line", 1, 4, H_1ln),
        ("u2_d4_W1_PG23_minus_1pt_2inclines", 2, 4, H_w1),
        ("u2_d4_W2_PG23_minus_1line_2incpts", 2, 4, H_w2),
    ]:
        J, sel_v, sel_e = construct_spanning_4reg_from_pg23_deletion(H, u)
        report["phase_witnesses"].append({
            "label": label, "u": u, "d": d, "hub_mode": "K_u",
            "k_H": H.n, "N": J.n, "M": len(J.edges()),
            "H_g6": to_g6(H), "J_g6": to_g6(J),
            "certified_4reg_n": len(sel_v),
        })

    H_k2 = SimpleGraph(2); H_k2.add_edge(0, 1)
    H_2k2 = SimpleGraph(4); H_2k2.add_edge(0, 2); H_2k2.add_edge(1, 3)
    H_k1 = SimpleGraph(1)
    H_i4 = SimpleGraph(4)
    for label, u, d, clq, H in [
        ("u3_clique_d1_K2", 3, 1, True, H_k2),
        ("u3_indep_d1_2K2", 3, 1, False, H_2k2),
        ("u4_clique_d0_K1", 4, 0, True, H_k1),
        ("u4_indep_d0_I4", 4, 0, False, H_i4),
    ]:
        J = join_hubs(H, u, clique=clq)
        r_bt = has_4reg_backtrack(J)
        assert r_bt is not None
        report["phase_witnesses"].append({
            "label": label, "u": u, "d": d, "hub_mode": "K_u" if clq else "I_u",
            "k_H": H.n, "N": J.n, "M": len(J.edges()),
            "H_g6": to_g6(H), "J_g6": to_g6(J),
            "certified_4reg_n": len(r_bt[0]),
        })

    return report


class TestOnsav2BipartiteAudit(unittest.TestCase):
    def test_dd501e_cycle_false_positive(self):
        for k in (4, 5, 6, 7):
            J = join_hubs(cycle_graph(k), 2, clique=True)
            r_bt = has_4reg_backtrack(J)
            if k == 4:
                self.assertIsNotNone(r_bt)
            else:
                self.assertIsNone(r_bt)

    def test_dd501e_k2r_false_negative(self):
        for r in (2, 3, 4, 5):
            J = join_hubs(complete_bipartite(2, r), 2, clique=True)
            self.assertIsNotNone(has_4reg_backtrack(J))

    def test_pg23_u0_u1_u2_sharp_witnesses(self):
        PG = build_pg23()
        self.assertTrue(is_c4_free_bipartite(PG, 13))
        H_1pt = PG.copy_without([0])
        J1, v1, _ = construct_spanning_4reg_from_pg23_deletion(H_1pt, 1)
        self.assertEqual((H_1pt.n, J1.n, len(v1)), (25, 26, 26))
        inc_lines = sorted(PG.adj[0])
        H_w1 = PG.copy_without([0, inc_lines[0], inc_lines[1]])
        J2, v2, _ = construct_spanning_4reg_from_pg23_deletion(H_w1, 2)
        self.assertEqual((H_w1.n, J2.n, len(v2)), (23, 25, 25))

    def test_u3_and_u4_hub_phase_transition(self):
        H_k2 = SimpleGraph(2); H_k2.add_edge(0, 1)
        self.assertEqual(len(has_4reg_backtrack(join_hubs(H_k2, 3, True))[0]), 5)
        H_2k2 = SimpleGraph(4); H_2k2.add_edge(0, 2); H_2k2.add_edge(1, 3)
        self.assertEqual(len(has_4reg_backtrack(join_hubs(H_2k2, 3, False))[0]), 7)
        H_i4 = SimpleGraph(4)
        self.assertEqual(len(has_4reg_backtrack(join_hubs(H_i4, 4, False))[0]), 8)


if __name__ == "__main__":
    rep = run_full_audit()
    print(json.dumps(rep, indent=2))
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOnsav2BipartiteAudit)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
