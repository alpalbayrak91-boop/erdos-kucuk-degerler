#!/usr/bin/env python3
"""
Erdos 585 Conjectures 1 & 2 — COI=0 Dual-Method Independent Sharpness & Control Verifier.
Package: FLEX-202612112245-38E873 | Account: gugilokan7 | Date: 2026-12-14

Method A: Explicit 4-regular subgraph & structural property verification.
Method B: Pure-stdlib exact branch-and-bound + unit-propagation DFS over all
          nonempty vertex/edge subsets of K_2 v H (5 sharpness witnesses + 2 negative controls).
"""
import json
from itertools import combinations


def build_k2_join(n_h, edges_h):
    N = n_h + 2
    adj = [set() for _ in range(N)]
    adj[0].add(1)
    adj[1].add(0)
    for u in range(2, N):
        adj[0].add(u)
        adj[u].add(0)
        adj[1].add(u)
        adj[u].add(1)
    for u, v in edges_h:
        adj[u + 2].add(v + 2)
        adj[v + 2].add(u + 2)
    return N, adj


def method_a_check_explicit_4reg(N, adj, sub_edges):
    deg = [0] * N
    seen = set()
    for u, v in sub_edges:
        if u == v or v not in adj[u]:
            return False, deg
        e = (min(u, v), max(u, v))
        if e in seen:
            return False, deg
        seen.add(e)
        deg[u] += 1
        deg[v] += 1
    active = [v for v in range(N) if deg[v] > 0]
    return (len(active) > 0 and all(deg[v] == 4 for v in active)), deg


def method_b_exact_4reg_search(N, adj, max_nodes=250000):
    edges = [(u, v) for u in range(N) for v in adj[u] if u < v]
    m = len(edges)
    inc = [[] for _ in range(N)]
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx)
        inc[v].append(idx)

    nodes = [0]

    def propagate(vstate, estate):
        vstate = list(vstate)
        estate = list(estate)
        changed = True
        while changed:
            changed = False
            for idx, (u, v) in enumerate(edges):
                if estate[idx] == 1:
                    if vstate[u] == 0 or vstate[v] == 0:
                        return None
                    if vstate[u] == -1:
                        vstate[u] = 1
                        changed = True
                    if vstate[v] == -1:
                        vstate[v] = 1
                        changed = True
                elif estate[idx] == -1:
                    if vstate[u] == 0 or vstate[v] == 0:
                        estate[idx] = 0
                        changed = True
            for v in range(N):
                in_e = 0
                und_e = []
                for idx in inc[v]:
                    if estate[idx] == 1:
                        in_e += 1
                    elif estate[idx] == -1:
                        und_e.append(idx)
                if vstate[v] == 0:
                    if in_e > 0:
                        return None
                elif vstate[v] == 1:
                    if in_e > 4 or in_e + len(und_e) < 4:
                        return None
                    if in_e == 4 and und_e:
                        for idx in und_e:
                            estate[idx] = 0
                        changed = True
                    elif in_e + len(und_e) == 4 and und_e:
                        for idx in und_e:
                            estate[idx] = 1
                        changed = True
                else:
                    if in_e > 0:
                        vstate[v] = 1
                        changed = True
                    elif len(und_e) < 4:
                        vstate[v] = 0
                        changed = True
        return vstate, estate

    def dfs(vstate, estate):
        nodes[0] += 1
        if nodes[0] > max_nodes:
            return "TIMEOUT"
        res = propagate(vstate, estate)
        if res is None:
            return None
        vstate, estate = res

        best_e = None
        best_score = 999
        for v in range(N):
            if vstate[v] == 1:
                in_e = sum(1 for idx in inc[v] if estate[idx] == 1)
                und = [idx for idx in inc[v] if estate[idx] == -1]
                if und:
                    slack = len(und) - (4 - in_e)
                    if slack < best_score:
                        best_score = slack
                        best_e = und[0]
        if best_e is not None:
            for val in (1, 0):
                ne = list(estate)
                ne[best_e] = val
                r = dfs(vstate, ne)
                if r is not None:
                    return r
            return None

        if any(vs == 1 for vs in vstate):
            chosen_v = [v for v in range(N) if vstate[v] == 1]
            chosen_e = [edges[i] for i in range(m) if estate[i] == 1]
            return (chosen_v, chosen_e)

        und_v = [v for v in range(N) if vstate[v] == -1]
        if not und_v:
            return None
        v = und_v[0]
        for val in (1, 0):
            nv = list(vstate)
            nv[v] = val
            r = dfs(nv, estate)
            if r is not None:
                return r
        return None

    r = dfs([-1] * N, [-1] * m)
    if r == "TIMEOUT":
        return {"status": "TIMEOUT", "nodes": nodes[0]}
    if r is None:
        return {"status": "UNSAT", "nodes": nodes[0]}
    return {"status": "SAT", "num_verts": len(r[0]), "num_edges": len(r[1]), "nodes": nodes[0]}


def check_graph_props_general(n_h, edges_h):
    adj_h = [set() for _ in range(n_h)]
    for u, v in edges_h:
        adj_h[u].add(v)
        adj_h[v].add(u)
    tri_free = True
    for u, v, w in combinations(range(n_h), 3):
        if v in adj_h[u] and w in adj_h[v] and w in adj_h[u]:
            tri_free = False
            break
    max_excess_2t5 = -999
    max_excess_2t4 = -999
    for t in range(4, n_h + 1):
        for S in combinations(range(n_h), t):
            Sset = set(S)
            ec = sum(1 for u, v in edges_h if u in Sset and v in Sset)
            max_excess_2t5 = max(max_excess_2t5, ec - (2 * t - 5))
            max_excess_2t4 = max(max_excess_2t4, ec - (2 * t - 4))
    return {
        "triangle_free": tri_free,
        "max_e_minus_2t5": max_excess_2t5,
        "max_e_minus_2t4": max_excess_2t4,
    }


def check_bipartite_props(a, b, blocks):
    c4_free = True
    for b1, b2 in combinations(range(b), 2):
        if len(set(blocks[b1]) & set(blocks[b2])) >= 2:
            c4_free = False
            break
    max_deg_b = max(len(bl) for bl in blocks)
    deg_a = [0] * a
    for bl in blocks:
        for x in bl:
            deg_a[x] += 1
    return {
        "a": a,
        "b": b,
        "N_join": a + b + 2,
        "c4_free": c4_free,
        "max_deg_b": max_deg_b,
        "deg_a": deg_a,
        "deg_b": [len(bl) for bl in blocks],
    }


def main():
    c4_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    N_c4, adj_c4 = build_k2_join(4, c4_edges)
    c4_expl = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (4, 5), (5, 2)]

    k3_edges = [(0, 1), (1, 2), (2, 0)]
    N_k3, adj_k3 = build_k2_join(3, k3_edges)
    k3_expl = [(u, v) for u in range(5) for v in range(u + 1, 5)]

    blocks_k33 = [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
    k33_edges = [(x, 3 + y) for y, bl in enumerate(blocks_k33) for x in bl]
    N_k33, adj_k33 = build_k2_join(6, k33_edges)
    k33_expl = (
        [(0, 1)]
        + [(0, 2 + a) for a in range(3)]
        + [(1, 5 + b) for b in range(3)]
        + [(2 + a, 5 + b) for a in range(3) for b in range(3)]
    )

    blocks_w1 = [
        [1, 4, 7, 10], [0, 4, 5, 6], [3, 4, 9, 11], [0, 1, 2, 3],
        [1, 5, 8, 11], [3, 6, 8, 10], [2, 5, 9, 10], [0, 7, 8, 9],
        [2, 6, 7, 11], [2, 4, 8], [1, 6, 9],
    ]
    w1_edges = [(x, 12 + y) for y, bl in enumerate(blocks_w1) for x in bl]
    N_w1, adj_w1 = build_k2_join(23, w1_edges)
    w1_expl = (
        [(0, 2 + a) for a in [0, 3, 5, 7]]
        + [(1, 2 + a) for a in [10, 11]]
        + [(1, 14 + b) for b in [9, 10]]
        + [(2 + x, 14 + y) for y, bl in enumerate(blocks_w1) for x in bl]
    )

    blocks_w2 = [
        [1, 4, 7, 10], [0, 4, 5, 6], [3, 4, 9], [2, 4, 8],
        [0, 1, 2, 3], [1, 6, 9], [1, 5, 8], [3, 6, 8, 10],
        [2, 5, 9, 10], [0, 7, 8, 9], [2, 6, 7], [3, 5, 7],
    ]
    w2_edges = [(x, 11 + y) for y, bl in enumerate(blocks_w2) for x in bl]
    N_w2, adj_w2 = build_k2_join(23, w2_edges)
    w2_expl = (
        [(0, 2 + a) for a in [0, 10]]
        + [(0, 13 + b) for b in [2, 3]]
        + [(1, 13 + b) for b in [5, 6, 10, 11]]
        + [(2 + x, 13 + y) for y, bl in enumerate(blocks_w2) for x in bl]
    )

    pet_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    N_pet, adj_pet = build_k2_join(10, pet_edges)

    blocks_fano = [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]
    fano_edges = [(x, 7 + y) for y, bl in enumerate(blocks_fano) for x in bl]
    N_fano, adj_fano = build_k2_join(14, fano_edges)

    report = {
        "witnesses": {
            "W_C4": {
                "props": check_graph_props_general(4, c4_edges),
                "method_a_explicit_4reg": method_a_check_explicit_4reg(N_c4, adj_c4, c4_expl)[0],
                "method_b_exact_dfs": method_b_exact_4reg_search(N_c4, adj_c4),
            },
            "W_K3": {
                "props": check_graph_props_general(3, k3_edges),
                "method_a_explicit_4reg": method_a_check_explicit_4reg(N_k3, adj_k3, k3_expl)[0],
                "method_b_exact_dfs": method_b_exact_4reg_search(N_k3, adj_k3),
            },
            "W_K33": {
                "props": check_bipartite_props(3, 3, blocks_k33),
                "method_a_explicit_4reg": method_a_check_explicit_4reg(N_k33, adj_k33, k33_expl)[0],
                "method_b_exact_dfs": method_b_exact_4reg_search(N_k33, adj_k33),
            },
            "W1_PG23_a12_b11": {
                "props": check_bipartite_props(12, 11, blocks_w1),
                "method_a_explicit_4reg": method_a_check_explicit_4reg(N_w1, adj_w1, w1_expl)[0],
                "method_b_exact_dfs": method_b_exact_4reg_search(N_w1, adj_w1),
            },
            "W2_PG23_a11_b12": {
                "props": check_bipartite_props(11, 12, blocks_w2),
                "method_a_explicit_4reg": method_a_check_explicit_4reg(N_w2, adj_w2, w2_expl)[0],
                "method_b_exact_dfs": method_b_exact_4reg_search(N_w2, adj_w2),
            },
        },
        "negative_controls": {
            "Petersen_10_15": {
                "props": check_graph_props_general(10, pet_edges),
                "method_b_exact_dfs": method_b_exact_4reg_search(N_pet, adj_pet),
            },
            "Fano_STS7": {
                "props": check_bipartite_props(7, 7, blocks_fano),
                "method_b_exact_dfs": method_b_exact_4reg_search(N_fano, adj_fano),
            },
        },
    }
    assert all(w["method_a_explicit_4reg"] and w["method_b_exact_dfs"]["status"] == "SAT" for w in report["witnesses"].values())
    assert all(c["method_b_exact_dfs"]["status"] == "UNSAT" for c in report["negative_controls"].values())
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
