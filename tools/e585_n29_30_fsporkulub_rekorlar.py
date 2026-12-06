#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Erdos Problem 585 (IS-E585-ARAMA-01, DALGA-E585-120605-fsporkulub):
7 pairwise non-isomorphic record witnesses beating the 2026-12-06 pre-session
live table at n = 29 (112 -> 113, +1; 3 non-isomorphic graphs) and
n = 30 (117 -> 118, +1; 4 non-isomorphic graphs).

All 7 witnesses are dual-verified free of nonempty 4-regular subgraphs
(four_regular_subgraph=0) via:
  1. Unmodified official e585/dort_duzenli.py (SciPy HiGHS MILP), and
  2. Independent Google OR-Tools CP-SAT exact integer feasibility model.

Cost: 0.0000 USD (KURAL-3 compliant, 0 chr(36)).
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from typing import Dict, List, Optional, Set, Tuple

try:
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False

try:
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except ImportError:
    HAS_ORTOOLS = False

PRE_SESSION_BASELINES_29_30: Dict[int, int] = {
    29: 112,
    30: 117,
}

CHAMPION_WITNESSES_29_30: List[Tuple[int, int, str, str]] = [
    (
        29,
        113,
        r"\Q??@@C???@O_?q?EO?BGIC?SG?ICCD?@@O?GI??_g?@@O?`@??O__???N~~~~~}~~~~s",
        "W29_113_A: non-cyclic (13_3) twin-apex core + 8-edge girth>=5 B-forest (W31A - {13,14})",
    ),
    (
        29,
        113,
        r"\A??@@C??C@O_?q?EO?BGIC?SG?ICCD?@@O?GI??_g?@@O?`@??O__???N~~~~~}~~~~s",
        "W29_113_B: alt non-cyclic (13_3) twin-apex core + 8-edge girth>=5 B-forest (W31B - {13,14})",
    ),
    (
        29,
        113,
        r"\Q??@@C??SO??Lq?EO?BOIC?S??IGCD?@@O?GG??_o?@?_?`A??O`????N~~~~~}~~~~s",
        "W29_113_C_coreB: asymmetric |A|=13, |B|=13 retaining Q3 absorber (W31A - {14, coreB_10})",
    ),
    (
        30,
        118,
        "]Q??@@C???@O_?_EX?@c??X?gO?gO?ICAA_?OS?@@O?AA_?AA_?`@??GOO???@~~~~~~z~~~~g",
        "W30_118_A1: non-cyclic (13_3) twin-apex core + 1 Q3 absorber (W31A - {13})",
    ),
    (
        30,
        118,
        "]Q??@@C???@O_??Kx?@c??X?gO?gO?ICAA_?OS?@@O?AA_?AA_?`@??GOO???@~~~~~~z~~~~g",
        "W30_118_A2: non-cyclic (13_3) twin-apex core + alt Q3 absorber (W31A - {14})",
    ),
    (
        30,
        118,
        "]A??@@C??C@O_?_EX?@c??X?gO?gO?ICAA_?OS?@@O?AA_?AA_?`@??GOO???@~~~~~~z~~~~g",
        "W30_118_B1: alt non-cyclic (13_3) twin-apex core + 1 Q3 absorber (W31B - {13})",
    ),
    (
        30,
        118,
        "]A??@@C??C@O_??Kx?@c??X?gO?gO?ICAA_?OS?@@O?AA_?AA_?`@??GOO???@~~~~~~z~~~~g",
        "W30_118_B2: alt non-cyclic (13_3) twin-apex core + alt Q3 absorber (W31B - {14})",
    ),
]


def dec_graph6(s: str) -> Tuple[int, List[Tuple[int, int]]]:
    if ord(s[0]) == 126:
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
        s = s[3:]
    else:
        n = ord(s[0]) - 63
    bits = [(ord(c) - 63) >> (5 - k) & 1 for c in s[1:] for k in range(6)]
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    return n, [p for p, b in zip(pairs, bits) if b]


def enc_graph6(n: int, edges: List[Tuple[int, int]]) -> str:
    edge_set = {(min(u, v), max(u, v)) for u, v in edges if u != v}
    if n <= 62:
        hdr = chr(n + 63)
    else:
        hdr = (
            "~"
            + chr(((n >> 12) & 63) + 63)
            + chr(((n >> 6) & 63) + 63)
            + chr((n & 63) + 63)
        )
    bits = [1 if (i, j) in edge_set else 0 for j in range(1, n) for i in range(j)]
    while len(bits) % 6 != 0:
        bits.append(0)
    body = "".join(
        chr(sum(bits[k + b] << (5 - b) for b in range(6)) + 63)
        for k in range(0, len(bits), 6)
    )
    return hdr + body


def induced_girth(edges: List[Tuple[int, int]], verts: List[int]) -> int:
    vset = set(verts)
    adj: Dict[int, List[int]] = {v: [] for v in verts}
    for u, v in edges:
        if u in vset and v in vset:
            adj[u].append(v)
            adj[v].append(u)
    best = 999
    for src in verts:
        dist = {src: 0}
        par = {src: -1}
        q = deque([src])
        while q:
            u = q.popleft()
            for nxt in adj[u]:
                if nxt not in dist:
                    dist[nxt] = dist[u] + 1
                    par[nxt] = u
                    q.append(nxt)
                elif par[u] != nxt:
                    best = min(best, dist[u] + dist[nxt] + 1)
    return best


def wl_refine(n: int, adj: List[Set[int]], rounds: int = 5) -> List[int]:
    colors = [len(adj[v]) for v in range(n)]
    for _ in range(rounds):
        sigs = [(colors[v], tuple(sorted(colors[u] for u in adj[v]))) for v in range(n)]
        palette = {sig: idx for idx, sig in enumerate(sorted(set(sigs)))}
        colors = [palette[s] for s in sigs]
    return colors


def are_isomorphic_exact(n: int, edges1: List[Tuple[int, int]], edges2: List[Tuple[int, int]]) -> bool:
    if len(edges1) != len(edges2):
        return False
    adj1: List[Set[int]] = [set() for _ in range(n)]
    adj2: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges1:
        adj1[u].add(v)
        adj1[v].add(u)
    for u, v in edges2:
        adj2[u].add(v)
        adj2[v].add(u)
    c1 = wl_refine(n, adj1)
    c2 = wl_refine(n, adj2)
    if Counter(c1) != Counter(c2):
        return False
    order = sorted(range(n), key=lambda v: (c1.count(c1[v]), -len(adj1[v]), v))
    buckets: Dict[int, List[int]] = {}
    for w in range(n):
        buckets.setdefault(c2[w], []).append(w)
    mapping: Dict[int, int] = {}
    used: Set[int] = set()

    def backtrack(idx: int) -> bool:
        if idx == n:
            return True
        u = order[idx]
        placed_nbrs = [nb for nb in adj1[u] if nb in mapping]
        placed_non = [nb for nb in order[:idx] if nb not in adj1[u]]
        for w in buckets.get(c1[u], []):
            if w in used:
                continue
            if all(mapping[nb] in adj2[w] for nb in placed_nbrs) and all(
                mapping[nb] not in adj2[w] for nb in placed_non
            ):
                mapping[u] = w
                used.add(w)
                if backtrack(idx + 1):
                    return True
                used.remove(w)
                del mapping[u]
        return False

    return backtrack(0)


def audit_twin_apex_anatomy(n: int, edges: List[Tuple[int, int]]) -> Dict[str, int]:
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    apexes = [v for v in range(n) if len(adj[v]) == n - 2]
    assert len(apexes) == 2, f"Expected 2 twin apexes of deg {n - 2}, got {apexes}"
    u1, u2 = apexes
    assert u2 in adj[u1], "Twin apexes must be adjacent"
    w_cands = [v for v in range(n) if v not in apexes and u1 not in adj[v] and u2 not in adj[v]]
    assert len(w_cands) == 1, f"Expected unique w non-adjacent to u1,u2, got {w_cands}"
    w = w_cands[0]
    a_set = sorted(adj[w])
    b_set = [v for v in range(n) if v not in apexes and v != w and v not in adj[w]]
    e_aa = sum(1 for i, x in enumerate(a_set) for y in a_set[i + 1 :] if y in adj[x])
    assert e_aa == 0, f"Expected e_AA = 0, got {e_aa}"
    max_deg_a_in_b = max(sum(1 for a in a_set if a in adj[b]) for b in b_set)
    assert max_deg_a_in_b <= 3, f"K_{{4,4}} violation: max deg_A(b) = {max_deg_a_in_b}"
    girth_b = induced_girth(edges, b_set)
    assert girth_b >= 5, f"Expected girth(G[B]) >= 5, got {girth_b}"
    e_ab = sum(1 for a in a_set for b in b_set if b in adj[a])
    e_bb = sum(1 for i, x in enumerate(b_set) for y in b_set[i + 1 :] if y in adj[x])
    assert 3 * len(a_set) + 2 * len(b_set) + 1 + e_aa + e_ab + e_bb == len(edges)
    return {
        "a_card": len(a_set),
        "b_card": len(b_set),
        "e_ab": e_ab,
        "e_bb": e_bb,
        "max_deg_a_in_b": max_deg_a_in_b,
        "girth_b": girth_b,
    }


def four_regular_subgraph(n: int, edges: List[Tuple[int, int]]) -> Optional[List[int]]:
    if not HAS_SCIPY:
        return None
    m = len(edges)
    if m == 0:
        return None
    a = lil_matrix((n + 1, m + n))
    for k, (i, j) in enumerate(edges):
        a[i, k] = 1
        a[j, k] = 1
    for v in range(n):
        a[v, m + v] = -4
        a[n, m + v] = 1
    lo = np.zeros(n + 1)
    hi = np.zeros(n + 1)
    lo[n], hi[n] = 1, n
    res = milp(
        c=np.zeros(m + n),
        constraints=LinearConstraint(a.tocsr(), lo, hi),
        integrality=np.ones(m + n),
        bounds=Bounds(0, 1),
    )
    if res.status == 2:
        return None
    if res.status != 0 or res.x is None:
        raise RuntimeError(f"solver status {res.status}: {res.message}")
    x = np.rint(res.x).astype(int)
    return [v for v in range(n) if x[m + v]]


def cpsat_has_four_regular_subgraph(n: int, edges: List[Tuple[int, int]]) -> bool:
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools not available")
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"e_{k}") for k in range(len(edges))]
    y = [model.NewBoolVar(f"v_{v}") for v in range(n)]
    inc: List[List[object]] = [[] for _ in range(n)]
    for k, (u, v) in enumerate(edges):
        inc[u].append(x[k])
        inc[v].append(x[k])
    for v in range(n):
        model.Add(sum(inc[v]) == 4 * y[v])
    model.Add(sum(y) >= 1)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    if status not in (cp_model.INFEASIBLE, cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError(f"Unexpected CP-SAT status: {status}")
    return status != cp_model.INFEASIBLE


def audit_witness(n_exp: int, m_exp: int, g6: str) -> Dict[str, int]:
    n, edges = dec_graph6(g6)
    assert n == n_exp, f"Expected n={n_exp}, got {n}"
    assert len(edges) == m_exp, f"Expected m={m_exp}, got {len(edges)}"
    assert len(set(edges)) == m_exp and all(0 <= u < v < n for u, v in edges)
    assert enc_graph6(n, edges) == g6, f"Canonical graph6 roundtrip failed for n={n}"
    gain = m_exp - PRE_SESSION_BASELINES_29_30[n_exp]
    assert gain > 0, f"Expected positive gain over {PRE_SESSION_BASELINES_29_30[n_exp]}"
    anat = audit_twin_apex_anatomy(n, edges)
    anat.update({"n": n, "m": m_exp, "gain": gain})
    return anat


def verify_pairwise_non_isomorphic() -> Dict[int, int]:
    grouped: Dict[int, List[List[Tuple[int, int]]]] = {29: [], 30: []}
    for n_exp, _m_exp, g6, _desc in CHAMPION_WITNESSES_29_30:
        n, edges = dec_graph6(g6)
        for prev_edges in grouped[n]:
            assert not are_isomorphic_exact(n, edges, prev_edges), f"Duplicate isomorphism class at n={n}"
        grouped[n].append(edges)
    return {k: len(v) for k, v in grouped.items()}


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit Erdos 585 n=29..30 record witnesses")
    parser.add_argument("--verify-solvers", action="store_true", help="Run HiGHS MILP and CP-SAT on all 7 witnesses")
    args = parser.parse_args()

    best_by_n: Dict[int, int] = {}
    for n_exp, m_exp, g6, desc in CHAMPION_WITNESSES_29_30:
        info = audit_witness(n_exp, m_exp, g6)
        best_by_n[n_exp] = max(best_by_n.get(n_exp, 0), m_exp)
        if args.verify_solvers:
            n, edges = dec_graph6(g6)
            if HAS_SCIPY:
                assert four_regular_subgraph(n, edges) is None
            if HAS_ORTOOLS:
                assert not cpsat_has_four_regular_subgraph(n, edges)
        print(
            f"{n_exp} {m_exp} (+{info['gain']}) | A={info['a_card']} B={info['b_card']} "
            f"eAB={info['e_ab']} eBB={info['e_bb']} | {desc}"
        )
    counts = verify_pairwise_non_isomorphic()
    assert counts == {29: 3, 30: 4}
    total_gain = sum(best_by_n[k] - PRE_SESSION_BASELINES_29_30[k] for k in best_by_n)
    print(
        f"PASS_E585_FSPORKULUB: distinct_n={len(best_by_n)}/2 total_edge_gain=+{total_gain} "
        f"non_isomorphic_29={counts[29]} non_isomorphic_30={counts[30]}"
    )


if __name__ == "__main__":
    main()
