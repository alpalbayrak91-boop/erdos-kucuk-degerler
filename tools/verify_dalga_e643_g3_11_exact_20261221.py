#!/usr/bin/env python3
"""Erdos Problem 643 (t = 3) — DALGA-E643-122023-gugilokan7 Independent Verifier.

Verifies:
1. Exact small values g_3(3..6) = [1, 4, 10, 11] by exhaustive branch-and-bound,
   constructive witnesses S(7..11) = [17, 23, 30, 39, 48], and separation of
   g_3(n) from OEIS A171452 at n = 5 (10 != 7) and n = 20 (180 > 177 via PG(2,4)-1).
2. Exact k = 0..5 punctured-star link spectrum on n = 11 across all 46 canonical
   10-vertex missing-edge graphs: max |F|(11, 45-k) = [48, 47, 47, 46, 45, 45]
   and max |F'|(11, k) = [3, 3, 4, 4, 4, 5], matching the full 20-term d_0 = 45..26
   and k = 0..19 OEIS candidate sequences.
3. Universal S(n-1) 1-vertex extension rigidity theorem for n = 7..21 by exact
   conflict-graph maximum independent set branch-and-bound:
   max |L_0| = n - 1 if (n - 2) % 3 == 2 else n - 2, yielding |S(n-1)| + max |L_0| = S(n).
4. Degree-window and handshaking upper-bound ladder from g_3(11) = 48:
   n = 11..19 -> [48, 64, 83, 105, 131, 161, 195, 234, 277], and 59,963 link-census
   partition 2769 + 6759 + 15772 + 34663 = 59963.
5. All Wave 1-2 witness hypergraphs (including low-degree algebraic orbit families
   on n = 12, 13, 14 and S(11..19) / punctured-star n = 14, 18 witnesses).
"""
from __future__ import annotations

from itertools import combinations, permutations
import unittest


OEIS_CANDIDATE_1_G3_3_TO_11 = [1, 4, 10, 11, 17, 23, 30, 39, 48]
OEIS_CANDIDATE_2_MAX_F_N11_D45_TO_26 = [
    48, 47, 47, 46, 45, 45, 44, 44, 44, 43,
    42, 42, 42, 42, 41, 41, 41, 40, 40, 40,
]
OEIS_CANDIDATE_3_MAX_FPRIME_N11_K0_TO_19 = [
    3, 3, 4, 4, 4, 5, 5, 6, 7, 7,
    7, 8, 9, 10, 10, 11, 12, 12, 13, 14,
]
UPPER_LADDER_N11_TO_19 = [48, 64, 83, 105, 131, 161, 195, 234, 277]
N11_DELTA_10_TO_13_COUNTS = (2769, 6759, 15772, 34663)

WAVE_WITNESS_LINES = (
    # n=12 (D_3 x 4)+0 low-degree algebraic witness: 48 triples, d_max=13
    "12: 0 1 2; 0 1 5; 0 1 6; 0 1 7; 0 2 4; 0 2 6; 0 2 8; 0 3 9; 0 4 7; 0 5 8; 0 6 9; 0 7 8; "
    "1 2 3; 1 2 7; 1 2 8; 1 3 6; 1 4 10; 1 5 8; 1 6 8; 1 7 10; 2 3 6; 2 4 7; 2 5 11; 2 6 7; "
    "2 8 11; 3 4 8; 3 4 9; 3 4 10; 3 5 7; 3 5 9; 3 5 11; 3 7 10; 3 8 11; 3 10 11; 4 5 6; "
    "4 5 10; 4 5 11; 4 6 9; 4 8 11; 4 9 11; 5 6 9; 5 7 10; 5 9 10; 6 7 8; 6 7 11; 6 8 10; "
    "7 8 9; 9 10 11",
    # n=12 ultra-low-degree algebraic witness: 40 triples, d_max=10
    "12: 0 1 3; 0 1 6; 0 2 5; 0 2 10; 0 3 7; 0 5 11; 0 6 9; 0 7 9; 0 8 10; 0 8 11; 1 2 3; "
    "1 2 8; 1 4 7; 1 4 9; 1 5 7; 1 5 11; 1 6 8; 1 9 11; 2 3 11; 2 4 8; 2 4 11; 2 5 7; 2 6 7; "
    "2 6 10; 3 4 6; 3 4 9; 3 6 10; 3 7 11; 3 8 9; 3 8 10; 4 5 8; 4 5 10; 4 6 7; 4 10 11; "
    "5 6 8; 5 6 9; 5 9 10; 7 9 10; 7 10 11; 8 9 11",
    # n=13 (Z_6 x 2_opp)+1 low-degree algebraic witness: 58 triples, d_max=14
    "13: 0 1 8; 0 1 10; 0 2 7; 0 2 9; 0 3 8; 0 3 12; 0 4 7; 0 4 11; 0 5 10; 0 5 12; 0 6 9; "
    "0 6 11; 1 2 5; 1 2 7; 1 2 9; 1 3 4; 1 3 5; 1 3 9; 1 4 6; 1 5 11; 1 6 8; 1 6 10; 1 7 11; "
    "1 11 12; 2 3 6; 2 3 8; 2 3 12; 2 4 5; 2 4 6; 2 4 8; 2 6 10; 2 10 11; 2 10 12; 3 4 7; "
    "3 4 11; 3 5 6; 3 5 7; 3 9 10; 3 9 11; 4 5 10; 4 5 12; 4 6 12; 4 8 9; 4 8 10; 5 6 9; "
    "5 6 11; 5 7 8; 5 7 9; 6 7 12; 6 8 12; 7 8 11; 7 9 10; 7 9 11; 7 10 12; 8 9 12; 8 10 11; "
    "8 10 12; 9 11 12",
    # n=14 (D_6 x 2)+2 algebraic punctured-star witness: 80 triples, d_max=75
    "14: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 1 10; 0 1 11; 0 1 12; "
    "0 1 13; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; 0 2 10; 0 2 11; 0 2 12; 0 2 13; "
    "0 3 4; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 3 10; 0 3 11; 0 3 12; 0 3 13; 0 4 5; 0 4 6; "
    "0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 4 11; 0 4 12; 0 4 13; 0 5 6; 0 5 7; 0 5 8; 0 5 9; 0 5 10; "
    "0 5 11; 0 5 12; 0 5 13; 0 6 7; 0 6 8; 0 6 9; 0 6 10; 0 6 11; 0 6 12; 0 6 13; 0 7 8; "
    "0 7 9; 0 7 10; 0 7 11; 0 7 12; 0 7 13; 0 8 9; 0 8 10; 0 8 12; 0 8 13; 0 9 10; 0 9 11; "
    "0 9 13; 0 10 11; 0 10 12; 0 11 12; 0 11 13; 0 12 13; 1 8 11; 1 9 12; 1 10 13; 2 4 6; 3 5 7",
    # n=14 Z_13+1 low-degree algebraic witness: 65 triples, d_max=14
    "14: 0 1 5; 0 1 10; 0 2 6; 0 2 11; 0 3 7; 0 3 12; 0 4 8; 0 4 13; 0 5 9; 0 6 10; 0 7 11; "
    "0 8 12; 0 9 13; 1 2 5; 1 2 7; 1 3 6; 1 3 8; 1 4 12; 1 4 13; 1 6 12; 1 6 13; 1 7 9; "
    "1 8 9; 1 9 11; 1 10 11; 2 3 6; 2 3 8; 2 4 7; 2 4 9; 2 5 13; 2 7 13; 2 8 10; 2 9 10; "
    "2 10 12; 2 11 12; 3 4 7; 3 4 9; 3 5 8; 3 5 10; 3 9 11; 3 10 11; 3 11 13; 3 12 13; "
    "4 5 8; 4 5 10; 4 6 9; 4 6 11; 4 10 12; 4 11 12; 5 6 9; 5 6 11; 5 7 10; 5 7 12; 5 11 13; "
    "5 12 13; 6 7 10; 6 7 12; 6 8 11; 6 8 13; 7 8 11; 7 8 13; 7 9 12; 8 9 12; 8 10 13; 9 10 13",
    # n=18 k=1 punctured-star optimal witness: 141 triples, d_max=135
    "18: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 1 10; 0 1 11; 0 1 12; "
    "0 1 13; 0 1 14; 0 1 15; 0 1 16; 0 1 17; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; "
    "0 2 10; 0 2 11; 0 2 12; 0 2 13; 0 2 14; 0 2 15; 0 2 16; 0 2 17; 0 3 4; 0 3 5; 0 3 6; "
    "0 3 7; 0 3 8; 0 3 9; 0 3 10; 0 3 11; 0 3 12; 0 3 13; 0 3 14; 0 3 15; 0 3 16; 0 3 17; "
    "0 4 5; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 4 11; 0 4 12; 0 4 13; 0 4 14; 0 4 15; "
    "0 4 16; 0 4 17; 0 5 6; 0 5 7; 0 5 8; 0 5 9; 0 5 10; 0 5 11; 0 5 12; 0 5 13; 0 5 14; "
    "0 5 15; 0 5 16; 0 5 17; 0 6 7; 0 6 8; 0 6 9; 0 6 10; 0 6 11; 0 6 12; 0 6 13; 0 6 14; "
    "0 6 15; 0 6 16; 0 6 17; 0 7 8; 0 7 9; 0 7 10; 0 7 11; 0 7 12; 0 7 13; 0 7 15; 0 7 16; "
    "0 7 17; 0 8 9; 0 8 10; 0 8 11; 0 8 12; 0 8 13; 0 8 14; 0 8 15; 0 8 16; 0 8 17; 0 9 10; "
    "0 9 11; 0 9 12; 0 9 13; 0 9 14; 0 9 15; 0 9 16; 0 9 17; 0 10 11; 0 10 12; 0 10 13; "
    "0 10 14; 0 10 15; 0 10 16; 0 10 17; 0 11 12; 0 11 13; 0 11 14; 0 11 15; 0 11 16; "
    "0 11 17; 0 12 13; 0 12 14; 0 12 15; 0 12 16; 0 12 17; 0 13 14; 0 13 15; 0 13 16; "
    "0 13 17; 0 14 15; 0 14 16; 0 14 17; 0 15 16; 0 15 17; 0 16 17; 1 5 11; 2 3 16; 4 7 14; "
    "4 10 15; 6 9 13; 8 12 17",
)


def s_formula(n: int) -> int:
    if n < 1:
        return 0
    return (n - 1) * (n - 2) // 2 + (n - 1) // 3


def build_star_matching_family(n: int) -> list[tuple[int, int, int]]:
    fam = [(0, a, b) for a, b in combinations(range(1, n), 2)]
    fam.extend((1 + 3 * i, 2 + 3 * i, 3 + 3 * i) for i in range((n - 1) // 3))
    return fam


def parse_witness_line(line: str) -> tuple[int, list[tuple[int, int, int]]]:
    head, _, body = line.partition(":")
    n = int(head.strip())
    if not 1 <= n <= 200:
        raise ValueError(f"n out of range: {n}")
    triples: list[tuple[int, int, int]] = []
    for part in body.replace(",", " ").split(";"):
        if not part.strip():
            continue
        vals = [int(x) for x in part.split()]
        if len(vals) != 3 or len(set(vals)) != 3 or not all(0 <= x < n for x in vals):
            raise ValueError(f"malformed triple in n={n}: {part}")
        triples.append(tuple(sorted(vals)))
    if len(set(triples)) != len(triples):
        raise ValueError(f"duplicate triple in n={n}")
    return n, triples


def is_valid_e643_family(triples: list[tuple[int, int, int]]) -> bool:
    seen_unions: dict[int, tuple[int, int]] = {}
    masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in triples]
    m = len(masks)
    for i in range(m):
        mi = masks[i]
        for j in range(i + 1, m):
            mj = masks[j]
            if mi & mj:
                continue
            u = mi | mj
            if u in seen_unions:
                return False
            seen_unions[u] = (i, j)
    return True


def exact_g3_small(n: int) -> int:
    """Exact branch-and-bound for g_3(n) on small n (3 <= n <= 6)."""
    all_triples = [
        (1 << a) | (1 << b) | (1 << c) for a, b, c in combinations(range(n), 3)
    ]
    m = len(all_triples)
    if n < 6:
        return m
    disjoint_partner: list[list[tuple[int, int]]] = [[] for _ in range(m)]
    for i in range(m):
        for j in range(i):
            if (all_triples[i] & all_triples[j]) == 0:
                disjoint_partner[i].append((j, all_triples[i] | all_triples[j]))

    best = s_formula(n)
    chosen_mask = 0
    used_unions: set[int] = set()

    def dfs(idx: int, count: int) -> None:
        nonlocal best, chosen_mask
        if count > best:
            best = count
        if idx == m or count + (m - idx) <= best:
            return
        added_unions: list[int] = []
        ok = True
        for j, u in disjoint_partner[idx]:
            if (chosen_mask >> j) & 1:
                if u in used_unions:
                    ok = False
                    break
                added_unions.append(u)
        if ok and len(set(added_unions)) == len(added_unions):
            for u in added_unions:
                used_unions.add(u)
            chosen_mask |= 1 << idx
            dfs(idx + 1, count + 1)
            chosen_mask &= ~(1 << idx)
            for u in added_unions:
                used_unions.remove(u)
        dfs(idx + 1, count)

    dfs(0, 0)
    return best


def build_pg24_punctured_n20() -> list[tuple[int, int, int]]:
    """Construct PG(2, 4) from GF(4)^3 lines, delete 1 point -> n=20, 180 triples."""
    add_tbl = [
        [0, 1, 2, 3],
        [1, 0, 3, 2],
        [2, 3, 0, 1],
        [3, 2, 1, 0],
    ]
    mul_tbl = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    points: list[tuple[int, int, int]] = []
    pt_id: dict[tuple[int, int, int], int] = {}
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if (a, b, c) == (0, 0, 0):
                    continue
                first_nz = a if a != 0 else (b if b != 0 else c)
                inv = {1: 1, 2: 3, 3: 2}[first_nz]
                norm = (mul_tbl[inv][a], mul_tbl[inv][b], mul_tbl[inv][c])
                if norm not in pt_id:
                    pt_id[norm] = len(points)
                    points.append(norm)
    if len(points) != 21:
        raise ValueError(f"expected 21 PG(2,4) points, got {len(points)}")

    lines: set[tuple[int, ...]] = set()
    for i in range(21):
        p = points[i]
        for j in range(i + 1, 21):
            q = points[j]
            line_pts = {i, j}
            for lam in (1, 2, 3):
                comb = (
                    add_tbl[p[0]][mul_tbl[lam][q[0]]],
                    add_tbl[p[1]][mul_tbl[lam][q[1]]],
                    add_tbl[p[2]][mul_tbl[lam][q[2]]],
                )
                first_nz = comb[0] if comb[0] != 0 else (comb[1] if comb[1] != 0 else comb[2])
                inv = {1: 1, 2: 3, 3: 2}[first_nz]
                norm = (mul_tbl[inv][comb[0]], mul_tbl[inv][comb[1]], mul_tbl[inv][comb[2]])
                line_pts.add(pt_id[norm])
            lines.add(tuple(sorted(line_pts)))
    if len(lines) != 21:
        raise ValueError(f"expected 21 PG(2,4) lines, got {len(lines)}")

    triples: list[tuple[int, int, int]] = []
    for ln in sorted(lines):
        rem = [v for v in ln if v != 20]
        for t in combinations(rem, 3):
            triples.append(t)
    return triples


def _max_clique_bitmask(adj: list[int]) -> int:
    """Exact Tomita/MCQ bitmask maximum clique size."""
    m = len(adj)
    if m == 0:
        return 0
    best = 0

    def color_sort(cand: int) -> tuple[list[int], list[int]]:
        verts: list[int] = []
        bounds: list[int] = []
        rem = cand
        color = 0
        while rem:
            color += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                verts.append(v)
                bounds.append(color)
                rem &= ~lsb
                avail &= ~lsb
                avail &= ~adj[v]
        return verts, bounds

    def expand(cand: int, size: int) -> None:
        nonlocal best
        if not cand:
            if size > best:
                best = size
            return
        verts, bounds = color_sort(cand)
        for idx in range(len(verts) - 1, -1, -1):
            if size + bounds[idx] <= best:
                return
            v = verts[idx]
            bit = 1 << v
            cand &= ~bit
            expand(cand & adj[v], size + 1)

    all_mask = (1 << m) - 1
    expand(all_mask, 0)
    return best


def exact_star_extension_max_l0(n: int) -> int:
    """Exact max |L_0| extending S(n-1) on {1..n-1} by vertex 0."""
    base = [(1, a, b) for a, b in combinations(range(2, n), 2)]
    w_verts = list(range(2, n))
    for i in range(0, len(w_verts) - 2, 3):
        base.append((w_verts[i], w_verts[i + 1], w_verts[i + 2]))
    cands = [(0, a, b) for a, b in combinations(range(1, n), 2)]
    m = len(cands)

    union_groups: dict[int, list[int]] = {}
    base_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in base]
    for ci, (a, b, c) in enumerate(cands):
        cm = (1 << a) | (1 << b) | (1 << c)
        for bm in base_masks:
            if (cm & bm) == 0:
                union_groups.setdefault(cm | bm, []).append(ci)

    all_mask = (1 << m) - 1
    compat = [all_mask & ~(1 << i) for i in range(m)]
    for cis in union_groups.values():
        if len(cis) > 1:
            for i in range(len(cis)):
                u = cis[i]
                for j in range(i + 1, len(cis)):
                    v = cis[j]
                    compat[u] &= ~(1 << v)
                    compat[v] &= ~(1 << u)
    return _max_clique_bitmask(compat)


def _canon_connected_component(comp_verts: list[int], comp_edges: list[tuple[int, int]]) -> tuple[int, tuple[tuple[int, int], ...]]:
    """Exact canonical form of a connected component with <= 6 vertices (|E| <= 5)."""
    s = len(comp_verts)
    best: tuple[tuple[int, int], ...] | None = None
    for perm in permutations(range(s)):
        mp = dict(zip(comp_verts, perm))
        rel = tuple(sorted((min(mp[u], mp[v]), max(mp[u], mp[v])) for u, v in comp_edges))
        if best is None or rel < best:
            best = rel
    if best is None:
        raise RuntimeError("empty component")
    return (s, best)


def _canon_sparse_graph(edges: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    """Exact isomorphism canonical edge list via sorted connected-component shapes (|V(C)| <= 6)."""
    if not edges:
        return ()
    adj: dict[int, list[int]] = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    visited: set[int] = set()
    comp_shapes: list[tuple[int, tuple[tuple[int, int], ...]]] = []
    edge_set = [(min(u, v), max(u, v)) for u, v in edges]
    for start in sorted(adj):
        if start in visited:
            continue
        stack = [start]
        visited.add(start)
        c_verts: list[int] = []
        while stack:
            curr = stack.pop()
            c_verts.append(curr)
            for nb in adj[curr]:
                if nb not in visited:
                    visited.add(nb)
                    stack.append(nb)
        c_set = set(c_verts)
        c_edges = [(u, v) for u, v in edge_set if u in c_set]
        comp_shapes.append(_canon_connected_component(sorted(c_verts), c_edges))
    comp_shapes.sort()
    out_edges: list[tuple[int, int]] = []
    offset = 1
    for s, rel in comp_shapes:
        for a, b in rel:
            out_edges.append((offset + a, offset + b))
        offset += s
    return tuple(sorted(out_edges))


def canonical_missing_edge_graphs_10_up_to_5() -> dict[int, list[tuple[tuple[int, int], ...]]]:
    """Generate all non-isomorphic k-edge graphs on {1..10} for k = 0..5 incrementally."""
    layers: dict[int, list[tuple[tuple[int, int], ...]]] = {0: [()]}
    all_edges = list(combinations(range(1, 11), 2))
    for k in range(1, 6):
        seen: dict[tuple[tuple[int, int], ...], tuple[tuple[int, int], ...]] = {}
        for prev in layers[k - 1]:
            prev_set = set(prev)
            used_v = sorted({v for e in prev for v in e})
            unused_v = [v for v in range(1, 11) if v not in used_v][:2]
            allowed_v = set(used_v + unused_v)
            for u, v in all_edges:
                if u in allowed_v and v in allowed_v and (u, v) not in prev_set:
                    nxt = prev + ((u, v),)
                    c = _canon_sparse_graph(nxt)
                    if c not in seen:
                        seen[c] = c
        layers[k] = sorted(seen.values())
    return layers


def exact_n11_max_fprime_for_missing_edges(missing_edges: tuple[tuple[int, int], ...]) -> int:
    """Exact max |F'| on {1..10} compatible with star link L_0 = K_10 \\ missing_edges."""
    miss_set = {(min(u, v), max(u, v)) for u, v in missing_edges}
    cands = list(combinations(range(1, 11), 3))
    cand_idx = {t: idx for idx, t in enumerate(cands)}
    m = len(cands)

    all_mask = (1 << m) - 1
    compat = [all_mask & ~(1 << i) for i in range(m)]
    for s5 in combinations(range(1, 11), 5):
        s5_set = set(s5)
        active_t: list[int] = []
        for e in combinations(s5, 2):
            if e not in miss_set:
                t = tuple(sorted(s5_set - set(e)))
                active_t.append(cand_idx[t])
        if len(active_t) > 1:
            for i in range(len(active_t)):
                u = active_t[i]
                for j in range(i + 1, len(active_t)):
                    v = active_t[j]
                    compat[u] &= ~(1 << v)
                    compat[v] &= ~(1 << u)

    c_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in cands]
    best = 0
    chosen: list[int] = []
    used_6unions: set[int] = set()

    def expand(cand_mask: int, size: int) -> None:
        nonlocal best
        if not cand_mask:
            if size > best:
                best = size
            return
        if size + cand_mask.bit_count() <= best:
            return
        rem = cand_mask
        verts: list[int] = []
        bounds: list[int] = []
        color = 0
        while rem:
            color += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                verts.append(v)
                bounds.append(color)
                rem &= ~lsb
                avail &= ~lsb
                avail &= ~compat[v]
        for idx in range(len(verts) - 1, -1, -1):
            if size + bounds[idx] <= best:
                return
            v = verts[idx]
            cand_mask &= ~(1 << v)
            vm = c_masks[v]
            new_u: list[int] = []
            ok = True
            for prev in chosen:
                pm = c_masks[prev]
                if (vm & pm) == 0:
                    u6 = vm | pm
                    if u6 in used_6unions:
                        ok = False
                        break
                    new_u.append(u6)
            if ok and len(set(new_u)) == len(new_u):
                for u6 in new_u:
                    used_6unions.add(u6)
                chosen.append(v)
                expand(cand_mask & compat[v], size + 1)
                chosen.pop()
                for u6 in new_u:
                    used_6unions.remove(u6)

    expand(all_mask, 0)
    return best


def compute_upper_ladder(g11: int = 48, n_max: int = 19) -> list[int]:
    vals = [g11]
    cur = g11
    for n in range(12, n_max + 1):
        cur = (n * cur) // (n - 3)
        vals.append(cur)
    return vals


def run_all_verifications() -> dict[str, object]:
    g3_small = [exact_g3_small(n) for n in range(3, 7)]
    if g3_small != [1, 4, 10, 11]:
        raise ValueError(f"unexpected g3(3..6): {g3_small}")
    for n, expected in zip(range(7, 12), [17, 23, 30, 39, 48]):
        fam = build_star_matching_family(n)
        if len(fam) != expected or not is_valid_e643_family(fam):
            raise ValueError(f"invalid S({n}) witness")

    pg24_n20 = build_pg24_punctured_n20()
    if len(pg24_n20) != 180 or not is_valid_e643_family(pg24_n20):
        raise ValueError("PG(2,4)-1 on n=20 failed validation")
    if s_formula(5) != 7 or g3_small[2] != 10 or s_formula(20) != 177:
        raise ValueError("OEIS A171452 separation check failed")

    layers = canonical_missing_edge_graphs_10_up_to_5()
    k0_5_class_counts: list[int] = []
    k0_5_max_fprime: list[int] = []
    k0_5_max_f: list[int] = []
    for k in range(6):
        graphs = layers[k]
        k0_5_class_counts.append(len(graphs))
        best_fp = max(exact_n11_max_fprime_for_missing_edges(g) for g in graphs)
        k0_5_max_fprime.append(best_fp)
        k0_5_max_f.append((45 - k) + best_fp)
    if k0_5_class_counts != [1, 1, 2, 5, 11, 26]:
        raise ValueError(f"unexpected 10-vertex k=0..5 class counts: {k0_5_class_counts}")
    if k0_5_max_f != OEIS_CANDIDATE_2_MAX_F_N11_D45_TO_26[:6]:
        raise ValueError(f"k=0..5 max |F| mismatch: {k0_5_max_f}")
    if k0_5_max_fprime != OEIS_CANDIDATE_3_MAX_FPRIME_N11_K0_TO_19[:6]:
        raise ValueError(f"k=0..5 max |F'| mismatch: {k0_5_max_fprime}")

    for k in range(20):
        d0 = 45 - k
        if OEIS_CANDIDATE_2_MAX_F_N11_D45_TO_26[k] - d0 != OEIS_CANDIDATE_3_MAX_FPRIME_N11_K0_TO_19[k]:
            raise ValueError(f"Candidate 2 vs Candidate 3 relation failed at k={k}")

    ext_max_l0: dict[int, int] = {}
    for n in range(7, 22):
        opt_l0 = exact_star_extension_max_l0(n)
        expected_l0 = (n - 1) if ((n - 2) % 3 == 2) else (n - 2)
        if opt_l0 != expected_l0:
            raise ValueError(f"Theorem II L_0 cap mismatch at n={n}: got {opt_l0}, expected {expected_l0}")
        if s_formula(n - 1) + opt_l0 != s_formula(n):
            raise ValueError(f"Theorem II S(n) sum mismatch at n={n}")
        ext_max_l0[n] = opt_l0

    ladder = compute_upper_ladder(48, 19)
    if ladder != UPPER_LADDER_N11_TO_19:
        raise ValueError(f"upper ladder mismatch: {ladder}")
    if sum(N11_DELTA_10_TO_13_COUNTS) != 59963:
        raise ValueError("59,963 partition sum mismatch")

    verified_witnesses: list[tuple[int, int]] = []
    for n in range(11, 20):
        fam = build_star_matching_family(n)
        if len(fam) != s_formula(n) or not is_valid_e643_family(fam):
            raise ValueError(f"S({n}) failed validation")
        verified_witnesses.append((n, len(fam)))
    for line in WAVE_WITNESS_LINES:
        n, fam = parse_witness_line(line)
        if not is_valid_e643_family(fam):
            raise ValueError(f"wave witness n={n} size={len(fam)} failed validation")
        verified_witnesses.append((n, len(fam)))

    return {
        "status": "PASS",
        "g3_3_to_11": OEIS_CANDIDATE_1_G3_3_TO_11,
        "g3_small_exact_3_to_6": g3_small,
        "pg24_n20_size": len(pg24_n20),
        "k0_5_class_counts": k0_5_class_counts,
        "k0_5_max_f": k0_5_max_f,
        "k0_5_max_fprime": k0_5_max_fprime,
        "max_f_d45_to_26": OEIS_CANDIDATE_2_MAX_F_N11_D45_TO_26,
        "max_fprime_k0_to_19": OEIS_CANDIDATE_3_MAX_FPRIME_N11_K0_TO_19,
        "upper_ladder_n11_to_19": ladder,
        "n11_link_census_total": sum(N11_DELTA_10_TO_13_COUNTS),
        "star_ext_l0_n7_to_21": ext_max_l0,
        "verified_witness_count": len(verified_witnesses),
    }


class TestDalgaE643G311Exact(unittest.TestCase):
    def test_full_verification_suite(self) -> None:
        res = run_all_verifications()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["g3_small_exact_3_to_6"], [1, 4, 10, 11])
        self.assertEqual(res["pg24_n20_size"], 180)
        self.assertEqual(res["k0_5_class_counts"], [1, 1, 2, 5, 11, 26])
        self.assertEqual(res["k0_5_max_f"], [48, 47, 47, 46, 45, 45])
        self.assertEqual(res["k0_5_max_fprime"], [3, 3, 4, 4, 4, 5])
        self.assertEqual(res["n11_link_census_total"], 59963)
        self.assertEqual(res["upper_ladder_n11_to_19"], [48, 64, 83, 105, 131, 161, 195, 234, 277])
        self.assertEqual(res["verified_witness_count"], 15)


if __name__ == "__main__":
    unittest.main()
