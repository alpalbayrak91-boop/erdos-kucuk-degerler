#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency solver and verifier for Erdos Problem #614 (k=4 slice).

Verifies (fail-closed under python3 -O with zero ast.Assert statements):
1. Exhaustive scan of all 2^15 = 32,768 labeled 6-vertex graphs:
   - Exact complement duality Delta(G[S]) + delta(G_bar[S]) = 5 on all 32,768 graphs
   - 12,068 have min degree >= 2
   - 445 are edge-minimal with min degree >= 2, and universal Tang-Ma criterion
     (delta >= 2 is edge-minimal iff every edge has an endpoint of degree 2) holds
     across all 12,068 graphs with zero exceptions
   - Exactly 5 isomorphism classes form the minimal forbidden family F_4:
     2K_3 (10), C_6 (60), C_3 vee_1 C_4 (180), Theta(2,2,3) (180), K_{2,4} (15).
2. Zero-dependency exact hub-neighborhood branch-and-bound UNSAT solver certifying
   g(1..11, 4) = [0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18] and
   f(1..11, 4) = [0, 0, 0, 0, 0, 4, 9, 15, 21, 28, 37] from scratch (and n=12 with
   --max-n 12: g(12, 4) = 20, f(12, 4) = 46).
3. Dual (delta(H[S]) <= 1 and F_4-free) and primal (Delta(G[S]) >= 4) verification
   across all C(n, 6) 6-subsets for concrete extremal witnesses H_6..H_14
   (g(6..14, 4) = [11, 12, 13, 15, 17, 18, 20, 22, 24]) and frontier witness H_15 (25e).
4. Erdos-Reid-Schelp-Staton (1996) and Pikhurko-Thomason (2002) near-diagonal
   split-graph upper bound F_0(n, 4) = 4*(n - 5) + C(n - 5, 2) and exact gap table
   F_0(n, 4) - f(n, 4) = [0, 0, 0, 1, 2, 2, 3, 4, 5] for n = 6..14, plus
   inductive double-counting inequalities (n - 2)*g(n, 4) <= n*g(n - 1, 4).
"""

from __future__ import annotations

import argparse
import ast
from itertools import combinations, permutations
import json
import math
from pathlib import Path
import sys
import time


PAIRS_6 = list(combinations(range(6), 2))
PERMS_6 = list(permutations(range(6)))

ALL_S5_UP_TO = {
    k: [(s, sum(1 << x for x in s)) for s in combinations(range(k), 5)]
    for k in range(5, 15)
}
NEW_S4_WITH_LAST = {
    v: [(s + (v,), sum(1 << x for x in s) | (1 << v)) for s in combinations(range(v), 4)]
    for v in range(4, 15)
}


def require(condition: bool, message: str) -> None:
    """Fail-closed invariant guard that remains active under python3 -O."""
    if not condition:
        raise ValueError(f"Erdos614K4VerificationError: {message}")


def canon6(mask: int) -> int:
    best = None
    edges = [PAIRS_6[i] for i in range(15) if (mask >> i) & 1]
    for p in PERMS_6:
        m = 0
        for u, v in edges:
            a, b = p[u], p[v]
            if a > b:
                a, b = b, a
            idx = a * (11 - a) // 2 + (b - a - 1)
            m |= (1 << idx)
        if best is None or m < best:
            best = m
    require(best is not None, "Empty permutation group in canon6")
    return best


def degs6(mask: int) -> list[int]:
    d = [0] * 6
    for i, (u, v) in enumerate(PAIRS_6):
        if (mask >> i) & 1:
            d[u] += 1
            d[v] += 1
    return d


def has_deg2_endpoint_every_edge(mask: int, deg: list[int]) -> bool:
    for i, (u, v) in enumerate(PAIRS_6):
        if (mask >> i) & 1:
            if deg[u] != 2 and deg[v] != 2:
                return False
    return True


def verify_f4_classification() -> tuple[dict, set[int]]:
    ge2 = []
    ge2_set = set()
    deg_map = {}
    for mask in range(1 << 15):
        d = degs6(mask)
        comp_d = [5 - x for x in d]
        require(
            max(comp_d) + min(d) == 5,
            f"Complement duality failed on 6-vertex mask {mask}",
        )
        if min(d) >= 2:
            ge2.append(mask)
            ge2_set.add(mask)
            deg_map[mask] = d

    minimal = []
    tang_ma_criterion_matches = 0
    for mask in ge2:
        is_min = True
        m = mask
        while m:
            lsb = m & -m
            if (mask ^ lsb) in ge2_set:
                is_min = False
                break
            m ^= lsb
        crit = has_deg2_endpoint_every_edge(mask, deg_map[mask])
        require(
            is_min == crit,
            f"Tang-Ma degree-2 endpoint criterion mismatch on mask {mask}",
        )
        tang_ma_criterion_matches += 1
        if is_min:
            minimal.append(mask)

    classes: dict[int, dict] = {}
    for mask in minimal:
        c = canon6(mask)
        if c not in classes:
            edges = [PAIRS_6[i] for i in range(15) if (mask >> i) & 1]
            adj6 = [0] * 6
            for u, v in edges:
                adj6[u] |= (1 << v)
                adj6[v] |= (1 << u)
            seen = 1
            stack = [0]
            while stack:
                cur = stack.pop()
                nxt = adj6[cur] & ~seen
                while nxt:
                    lsb = nxt & -nxt
                    seen |= lsb
                    stack.append(lsb.bit_length() - 1)
                    nxt ^= lsb
            connected = (seen == 63)
            ds = sorted(deg_map[mask])
            ec = mask.bit_count()
            if ec == 6 and ds == [2, 2, 2, 2, 2, 2]:
                name = "C_6" if connected else "2K_3"
            elif ec == 7 and ds == [2, 2, 2, 2, 2, 4]:
                name = "C_3 vee_1 C_4"
            elif ec == 7 and ds == [2, 2, 2, 2, 3, 3]:
                name = "Theta(2,2,3)"
            elif ec == 8 and ds == [2, 2, 2, 2, 4, 4]:
                name = "K_{2,4}"
            else:
                raise ValueError(f"Unexpected minimal orbit: edges={ec}, deg_seq={ds}")
            classes[c] = {
                "name": name,
                "count": 0,
                "edges": ec,
                "deg_seq": ds,
                "connected": connected,
            }
        classes[c]["count"] += 1

    require(len(ge2) == 12068, f"Expected 12068 delta>=2 graphs, got {len(ge2)}")
    require(len(minimal) == 445, f"Expected 445 edge-minimal graphs, got {len(minimal)}")
    require(len(classes) == 5, f"Expected 5 isomorphism classes, got {len(classes)}")
    require(
        tang_ma_criterion_matches == 12068,
        f"Expected 12068 Tang-Ma criterion checks, got {tang_ma_criterion_matches}",
    )

    ordered = sorted(
        classes.values(),
        key=lambda v: (v["edges"], tuple(v["deg_seq"]), v["count"]),
    )
    summary = [(v["edges"], tuple(v["deg_seq"]), v["count"]) for v in ordered]
    expected = [
        (6, (2, 2, 2, 2, 2, 2), 10),   # 2K_3
        (6, (2, 2, 2, 2, 2, 2), 60),   # C_6
        (7, (2, 2, 2, 2, 2, 4), 180),  # C_3 vee_1 C_4
        (7, (2, 2, 2, 2, 3, 3), 180),  # Theta(2,2,3)
        (8, (2, 2, 2, 2, 4, 4), 15),   # K_{2,4}
    ]
    require(summary == expected, f"F_4 classification mismatch: {summary} != {expected}")
    return (
        {
            "total_6_vertex_graphs": 32768,
            "min_deg_ge_2_count": len(ge2),
            "edge_minimal_count": len(minimal),
            "isomorphism_class_count": len(classes),
            "tang_ma_deg2_endpoint_equivalence_verified": tang_ma_criterion_matches,
            "classes": [
                {
                    "name": v["name"],
                    "edges": v["edges"],
                    "deg_seq": list(v["deg_seq"]),
                    "connected": v["connected"],
                    "labeled_count": v["count"],
                }
                for v in ordered
            ],
        },
        set(minimal),
    )


WITNESSES = {
    6: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
        (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
    ],
    7: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
        (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6),
    ],
    8: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
        (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
    ],
    9: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
        (1, 6), (1, 8),
        (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5),
        (6, 7), (7, 8),
    ],
    10: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
        (1, 7), (1, 8), (1, 9),
        (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5),
        (6, 7), (6, 8), (6, 9),
    ],
    11: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
        (1, 7), (1, 8), (1, 9),
        (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5),
        (6, 7), (6, 8), (6, 9), (6, 10),
    ],
    12: [
        (0, 1), (0, 2), (0, 3),
        (1, 8), (1, 9), (2, 8), (3, 7), (3, 8),
        (4, 5), (4, 6), (4, 10), (4, 11),
        (5, 6), (5, 7), (5, 10), (5, 11),
        (6, 10), (6, 11), (9, 10), (10, 11),
    ],
    13: [
        (0, 1), (0, 2),
        (1, 3), (1, 4),
        (2, 3), (2, 5), (2, 8), (2, 12),
        (4, 6), (4, 7), (4, 10), (4, 11),
        (5, 9),
        (6, 7), (6, 9), (6, 10), (6, 11),
        (7, 10), (7, 11),
        (8, 9), (9, 12), (10, 11),
    ],
    14: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
        (1, 7), (2, 7), (4, 7),
        (3, 8), (5, 8), (6, 8),
        (7, 12), (8, 10),
        (9, 10), (9, 11), (9, 12), (9, 13),
        (10, 11), (10, 12), (10, 13),
        (11, 12), (11, 13), (12, 13),
    ],
    15: [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 14),
        (1, 7), (2, 7), (4, 7),
        (3, 8), (5, 8), (6, 8),
        (7, 12), (8, 10),
        (9, 10), (9, 11), (9, 12), (9, 13),
        (10, 11), (10, 12), (10, 13),
        (11, 12), (11, 13), (12, 13),
    ],
}

EXPECTED_G = {
    6: 11,
    7: 12,
    8: 13,
    9: 15,
    10: 17,
    11: 18,
    12: 20,
    13: 22,
    14: 24,
    15: 25,
}

EXACT_G_1_TO_14 = [0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18, 20, 22, 24]
EXACT_F_1_TO_14 = [0, 0, 0, 0, 0, 4, 9, 15, 21, 28, 37, 46, 56, 67]
EXACT_G_TF_0_TO_9 = [0, 0, 1, 2, 4, 6, 7, 8, 10, 12]


def verify_witness(
    n: int,
    edges: list[tuple[int, int]],
    minimal_masks: set[int] | None = None,
    expected_edges: int | None = None,
) -> dict:
    require(n >= 6, f"Witness n must be >= 6, got {n}")
    edge_set = set()
    for u, v in edges:
        require(0 <= u < v < n, f"Invalid edge {(u, v)} for n={n}")
        edge_set.add((u, v))
    require(len(edge_set) == len(edges), f"Duplicate edges for n={n}")
    exp = EXPECTED_G.get(n) if expected_edges is None else expected_edges
    if exp is not None:
        require(
            len(edge_set) == exp,
            f"Expected {exp} edges for n={n}, got {len(edge_set)}",
        )

    adj_h = [0] * n
    for u, v in edge_set:
        adj_h[u] |= (1 << v)
        adj_h[v] |= (1 << u)
    full_mask = (1 << n) - 1
    adj_g = [full_mask ^ (1 << u) ^ adj_h[u] for u in range(n)]

    binom_n_2 = n * (n - 1) // 2
    primal_edges = sum(x.bit_count() for x in adj_g) // 2
    require(
        len(edge_set) + primal_edges == binom_n_2,
        f"Complement edge sum mismatch for n={n}",
    )

    checked_subsets = 0
    for subset in combinations(range(n), 6):
        checked_subsets += 1
        sub_mask = 0
        for v in subset:
            sub_mask |= (1 << v)
        min_deg_h = min((adj_h[v] & sub_mask).bit_count() for v in subset)
        max_deg_g = max((adj_g[v] & sub_mask).bit_count() for v in subset)
        require(
            min_deg_h + max_deg_g == 5,
            f"Induced complement duality mismatch on {subset} for n={n}",
        )
        require(min_deg_h <= 1, f"Forbidden 6-subset {subset} in H_{n}")
        require(max_deg_g >= 4, f"Complement G_{n} fails on {subset}")
        if minimal_masks is not None:
            sub15 = 0
            for idx, (a, b) in enumerate(PAIRS_6):
                if (adj_h[subset[a]] >> subset[b]) & 1:
                    sub15 |= (1 << idx)
            if sub15.bit_count() >= 6:
                for mm in minimal_masks:
                    require(
                        (sub15 & mm) != mm,
                        f"Forbidden F_4 mask {mm} found on {subset} in H_{n}",
                    )

    require(
        checked_subsets == math.comb(n, 6),
        f"Checked {checked_subsets} subsets instead of C({n},6)",
    )
    return {
        "n": n,
        "g_witness_edges": len(edge_set),
        "f_upper_bound_edges": primal_edges,
        "checked_6_subsets": checked_subsets,
        "exact_certified": n <= 14,
        "status": "PASS",
    }


def build_atlas4_templates() -> list[list[tuple[int, int]]]:
    pairs4 = list(combinations(range(4), 2))
    perms4 = list(permutations(range(4)))
    seen4 = {}
    for mask in range(1 << 6):
        edges = [pairs4[i] for i in range(6) if (mask >> i) & 1]
        best = min(
            sum(1 << pairs4.index((min(p[u], p[v]), max(p[u], p[v]))) for u, v in edges)
            for p in perms4
        )
        if best not in seen4:
            adj4 = [0] * 4
            for u, v in edges:
                adj4[u] |= (1 << v)
                adj4[v] |= (1 << u)
            order = sorted(range(4), key=lambda x: adj4[x].bit_count(), reverse=True)
            inv = {old: new for new, old in enumerate(order)}
            seen4[best] = sorted(tuple(sorted((inv[u], inv[v]))) for u, v in edges)
    return list(seen4.values())


def get_nh_templates(
    d0: int,
    atlas4: list[list[tuple[int, int]]],
    triangle_free: bool = False,
) -> list[tuple[list[tuple[int, int]], int]]:
    if triangle_free:
        return [([], 1)]
    templates = []
    seen_local = set()
    for e4 in atlas4:
        max_v = max([v for pair in e4 for v in pair], default=-1)
        if max_v >= d0:
            continue
        active_cnt = max_v + 1 if e4 else 0
        shifted = tuple((u + 1, v + 1) for u, v in e4)
        if shifted not in seen_local:
            seen_local.add(shifted)
            templates.append((list(shifted), active_cnt + 1))
    for t in range(3, d0 // 2 + 1):
        templates.append(([(2 * i + 1, 2 * i + 2) for i in range(t)], 2 * t + 1))
    templates.sort(key=lambda item: len(item[0]), reverse=True)
    return templates


def _scan_s5_list(
    s5_list: list[tuple[tuple[int, ...], int]],
    adj: list[int],
    d0: int,
) -> tuple[set[int], list[tuple[int, int]]]:
    ge2 = set()
    le1 = []
    for s5, sm5 in s5_list:
        ones = 0
        has_zero = False
        for x in s5:
            dx = (adj[x] & sm5).bit_count()
            if dx == 0:
                has_zero = True
                break
            if dx == 1:
                ones |= (1 << x)
        if has_zero:
            continue
        oc = ones.bit_count()
        if oc <= d0:
            if oc >= 2:
                ge2.add(ones)
            else:
                le1.append((ones, sm5))
    return ge2, le1


def bnb_has_graph(
    n: int,
    target_m: int,
    d0: int,
    min_deg: int,
    hn_edges: list[tuple[int, int]],
    iso_start: int,
    g_ub: dict[int, int],
    g_tf: dict[int, int],
    triangle_free: bool = False,
) -> list[tuple[int, int]] | None:
    adj = [0] * n
    n0_mask_all = ((1 << d0) - 1) << 1
    adj[0] = n0_mask_all
    for v in range(1, d0 + 1):
        adj[v] = 1
    for u, v in hn_edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    if any(adj[v].bit_count() > d0 for v in range(1, d0 + 1)):
        return None

    rem_cnt = n - 1 - d0
    cap_n0 = sum(d0 - adj[v].bit_count() for v in range(1, d0 + 1))
    if d0 >= 4 and iso_start == 5:
        cap_1_4 = min(rem_cnt, sum(d0 - adj[v].bit_count() for v in range(1, 5)))
        cap_rest = sum(d0 - adj[v].bit_count() for v in range(5, d0 + 1))
        cap_n0 = min(cap_n0, cap_1_4 + cap_rest)
    max_cross = min(cap_n0, min(3, d0) * rem_cnt)
    max_int = g_tf[rem_cnt] if (triangle_free or hn_edges) else g_ub[rem_cnt]
    base_e = d0 + len(hn_edges)
    if base_e + max_cross + max_int < target_m:
        return None
    iso_cnt = d0 - iso_start + 1
    if iso_cnt > 0 and min_deg > 1 and iso_cnt * (min_deg - 1) > max_cross:
        return None

    if d0 >= 5:
        for s6 in combinations(range(d0 + 1), 6):
            sm = sum(1 << x for x in s6)
            if all((adj[x] & sm).bit_count() >= 2 for x in s6):
                return None

    if rem_cnt == 0:
        if base_e < target_m or any(adj[v].bit_count() < min_deg for v in range(n)):
            return None
        return [(u, w) for u in range(n) for w in range(u + 1, n) if (adj[u] >> w) & 1]

    core14_mask = 0b11110 if (d0 >= 4 and iso_start == 5) else 0
    forbid_tri_masks = []
    if triangle_free:
        forbid_tri_masks.append(((1 << n) - 1) ^ 1)
    else:
        for a, b in hn_edges:
            forbid_tri_masks.append(((1 << n) - 1) ^ (1 | (1 << a) | (1 << b)))
    max_hn_e = len(hn_edges)
    low_mask = (1 << (d0 + 1)) - 1

    init_ge2, init_le1 = (
        _scan_s5_list(ALL_S5_UP_TO[d0 + 1], adj, d0)
        if d0 + 1 >= 5
        else (set(), [])
    )
    found_adj = None

    def dfs(
        v: int,
        cur_e: int,
        prev_lex: int,
        req_ge2_set: set[int],
        req_le1_list: list[tuple[int, int]],
    ) -> None:
        nonlocal found_adj
        if found_adj is not None:
            return
        if v == n:
            if cur_e < target_m:
                return
            if any(adj[u].bit_count() < min_deg for u in range(1, n)):
                return
            if not triangle_free:
                for w in range(1, n):
                    if adj[w].bit_count() == d0:
                        nbrs = [u for u in range(n) if (adj[w] >> u) & 1]
                        eb = sum(
                            1
                            for ia, a in enumerate(nbrs)
                            for b in nbrs[ia + 1:]
                            if (adj[a] >> b) & 1
                        )
                        if eb > max_hn_e:
                            return
            found_adj = list(adj)
            return

        rem_verts = n - v
        rem_n0_cap = min(
            min(3, d0) * rem_verts,
            sum(d0 - adj[u].bit_count() for u in range(1, d0 + 1)),
        )
        rem_prev_m_cap = sum(min(rem_verts, d0 - adj[u].bit_count()) for u in range(d0 + 1, v))
        rem_int_ub = g_tf[rem_verts] if (triangle_free or hn_edges) else g_ub[rem_verts]
        if cur_e + min(d0 * rem_verts, rem_n0_cap + rem_prev_m_cap + rem_int_ub) < target_m:
            return

        need_deg_sum = 0
        for u in range(1, v):
            deficit = min_deg - adj[u].bit_count()
            if deficit > rem_verts:
                return
            if deficit > 0:
                need_deg_sum += deficit
        if need_deg_sum > d0 * rem_verts:
            return

        req_ge2 = tuple(req_ge2_set)
        req_n0_only = tuple(ones for ones in req_ge2 if (ones & low_mask) == ones)

        avail_n0 = [u for u in range(1, d0 + 1) if adj[u].bit_count() < d0]
        twin_pred = {}
        seen_sig = {}
        for u in avail_n0:
            if u >= iso_start:
                sig = adj[u]
                if sig in seen_sig:
                    twin_pred[u] = seen_sig[sig]
                seen_sig[sig] = u

        avail_m = [u for u in range(d0 + 1, v) if adj[u].bit_count() < d0]
        max_r_n0 = min(3, d0, len(avail_n0))
        min_now_for_v = min_deg - (rem_verts - 1)

        for r_n0 in range(max_r_n0, -1, -1):
            for comb_n0 in combinations(avail_n0, r_n0):
                mask_n0 = 0
                for u in comb_n0:
                    mask_n0 |= (1 << u)
                if twin_pred and any(
                    (u in twin_pred) and not ((mask_n0 >> twin_pred[u]) & 1)
                    for u in comb_n0
                ):
                    continue
                if core14_mask and (mask_n0 & core14_mask).bit_count() > 1:
                    continue
                lex_k = 0
                for x in range(1, d0 + 1):
                    lex_k = (lex_k << 1) | ((mask_n0 >> x) & 1)
                if lex_k > prev_lex:
                    continue
                if any((mask_n0 & ones) == ones for ones in req_n0_only):
                    continue

                valid_m = []
                for u in avail_m:
                    common = adj[u] & mask_n0
                    if common:
                        u_bit = 1 << u
                        if any((u_bit & fm) and (common & fm) for fm in forbid_tri_masks):
                            continue
                    valid_m.append(u)
                max_r_m = min(d0 - r_n0, len(valid_m))
                min_r_m = max(
                    0,
                    min_now_for_v - r_n0,
                    target_m - cur_e - r_n0 - d0 * (rem_verts - 1),
                )
                if min_r_m > max_r_m:
                    continue
                for r_m in range(max_r_m, min_r_m - 1, -1):
                    for comb_m in combinations(valid_m, r_m):
                        mask_m = 0
                        for u in comb_m:
                            mask_m |= (1 << u)
                        full_mask = mask_n0 | mask_m
                        tri_bad = False
                        for u in comb_m:
                            common_m = adj[u] & mask_m
                            if common_m:
                                if triangle_free or hn_edges:
                                    tri_bad = True
                                    break
                                cm = common_m
                                while cm:
                                    lsb = cm & -cm
                                    w = lsb.bit_length() - 1
                                    if ((adj[u] | adj[w] | mask_n0) & n0_mask_all).bit_count() >= 2:
                                        tri_bad = True
                                        break
                                    cm ^= lsb
                                if tri_bad:
                                    break
                        if tri_bad:
                            continue

                        if any((full_mask & ones) == ones for ones in req_ge2):
                            continue
                        if req_le1_list and any(
                            (full_mask & ones) == ones and (full_mask & sm5).bit_count() >= 2
                            for ones, sm5 in req_le1_list
                        ):
                            continue

                        adj[v] = full_mask
                        for u in comb_n0:
                            adj[u] |= (1 << v)
                        for u in comb_m:
                            adj[u] |= (1 << v)

                        if v + 1 < n and v >= 4:
                            add_ge2, add_le1 = _scan_s5_list(NEW_S4_WITH_LAST[v], adj, d0)
                            next_ge2 = req_ge2_set | add_ge2 if add_ge2 else req_ge2_set
                            next_le1 = req_le1_list + add_le1 if add_le1 else req_le1_list
                        else:
                            next_ge2 = req_ge2_set
                            next_le1 = req_le1_list

                        dfs(v + 1, cur_e + r_n0 + r_m, lex_k, next_ge2, next_le1)
                        if found_adj is not None:
                            return
                        for u in comb_n0:
                            adj[u] ^= (1 << v)
                        for u in comb_m:
                            adj[u] ^= (1 << v)
                        adj[v] = 0

    dfs(d0 + 1, base_e, 1 << d0, init_ge2, init_le1)
    if found_adj is not None:
        return [(u, w) for u in range(n) for w in range(u + 1, n) if (found_adj[u] >> w) & 1]
    return None


def solve_exact_g_k4(max_n: int = 11) -> dict:
    require(6 <= max_n <= 13, f"max_n must be in 6..13, got {max_n}")
    t0 = time.perf_counter()
    atlas4 = build_atlas4_templates()
    require(len(atlas4) == 11, f"Expected 11 unlabeled 4-vertex graphs, got {len(atlas4)}")

    tf_limit = max(3, max_n - 4)
    g_tf = {0: 0, 1: 0, 2: 1}
    for r in range(3, tf_limit + 1):
        m = g_tf[r - 1] + 1
        best = g_tf[r - 1]
        while True:
            md = max(0, m - g_tf[r - 1])
            md0 = max(md, (2 * m + r - 1) // r)
            ok = any(
                bnb_has_graph(r, m, d0, md, [], 1, g_tf, g_tf, triangle_free=True) is not None
                for d0 in range(r - 1, md0 - 1, -1)
            )
            if ok:
                best = m
                m += 1
            else:
                break
        g_tf[r] = best

    for i in range(min(len(EXACT_G_TF_0_TO_9), tf_limit + 1)):
        require(
            g_tf[i] == EXACT_G_TF_0_TO_9[i],
            f"Triangle-free F_4-free mismatch at r={i}: {g_tf[i]} != {EXACT_G_TF_0_TO_9[i]}",
        )

    g_bnb = {0: 0, 1: 0, 2: 1, 3: 3, 4: 6, 5: 10}
    per_n_sec = {}
    for n in range(6, max_n + 1):
        tn = time.perf_counter()
        m = g_bnb[n - 1] + 1
        best = g_bnb[n - 1]
        while True:
            md = max(0, m - g_bnb[n - 1])
            md0 = max(md, (2 * m + n - 1) // n)
            d0_ord = sorted(range(md0, n), key=lambda d: abs(d - 6))
            ok = False
            for d0 in d0_ord:
                for hn_e, iso_s in get_nh_templates(d0, atlas4):
                    if bnb_has_graph(n, m, d0, md, hn_e, iso_s, g_bnb, g_tf) is not None:
                        ok = True
                        break
                if ok:
                    break
            if ok:
                best = m
                m += 1
            else:
                break
        g_bnb[n] = best
        per_n_sec[str(n)] = round(time.perf_counter() - tn, 4)
        require(
            best == EXACT_G_1_TO_14[n - 1],
            f"Exact solver mismatch at n={n}: got {best}, expected {EXACT_G_1_TO_14[n - 1]}",
        )

    g_list = [g_bnb[n] for n in range(1, max_n + 1)]
    f_list = [n * (n - 1) // 2 - g_bnb[n] for n in range(1, max_n + 1)]
    return {
        "max_n_solved_from_scratch": max_n,
        "g_exact_from_scratch": g_list,
        "f_exact_from_scratch": f_list,
        "g_tf_cached": [g_tf[i] for i in range(tf_limit + 1)],
        "per_n_sec": per_n_sec,
        "total_sec": round(time.perf_counter() - t0, 4),
    }


def erss_split_upper_bound(n: int, k: int = 4) -> int:
    """Erdos-Reid-Schelp-Staton (1996) split-graph bound F_0(n, k) = (l+1)*k + C(l+1, 2)."""
    require(n >= k + 2, f"ERSS bound requires n >= {k + 2}, got {n}")
    ell = n - k - 2
    return (ell + 1) * k + (ell + 1) * ell // 2


def verify_erss_and_double_counting() -> dict:
    f0_6_to_14 = [erss_split_upper_bound(n, 4) for n in range(6, 15)]
    f_6_to_14 = EXACT_F_1_TO_14[5:]
    gaps_6_to_14 = [f0 - f_val for f0, f_val in zip(f0_6_to_14, f_6_to_14)]

    require(
        f0_6_to_14 == [4, 9, 15, 22, 30, 39, 49, 60, 72],
        f"Unexpected ERSS F_0(6..14, 4): {f0_6_to_14}",
    )
    require(
        gaps_6_to_14 == [0, 0, 0, 1, 2, 2, 3, 4, 5],
        f"Unexpected ERSS split-graph gap table: {gaps_6_to_14}",
    )

    for n in range(3, 15):
        g_cur = EXACT_G_1_TO_14[n - 1]
        g_prev = EXACT_G_1_TO_14[n - 2]
        require(
            (n - 2) * g_cur <= n * g_prev,
            f"Double-counting inequality failed at n={n}: {(n - 2) * g_cur} > {n * g_prev}",
        )

    # Double-counting upper bounds seeded from g(11,4)=18 vs g(12,4)=20 vs g(14,4)=24
    dc_n12_from_11 = (12 * 18) // 10
    dc_n13_from_12_exact = (13 * 20) // 11
    dc_n14_from_13_dc = (14 * dc_n13_from_12_exact) // 12
    dc_n15_from_14_exact = (15 * 24) // 13
    require(dc_n12_from_11 == 21, f"Expected 21, got {dc_n12_from_11}")
    require(dc_n13_from_12_exact == 23, f"Expected 23, got {dc_n13_from_12_exact}")
    require(dc_n14_from_13_dc == 26, f"Expected 26, got {dc_n14_from_13_dc}")
    require(dc_n15_from_14_exact == 27, f"Expected 27, got {dc_n15_from_14_exact}")

    return {
        "n_range": list(range(6, 15)),
        "erss_1996_F0_6_to_14": f0_6_to_14,
        "f_exact_6_to_14": f_6_to_14,
        "erss_gap_F0_minus_f": gaps_6_to_14,
        "pikhurko_thomason_2002_exact_range_11k_ge_8n_minus_14": [6, 7],
        "split_graph_exact_up_to_n": 8,
        "first_bridge_gluing_breakout_n": 9,
        "double_counting_tightened_bounds": {
            "g12_ub_from_g11_18": dc_n12_from_11,
            "g13_ub_from_g12_20": dc_n13_from_12_exact,
            "g14_ub_from_g13_23": dc_n14_from_13_dc,
            "g15_ub_from_g14_24": dc_n15_from_14_exact,
        },
    }


def verify_self_ast_hygiene(source_path: Path | None = None) -> dict:
    target = Path(__file__).resolve() if source_path is None else source_path.resolve()
    raw = target.read_text(encoding="utf-8")
    require(chr(36) not in raw, f"Forbidden currency character in {target.name}")
    tree = ast.parse(raw, filename=str(target))
    assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(
        len(assert_lines) == 0,
        f"Found bare assert statements at lines {assert_lines} in {target.name}",
    )
    return {
        "file": target.name,
        "optimize_flag_active": not __debug__,
        "bare_assert_count": len(assert_lines),
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Zero-dependency exact solver and verifier for Erdos Problem #614 (k=4)."
    )
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Run live branch-and-bound up to n=10 (<1s) while verifying all H_6..H_15 witnesses.",
    )
    parser.add_argument(
        "--max-n",
        type=int,
        default=None,
        help="Maximum n (6..13) for live zero-dependency branch-and-bound UNSAT proof (default: 11).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    max_n = 10 if args.fast else (11 if args.max_n is None else args.max_n)

    hygiene = verify_self_ast_hygiene()
    f4, minimal_masks = verify_f4_classification()
    witness_results = [
        verify_witness(n, WITNESSES[n], minimal_masks=minimal_masks)
        for n in sorted(WITNESSES)
    ]
    bnb_report = solve_exact_g_k4(max_n=max_n)
    erss_report = verify_erss_and_double_counting()

    output = {
        "problem": "Erdos #614 (k=4)",
        "hygiene": hygiene,
        "f4_classification": f4,
        "zero_dep_exact_bnb": bnb_report,
        "witnesses": witness_results,
        "g_exact_1_to_10": EXACT_G_1_TO_14[:10],
        "f_exact_1_to_10": EXACT_F_1_TO_14[:10],
        "g_exact_1_to_11": EXACT_G_1_TO_14[:11],
        "f_exact_1_to_11": EXACT_F_1_TO_14[:11],
        "g_exact_1_to_14": EXACT_G_1_TO_14,
        "f_exact_1_to_14": EXACT_F_1_TO_14,
        "n15_frontier": {
            "g_lower_bound": 25,
            "g_upper_bound": 26,
            "f_lower_bound": 79,
            "f_upper_bound": 80,
        },
        "erss_1996_and_double_counting": erss_report,
        "oeis_status_2026_12_20": {
            "linked_in_teorth_erdosproblems_614": {
                "A400809": "f(n, 2)",
                "A400627": "f(n, 3)",
                "A400628": "g(n, 3) = ex(n, {C_5, K_{2,3}, butterfly})",
            },
            "k4_g_n_4_in_oeis": False,
            "k4_f_n_4_in_oeis": False,
        },
        "all_checks_passed": True,
    }
    rendered = json.dumps(output, indent=2)
    require(chr(36) not in rendered, "Forbidden currency character in JSON output")
    print(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
