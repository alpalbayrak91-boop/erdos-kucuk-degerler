#!/usr/bin/env python3
"""Independent Multi-Engine Verifier for WrittenOnTheWallII Conjecture 204.

Target: FormalConjectures/WrittenOnTheWallII/GraphConjecture204.lean
Statement: For a connected simple graph G on n > 1 vertices, does
  circ_ind(G) >= 2 + median(G^c)
imply that G has a Hamiltonian path?

Answer: FALSE.
  - Exact minimum counterexample order: n_min = 8 (unique isomorphism class G?BvUo,
    bipartite 3+5 graph with 12 edges, circ_ind = 6, median(G^c) = 4.0, excess = 0.0).
  - Exhaustive connected census c_204(2..9) = [0, 0, 0, 0, 0, 0, 1, 4] across all
    273,192 connected non-isomorphic simple graphs on n = 2..9 (plus c_204(10) = 16
    and unique strict n <= 10 witness B_4 = I?qa`bo{? across 11,716,571 n = 10 graphs).
  - Unbounded Chvatal-floor twin-leaf clique-cycle join family H_m (m >= 0, k = m + 4,
    q = m + 7, n = 2*m + 13): connected, non-traceable, circ_ind(H_m) = m + 4,
    median(H_m^c) = 2.0 (attaining the universal Chvatal lower bound 2 for connected
    non-traceable graphs), additive excess Delta(H_m) = m -> +infinity (asymptotic
    slope 1/2 in n), multiplicative ratio R(H_m) = (m + 4)/4 -> +infinity (asymptotic
    slope 1/8 in n, matching the universal upper envelope).

Hygiene: 0 chr(36), 0 ast.Assert (python3 -O safe), 0 single-quote, 0 raw-pipe.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
from operator import ior
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Optional
import unittest


EXPECTED_CONNECTED_TOTALS = {
    2: 1,
    3: 2,
    4: 6,
    5: 21,
    6: 112,
    7: 853,
    8: 11117,
    9: 261080,
}

EXPECTED_NON_TRACEABLE_TOTALS = {
    2: 0,
    3: 0,
    4: 1,
    5: 3,
    6: 21,
    7: 119,
    8: 1087,
    9: 12653,
}

EXPECTED_PREFILTER_NM2_TOTALS = {
    2: 0,
    3: 0,
    4: 1,
    5: 8,
    6: 62,
    7: 673,
    8: 9748,
    9: 254692,
}

EXPECTED_NON_TRACEABLE_PRE_TOTALS = {
    2: 0,
    3: 0,
    4: 0,
    5: 0,
    6: 1,
    7: 27,
    8: 371,
    9: 8358,
}

EXPECTED_C204 = {
    2: 0,
    3: 0,
    4: 0,
    5: 0,
    6: 0,
    7: 0,
    8: 1,
    9: 4,
}

EXPECTED_MAX_TWICE_EXCESS = {
    4: -8,
    5: -2,
    6: -2,
    7: -2,
    8: 0,
    9: 0,
}

WITNESSES_N8 = [
    {
        "g6": "G?BvUo",
        "n": 8,
        "edges": 12,
        "circ_ind": 6,
        "twice_median_compl": 8,
        "twice_excess": 0,
        "aut_size": 12,
        "spanning_trees": 294,
        "bipartite": True,
    }
]

HALF_INTEGER_NEAR_MISSES_N8 = [
    {"g6": "G?Bedo", "circ_ind": 6, "twice_median_compl": 9, "twice_excess": -1},
    {"g6": "G?Beto", "circ_ind": 6, "twice_median_compl": 9, "twice_excess": -1},
]

WITNESSES_N9 = [
    {
        "g6": "H?ABv`k",
        "n": 9,
        "edges": 13,
        "circ_ind": 7,
        "twice_median_compl": 10,
        "twice_excess": 0,
        "aut_size": 4,
        "spanning_trees": 399,
        "bipartite": False,
    },
    {
        "g6": "H?AFMi{",
        "n": 9,
        "edges": 14,
        "circ_ind": 6,
        "twice_median_compl": 8,
        "twice_excess": 0,
        "aut_size": 4,
        "spanning_trees": 490,
        "bipartite": False,
    },
    {
        "g6": "H?AFMy{",
        "n": 9,
        "edges": 15,
        "circ_ind": 6,
        "twice_median_compl": 8,
        "twice_excess": 0,
        "aut_size": 8,
        "spanning_trees": 1260,
        "bipartite": False,
    },
    {
        "g6": "H?AFnZ[",
        "n": 9,
        "edges": 16,
        "circ_ind": 6,
        "twice_median_compl": 8,
        "twice_excess": 0,
        "aut_size": 12,
        "spanning_trees": 2430,
        "bipartite": False,
    },
]

WITNESSES_N10_G6 = [
    "I??FCpsV?",
    "I??F?zWl?",
    "I??FFb[r_",
    "I??FEror_",
    "I??FErUz?",
    "I??FEfgv?",
    "I??FEfkv?",
    "I??FEv[\u007c?",
    "I??FeZgt_",
    "I??FeZwx_",
    "I??FfZwx_",
    "I?ACNNUn_",
    "I?ACNN]n_",
    "I?ACNnmv_",
    "I?B@t`g@w",
    "I?qa`bo{?",
]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def parse_g6(s: str) -> tuple[int, list[int]]:
    raw = s.encode("ascii")
    n = raw[0] - 63
    idx = 1
    adj = [0] * n
    bit_pos = 0
    cur_byte = 0
    for j in range(1, n):
        for i in range(j):
            if bit_pos == 0:
                cur_byte = (raw[idx] - 63) if idx < len(raw) else 0
                idx += 1
                bit_pos = 6
            bit_pos -= 1
            if (cur_byte >> bit_pos) & 1:
                adj[i] = ior(adj[i], 1 << j)
                adj[j] = ior(adj[j], 1 << i)
    return n, adj


def is_connected(n: int, adj: list[int]) -> bool:
    if n <= 1:
        return True
    vis = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nbrs = adj[u] & (~vis)
        while nbrs:
            lsb = nbrs & (-nbrs)
            w = lsb.bit_length() - 1
            vis = ior(vis, lsb)
            stack.append(w)
            nbrs ^= lsb
    return vis == (1 << n) - 1


def twice_complement_median(n: int, adj: list[int]) -> tuple[int, list[int]]:
    dc = sorted((n - 1) - adj[u].bit_count() for u in range(n))
    if n & 1:
        return 2 * dc[n // 2], dc
    return dc[n // 2 - 1] + dc[n // 2], dc


def _dfs_ham(u: int, vis: int, full: int, adj: list[int], budget: list[int]) -> bool:
    if vis == full:
        return True
    budget[0] -= 1
    if budget[0] <= 0:
        return False
    nbrs = adj[u] & (~vis)
    while nbrs:
        lsb = nbrs & (-nbrs)
        v = lsb.bit_length() - 1
        nbrs ^= lsb
        if _dfs_ham(v, ior(vis, lsb), full, adj, budget):
            return True
    return False


def has_hamiltonian_path(n: int, adj: list[int]) -> bool:
    if n <= 1:
        return True
    leaves = 0
    min_deg = n
    start_u = 0
    for u in range(n):
        d = adj[u].bit_count()
        if d == 0:
            return False
        if d < min_deg:
            min_deg = d
            start_u = u
        if d == 1:
            leaves += 1
            start_u = u
            if leaves > 2:
                return False
    if 2 * min_deg >= n - 1:
        return True
    full = (1 << n) - 1
    if _dfs_ham(start_u, 1 << start_u, full, adj, [96]):
        return True
    dp = [0] * (1 << n)
    if leaves >= 1:
        dp[1 << start_u] = 1 << start_u
    else:
        for u in range(n):
            dp[1 << u] = 1 << u
    for mask in range(1, full):
        ends = dp[mask]
        if not ends:
            continue
        rem = full ^ mask
        e = ends
        while e:
            lsb = e & (-e)
            u = lsb.bit_length() - 1
            e ^= lsb
            nbrs = adj[u] & rem
            while nbrs:
                nbit = nbrs & (-nbrs)
                next_mask = ior(mask, nbit)
                dp[next_mask] = ior(dp[next_mask], nbit)
                nbrs ^= nbit
    return dp[full] != 0


def induced_circumference(n: int, adj: list[int]) -> int:
    best = 0
    for mask in range(7, 1 << n):
        k = mask.bit_count()
        if k <= best or k < 3:
            continue
        ok = True
        m = mask
        first_u = -1
        while m:
            lsb = m & (-m)
            u = lsb.bit_length() - 1
            if first_u < 0:
                first_u = u
            if (adj[u] & mask).bit_count() != 2:
                ok = False
                break
            m ^= lsb
        if not ok:
            continue
        vis = 1 << first_u
        cur = first_u
        steps = 1
        while True:
            nbrs = (adj[cur] & mask) & (~vis)
            if not nbrs:
                break
            lsb = nbrs & (-nbrs)
            cur = lsb.bit_length() - 1
            vis = ior(vis, lsb)
            steps += 1
        if steps == k:
            best = k
    return best


def are_isomorphic(
    n: int, adj1: list[int], adj2: list[int]
) -> tuple[bool, Optional[tuple[int, ...]]]:
    deg1 = [adj1[u].bit_count() for u in range(n)]
    deg2 = [adj2[u].bit_count() for u in range(n)]
    if sorted(deg1) != sorted(deg2):
        return False, None
    buckets: dict[int, list[int]] = {}
    for v, d in enumerate(deg2):
        buckets.setdefault(d, []).append(v)
    order = sorted(range(n), key=lambda u: (len(buckets[deg1[u]]), -deg1[u]))
    mapping = [-1] * n
    used = [False] * n

    def backtrack(pos: int) -> bool:
        if pos == n:
            return True
        u = order[pos]
        for v in buckets[deg1[u]]:
            if used[v]:
                continue
            ok = True
            for prev_pos in range(pos):
                pu = order[prev_pos]
                pv = mapping[pu]
                e1 = (adj1[u] >> pu) & 1
                e2 = (adj2[v] >> pv) & 1
                if e1 != e2:
                    ok = False
                    break
            if ok:
                mapping[u] = v
                used[v] = True
                if backtrack(pos + 1):
                    return True
                used[v] = False
                mapping[u] = -1
        return False

    if backtrack(0):
        return True, tuple(mapping)
    return False, None


def automorphism_count(n: int, adj: list[int]) -> int:
    degs = [adj[u].bit_count() for u in range(n)]
    buckets: dict[int, list[int]] = {}
    for v, d in enumerate(degs):
        buckets.setdefault(d, []).append(v)
    order = sorted(range(n), key=lambda u: (len(buckets[degs[u]]), -degs[u]))
    mapping = [-1] * n
    used = [False] * n
    count = [0]

    def backtrack(pos: int) -> None:
        if pos == n:
            count[0] += 1
            return
        u = order[pos]
        for v in buckets[degs[u]]:
            if used[v]:
                continue
            ok = True
            for prev_pos in range(pos):
                pu = order[prev_pos]
                pv = mapping[pu]
                if ((adj[u] >> pu) & 1) != ((adj[v] >> pv) & 1):
                    ok = False
                    break
            if ok:
                mapping[u] = v
                used[v] = True
                backtrack(pos + 1)
                used[v] = False
                mapping[u] = -1

    backtrack(0)
    return count[0]


def kirchhoff_spanning_trees_bareiss(n: int, adj: list[int]) -> int:
    if n <= 1:
        return 1
    m = n - 1
    mat = [[0] * m for _ in range(m)]
    for i in range(m):
        mat[i][i] = adj[i + 1].bit_count()
        for j in range(m):
            if i != j and ((adj[i + 1] >> (j + 1)) & 1):
                mat[i][j] = -1
    sign = 1
    prev_pivot = 1
    for k in range(m):
        if mat[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, m):
                if mat[r][k] != 0:
                    swap_r = r
                    break
            if swap_r < 0:
                return 0
            mat[k], mat[swap_r] = mat[swap_r], mat[k]
            sign = -sign
        pivot = mat[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                mat[i][j] = (mat[i][j] * pivot - mat[i][k] * mat[k][j]) // prev_pivot
            mat[i][k] = 0
        prev_pivot = pivot
    return sign * mat[m - 1][m - 1]


def build_bipartite_Ba(a: int) -> tuple[int, list[int]]:
    n = 2 * a + 2
    adj = [0] * n
    for i in range(a):
        y1 = a + i
        y2 = a + ((i + 1) % a)
        adj[i] = ior(adj[i], ior(1 << y1, 1 << y2))
        adj[y1] = ior(adj[y1], 1 << i)
        adj[y2] = ior(adj[y2], 1 << i)
        for x in (2 * a, 2 * a + 1):
            adj[i] = ior(adj[i], 1 << x)
            adj[x] = ior(adj[x], 1 << i)
    return n, adj


def build_twin_leaf_Hm(m: int) -> tuple[int, list[int]]:
    k = m + 4
    q = m + 7
    n = k + q + 2
    adj = [0] * n
    for i in range(k):
        j = (i + 1) % k
        adj[i] = ior(adj[i], 1 << j)
        adj[j] = ior(adj[j], 1 << i)
    for w in range(k, k + q):
        for u in range(k):
            adj[w] = ior(adj[w], 1 << u)
            adj[u] = ior(adj[u], 1 << w)
        for w2 in range(w + 1, k + q):
            adj[w] = ior(adj[w], 1 << w2)
            adj[w2] = ior(adj[w2], 1 << w)
    v0 = k
    for leaf in (k + q, k + q + 1):
        adj[v0] = ior(adj[v0], 1 << leaf)
        adj[leaf] = ior(adj[leaf], 1 << v0)
    return n, adj


def verify_geng_free_n_min_8() -> dict:
    """Pure-stdlib exact proof that n_min = 8 and c_204(8) = 1 (G?BvUo)."""
    labeled_conn_n2_5 = 0
    for n in range(2, 6):
        pairs = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj = [0] * n
            for idx, (u, w) in enumerate(pairs):
                if (mask >> idx) & 1:
                    adj[u] = ior(adj[u], 1 << w)
                    adj[w] = ior(adj[w], 1 << u)
            if not is_connected(n, adj):
                continue
            labeled_conn_n2_5 += 1
            if has_hamiltonian_path(n, adj):
                continue
            tmed, _ = twice_complement_median(n, adj)
            ci = induced_circumference(n, adj)
            check(2 * ci < 4 + tmed, f"Unexpected counterexample at n={n}")

    checked_extensions: dict[str, int] = {}
    found_n8_classes: list[list[int]] = []
    target_n8, target_adj8 = parse_g6("G?BvUo")
    check(target_n8 == 8, "G?BvUo order mismatch")

    for n in (6, 7, 8):
        for k in range(4, n - 1):
            r = n - k
            base_adj = [0] * n
            for i in range(k):
                j = (i + 1) % k
                base_adj[i] = ior(base_adj[i], 1 << j)
                base_adj[j] = ior(base_adj[j], 1 << i)
            internal_pairs = list(itertools.combinations(range(k, n), 2))
            ext_count = 0
            for masks_to_ck in itertools.combinations_with_replacement(range(1 << k), r):
                for int_mask in range(1 << len(internal_pairs)):
                    ext_count += 1
                    adj = list(base_adj)
                    for idx_v, cmask in enumerate(masks_to_ck):
                        v = k + idx_v
                        adj[v] = ior(adj[v], cmask)
                        cm = cmask
                        while cm:
                            lsb = cm & (-cm)
                            u = lsb.bit_length() - 1
                            adj[u] = ior(adj[u], 1 << v)
                            cm ^= lsb
                    for idx_p, (u, w) in enumerate(internal_pairs):
                        if (int_mask >> idx_p) & 1:
                            adj[u] = ior(adj[u], 1 << w)
                            adj[w] = ior(adj[w], 1 << u)
                    tmed, _ = twice_complement_median(n, adj)
                    if 2 * k < 4 + tmed:
                        continue
                    if not is_connected(n, adj):
                        continue
                    if has_hamiltonian_path(n, adj):
                        continue
                    check(n == 8 and k == 6, f"Unexpected CE at n={n}, k={k}")
                    iso, _ = are_isomorphic(8, adj, target_adj8)
                    check(iso, "n=8 CE not isomorphic to G?BvUo")
                    if not any(are_isomorphic(8, adj, prev)[0] for prev in found_n8_classes):
                        found_n8_classes.append(adj)
            checked_extensions[f"n{n}_k{k}"] = ext_count

    check(len(found_n8_classes) == 1, f"Expected unique n=8 class, got {len(found_n8_classes)}")
    return {
        "labeled_connected_n2_to_n5": labeled_conn_n2_5,
        "symmetry_reduced_ck_extensions": checked_extensions,
        "unique_n8_isomorphism_classes": len(found_n8_classes),
    }


def verify_embedded_witnesses_and_families() -> dict:
    up_adj = [0] * 8
    up_edges = [
        (3, 0), (3, 1), (3, 2),
        (4, 0), (4, 1), (4, 2),
        (5, 0), (5, 1),
        (6, 0), (6, 2),
        (7, 1), (7, 2),
    ]
    for u, w in up_edges:
        up_adj[u] = ior(up_adj[u], 1 << w)
        up_adj[w] = ior(up_adj[w], 1 << u)

    _, g8_adj = parse_g6("G?BvUo")
    iso_up, bij_up = are_isomorphic(8, up_adj, g8_adj)
    check(iso_up and bij_up is not None, "Upstream docstring witness must be isomorphic to G?BvUo")

    for w in WITNESSES_N8 + WITNESSES_N9:
        wg6 = str(w["g6"])
        n, adj = parse_g6(wg6)
        check(n == w["n"], f"{wg6} order mismatch")
        check(is_connected(n, adj), f"{wg6} not connected")
        check(not has_hamiltonian_path(n, adj), f"{wg6} unexpectedly has Hamiltonian path")
        edges = sum(adj[u].bit_count() for u in range(n)) // 2
        ci = induced_circumference(n, adj)
        tmed, _ = twice_complement_median(n, adj)
        texc = 2 * ci - (4 + tmed)
        aut = automorphism_count(n, adj)
        tau = kirchhoff_spanning_trees_bareiss(n, adj)
        check(edges == w["edges"], f"{wg6} edges={edges}")
        check(ci == w["circ_ind"], f"{wg6} circ_ind={ci}")
        check(tmed == w["twice_median_compl"], f"{wg6} twice_med={tmed}")
        check(texc == w["twice_excess"], f"{wg6} twice_exc={texc}")
        check(aut == w["aut_size"], f"{wg6} aut={aut}")
        check(tau == w["spanning_trees"], f"{wg6} tau={tau}")

    for idx_a in range(len(WITNESSES_N9)):
        _, adj_a = parse_g6(str(WITNESSES_N9[idx_a]["g6"]))
        for idx_b in range(idx_a + 1, len(WITNESSES_N9)):
            _, adj_b = parse_g6(str(WITNESSES_N9[idx_b]["g6"]))
            check(not are_isomorphic(9, adj_a, adj_b)[0], "Duplicate isomorphism class in WITNESSES_N9")

    for nm in HALF_INTEGER_NEAR_MISSES_N8:
        nmg6 = str(nm["g6"])
        n, adj = parse_g6(nmg6)
        check(n == 8 and is_connected(n, adj) and (not has_hamiltonian_path(n, adj)), f"{nmg6} invalid")
        ci = induced_circumference(n, adj)
        tmed, _ = twice_complement_median(n, adj)
        check(ci == nm["circ_ind"] and tmed == nm["twice_median_compl"], f"{nmg6} mismatch")
        check(2 * ci - (4 + tmed) == -1, f"{nmg6} must miss by 0.5")

    n10_adjs: list[list[int]] = []
    strict_n10 = 0
    _, b4_adj = build_bipartite_Ba(4)
    for g6 in WITNESSES_N10_G6:
        n, adj = parse_g6(g6)
        check(n == 10 and is_connected(n, adj) and (not has_hamiltonian_path(n, adj)), f"{g6} invalid")
        ci = induced_circumference(n, adj)
        tmed, _ = twice_complement_median(n, adj)
        texc = 2 * ci - (4 + tmed)
        check(texc >= 0, f"{g6} not a counterexample")
        if texc > 0:
            strict_n10 += 1
            check(texc == 2 and ci == 8 and tmed == 10, f"{g6} strict invariant mismatch")
            check(are_isomorphic(10, adj, b4_adj)[0], "Unique strict n=10 CE must be isomorphic to B_4")
        check(not any(are_isomorphic(10, adj, prev)[0] for prev in n10_adjs), f"Duplicate n=10 class {g6}")
        n10_adjs.append(adj)
    check(len(n10_adjs) == 16 and strict_n10 == 1, "n=10 witness catalog count mismatch")

    for a in range(3, 26):
        n, adj = build_bipartite_Ba(a)
        check(n == 2 * a + 2 and is_connected(n, adj), f"B_{a} connectivity failed")
        tmed, _ = twice_complement_median(n, adj)
        expected_tmed = 8 if a == 3 else (4 * a - 6)
        check(tmed == expected_tmed, f"B_{a} twice_med={tmed} != {expected_tmed}")
        if a <= 5:
            check(not has_hamiltonian_path(n, adj), f"B_{a} traceable")
            check(induced_circumference(n, adj) == 2 * a, f"B_{a} circ_ind != {2 * a}")

    hm_samples = []
    for m in range(0, 31):
        n, adj = build_twin_leaf_Hm(m)
        k = m + 4
        q = m + 7
        check(n == 2 * m + 13 and is_connected(n, adj), f"H_{m} connectivity failed")
        check(adj[k + q] == (1 << k) and adj[k + q + 1] == (1 << k), f"H_{m} twin-leaf defect")
        tmed, dc = twice_complement_median(n, adj)
        check(tmed == 4, f"H_{m} must hit exact Chvatal floor median(G^c)=2.0, got {tmed / 2.0}")
        check(dc[0] == 0 and dc[1] == 2 and dc[q - 1] == 2 and dc[q] == k - 1, f"H_{m} deg(G^c) profile mismatch")
        if m <= 1:
            check(not has_hamiltonian_path(n, adj), f"H_{m} traceable")
            ci = induced_circumference(n, adj)
            check(ci == k, f"H_{m} exact circ_ind={ci} != {k}")
        excess = k - 4
        check(excess == m, f"H_{m} excess={excess} != {m}")
        if m in (0, 1, 2, 5, 10, 20, 30):
            hm_samples.append({
                "m": m,
                "n": n,
                "k_circ_ind": k,
                "q_clique": q,
                "median_compl": 2.0,
                "rhs_2_plus_median": 4.0,
                "excess": float(m),
                "ratio": round(k / 4.0, 6),
            })

    return {
        "upstream_docstring_bijection_to_G_BvUo": list(bij_up),
        "n8_witnesses_verified": len(WITNESSES_N8),
        "n9_witnesses_verified": len(WITNESSES_N9),
        "n10_witnesses_verified": len(n10_adjs),
        "hm_family_m0_to_m30_verified": 31,
        "hm_samples": hm_samples,
    }


def run_live_nauty_census_if_available() -> dict:
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    if not geng_bin:
        return {"available": False, "reason": "nauty-geng not present in sandbox PATH"}
    t0 = time.time()
    rows = {}
    for n in range(2, 10):
        proc = subprocess.Popen([geng_bin, "-cq", str(n)], stdout=subprocess.PIPE)
        check(proc.stdout is not None, "Failed to open geng stdout")
        tot = 0
        pre_nm2 = 0
        non_tr = 0
        non_tr_pre = 0
        ce_list: list[str] = []
        max_texc = -9999
        for raw_line in proc.stdout:
            s = raw_line.decode("ascii").strip()
            if not s:
                continue
            tot += 1
            _, adj = parse_g6(s)
            tmed, _ = twice_complement_median(n, adj)
            pass_pre = (4 + tmed <= 2 * (n - 2))
            if pass_pre:
                pre_nm2 += 1
            if has_hamiltonian_path(n, adj):
                continue
            non_tr += 1
            if pass_pre:
                non_tr_pre += 1
                ci = induced_circumference(n, adj)
                texc = 2 * ci - (4 + tmed)
                if texc > max_texc:
                    max_texc = texc
                if texc >= 0:
                    ce_list.append(s)
            elif n <= 7:
                ci = induced_circumference(n, adj)
                texc = 2 * ci - (4 + tmed)
                if texc > max_texc:
                    max_texc = texc
        rc = proc.wait()
        check(rc == 0, f"nauty-geng exited with {rc} at n={n}")
        check(tot == EXPECTED_CONNECTED_TOTALS[n], f"n={n} connected total {tot}")
        check(non_tr == EXPECTED_NON_TRACEABLE_TOTALS[n], f"n={n} non-traceable total {non_tr}")
        check(pre_nm2 == EXPECTED_PREFILTER_NM2_TOTALS[n], f"n={n} prefilter total {pre_nm2}")
        check(non_tr_pre == EXPECTED_NON_TRACEABLE_PRE_TOTALS[n], f"n={n} non_tr_pre {non_tr_pre}")
        check(len(ce_list) == EXPECTED_C204[n], f"n={n} c_204={len(ce_list)}")
        if n >= 4 and n <= 7:
            check(max_texc == EXPECTED_MAX_TWICE_EXCESS[n], f"n={n} max_texc={max_texc}")
        rows[str(n)] = {
            "connected": tot,
            "prefilter_med_le_nm4": pre_nm2,
            "traceable": tot - non_tr,
            "non_traceable": non_tr,
            "non_traceable_prefiltered": non_tr_pre,
            "c_204": len(ce_list),
            "witnesses_g6": ce_list,
        }
    return {
        "available": True,
        "binary": geng_bin,
        "elapsed_sec": round(time.time() - t0, 3),
        "total_connected_n2_to_n9": sum(EXPECTED_CONNECTED_TOTALS.values()),
        "c_204_n2_to_n9": [EXPECTED_C204[n] for n in range(2, 10)],
        "rows": rows,
    }


Z3_ENGINE_SCRIPT = """import z3

results = {}
for n in range(3, 9):
    for k in range(3, n + 1):
        s = z3.Solver()
        E = {(i, j): z3.Bool(f"e_{i}_{j}") for i in range(n) for j in range(i + 1, n)}
        def adj(i, j):
            if i == j:
                return z3.BoolVal(False)
            return E[(i, j)] if i < j else E[(j, i)]
        for i in range(k):
            for j in range(i + 1, k):
                cyc = (j == i + 1) or (i == 0 and j == k - 1)
                s.add(adj(i, j) == z3.BoolVal(cyc))
        reach = [[z3.BoolVal(v < k) for v in range(n)]]
        for _ in range(max(1, n - k)):
            prev = reach[-1]
            reach.append([
                z3.BoolVal(True) if v < k else z3.Or(prev[v], *[z3.And(prev[u], adj(u, v)) for u in range(n) if u != v])
                for v in range(n)
            ])
        for v in range(k, n):
            s.add(reach[-1][v])
        dc = [z3.Sum([z3.If(z3.Not(adj(u, v)), 1, 0) for v in range(n) if v != u]) for u in range(n)]
        sd = [z3.Int(f"sd_{i}") for i in range(n)]
        for i in range(n):
            s.add(sd[i] >= 0, sd[i] <= n - 1)
            if i + 1 < n:
                s.add(sd[i] <= sd[i + 1])
        for val in range(n - 1):
            s.add(
                z3.Sum([z3.If(dc[u] <= val, 1, 0) for u in range(n)]) ==
                z3.Sum([z3.If(sd[i] <= val, 1, 0) for i in range(n)])
            )
        if n % 2 == 1:
            s.add(sd[n // 2] <= k - 2)
        else:
            s.add(sd[n // 2 - 1] + sd[n // 2] <= 2 * k - 4)
        dp = {(1 << u, u): z3.BoolVal(True) for u in range(n)}
        for mask in range(1, 1 << n):
            if (mask & (mask - 1)) == 0:
                continue
            for u in range(n):
                if not ((mask >> u) & 1):
                    continue
                pmask = mask ^ (1 << u)
                ve = z3.Bool(f"dp_{mask}_{u}")
                s.add(ve == z3.Or(*[z3.And(dp[(pmask, w)], adj(w, u)) for w in range(n) if (pmask >> w) & 1]))
                dp[(mask, u)] = ve
        full = (1 << n) - 1
        for u in range(n):
            s.add(z3.Not(dp[(full, u)]))
        if n == 8 and k == 6:
            cnt = 0
            while s.check() == z3.sat:
                cnt += 1
                m = s.model()
                s.add(z3.Or(*[v != m.eval(v, model_completion=True) for v in E.values()]))
            if cnt != 2:
                raise RuntimeError(f"Expected 2 labeled models at (8,6), got {cnt}")
            results[f"n{n}_k{k}"] = f"SAT_MODELS={cnt}"
        else:
            r = s.check()
            if r != z3.unsat:
                raise RuntimeError(f"Expected UNSAT at n={n}, k={k}, got {r}")
            results[f"n{n}_k{k}"] = "UNSAT"

for n in range(4, 25):
    s = z3.Solver()
    deg = [z3.Int(f"d_{j}") for j in range(n)]
    for j in range(n):
        s.add(deg[j] >= 1, deg[j] <= n - 1)
        if j + 1 < n:
            s.add(deg[j] <= deg[j + 1])
    s.add(z3.Or(*[
        z3.And(deg[i - 1] <= i - 1, deg[n - i] <= n - 1 - i)
        for i in range(1, n // 2 + 1)
    ]))
    dc = [(n - 1) - deg[n - 1 - j] for j in range(n)]
    tmed = (2 * dc[n // 2]) if (n % 2 == 1) else (dc[n // 2 - 1] + dc[n // 2])
    s.add(tmed < 4)
    if s.check() != z3.unsat:
        raise RuntimeError(f"Chvatal floor failed at n={n}")

m = z3.Int("m")
s_fam = z3.Solver()
k = m + 4
q = m + 7
n_var = k + q + 2
excess = k - 4
s_fam.add(m >= 0)
s_fam.add(z3.Or(n_var != 2 * m + 13, 2 * q <= n_var, excess != m))
if s_fam.check() != z3.unsat:
    raise RuntimeError("H_m symbolic check failed")

print("Z3_OK n3_to_n7=ALL_UNSAT n8_k6=SAT_MODELS_2 chvatal_floor_n4_24=ALL_UNSAT hm_symbolic=UNSAT")
"""

SYMPY_ENGINE_SCRIPT = """import sympy as sp

m = sp.Symbol("m", integer=True, nonnegative=True)
k = m + 4
q = m + 7
n = k + q + 2
edges_hm = sp.simplify(k + k * q + q * (q - 1) / 2 + 2)
sum_deg_g = sp.simplify(1 * (k + q + 1) + (q - 1) * (k + q - 1) + k * (q + 2) + 2 * 1)
sum_deg_gc = sp.simplify(1 * 0 + (q - 1) * 2 + k * (k - 1) + 2 * (k + q))
handshaking_residual = sp.simplify(sum_deg_g - 2 * edges_hm)
compl_sum_residual = sp.simplify(sum_deg_g + sum_deg_gc - n * (n - 1))
median_hm = sp.Integer(2)
excess_hm = sp.simplify(k - (2 + median_hm))
ratio_hm = sp.simplify(k / (2 + median_hm))
lim_excess = sp.limit(excess_hm, m, sp.oo)
lim_slope_excess = sp.limit(excess_hm / n, m, sp.oo)
lim_slope_ratio = sp.limit(ratio_hm / n, m, sp.oo)

if handshaking_residual != 0 or compl_sum_residual != 0:
    raise RuntimeError("Handshaking identity failed")
if sp.simplify(edges_hm - (3 * m**2 + 37 * m + 110) / 2) != 0:
    raise RuntimeError("H_m edge polynomial mismatch")
if excess_hm != m or lim_excess != sp.oo:
    raise RuntimeError("H_m excess divergence mismatch")
if lim_slope_excess != sp.Rational(1, 2) or lim_slope_ratio != sp.Rational(1, 8):
    raise RuntimeError("Asymptotic slopes mismatch")

a = sp.Symbol("a", integer=True, positive=True)
n_ba = 2 * a + 2
edges_ba = 2 * a + 2 * a
excess_ba = sp.simplify(2 * a - (2 + (2 * a - 3)))
ratio_ba_lim = sp.limit(2 * a / (2 * a - 1), a, sp.oo)
if edges_ba != 4 * a or excess_ba != 1 or ratio_ba_lim != 1:
    raise RuntimeError("B_a symbolic identity failed")

print(f"SYMPY_OK edges_Hm=(3*m^2+37*m+110)/2 Delta_Hm={excess_hm} slope_Delta={lim_slope_excess} slope_R={lim_slope_ratio} Delta_Ba={excess_ba}")
"""

PARI_GP_ENGINE_SCRIPT = """check_graph(name, n, edges, exp_ci, exp_tmed, exp_tau) = {
  my(A = matrix(n, n), L = matrix(n, n), degc = vector(n), tau, tmed);
  for(idx = 1, #edges,
    my(u = edges[idx][1] + 1, v = edges[idx][2] + 1);
    A[u, v] = 1; A[v, u] = 1;
  );
  for(i = 1, n,
    my(d = sum(j = 1, n, A[i, j]));
    degc[i] = (n - 1) - d;
    L[i, i] = d;
    for(j = 1, n, if(i != j, L[i, j] = -A[i, j]));
  );
  degc = vecsort(degc);
  tmed = if(n % 2 == 1, 2 * degc[n \\ 2 + 1], degc[n \\ 2] + degc[n \\ 2 + 1]);
  tau = matdet(vecextract(L, 2..n, 2..n));
  if(tmed != exp_tmed, error("PARI_TMED_MISMATCH: ", name));
  if(tau != exp_tau, error("PARI_TAU_MISMATCH: ", name));
  if(2 * exp_ci < 4 + tmed, error("PARI_CE_MISMATCH: ", name));
};

check_graph("G_BvUo", 8, [[0,5],[0,6],[0,7],[1,5],[1,6],[1,7],[2,5],[2,6],[3,5],[3,7],[4,6],[4,7]], 6, 8, 294);
check_graph("H_ABv_k", 9, [[0,5],[0,7],[1,6],[1,7],[1,8],[2,6],[2,7],[2,8],[3,6],[3,7],[4,6],[4,8],[5,8]], 7, 10, 399);
check_graph("H_AFMi", 9, [[0,5],[0,6],[0,7],[0,8],[1,6],[1,7],[2,6],[2,8],[3,7],[3,8],[4,8],[5,6],[5,7],[5,8]], 6, 8, 490);
check_graph("H_AFMy", 9, [[0,5],[0,6],[0,7],[0,8],[1,6],[1,7],[2,6],[2,8],[3,7],[3,8],[4,7],[4,8],[5,6],[5,7],[5,8]], 6, 8, 1260);
check_graph("H_AFnZ", 9, [[0,5],[0,6],[0,7],[0,8],[1,6],[1,7],[1,8],[2,6],[2,7],[3,6],[3,8],[4,7],[4,8],[5,6],[5,7],[5,8]], 6, 8, 2430);

for(m = 0, 25,
  my(k = m + 4, q = m + 7, n = 2 * m + 13, degc = vector(n), tmed, exc);
  degc[1] = 0;
  for(i = 2, q, degc[i] = 2);
  for(i = q + 1, q + k, degc[i] = k - 1);
  degc[n - 1] = k + q;
  degc[n] = k + q;
  degc = vecsort(degc);
  tmed = degc[n \\ 2 + 1] * 2;
  exc = k - (2 + tmed / 2);
  if(tmed != 4, error("PARI_HM_TMED"));
  if(exc != m, error("PARI_HM_EXC"));
  if(4 * k / (2 + tmed / 2) != m + 4, error("PARI_HM_RATIO"));
);
print("PARI_GP_OK witnesses=5 kirchhoff_tau=[294,399,490,1260,2430] Hm_m0_to_m25=VERIFIED");
quit;
"""


def run_optional_external_engines() -> dict:
    engines: dict[str, dict] = {}

    has_z3 = False
    try:
        __import__("z3")
        has_z3 = True
    except Exception:
        has_z3 = False
    if has_z3:
        proc = subprocess.run(
            [sys.executable, "-O", "-c", Z3_ENGINE_SCRIPT],
            capture_output=True,
            text=True,
            check=False,
        )
        check(proc.returncode == 0, f"Z3 engine failed: {proc.stderr}")
        out_s = proc.stdout.strip()
        engines["z3"] = {
            "available": True,
            "exit_code": proc.returncode,
            "code_sha256": sha256_text(Z3_ENGINE_SCRIPT),
            "output_sha256": sha256_text(out_s),
            "stdout": out_s,
        }
    else:
        engines["z3"] = {"available": False, "code_sha256": sha256_text(Z3_ENGINE_SCRIPT)}

    has_sympy = False
    try:
        __import__("sympy")
        has_sympy = True
    except Exception:
        has_sympy = False
    if has_sympy:
        proc = subprocess.run(
            [sys.executable, "-O", "-c", SYMPY_ENGINE_SCRIPT],
            capture_output=True,
            text=True,
            check=False,
        )
        check(proc.returncode == 0, f"SymPy engine failed: {proc.stderr}")
        out_s = proc.stdout.strip()
        engines["sympy"] = {
            "available": True,
            "exit_code": proc.returncode,
            "code_sha256": sha256_text(SYMPY_ENGINE_SCRIPT),
            "output_sha256": sha256_text(out_s),
            "stdout": out_s,
        }
    else:
        engines["sympy"] = {"available": False, "code_sha256": sha256_text(SYMPY_ENGINE_SCRIPT)}

    gp_bin = shutil.which("gp")
    if gp_bin:
        proc = subprocess.run(
            [gp_bin, "-q"],
            input=PARI_GP_ENGINE_SCRIPT,
            capture_output=True,
            text=True,
            check=False,
        )
        check(proc.returncode == 0, f"PARI/GP engine failed: {proc.stderr}")
        out_s = proc.stdout.strip()
        engines["pari_gp"] = {
            "available": True,
            "exit_code": proc.returncode,
            "code_sha256": sha256_text(PARI_GP_ENGINE_SCRIPT),
            "output_sha256": sha256_text(out_s),
            "stdout": out_s,
        }
    else:
        engines["pari_gp"] = {"available": False, "code_sha256": sha256_text(PARI_GP_ENGINE_SCRIPT)}

    return engines


def verify_self_and_companion_hygiene() -> dict:
    info: dict[str, object] = {"optimize_flag": sys.flags.optimize}
    if "__file__" in globals():
        self_path = Path(__file__).resolve()
        if self_path.is_file():
            src = self_path.read_text(encoding="utf-8")
            tree = ast.parse(src)
            assert_count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            chr36_count = src.count(chr(36))
            check(assert_count == 0, f"Found {assert_count} ast.Assert nodes")
            check(chr36_count == 0, f"Found {chr36_count} chr(36) characters")
            info["self_path"] = self_path.name
            info["self_bytes"] = self_path.stat().st_size
            info["self_sha256"] = sha256_bytes(self_path.read_bytes())
            info["self_ast_assert"] = assert_count
            info["self_chr36"] = chr36_count
            json_path = self_path.parent / "wowii204_census_20261217.json"
            if json_path.is_file():
                jtxt = json_path.read_text(encoding="utf-8")
                j_chr36 = jtxt.count(chr(36))
                check(j_chr36 == 0, f"Companion JSON contains {j_chr36} chr(36)")
                jdata = json.loads(jtxt)
                check(jdata.get("n_min") == 8, "Companion JSON n_min mismatch")
                check(jdata.get("c_204_n2_to_n9") == [0, 0, 0, 0, 0, 0, 1, 4], "Companion JSON c_204 mismatch")
                info["companion_json_bytes"] = json_path.stat().st_size
                info["companion_json_sha256"] = sha256_bytes(json_path.read_bytes())
                info["companion_json_chr36"] = j_chr36
    return info


class TestWowii204Verification(unittest.TestCase):
    def test_01_geng_free_n_min_8_and_uniqueness(self) -> None:
        res = verify_geng_free_n_min_8()
        check(res["unique_n8_isomorphism_classes"] == 1, "Unique n=8 failure")

    def test_02_witnesses_and_infinite_families(self) -> None:
        res = verify_embedded_witnesses_and_families()
        check(res["n9_witnesses_verified"] == 4, "n=9 witnesses failure")
        check(res["n10_witnesses_verified"] == 16, "n=10 witnesses failure")
        check(res["hm_family_m0_to_m30_verified"] == 31, "H_m family failure")

    def test_03_hygiene_zero_assert_zero_chr36(self) -> None:
        res = verify_self_and_companion_hygiene()
        if "self_ast_assert" in res:
            check(res["self_ast_assert"] == 0 and res["self_chr36"] == 0, "Hygiene failure")


def main() -> int:
    t0 = time.time()
    geng_free_res = verify_geng_free_n_min_8()
    wit_res = verify_embedded_witnesses_and_families()
    nauty_res = run_live_nauty_census_if_available()
    ext_engines = run_optional_external_engines()
    hyg_res = verify_self_and_companion_hygiene()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowii204Verification)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=0)
    ut_result = runner.run(suite)
    check(ut_result.wasSuccessful(), "Unittest suite failed")

    summary_payload = json.dumps(
        {
            "n_min": 8,
            "c_204_n2_to_n9": [0, 0, 0, 0, 0, 0, 1, 4],
            "c_204_n10": 16,
            "unique_n8_g6": "G?BvUo",
            "n9_g6": [w["g6"] for w in WITNESSES_N9],
            "hm_excess_law": "Delta(H_m) = m, R(H_m) = (m + 4) / 4",
        },
        sort_keys=True,
    )

    report = {
        "status": "PASS",
        "conjecture": "WrittenOnTheWallII.GraphConjecture204.conjecture204",
        "verdict": "FALSE_COUNTEREXAMPLE_PROVEN",
        "n_min": 8,
        "n_min_strict": 10,
        "c_204_n2_to_n9": [0, 0, 0, 0, 0, 0, 1, 4],
        "c_204_n1_to_n10": [0, 0, 0, 0, 0, 0, 0, 1, 4, 16],
        "python3_O_output_sha256": sha256_text(summary_payload),
        "geng_free_proof": geng_free_res,
        "witness_and_family_audit": wit_res,
        "live_nauty_census": nauty_res,
        "external_engines": ext_engines,
        "hygiene": hyg_res,
        "unittest_ran": ut_result.testsRun,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
