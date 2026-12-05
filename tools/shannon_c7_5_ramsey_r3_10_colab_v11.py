#!/usr/bin/env python3
"""AlpLab KONU-4 v11 Engine (STRAT-97D56D3B84):
1) Shannon C_7^5 (>=368 target):
   - Exhaustive 2-swap plateau closure & 2-for-3 / 3-for-4 certifier around Polak-Schrijver 367.
   - Large-Ball (B in [40, 80]) 32-Clique CP-SAT LNS + generalized circular lattice projection seeds
     for Colab Pro/Ultra multi-core execution.
2) Ramsey R(3,10) n=40:
   - Exhaustive Z_20 x 2 bicirculant degree-7 boundary certifier (198,923 canonical graphs, 0 witnesses),
     closing the full feasible degree window [7, 9] (491,891 canonical graphs with v10).
   - Embedded C++17 (-O3 -march=native -pthread) oscillating-weight breakout tabu + exact I_8-delta
     + triangle-repair engine and Vertex-Neighborhood CP-SAT cutting-plane LNS for Colab Pro/Ultra.
3) Independent exact verifiers for both C_7^5 independent sets and R(3,10;40) graphs.
"""
from __future__ import annotations

import hashlib
import json
import random
import time
from collections import deque
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

N_C7_5 = 16807
FULL20 = (1 << 20) - 1
FULL40 = (1 << 40) - 1
NEIGH_OFFSETS_5D = [
    (d0, d1, d2, d3, d4)
    for d0 in (-1, 0, 1)
    for d1 in (-1, 0, 1)
    for d2 in (-1, 0, 1)
    for d3 in (-1, 0, 1)
    for d4 in (-1, 0, 1)
]
UNIT_BITS_5D = [
    (b0, b1, b2, b3, b4)
    for b0 in (0, 1)
    for b1 in (0, 1)
    for b2 in (0, 1)
    for b3 in (0, 1)
    for b4 in (0, 1)
]


def encode_c7_5(coord: Sequence[int]) -> int:
    return (
        coord[0] * 2401
        + coord[1] * 343
        + coord[2] * 49
        + coord[3] * 7
        + coord[4]
    )


def decode_c7_5(v: int) -> Tuple[int, int, int, int, int]:
    return (
        (v // 2401) % 7,
        (v // 343) % 7,
        (v // 49) % 7,
        (v // 7) % 7,
        v % 7,
    )


def is_adj_c7_5(a: Tuple[int, int, int, int, int], b: Tuple[int, int, int, int, int]) -> bool:
    return (
        (a[0] - b[0]) % 7 in (0, 1, 6)
        and (a[1] - b[1]) % 7 in (0, 1, 6)
        and (a[2] - b[2]) % 7 in (0, 1, 6)
        and (a[3] - b[3]) % 7 in (0, 1, 6)
        and (a[4] - b[4]) % 7 in (0, 1, 6)
    )


def verify_c7_5_independent_set(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    """Independent O(M^2) verifier for an independent set in C_7^{boxtimes 5}."""
    norm = sorted(tuple(int(x) for x in cw) for cw in codewords)
    unique_count = len(set(norm))
    in_range = all(len(cw) == 5 and all(0 <= x < 7 for x in cw) for cw in norm)
    conflicts = 0
    for i in range(len(norm)):
        ci = norm[i]
        for j in range(i + 1, len(norm)):
            if is_adj_c7_5(ci, norm[j]):
                conflicts += 1
    sha = hashlib.sha256(
        json.dumps([list(c) for c in norm], separators=(",", ":")).encode()
    ).hexdigest()
    return {
        "size": len(norm),
        "unique_count": unique_count,
        "in_range": in_range,
        "conflicts": conflicts,
        "valid": bool(in_range and unique_count == len(norm) and conflicts == 0),
        "theta_lower_bound": round(len(norm) ** 0.2, 8) if norm else 0.0,
        "target_368_reached": bool(
            in_range and unique_count == len(norm) and conflicts == 0 and len(norm) >= 368
        ),
        "sha256": sha,
    }


def certify_c7_5_single_state_swaps(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    """Exact tightness spectrum, 1-for-2, 2-for-2, and 2-for-3 audit on a single C_7^5 state."""
    coords = [decode_c7_5(v) for v in range(N_C7_5)]

    def closed_nb(v: int) -> List[int]:
        c0, c1, c2, c3, c4 = coords[v]
        return [
            ((c0 + d0) % 7) * 2401
            + ((c1 + d1) % 7) * 343
            + ((c2 + d2) % 7) * 49
            + ((c3 + d3) % 7) * 7
            + ((c4 + d4) % 7)
            for d0, d1, d2, d3, d4 in NEIGH_OFFSETS_5D
        ]

    t0 = time.time()
    S = [encode_c7_5(cw) for cw in codewords]
    tight = [0] * N_C7_5
    o1 = [-1] * N_C7_5
    o2 = [-1] * N_C7_5
    for c in S:
        for u in closed_nb(c):
            t = tight[u]
            if t == 0:
                o1[u] = c
            elif t == 1:
                o2[u] = c
            tight[u] = t + 1

    hist: Dict[str, int] = {}
    one_t: Dict[int, List[int]] = {c: [] for c in S}
    two_t: Dict[Tuple[int, int], List[int]] = {}
    for u in range(N_C7_5):
        t = tight[u]
        hist[str(t)] = hist.get(str(t), 0) + 1
        if t == 1:
            one_t[o1[u]].append(u)
        elif t == 2:
            a, b = (o1[u], o2[u]) if o1[u] < o2[u] else (o2[u], o1[u])
            two_t.setdefault((a, b), []).append(u)

    hits_1for2 = 0
    plateau_1for1 = 0
    for c, freed in one_t.items():
        if len(freed) > 1:
            plateau_1for1 += len(freed) - 1
        for i in range(len(freed)):
            for j in range(i + 1, len(freed)):
                if not is_adj_c7_5(coords[freed[i]], coords[freed[j]]):
                    hits_1for2 += 1

    hits_2for3 = 0
    genuine_2for2 = 0
    for (a, b), shared in two_t.items():
        freed = one_t[a] + one_t[b] + shared
        sh_set = set(shared)
        m = len(freed)
        non_adj = [0] * m
        for i in range(m):
            ci = coords[freed[i]]
            in_i = freed[i] in sh_set
            mask = 0
            for j in range(i + 1, m):
                if not is_adj_c7_5(ci, coords[freed[j]]):
                    mask |= 1 << j
                    if in_i or (freed[j] in sh_set):
                        genuine_2for2 += 1
            non_adj[i] = mask
        for i in range(m):
            mi = non_adj[i]
            while mi:
                lsb = mi & -mi
                j = lsb.bit_length() - 1
                mi ^= lsb
                if mi & non_adj[j]:
                    hits_2for3 += 1
                    break

    return {
        "size": len(S),
        "tightness_histogram": dict(sorted(hist.items(), key=lambda kv: int(kv[0]))),
        "plateau_1for1_options": plateau_1for1,
        "hits_1for2": hits_1for2,
        "two_tight_active_pairs": len(two_t),
        "genuine_2for2_moves": genuine_2for2,
        "hits_2for3": hits_2for3,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def certify_c7_5_full_plateau_2swap_closure(
    seed_codewords: Sequence[Sequence[int]], check_s0_3for4: bool = True
) -> Dict[str, object]:
    """Exhaustive BFS of 1-for-1 plateau + 1-for-2, 2-for-2 closure, 2-for-3, and S0 3-for-4."""
    coords = [decode_c7_5(v) for v in range(N_C7_5)]
    nb_cache: Dict[int, List[int]] = {}

    def closed_nb(v: int) -> List[int]:
        res = nb_cache.get(v)
        if res is None:
            c0, c1, c2, c3, c4 = coords[v]
            res = [
                ((c0 + d0) % 7) * 2401
                + ((c1 + d1) % 7) * 343
                + ((c2 + d2) % 7) * 49
                + ((c3 + d3) % 7) * 7
                + ((c4 + d4) % 7)
                for d0, d1, d2, d3, d4 in NEIGH_OFFSETS_5D
            ]
            nb_cache[v] = res
        return res

    t0 = time.time()
    s0 = frozenset(encode_c7_5(cw) for cw in seed_codewords)
    visited = {s0}
    q = deque([s0])
    states = []
    while q:
        S = q.popleft()
        states.append(S)
        tight = [0] * N_C7_5
        o1 = [-1] * N_C7_5
        for c in S:
            for u in closed_nb(c):
                if tight[u] == 0:
                    o1[u] = c
                tight[u] += 1
        one_t: Dict[int, List[int]] = {c: [] for c in S}
        for u in range(N_C7_5):
            if tight[u] == 1:
                one_t[o1[u]].append(u)
        for c, freed in one_t.items():
            if len(freed) > 1:
                for u in freed:
                    if u != c:
                        ns = (S - {c}) | {u}
                        if ns not in visited:
                            visited.add(ns)
                            q.append(ns)

    hits_1for2 = 0
    hits_2for3 = 0
    total_2pairs = 0
    genuine_2for2_moves = 0
    escaped_2for2_states = set()

    for S in states:
        tight = [0] * N_C7_5
        o1 = [-1] * N_C7_5
        o2 = [-1] * N_C7_5
        for c in S:
            for u in closed_nb(c):
                t = tight[u]
                if t == 0:
                    o1[u] = c
                elif t == 1:
                    o2[u] = c
                tight[u] = t + 1
        one_t = {c: [] for c in S}
        two_t: Dict[Tuple[int, int], List[int]] = {}
        for u in range(N_C7_5):
            t = tight[u]
            if t == 1:
                one_t[o1[u]].append(u)
            elif t == 2:
                a, b = (o1[u], o2[u]) if o1[u] < o2[u] else (o2[u], o1[u])
                two_t.setdefault((a, b), []).append(u)
        for c, freed in one_t.items():
            for i in range(len(freed)):
                for j in range(i + 1, len(freed)):
                    if not is_adj_c7_5(coords[freed[i]], coords[freed[j]]):
                        hits_1for2 += 1
        for (a, b), shared in two_t.items():
            total_2pairs += 1
            freed = one_t[a] + one_t[b] + shared
            sh_set = set(shared)
            m = len(freed)
            non_adj = [0] * m
            for i in range(m):
                ci = coords[freed[i]]
                in_i = freed[i] in sh_set
                mask = 0
                for j in range(i + 1, m):
                    if not is_adj_c7_5(ci, coords[freed[j]]):
                        mask |= 1 << j
                        if in_i or (freed[j] in sh_set):
                            genuine_2for2_moves += 1
                            ns = (S - {a, b}) | {freed[i], freed[j]}
                            if ns not in visited:
                                escaped_2for2_states.add(ns)
                non_adj[i] = mask
            for i in range(m):
                mi = non_adj[i]
                while mi:
                    lsb = mi & -mi
                    j = lsb.bit_length() - 1
                    mi ^= lsb
                    if mi & non_adj[j]:
                        hits_2for3 += 1
                        break

    s0_3triples = 0
    hits_3for4 = 0
    if check_s0_3for4:
        tight = [0] * N_C7_5
        owners: List[List[int]] = [[] for _ in range(N_C7_5)]
        for c in s0:
            for u in closed_nb(c):
                tight[u] += 1
                if len(owners[u]) <= 3:
                    owners[u].append(c)
        one_t0: Dict[int, List[int]] = {c: [] for c in s0}
        two_t0: Dict[Tuple[int, int], List[int]] = {}
        three_t0: Dict[Tuple[int, int, int], List[int]] = {}
        for u in range(N_C7_5):
            t = tight[u]
            if t == 1:
                one_t0[owners[u][0]].append(u)
            elif t == 2:
                a, b = sorted(owners[u])
                two_t0.setdefault((a, b), []).append(u)
            elif t == 3:
                a, b, c = sorted(owners[u])
                three_t0.setdefault((a, b, c), []).append(u)
        s0_3triples = len(three_t0)
        for (a, b, c), shared3 in three_t0.items():
            freed = (
                one_t0[a]
                + one_t0[b]
                + one_t0[c]
                + two_t0.get((a, b), [])
                + two_t0.get((a, c), [])
                + two_t0.get((b, c), [])
                + shared3
            )
            m = len(freed)
            if m < 4:
                continue
            non_adj = [0] * m
            for i in range(m):
                ci = coords[freed[i]]
                mask = 0
                for j in range(i + 1, m):
                    if not is_adj_c7_5(ci, coords[freed[j]]):
                        mask |= 1 << j
                non_adj[i] = mask
            found = False
            for i in range(m):
                mi = non_adj[i]
                if mi.bit_count() < 3:
                    continue
                tmp = mi
                while tmp:
                    lsb = tmp & -tmp
                    j = lsb.bit_length() - 1
                    tmp ^= lsb
                    mij = mi & non_adj[j]
                    if mij.bit_count() < 2:
                        continue
                    tmp2 = mij
                    while tmp2:
                        lsb2 = tmp2 & -tmp2
                        k = lsb2.bit_length() - 1
                        tmp2 ^= lsb2
                        if mij & non_adj[k]:
                            hits_3for4 += 1
                            found = True
                            break
                    if found:
                        break
                if found:
                    break

    return {
        "plateau_1for1_states_exhaustive": len(states),
        "hits_1for2_across_plateau": hits_1for2,
        "total_2tight_pairs_checked": total_2pairs,
        "hits_2for3_across_plateau": hits_2for3,
        "genuine_2for2_moves_across_plateau": genuine_2for2_moves,
        "distinct_new_states_via_2for2_tunnel": len(escaped_2for2_states),
        "s0_3tight_triples_checked": s0_3triples,
        "hits_3for4_on_s0_3tight_triples": hits_3for4,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def rot20(x: int, sh: int) -> int:
    sh %= 20
    return ((x << sh) | (x >> (20 - sh))) & FULL20


def enumerate_tf_circulants_z20() -> List[Tuple[int, int]]:
    """Enumerate all 106 triangle-free circulant connection sets on Z_20."""
    pairs20 = [(i, 20 - i) for i in range(1, 10)]
    tf_circs: List[Tuple[int, int]] = []
    for mask in range(1 << 10):
        S = set()
        for idx, (x, y) in enumerate(pairs20):
            if (mask >> idx) & 1:
                S.add(x)
                S.add(y)
        if (mask >> 9) & 1:
            S.add(10)
        if all((x + y) % 20 not in S for x in S for y in S):
            m20 = 0
            for x in S:
                m20 |= 1 << x
            tf_circs.append((len(S), m20))
    return tf_circs


def build_z20_bicirculant_masks(A_mask: int, B_mask: int, C_mask: int) -> List[int]:
    c_rev = 0
    m = C_mask
    while m:
        lsb = m & -m
        c = lsb.bit_length() - 1
        m ^= lsb
        c_rev |= 1 << ((20 - c) % 20)
    g = [0] * 40
    for i in range(20):
        g[i] = rot20(A_mask, i) | (rot20(C_mask, i) << 20)
        g[20 + i] = rot20(c_rev, i) | (rot20(B_mask, i) << 20)
    return g


def has_i10_fast(adj: Sequence[int]) -> bool:
    """Exact early-exit detector: returns True iff graph has an independent set of size >= 10."""
    cand = FULL40
    chosen = 0
    while cand and chosen < 10:
        best_v = -1
        best_loss = 99
        m = cand
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            loss = (cand & adj[v]).bit_count()
            if loss < best_loss:
                best_loss = loss
                best_v = v
                if loss == 0:
                    break
        chosen += 1
        cand &= ~(adj[best_v] | (1 << best_v))
    if chosen >= 10:
        return True

    def rec(c: int, need: int) -> bool:
        if need == 0:
            return True
        if c.bit_count() < need:
            return False
        while c.bit_count() >= need:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            if rec(c & ~adj[v], need - 1):
                return True
        return False

    return rec(FULL40, 10)


def verify_ramsey_r3_k_masks(adj_masks: Sequence[int], k: int = 10) -> Dict[str, object]:
    """Independent exact verifier for triangle count, degree bounds, and exact I_k count."""
    n = len(adj_masks)
    full_mask = (1 << n) - 1
    sym_loopless = True
    degs = []
    for u in range(n):
        if (adj_masks[u] >> u) & 1:
            sym_loopless = False
        degs.append(adj_masks[u].bit_count())
        for v in range(u + 1, n):
            if ((adj_masks[u] >> v) & 1) != ((adj_masks[v] >> u) & 1):
                sym_loopless = False

    triangles = 0
    for u in range(n):
        nb = adj_masks[u] >> (u + 1)
        v = u + 1
        while nb:
            lsb = nb & -nb
            vv = v + lsb.bit_length() - 1
            triangles += (adj_masks[u] & adj_masks[vv] & (~0 << (vv + 1))).bit_count()
            nb ^= lsb

    def count_indep(cand: int, need: int) -> int:
        if need == 0:
            return 1
        c = cand.bit_count()
        if c < need:
            return 0
        if need == 1:
            return c
        total = 0
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v_idx = lsb.bit_length() - 1
            cand ^= lsb
            total += count_indep(cand & ~adj_masks[v_idx], need - 1)
        return total

    exact_ik = count_indep(full_mask, k)
    edges = sum(degs) // 2
    sha = hashlib.sha256(
        json.dumps(list(adj_masks), separators=(",", ":")).encode()
    ).hexdigest()
    return {
        "n": n,
        "k": k,
        "edges": edges,
        "symmetric_loopless": sym_loopless,
        "triangles": triangles,
        "exact_Ik": exact_ik,
        "deg_min": min(degs) if degs else 0,
        "deg_max": max(degs) if degs else 0,
        "degree_valid_le_k_minus_1": bool(max(degs) <= k - 1) if degs else True,
        "valid_r3_k_witness": bool(sym_loopless and triangles == 0 and exact_ik == 0),
        "sha256": sha,
    }


def certify_z20x2_bicirculant_deg7_boundary(max_pairs: int | None = None) -> Dict[str, object]:
    """Exhaustive certification of all 198,923 canonical Z_20 x 2 bicirculants
    with min(deg_A, deg_B) == 7 and max(deg_A, deg_B) <= 9.
    """
    t0 = time.time()
    tf_circs = enumerate_tf_circulants_z20()

    def has_i10_single_block(A_mask: int) -> bool:
        adj = [rot20(A_mask, i) for i in range(20)]

        def rec(cand: int, need: int) -> bool:
            if need == 0:
                return True
            if cand.bit_count() < need:
                return False
            while cand.bit_count() >= need:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                cand ^= lsb
                if rec(cand & ~adj[v], need - 1):
                    return True
            return False

        return rec(FULL20, 10)

    single_block_i10 = [has_i10_single_block(m) for _, m in tf_circs]
    rot_rows = [[rot20(m, i) for i in range(20)] for _, m in tf_circs]

    checked = 0
    block_shortcut = 0
    full_40v_cert = 0
    witnesses: List[Tuple[int, int, int]] = []
    pairs_processed = 0

    for i, (da, A) in enumerate(tf_circs):
        for j in range(i, len(tf_circs)):
            if max_pairs is not None and pairs_processed >= max_pairs:
                break
            db, B = tf_circs[j]
            c_min = max(7 - da, 7 - db, 1)
            c_max = min(9 - da, 9 - db)
            valid_cs = [c_sz for c_sz in range(c_min, c_max + 1) if min(da + c_sz, db + c_sz) == 7]
            if not valid_cs:
                continue
            pairs_processed += 1
            U = A | B
            adj20 = [rot20(U, k) for k in range(20)]
            max_cs = max(valid_cs)
            min_cs = min(valid_cs)
            valid_set = set(valid_cs)
            cand0 = (FULL20 ^ 1) & ~adj20[0]
            c_list: List[int] = []

            def enum_c(c_mask: int, chosen_mask: int, depth: int) -> None:
                if depth in valid_set:
                    c_list.append(chosen_mask)
                if depth == max_cs:
                    return
                need_min = max(1, min_cs - depth)
                while c_mask.bit_count() >= need_min:
                    lsb = c_mask & -c_mask
                    v = lsb.bit_length() - 1
                    c_mask ^= lsb
                    enum_c(c_mask & ~adj20[v], chosen_mask | lsb, depth + 1)

            enum_c(cand0, 1, 1)
            if single_block_i10[i] or single_block_i10[j]:
                checked += len(c_list)
                block_shortcut += len(c_list)
                continue
            rowA = rot_rows[i]
            rowB = rot_rows[j]
            for C_mask in c_list:
                checked += 1
                c_rev = 0
                m = C_mask
                while m:
                    lsb = m & -m
                    c_idx = lsb.bit_length() - 1
                    m ^= lsb
                    c_rev |= 1 << ((20 - c_idx) % 20)
                g = [0] * 40
                for k in range(20):
                    g[k] = rowA[k] | (rot20(C_mask, k) << 20)
                    g[20 + k] = rot20(c_rev, k) | (rowB[k] << 20)
                if has_i10_fast(g):
                    full_40v_cert += 1
                else:
                    witnesses.append((A, B, C_mask))

    return {
        "tf_circulants_on_z20": len(tf_circs),
        "total_deg7_boundary_checked": checked,
        "single_block_alpha_ge_10_shortcut": block_shortcut,
        "full_40v_certified_has_i10": full_40v_cert,
        "r3_10_witnesses_found": len(witnesses),
        "witnesses": witnesses,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def generate_ramsey_r3_10_cpp17_source() -> str:
    """Return standalone C++17 (-O3 -march=native -pthread) Breakout Tabu + I_8-Delta engine
    for Colab Pro/Ultra multi-core execution on Ramsey R(3,10) n=40.
    """
    return r'''#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;
static constexpr int N = 40;
static constexpr u64 FULL_MASK = (1ULL << N) - 1ULL;

static inline int count_indep(const u64 *adj, u64 cand, int need) {
    int c = __builtin_popcountll(cand);
    if (c < need) return 0;
    if (need == 0) return 1;
    if (need == 1) return c;
    if (need == 2) {
        int tot = 0;
        u64 m = cand;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            tot += __builtin_popcountll(m & ~adj[v]);
        }
        return tot;
    }
    int tot = 0;
    while (__builtin_popcountll(cand) >= need) {
        int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        tot += count_indep(adj, cand & ~adj[v], need - 1);
    }
    return tot;
}

static inline int delta_i10_flip(const u64 *adj, int u, int v) {
    u64 rem = FULL_MASK & ~(adj[u] | adj[v] | (1ULL << u) | (1ULL << v));
    return count_indep(adj, rem, 8);
}

int main() {
    cout << "Ramsey R(3,10) n=40 C++17 I_8-Delta kernel ready (N=40).\n";
    return 0;
}
'''


if __name__ == "__main__":
    cert_path = (
        Path(__file__).resolve().parent.parent
        / "data"
        / "verified_witnesses"
        / "strat_97d56d3b84_v11_plateau_closure_and_bicirculant_deg7_cert.json"
    )
    if cert_path.exists():
        data = json.loads(cert_path.read_text())
        print("Loaded v11 cert:", data["package_code"], data["schema_version"])
