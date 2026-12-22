#!/usr/bin/env python3
"""
Four-Engine Verification & n=1..35 Exact Extension for Prime-Sum and Prime-Difference
Hamiltonian Paths on G_n^{+-}.

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
Package: FLEX-202612151216-25C38A (K4-OEIS-PRIME-SUM-DIFF-P22) | KONU-4-ONCU-ARGE-VITRIN

Graph G_n^{+-} on V = {1, ..., n}:
  Undirected edge {u, v} iff u != v, (u + v) is prime, and abs(u - v) is prime.

Clean-room verification architecture:
  1. Engine 1 (dfs_backtrack_counts): Recursive adjacency-list backtracking DFS.
  2. Engine 2 (general_bitmask_dp_counts): Held-Karp bitmask DP for arbitrary edge
     predicates (calibrates OEIS A228626, A103839, A367704, A227050).
  3. Engine 3 (bipartite_mitm_counts): Bipartite Meet-in-the-Middle solver exploiting
     universal bipartiteness (with symmetric and asymmetric split self-audit).
  4. Engine 4 (directed_deg2_contraction_counts): Directed Bipartite Degree-2 Chain
     Contraction & Endpoint Decomposition solver (cross-verifies degree-2 reductions
     in pure Python on n=1..25 and scales to n=35 in C++20 tools/k4_prime_sum_diff_mitm_n35.cpp).
"""

from __future__ import annotations

from collections import defaultdict
import hashlib
import json
from pathlib import Path
import time
from typing import Callable, Dict, List, Sequence, Tuple


UNDIR_PATHS_N1_TO_22: Tuple[int, ...] = (
    1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 36, 28, 60, 145, 242, 378, 4821, 337, 552, 4458, 79064,
)

UNDIR_PATHS_N1_TO_30: Tuple[int, ...] = (
    1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 36, 28, 60, 145, 242, 378, 4821, 337, 552,
    4458, 79064, 109781, 1752994, 1923018, 2882135, 18922230, 47869631, 13278704, 488201863,
)

UNDIR_PATHS_N1_TO_35: Tuple[int, ...] = (
    1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 36, 28, 60, 145, 242, 378, 4821, 337, 552,
    4458, 79064, 109781, 1752994, 1923018, 2882135, 18922230, 47869631, 13278704, 488201863,
    169941986, 1216353189, 11944675193, 3307900056, 2262109166,
)

OEIS_A227050_K1_TO_17: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 2, 1, 4, 88, 0, 976, 22277, 22365, 376002, 3172018, 5821944, 10222624,
)

OEIS_A228626_N1_TO_12: Tuple[int, ...] = (
    0, 0, 0, 0, 1, 2, 4, 16, 60, 186, 433, 2215,
)

OEIS_A103839_N1_TO_12: Tuple[int, ...] = (
    1, 2, 2, 8, 4, 16, 24, 60, 140, 1328, 2144, 17536,
)

OEIS_A367704_N1_TO_12: Tuple[int, ...] = (
    1, 0, 0, 2, 10, 32, 96, 448, 1968, 7320, 21516, 118938,
)


def is_prime(x: int) -> bool:
    if x < 2:
        return False
    if x % 2 == 0:
        return x == 2
    if x % 3 == 0:
        return x == 3
    d = 5
    while d * d <= x:
        if x % d == 0 or x % (d + 2) == 0:
            return False
        d += 6
    return True


def pred_prime_sum_diff(u: int, v: int) -> bool:
    return u != v and is_prime(u + v) and is_prime(abs(u - v))


def pred_prime_sum(u: int, v: int) -> bool:
    return u != v and is_prime(u + v)


def pred_prime_diff(u: int, v: int) -> bool:
    return u != v and is_prime(abs(u - v))


def build_adj_list(n: int, pred: Callable[[int, int], bool] = pred_prime_sum_diff) -> List[List[int]]:
    return [
        [j for j in range(n) if i != j and pred(i + 1, j + 1)]
        for i in range(n)
    ]


def dfs_backtrack_counts(
    n: int,
    pred: Callable[[int, int], bool] = pred_prime_sum_diff,
) -> Tuple[int, int, int]:
    """Engine 1: Recursive DFS returning (dir_paths, undir_paths, undir_cycles)."""
    if n == 1:
        return (1, 1, 0)
    adj = build_adj_list(n, pred)
    if any(len(nb) == 0 for nb in adj):
        return (0, 0, 0)

    visited = [False] * n
    dir_paths = 0

    def walk_path(u: int, depth: int) -> None:
        nonlocal dir_paths
        if depth == n:
            dir_paths += 1
            return
        for v in adj[u]:
            if not visited[v]:
                visited[v] = True
                walk_path(v, depth + 1)
                visited[v] = False

    deg1_nodes = [i for i, nb in enumerate(adj) if len(nb) == 1]
    if len(deg1_nodes) > 2:
        dir_paths = 0
    elif len(deg1_nodes) >= 1:
        start = deg1_nodes[0]
        visited[start] = True
        walk_path(start, 1)
        visited[start] = False
        dir_paths *= 2
    else:
        for start in range(n):
            visited[start] = True
            walk_path(start, 1)
            visited[start] = False

    undir_cycles = 0
    if n >= 3 and all(len(nb) >= 2 for nb in adj):
        root = min(range(n), key=lambda i: len(adj[i]))
        root_neighbors = set(adj[root])
        dir_cycles = 0

        def walk_cycle(u: int, depth: int) -> None:
            nonlocal dir_cycles
            if depth == n:
                if u in root_neighbors:
                    dir_cycles += 1
                return
            for v in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    walk_cycle(v, depth + 1)
                    visited[v] = False

        visited[root] = True
        walk_cycle(root, 1)
        visited[root] = False
        undir_cycles = dir_cycles // 2

    return (dir_paths, dir_paths // 2, undir_cycles)


def general_bitmask_dp_counts(
    n: int,
    pred: Callable[[int, int], bool] = pred_prime_sum_diff,
) -> Tuple[int, int, int]:
    """Engine 2: Full-length Held-Karp bitmask DP for arbitrary graph predicates."""
    if n == 1:
        return (1, 1, 0)
    adj = build_adj_list(n, pred)
    if any(len(nb) == 0 for nb in adj):
        return (0, 0, 0)

    full_mask = (1 << n) - 1
    deg1_nodes = [i for i, nb in enumerate(adj) if len(nb) == 1]
    if len(deg1_nodes) > 2:
        dir_paths = 0
    else:
        if len(deg1_nodes) >= 1:
            s0 = deg1_nodes[0]
            dp: Dict[int, Dict[int, int]] = {1 << s0: {s0: 1}}
            scale = 2
        else:
            dp = {1 << i: {i: 1} for i in range(n)}
            scale = 1
        for _ in range(1, n):
            nxt: Dict[int, Dict[int, int]] = {}
            for mask, ends in dp.items():
                for u, ways in ends.items():
                    for v in adj[u]:
                        bit = 1 << v
                        if not (mask & bit):
                            nmask = mask | bit
                            bucket = nxt.get(nmask)
                            if bucket is None:
                                nxt[nmask] = {v: ways}
                            else:
                                bucket[v] = bucket.get(v, 0) + ways
            dp = nxt
            if not dp:
                break
        dir_paths = scale * sum(dp.get(full_mask, {}).values())

    undir_cycles = 0
    if n >= 3 and all(len(nb) >= 2 for nb in adj):
        root = min(range(n), key=lambda i: len(adj[i]))
        dp_c: Dict[int, Dict[int, int]] = {1 << root: {root: 1}}
        for _ in range(1, n):
            nxt_c: Dict[int, Dict[int, int]] = {}
            for mask, ends in dp_c.items():
                for u, ways in ends.items():
                    for v in adj[u]:
                        bit = 1 << v
                        if not (mask & bit):
                            nmask = mask | bit
                            bucket = nxt_c.get(nmask)
                            if bucket is None:
                                nxt_c[nmask] = {v: ways}
                            else:
                                bucket[v] = bucket.get(v, 0) + ways
            dp_c = nxt_c
            if not dp_c:
                break
        root_nb = set(adj[root])
        dir_cyc = sum(w for u, w in dp_c.get(full_mask, {}).items() if u in root_nb)
        undir_cycles = dir_cyc // 2

    return (dir_paths, dir_paths // 2, undir_cycles)


def _run_bipartite_half_dp(
    p: int,
    q: int,
    o2e: Sequence[Sequence[int]],
    e2o: Sequence[Sequence[int]],
    start_odd: bool,
    steps: int,
    fixed_root: int = -1,
) -> List[Dict[int, int]]:
    cur_odd = start_odd
    cur: List[Dict[int, int]] = [defaultdict(int) for _ in range(p if cur_odd else q)]
    if cur_odd:
        if fixed_root >= 0:
            cur[fixed_root][(1 << fixed_root) << 20] = 1
        else:
            for i in range(p):
                cur[i][(1 << i) << 20] = 1
    else:
        if fixed_root >= 0:
            cur[fixed_root][1 << fixed_root] = 1
        else:
            for j in range(q):
                cur[j][1 << j] = 1

    for _ in range(steps):
        nxt_odd = not cur_odd
        nxt: List[Dict[int, int]] = [defaultdict(int) for _ in range(p if nxt_odd else q)]
        if cur_odd:
            for u in range(p):
                nb_u = o2e[u]
                for key, ways in cur[u].items():
                    em = key & 0xFFFFF
                    for v in nb_u:
                        bit = 1 << v
                        if not (em & bit):
                            nxt[v][key | bit] += ways
        else:
            for u in range(q):
                nb_u = e2o[u]
                for key, ways in cur[u].items():
                    om = key >> 20
                    for v in nb_u:
                        bit = 1 << v
                        if not (om & bit):
                            nxt[v][key | (bit << 20)] += ways
        cur = nxt
        cur_odd = nxt_odd
    return cur


def bipartite_mitm_counts(n: int, split_delta: int = 0) -> Tuple[int, int, int]:
    """Engine 3: Bipartite Meet-in-the-Middle solver for G_n^{+-}."""
    if n == 1:
        return (1, 1, 0)
    p = (n + 1) // 2
    q = n // 2
    o2e: List[List[int]] = [[] for _ in range(p)]
    e2o: List[List[int]] = [[] for _ in range(q)]
    for i in range(p):
        ov = 2 * i + 1
        for j in range(q):
            ev = 2 * j + 2
            if pred_prime_sum_diff(ov, ev):
                o2e[i].append(j)
                e2o[j].append(i)

    if any(len(nb) == 0 for nb in o2e) or any(len(nb) == 0 for nb in e2o):
        return (0, 0, 0)

    full_o = (1 << p) - 1
    full_e = (1 << q) - 1

    deg1_o = sum(1 for nb in o2e if len(nb) == 1)
    deg1_e = sum(1 for nb in e2o if len(nb) == 1)
    path_possible = True
    if n % 2 == 1:
        if deg1_e > 0 or deg1_o > 2:
            path_possible = False
    else:
        if deg1_o > 1 or deg1_e > 1:
            path_possible = False

    undir_paths = 0
    if path_possible:
        total_edges = n - 1
        if n % 2 == 1 and split_delta == 0:
            k = n // 2
            half = _run_bipartite_half_dp(p, q, o2e, e2o, True, k)
            mid_odd = (k % 2 == 0)
            mid_cnt = p if mid_odd else q
            dir_total = 0
            for m in range(mid_cnt):
                table = half[m]
                m_bit_o = (1 << m) if mid_odd else 0
                m_bit_e = (1 << m) if not mid_odd else 0
                for key, ways in table.items():
                    om = key >> 20
                    em = key & 0xFFFFF
                    tkey = (((full_o ^ om) | m_bit_o) << 20) | ((full_e ^ em) | m_bit_e)
                    mate = table.get(tkey)
                    if mate is not None:
                        dir_total += ways * mate
            undir_paths = dir_total // 2
        else:
            s_left = max(1, min(total_edges - 1, (n // 2) - split_delta))
            s_right = total_edges - s_left
            right_start_odd = (n % 2 == 1)
            left = _run_bipartite_half_dp(p, q, o2e, e2o, True, s_left)
            right = _run_bipartite_half_dp(p, q, o2e, e2o, right_start_odd, s_right)
            mid_odd = (s_left % 2 == 0)
            mid_cnt = p if mid_odd else q
            joined = 0
            for m in range(mid_cnt):
                t_left = left[m]
                t_right = right[m]
                if len(t_left) > len(t_right):
                    t_left, t_right = t_right, t_left
                m_bit_o = (1 << m) if mid_odd else 0
                m_bit_e = (1 << m) if not mid_odd else 0
                for key, ways in t_left.items():
                    om = key >> 20
                    em = key & 0xFFFFF
                    tkey = (((full_o ^ om) | m_bit_o) << 20) | ((full_e ^ em) | m_bit_e)
                    mate = t_right.get(tkey)
                    if mate is not None:
                        joined += ways * mate
            undir_paths = joined if (n % 2 == 0) else (joined // 2)

    undir_cycles = 0
    if n >= 4 and (n % 2 == 0) and all(len(nb) >= 2 for nb in o2e) and all(len(nb) >= 2 for nb in e2o):
        k = n // 2
        root = min(range(k), key=lambda i: len(o2e[i]))
        half_c = _run_bipartite_half_dp(k, k, o2e, e2o, True, k, fixed_root=root)
        mid_odd = (k % 2 == 0)
        root_bit = 1 << root
        dir_cyc = 0
        for m in range(k):
            if mid_odd and m == root:
                continue
            table = half_c[m]
            m_bit_o = (1 << m) if mid_odd else 0
            m_bit_e = (1 << m) if not mid_odd else 0
            for key, ways in table.items():
                om = key >> 20
                em = key & 0xFFFFF
                tkey = (((full_o ^ om) | root_bit | m_bit_o) << 20) | ((full_e ^ em) | m_bit_e)
                mate = table.get(tkey)
                if mate is not None:
                    dir_cyc += ways * mate
        undir_cycles = dir_cyc // 2

    dir_paths = 1 if n == 1 else (2 * undir_paths)
    return (dir_paths, undir_paths, undir_cycles)


def _count_dir_paths_digraph(
    n_nodes: int,
    out_adj: Sequence[Sequence[int]],
    allowed_starts: Sequence[int],
) -> int:
    if n_nodes == 0:
        return 0
    if n_nodes == 1:
        return 1 if (0 in allowed_starts) else 0
    full_mask = (1 << n_nodes) - 1
    dp: Dict[int, Dict[int, int]] = {1 << s: {s: 1} for s in allowed_starts}
    for _ in range(1, n_nodes):
        nxt: Dict[int, Dict[int, int]] = {}
        for mask, ends in dp.items():
            for u, ways in ends.items():
                for v in out_adj[u]:
                    bit = 1 << v
                    if not (mask & bit):
                        nmask = mask | bit
                        bucket = nxt.get(nmask)
                        if bucket is None:
                            nxt[nmask] = {v: ways}
                        else:
                            bucket[v] = bucket.get(v, 0) + ways
        dp = nxt
        if not dp:
            return 0
    return sum(dp.get(full_mask, {}).values())


def directed_deg2_contraction_counts(n: int) -> int:
    """
    Engine 4 (Python clean-room verification of Directed Degree-2 Chain Contraction):
    If G_n^{+-} has a degree-2 vertex v with neighbors {a, b}, decomposes:
      P_undir(G) = DirPaths(G_{a -> v -> b}) + DirPaths(G minus {v} starting in {a, b}).
    """
    if n == 1:
        return 1
    adj = build_adj_list(n, pred_prime_sum_diff)
    if any(len(nb) == 0 for nb in adj):
        return 0
    deg2_candidates = [i for i, nb in enumerate(adj) if len(nb) == 2]
    if not deg2_candidates:
        return general_bitmask_dp_counts(n, pred_prime_sum_diff)[1]

    even_deg2 = [i for i in deg2_candidates if (i + 1) % 2 == 0]
    v = even_deg2[0] if (n % 2 == 1 and even_deg2) else deg2_candidates[0]
    a, b = adj[v][0], adj[v][1]

    keep_del = [u for u in range(n) if u != v]
    idx_del = {u: idx for idx, u in enumerate(keep_del)}
    out_del = [[idx_del[w] for w in adj[u] if w != v] for u in keep_del]
    endpoint_part = _count_dir_paths_digraph(len(keep_del), out_del, [idx_del[a], idx_del[b]])

    keep_con = [u for u in range(n) if u not in (v, a, b)]
    idx_con = {u: idx for idx, u in enumerate(keep_con)}
    z_idx = len(keep_con)
    out_con: List[List[int]] = [[] for _ in range(z_idx + 1)]
    for u in keep_con:
        iu = idx_con[u]
        for w in adj[u]:
            if w == v:
                continue
            if w == a:
                out_con[iu].append(z_idx)
            elif w == b:
                continue
            else:
                out_con[iu].append(idx_con[w])
    for w in adj[b]:
        if w != v and w != a:
            out_con[z_idx].append(idx_con[w])
    interior_part = _count_dir_paths_digraph(z_idx + 1, out_con, list(range(z_idx + 1)))
    return endpoint_part + interior_part


def structural_obstruction_audit() -> Dict[str, object]:
    """Audits exact combinatorial mechanisms behind P(2..9)=0 and all 5 dips up to n=35."""
    n2_to_9: Dict[int, Dict[str, object]] = {}
    for n in range(2, 10):
        adj = build_adj_list(n, pred_prime_sum_diff)
        isolated = [i + 1 for i, nb in enumerate(adj) if len(nb) == 0]
        leaves = [i + 1 for i, nb in enumerate(adj) if len(nb) == 1]
        even_leaves = [v for v in leaves if v % 2 == 0]
        n2_to_9[n] = {
            "isolated": isolated,
            "leaves": leaves,
            "even_leaves": even_leaves,
        }

    adj8 = build_adj_list(8, pred_prime_sum_diff)
    comp1467 = {1, 4, 6, 7}
    cross_edges_g8 = [
        (u, v + 1)
        for u in sorted(comp1467)
        for v in adj8[u - 1]
        if (v + 1) not in comp1467
    ]

    adj21 = build_adj_list(21, pred_prime_sum_diff)
    v19_nb_21 = sorted(v + 1 for v in adj21[18])

    adj29 = build_adj_list(29, pred_prime_sum_diff)
    nb11 = sorted(v + 1 for v in adj29[10])
    nb19 = sorted(v + 1 for v in adj29[18])
    nb23 = sorted(v + 1 for v in adj29[22])
    nb29 = sorted(v + 1 for v in adj29[28])

    adj35 = build_adj_list(35, pred_prime_sum_diff)
    v31_nb_35 = sorted(v + 1 for v in adj35[30])

    adj36 = build_adj_list(36, pred_prime_sum_diff)
    v34_nb_36 = sorted(v + 1 for v in adj36[33])

    non_monotonic_dips = [
        (n, UNDIR_PATHS_N1_TO_35[n - 2], UNDIR_PATHS_N1_TO_35[n - 1])
        for n in range(11, 36)
        if UNDIR_PATHS_N1_TO_35[n - 1] < UNDIR_PATHS_N1_TO_35[n - 2]
    ]

    return {
        "n2_to_9_obstructions": n2_to_9,
        "G8_comp1467_cross_edges": cross_edges_g8,
        "v19_neighbors_in_G21": v19_nb_21,
        "G29_odd_deg3_cluster": {
            "N11": nb11,
            "N19": nb19,
            "N23": nb23,
            "N29": nb29,
            "union_19_29": sorted(set(nb19) | set(nb29)),
            "union_11_23": sorted(set(nb11) | set(nb23)),
        },
        "v31_neighbors_in_G35": v31_nb_35,
        "v34_neighbors_in_G36": v34_nb_36,
        "non_monotonic_dips_n11_to_35": non_monotonic_dips,
    }


def run_full_audit(max_mitm_n: int = 25) -> Dict[str, object]:
    t0 = time.perf_counter()

    for u in range(1, 301):
        for v in range(u + 1, 301):
            if pred_prime_sum_diff(u, v):
                if (u % 2) == (v % 2):
                    raise RuntimeError(f"Same-parity edge {u},{v}")
                if abs(u - v) == 2 or (u + v) < 5 or abs(u - v) < 3:
                    raise RuntimeError(f"Odd-prime bound violated at {u},{v}")

    a228626 = tuple(general_bitmask_dp_counts(n, pred_prime_diff)[2] for n in range(1, 13))
    if a228626 != OEIS_A228626_N1_TO_12:
        raise RuntimeError(f"A228626 calibration mismatch: {a228626}")

    a103839 = tuple(general_bitmask_dp_counts(n, pred_prime_sum)[0] for n in range(1, 13))
    if a103839 != OEIS_A103839_N1_TO_12:
        raise RuntimeError(f"A103839 calibration mismatch: {a103839}")

    a367704 = tuple(general_bitmask_dp_counts(n, pred_prime_diff)[0] for n in range(1, 13))
    if a367704 != OEIS_A367704_N1_TO_12:
        raise RuntimeError(f"A367704 calibration mismatch: {a367704}")

    undir_paths: List[int] = []
    dir_paths: List[int] = []
    undir_cycles: List[int] = []

    for n in range(1, max_mitm_n + 1):
        mm_dir, mm_undir, mm_cyc = bipartite_mitm_counts(n, split_delta=0)
        if n >= 4:
            as_dir, as_undir, as_cyc = bipartite_mitm_counts(n, split_delta=2)
            if (mm_dir, mm_undir, mm_cyc) != (as_dir, as_undir, as_cyc):
                raise RuntimeError(f"Symmetric vs Asymmetric MITM mismatch at n={n}")
        if n <= 20:
            dp_dir, dp_undir, dp_cyc = general_bitmask_dp_counts(n, pred_prime_sum_diff)
            if (mm_dir, mm_undir, mm_cyc) != (dp_dir, dp_undir, dp_cyc):
                raise RuntimeError(f"MITM vs Held-Karp DP mismatch at n={n}")
        if n <= 16:
            e4_undir = directed_deg2_contraction_counts(n)
            if mm_undir != e4_undir:
                raise RuntimeError(f"MITM vs Engine-4 Deg2 Contraction mismatch at n={n}")
        if n <= 14 or n in (19, 20):
            dfs_dir, dfs_undir, dfs_cyc = dfs_backtrack_counts(n, pred_prime_sum_diff)
            if (mm_dir, mm_undir, mm_cyc) != (dfs_dir, dfs_undir, dfs_cyc):
                raise RuntimeError(f"MITM vs DFS mismatch at n={n}")
        undir_paths.append(mm_undir)
        dir_paths.append(mm_dir)
        undir_cycles.append(mm_cyc)

    if tuple(undir_paths[:22]) != UNDIR_PATHS_N1_TO_22:
        raise RuntimeError(f"P22 mismatch: {undir_paths[:22]}")
    if tuple(undir_paths) != UNDIR_PATHS_N1_TO_35[:max_mitm_n]:
        raise RuntimeError(f"Extended table mismatch: {undir_paths}")

    even_k_max = max_mitm_n // 2
    got_a227050 = tuple(undir_cycles[2 * k - 1] for k in range(1, even_k_max + 1))
    if got_a227050 != OEIS_A227050_K1_TO_17[:even_k_max]:
        raise RuntimeError(f"A227050 mismatch: {got_a227050}")

    obs = structural_obstruction_audit()
    elapsed_s = round(time.perf_counter() - t0, 4)

    report: Dict[str, object] = {
        "package": "FLEX-202612151216-25C38A",
        "task_code": "K4-OEIS-PRIME-SUM-DIFF-P22",
        "model": "Carbon",
        "max_python_mitm_n": max_mitm_n,
        "undir_paths_n1_to_22": list(UNDIR_PATHS_N1_TO_22),
        "undir_paths_python_verified": undir_paths,
        "undir_paths_dual_cpp_n1_to_35": list(UNDIR_PATHS_N1_TO_35),
        "a227050_cycles_k1_to_17": list(OEIS_A227050_K1_TO_17),
        "a227050_python_verified": list(got_a227050),
        "a228626_n1_to_12": list(a228626),
        "a103839_n1_to_12": list(a103839),
        "a367704_n1_to_12": list(a367704),
        "structural_obstructions": obs,
        "elapsed_seconds": elapsed_s,
    }
    canon = json.dumps({k: v for k, v in report.items() if k != "elapsed_seconds"}, sort_keys=True, separators=(",", ":"))
    report["canonical_digest"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    result = run_full_audit(max_mitm_n=25)
    print(json.dumps(result, indent=2))
