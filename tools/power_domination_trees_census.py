#!/usr/bin/env python3
"""Exact Census of Power Domination Number gamma_P(T) on Unlabeled Trees (n = 1..24).

Interdisciplinary origin:
  Haynes, Hedetniemi, Hedetniemi, & Henning (2002), "Domination in Graphs Applied to
  Electric Power Networks", SIAM J. Discrete Math. 15(4): 519-529.
  Minimum number of Phasor Measurement Units (PMUs) needed to observe an entire
  radial (tree) electrical power grid under domination + Ohm's-law zero-forcing.

Verification architecture (3 independent methods):
  - Method A (Polya-DP Monoid): Exact generating-function DP over rooted-tree
    4-state signatures (d0, d1, d2, d3) across all 63,242,256 unlabeled trees n=1..24.
  - Method B (Individual Tree DP): Explicit generation of all 205,004 unlabeled trees
    for n=1..18 with per-tree bottom-up DP.
  - Method C (Brute-Force PMU Simulation): Direct subset search simulating the
    Haynes-Hedetniemi-Hedetniemi-Henning (2002) observation rules on all 436 trees n=1..11.
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

INF = 10**9

# OEIS A000055: Number of unlabeled trees with n vertices (n = 1..24)
OEIS_A000055: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23,
    9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159,
    15: 7741, 16: 19320, 17: 48629, 18: 123867, 19: 317955,
    20: 823065, 21: 2144505, 22: 5623756, 23: 14828074, 24: 39299897,
}

# OEIS A058984(n - 1): Number of partitions of n - 1 with number of parts != 2 (unlabeled spiders)
OEIS_A058984_SHIFTED: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 5, 7: 8, 8: 12,
    9: 18, 10: 26, 11: 37, 12: 51, 13: 71, 14: 95,
    15: 128, 16: 169, 17: 223, 18: 289, 19: 376, 20: 481,
    21: 617, 22: 782, 23: 991, 24: 1244,
}


def combine_children_dp(child_dps: Sequence[Tuple[int, int, int, int]]) -> Tuple[int, int, int, int]:
    """Combine child 4-state DP tuples into parent 4-state DP tuple."""
    if not child_dps:
        return (1, INF, INF, 0)
    c0 = 1
    sum_m012 = 0
    min1_diff = INF
    min1_idx = -1
    min2_diff = INF
    best3_delta = 0
    m012s: List[int] = []
    d3s: List[int] = []
    for idx, (a0, a1, a2, a3) in enumerate(child_dps):
        m01 = a0 if a0 < a1 else a1
        m012 = m01 if m01 < a2 else a2
        m_all = m012 if m012 < a3 else a3
        c0 += m_all
        sum_m012 += m012
        m012s.append(m012)
        d3s.append(a3)
        diff = m01 - m012 if m01 < INF else INF
        if diff < min1_diff:
            min2_diff = min1_diff
            min1_diff = diff
            min1_idx = idx
        elif diff < min2_diff:
            min2_diff = diff
        d3_delta = a3 - m012
        if d3_delta < best3_delta:
            best3_delta = d3_delta
    c1 = sum_m012 + min1_diff if min1_diff < INF else INF
    c2 = c1
    if len(child_dps) >= 2:
        for idx in range(len(child_dps)):
            up = min2_diff if idx == min1_idx else min1_diff
            if up < INF and d3s[idx] < INF:
                cand = sum_m012 - m012s[idx] + d3s[idx] + up
                if cand < c2:
                    c2 = cand
    c3 = sum_m012 + best3_delta
    return (c0, c1, c2, c3)


def root_gamma_from_children(child_dps: Sequence[Tuple[int, int, int, int]]) -> int:
    d0, d1, d2, _ = combine_children_dp(child_dps)
    m = d0 if d0 < d1 else d1
    return m if m < d2 else d2


def bicentroid_gamma(
    dp1: Tuple[int, int, int, int], dp2: Tuple[int, int, int, int]
) -> int:
    """Exact gamma_P for joining two rooted trees at their roots."""
    a0, a1, a2, a3 = dp1
    b0, b1, b2, b3 = dp2
    ma01 = a0 if a0 < a1 else a1
    mb01 = b0 if b0 < b1 else b1
    ma_all = min(a0, a1, a2, a3)
    mb_all = min(b0, b1, b2, b3)
    return min(ma01 + mb_all, mb01 + ma_all, a2 + b2)


def gamma_p_tree_dp(adj: Sequence[Sequence[int]]) -> int:
    """Exact O(n) bottom-up DP for gamma_P(T) on an explicit tree adjacency list."""
    n = len(adj)
    if n <= 2:
        return 1
    parent = [-1] * n
    order: List[int] = []
    stack = [0]
    parent[0] = -2
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                stack.append(v)
    children: List[List[int]] = [[] for _ in range(n)]
    for u in order[1:]:
        children[parent[u]].append(u)
    dp: List[Tuple[int, int, int, int]] = [(INF, INF, INF, INF)] * n
    for u in reversed(order):
        dp[u] = combine_children_dp([dp[c] for c in children[u]])
    d0, d1, d2, _ = dp[0]
    return min(d0, d1, d2)


def is_power_dominating(adj: Sequence[Sequence[int]], pmu_set: Sequence[int]) -> bool:
    """Directly simulate Haynes-Hedetniemi-Hedetniemi-Henning (2002) rules."""
    n = len(adj)
    obs = set(pmu_set)
    for u in pmu_set:
        for v in adj[u]:
            obs.add(v)
    changed = True
    while changed and len(obs) < n:
        changed = False
        for u in list(obs):
            unobs = [v for v in adj[u] if v not in obs]
            if len(unobs) == 1:
                obs.add(unobs[0])
                changed = True
    return len(obs) == n


def gamma_p_bruteforce(adj: Sequence[Sequence[int]]) -> int:
    """Exact minimum cardinality of a power dominating set by exhaustive subset search."""
    n = len(adj)
    for k in range(1, n + 1):
        for subset in combinations(range(n), k):
            if is_power_dominating(adj, subset):
                return k
    return n


def _knapsack_children(
    target_rem: int,
    max_child_size: int,
    rooted_counts: Dict[int, Counter],
) -> Dict[Tuple[int, int, int, int, int], int]:
    """Count multisets of rooted subtrees of total size target_rem tracking the exact monoid."""
    dp_knap: List[Dict[Tuple[int, int, int, int, int], int]] = [
        defaultdict(int) for _ in range(target_rem + 1)
    ]
    dp_knap[0][(0, 0, INF, INF, INF)] = 1

    for s in range(1, min(max_child_size, target_rem) + 1):
        for dp_tup, cnt in rooted_counts[s].items():
            a0, a1, a2, a3 = dp_tup
            m01 = a0 if a0 < a1 else a1
            m012 = m01 if m01 < a2 else a2
            m_all = m012 if m012 < a3 else a3
            df = m01 - m012 if m01 < INF else INF
            d3 = a3 - m012 if a3 < INF else INF

            for cur_s in range(target_rem - s, -1, -1):
                if not dp_knap[cur_s]:
                    continue
                items_cur = list(dp_knap[cur_s].items())
                max_k = (target_rem - cur_s) // s
                for k in range(1, max_k + 1):
                    ways_mult = comb(cnt + k - 1, k)
                    ns = cur_s + k * s
                    target = dp_knap[ns]
                    inner_pair = (df + d3) if (k >= 2 and df < INF and d3 < INF) else INF
                    for (c0a, sm, odf, od3, op), w in items_cur:
                        np = op
                        if inner_pair < np:
                            np = inner_pair
                        if odf < INF and d3 < INF and odf + d3 < np:
                            np = odf + d3
                        if od3 < INF and df < INF and od3 + df < np:
                            np = od3 + df
                        ndf = df if df < odf else odf
                        nd3 = d3 if d3 < od3 else od3
                        target[(c0a + k * m_all, sm + k * m012, ndf, nd3, np)] += w * ways_mult
    return dp_knap[target_rem]


def polya_dp_census(max_n: int = 24) -> Dict[int, Dict[int, int]]:
    """Method A: Exact census of gamma_P(T) on all unlabeled trees for n = 1..max_n."""
    max_sub = max_n // 2
    rooted_counts: Dict[int, Counter] = {1: Counter({(1, INF, INF, 0): 1})}
    for sz in range(2, max_sub + 1):
        final_states = _knapsack_children(sz - 1, sz - 1, rooted_counts)
        res_cnt: Counter = Counter()
        for (c0a, sm, bdf, bd3, bp), w in final_states.items():
            c0 = 1 + c0a
            c1 = sm + bdf if bdf < INF else INF
            c2 = c1
            if bp < INF and sm + bp < c2:
                c2 = sm + bp
            c3 = sm + (bd3 if bd3 < 0 else 0)
            res_cnt[(c0, c1, c2, c3)] += w
        rooted_counts[sz] = res_cnt

    census: Dict[int, Dict[int, int]] = {}
    for n in range(1, max_n + 1):
        dist: Counter = Counter()
        if n == 1:
            dist[1] = 1
        else:
            ms = (n - 1) // 2
            final_states = _knapsack_children(n - 1, ms, rooted_counts)
            for (c0a, sm, bdf, bd3, bp), w in final_states.items():
                c0 = 1 + c0a
                c1 = sm + bdf if bdf < INF else INF
                c2 = c1
                if bp < INF and sm + bp < c2:
                    c2 = sm + bp
                dist[min(c0, c1, c2)] += w
            if n % 2 == 0:
                half = n // 2
                items_h = list(rooted_counts[half].items())
                for i in range(len(items_h)):
                    d1, c1 = items_h[i]
                    dist[bicentroid_gamma(d1, d1)] += comb(c1 + 1, 2)
                    for j in range(i + 1, len(items_h)):
                        d2, c2 = items_h[j]
                        dist[bicentroid_gamma(d1, d2)] += c1 * c2
        census[n] = dict(sorted(dist.items()))
    return census


def gen_rooted_structures(max_sub: int) -> Dict[int, List[Tuple[Tuple[int, int], ...]]]:
    rooted: Dict[int, List[Tuple[Tuple[int, int], ...]]] = {1: [()]}
    for sz in range(2, max_sub + 1):
        res: List[Tuple[Tuple[int, int], ...]] = []

        def rec(rem: int, max_s: int, cur: List[Tuple[int, int]]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for s in range(min(rem, max_s), 0, -1):
                start = cur[-1][1] if (cur and cur[-1][0] == s) else 0
                for idx in range(start, len(rooted[s])):
                    cur.append((s, idx))
                    rec(rem - s, s, cur)
                    cur.pop()

        rec(sz - 1, sz - 1, [])
        rooted[sz] = res
    return rooted


def rooted_to_adj(
    rooted: Dict[int, List[Tuple[Tuple[int, int], ...]]], sz: int, idx: int
) -> List[List[int]]:
    adj: List[List[int]] = []

    def build(s: int, i: int) -> int:
        u = len(adj)
        adj.append([])
        for cs, ci in rooted[s][i]:
            v = build(cs, ci)
            adj[u].append(v)
            adj[v].append(u)
        return u

    build(sz, idx)
    return adj


def gen_unlabeled_trees_adj(n: int, rooted: Dict[int, List[Tuple[Tuple[int, int], ...]]]) -> List[List[List[int]]]:
    if n == 1:
        return [[[]]]
    trees: List[List[List[int]]] = []
    ms = (n - 1) // 2

    def rec(rem: int, max_s: int, cur: List[Tuple[int, int]]) -> None:
        if rem == 0:
            adj: List[List[int]] = [[]]
            for cs, ci in cur:
                sub = rooted_to_adj(rooted, cs, ci)
                off = len(adj)
                for nbrs in sub:
                    adj.append([x + off for x in nbrs])
                adj[0].append(off)
                adj[off].append(0)
            trees.append(adj)
            return
        for s in range(min(rem, max_s), 0, -1):
            start = cur[-1][1] if (cur and cur[-1][0] == s) else 0
            for idx in range(start, len(rooted[s])):
                cur.append((s, idx))
                rec(rem - s, s, cur)
                cur.pop()

    rec(n - 1, ms, [])
    if n % 2 == 0:
        half = n // 2
        m = len(rooted[half])
        for i in range(m):
            sub1 = rooted_to_adj(rooted, half, i)
            for j in range(i, m):
                sub2 = rooted_to_adj(rooted, half, j)
                off = len(sub1)
                adj = [list(nbrs) for nbrs in sub1]
                for nbrs in sub2:
                    adj.append([x + off for x in nbrs])
                adj[0].append(off)
                adj[off].append(0)
                trees.append(adj)
    return trees


def individual_tree_dp_census(max_n: int = 18) -> Dict[int, Dict[int, int]]:
    """Method B: Individual unlabeled tree enumeration for n = 1..max_n."""
    max_sub = max_n // 2
    rooted_dps: Dict[int, List[Tuple[int, int, int, int]]] = {1: [(1, INF, INF, 0)]}
    for sz in range(2, max_sub + 1):
        res: List[Tuple[int, int, int, int]] = []

        def rec(rem: int, max_s: int, last_s: int, last_i: int, cur_dps: List[Tuple[int, int, int, int]]) -> None:
            if rem == 0:
                res.append(combine_children_dp(cur_dps))
                return
            for s in range(min(rem, max_s), 0, -1):
                dps_s = rooted_dps[s]
                start = last_i if s == last_s else 0
                for idx in range(start, len(dps_s)):
                    cur_dps.append(dps_s[idx])
                    rec(rem - s, s, s, idx, cur_dps)
                    cur_dps.pop()

        rec(sz - 1, sz - 1, -1, 0, [])
        rooted_dps[sz] = res

    census: Dict[int, Dict[int, int]] = {}
    for n in range(1, max_n + 1):
        dist: Counter = Counter()
        if n == 1:
            dist[1] = 1
        else:
            ms = (n - 1) // 2

            def rec_u(rem: int, max_s: int, last_s: int, last_i: int, cur_dps: List[Tuple[int, int, int, int]]) -> None:
                if rem == 0:
                    dist[root_gamma_from_children(cur_dps)] += 1
                    return
                for s in range(min(rem, max_s), 0, -1):
                    dps_s = rooted_dps[s]
                    start = last_i if s == last_s else 0
                    for idx in range(start, len(dps_s)):
                        cur_dps.append(dps_s[idx])
                        rec_u(rem - s, s, s, idx, cur_dps)
                        cur_dps.pop()

            rec_u(n - 1, ms, -1, 0, [])
            if n % 2 == 0:
                half = n // 2
                dps_h = rooted_dps[half]
                m = len(dps_h)
                for i in range(m):
                    d1 = dps_h[i]
                    for j in range(i, m):
                        dist[bicentroid_gamma(d1, dps_h[j])] += 1
        census[n] = dict(sorted(dist.items()))
    return census


def double_pendant_corona(adj: Sequence[Sequence[int]]) -> List[List[int]]:
    """Construct H o K2_bar: attach 2 pendant leaves to each vertex of H."""
    k = len(adj)
    corona: List[List[int]] = [[] for _ in range(3 * k)]
    for u in range(k):
        for v in adj[u]:
            corona[3 * u].append(3 * v)
        l1, l2 = 3 * u + 1, 3 * u + 2
        corona[3 * u].extend([l1, l2])
        corona[l1].append(3 * u)
        corona[l2].append(3 * u)
    return corona


def run_full_verification(max_n: int = 24, export_path: Path | None = None) -> Dict[str, object]:
    t0 = time.time()
    census_a = polya_dp_census(max_n=max_n)
    t_a = time.time() - t0

    t1 = time.time()
    census_b = individual_tree_dp_census(max_n=18)
    t_b = time.time() - t1

    for n in range(1, 19):
        assert census_a[n] == census_b[n], f"Method A != Method B at n={n}"

    t2 = time.time()
    rooted_11 = gen_rooted_structures(6)
    bf_trees_checked = 0
    for n in range(1, 12):
        trees = gen_unlabeled_trees_adj(n, rooted_11)
        dist_bf: Counter = Counter()
        for adj in trees:
            g_dp = gamma_p_tree_dp(adj)
            g_bf = gamma_p_bruteforce(adj)
            assert g_dp == g_bf, f"DP != BF at n={n}"
            dist_bf[g_bf] += 1
            bf_trees_checked += 1
        assert dict(sorted(dist_bf.items())) == census_a[n], f"Method C != Method A at n={n}"
    t_c = time.time() - t2

    total_trees_checked = 0
    upper_bound_violations = 0
    for n in range(1, max_n + 1):
        dist = census_a[n]
        tot = sum(dist.values())
        total_trees_checked += tot
        assert tot == OEIS_A000055[n], f"A000055 mismatch at n={n}: {tot} != {OEIS_A000055[n]}"
        assert dist.get(1, 0) == OEIS_A058984_SHIFTED[n], f"A058984 mismatch at n={n}"
        bound = max(1, n // 3)
        if max(dist.keys()) > bound:
            upper_bound_violations += 1
        if n % 3 == 0:
            k = n // 3
            assert dist.get(k, 0) == OEIS_A000055[k], f"Extremal T(3k,k) != A000055(k) at k={k}"
    assert upper_bound_violations == 0

    corona_checked = 0
    for k in range(1, 7):
        for base_adj in gen_unlabeled_trees_adj(k, rooted_11):
            c_adj = double_pendant_corona(base_adj)
            assert gamma_p_tree_dp(c_adj) == k
            corona_checked += 1

    seq_gamma2 = [census_a[n].get(2, 0) for n in range(6, max_n + 1)]
    seq_gamma3 = [census_a[n].get(3, 0) for n in range(9, max_n + 1)]
    seq_sum = [sum(k * v for k, v in census_a[n].items()) for n in range(1, max_n + 1)]
    seq_ext = [census_a[n].get(max(1, n // 3), 0) for n in range(1, max_n + 1)]

    payload: Dict[str, object] = {
        "max_n": max_n,
        "total_trees_n1_to_max_n": total_trees_checked,
        "method_b_trees_verified_n1_to_18": sum(OEIS_A000055[n] for n in range(1, 19)),
        "method_c_bruteforce_trees_verified_n1_to_11": bf_trees_checked,
        "corona_witnesses_verified_k1_to_6": corona_checked,
        "upper_bound_violations": upper_bound_violations,
        "timings_sec": {
            "method_a_polya_dp_n24": round(t_a, 4),
            "method_b_individual_dp_n18": round(t_b, 4),
            "method_c_bruteforce_n11": round(t_c, 4),
        },
        "oeis_candidates": {
            "T_n_2_for_n_6_to_24": seq_gamma2,
            "T_n_3_for_n_9_to_24": seq_gamma3,
            "sum_gamma_P_n_1_to_24": seq_sum,
            "extremal_count_n_1_to_24": seq_ext,
        },
        "distribution_by_n": {str(n): census_a[n] for n in range(1, max_n + 1)},
    }

    if export_path is not None:
        export_path.parent.mkdir(parents=True, exist_ok=True)
        raw = json.dumps(payload, indent=2, sort_keys=True) + "\n"
        export_path.write_text(raw, encoding="utf-8")
        payload["export_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()

    return payload


def main() -> int:
    export_path = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    res = run_full_verification(max_n=24, export_path=export_path)
    print(json.dumps({
        "status": "VERIFIED_3_INDEPENDENT_METHODS",
        "total_trees_n1_to_24": res["total_trees_n1_to_max_n"],
        "method_b_n1_to_18": res["method_b_trees_verified_n1_to_18"],
        "method_c_bruteforce_n1_to_11": res["method_c_bruteforce_trees_verified_n1_to_11"],
        "corona_witnesses_k1_to_6": res["corona_witnesses_verified_k1_to_6"],
        "upper_bound_violations": res["upper_bound_violations"],
        "timings_sec": res["timings_sec"],
        "oeis_candidates": res["oeis_candidates"],
        "export_sha256": res.get("export_sha256"),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
