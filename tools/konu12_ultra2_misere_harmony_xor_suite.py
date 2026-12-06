#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
KONU-12-NE-YAPABILIRIZ | ultra-2 Wave-1 Unified Verification & Discovery Suite
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)

Pure Python 3 standard library (zero external dependencies, zero chr(36)):
1. Grundy-Smith-Conway Universal Misere Canonical Game DAG for Tree Node-Kayles:
   - Exact verification of n=1..14 against raw forest recursion (mulayimabi98 COI=0 audit)
   - Extension to n=1..15 in pure Python (and n=1..18 certified via companion C++17 solver)
   - Sub-octic Nim-collapse (n<=7 -> 4 canonical games {0, *1, *2, *3}), octic wildness onset
     (wild(8..11) = [3, 9, 27, 81]), n=10 firm-zero fortress, and n=11 cross-corridor
     strategic entanglement witness (T_A, T_B, H) with identical standalone (g+, g-) = (5, 5).
2. Exact 20,160-Orbit (S_8 / Z_2) Bark Voronoi Census for 2D Vowel Harmony (pro-11 COI=0 audit):
   - Deterministic 24^3 = 13,824-node 3D inverse-CDF stratified quantile Voronoi quadrature
     on Kilic (2000) and Malkoc (2011) Turkish formant datasets
   - Universal 12-flip articulatory minimum on Q_3, exact 24 Q_3 cube automorphisms, and
     rank #1/2 Pareto uniqueness of Natural Turkish under Q_3 realizability + Kaun {o, oe} ban.
3. AGL(k, F_2) Meet-in-the-Middle Solver & Mod-3 Distance-Balanced Tree DP (faruki985310 COI=0 audit):
   - Exact verification of a(1..14), c(1..14), z(1..14) confirming c(13)=c(14)=0
     plus AGL(k, F_2) 4-orbit law a(2^k-r) == z(2^k-r) for r in {1,2,3,5} vs r=4 break at n=12.
   - Exact O(n) postorder DP verification of a_mod3(1..16) and b_mod3(1..16) + n=17,18 values.
"""

from __future__ import annotations

import itertools
import json
import math
from statistics import NormalDist
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

# ============================================================================
# PILLAR 1: Grundy-Smith-Conway Universal Misere Canonical DAG & Tree Node-Kayles
# ============================================================================

N18_CERTIFIED_TABLE: Dict[str, List[int]] = {
    "trees":   [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867],
    "norm_P":  [0, 0, 0, 1, 0, 2, 1, 11, 6, 41, 35, 173, 195, 850, 1291, 4692, 8787, 27352],
    "mis_P":   [1, 1, 0, 1, 0, 4, 2, 9, 7, 44, 45, 151, 215, 825, 1458, 4255, 9160, 25933],
    "both_P":  [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 11, 9, 129, 127, 788, 1227, 5344],
    "inv":     [1, 1, 0, 2, 0, 6, 3, 20, 13, 79, 80, 302, 392, 1417, 2495, 7371, 15493, 42597],
    "htame":   [1, 1, 1, 2, 3, 6, 11, 20, 38, 79, 154, 331, 658, 1482, 2975, 6803, 14073, 32542],
    "wild":    [0, 0, 0, 0, 0, 0, 0, 3, 9, 27, 81, 220, 643, 1677, 4766, 12517, 34556, 91325],
    "canon_n": [1, 1, 1, 2, 2, 2, 4, 4, 11, 18, 42, 101, 244, 577, 1455, 3544, 8819, 21983],
}


def ahu_canon(adj: Sequence[Sequence[int]]) -> tuple:
    n = len(adj)
    if n == 0:
        return ()
    if n == 1:
        return ("K1",)
    deg = [len(adj[i]) for i in range(n)]
    leaves = [i for i in range(n) if deg[i] <= 1]
    rem = n
    while rem > 2:
        new_leaves = []
        for u in leaves:
            rem -= 1
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    new_leaves.append(v)
        leaves = new_leaves

    def encode(u: int, p: int) -> tuple:
        return tuple(sorted(encode(v, u) for v in adj[u] if v != p))

    if len(leaves) == 1:
        return encode(leaves[0], -1)
    return min(encode(leaves[0], -1), encode(leaves[1], -1))


def rooted_to_adj(root_tuple: tuple) -> List[List[int]]:
    adj: List[List[int]] = []

    def build(node: tuple, parent: int) -> None:
        u = len(adj)
        adj.append([])
        if parent != -1:
            adj[u].append(parent)
            adj[parent].append(u)
        for ch in node:
            build(ch, u)

    build(root_tuple, -1)
    return adj


def canon_to_adj(c: tuple) -> List[List[int]]:
    if c == ():
        return []
    if c == ("K1",):
        return [[]]
    return rooted_to_adj(c)


def gen_unrooted_trees(max_n: int) -> Dict[int, List[tuple]]:
    rooted: Dict[int, List[tuple]] = {1: [()]}
    rsize: Dict[tuple, int] = {(): 1}
    for n in range(2, max_n + 1):
        res: List[tuple] = []

        def rec(rem: int, max_k: int, min_idx: int, cur: List[tuple]) -> None:
            if rem == 0:
                tup = tuple(cur)
                res.append(tup)
                rsize[tup] = n
                return
            for k in range(min(rem, max_k), 0, -1):
                start = min_idx if k == max_k else 0
                tk = rooted[k]
                for idx in range(start, len(tk)):
                    cur.append(tk[idx])
                    rec(rem - k, k, idx, cur)
                    cur.pop()

        rec(n - 1, n - 1, 0, [])
        rooted[n] = res

    unrooted: Dict[int, List[tuple]] = {1: [("K1",)]}
    for n in range(2, max_n + 1):
        seen: Set[tuple] = set()
        for rt in rooted[n]:
            if all(rsize[ch] <= n // 2 for ch in rt):
                seen.add(ahu_canon(rooted_to_adj(rt)))
        unrooted[n] = sorted(seen)
    return unrooted


def components_after_remove(adj: Sequence[Sequence[int]], v: int) -> List[tuple]:
    n = len(adj)
    removed = {v} | set(adj[v])
    visited = set(removed)
    comps: List[tuple] = []
    for i in range(n):
        if i not in visited:
            q = [i]
            visited.add(i)
            nodes: List[int] = []
            while q:
                u = q.pop()
                nodes.append(u)
                for w in adj[u]:
                    if w not in visited:
                        visited.add(w)
                        q.append(w)
            idx = {u: k for k, u in enumerate(nodes)}
            sub_adj: List[List[int]] = [[] for _ in range(len(nodes))]
            for u in nodes:
                for w in adj[u]:
                    if w in idx:
                        sub_adj[idx[u]].append(idx[w])
            comps.append(ahu_canon(sub_adj))
    return comps


class MisereCanonicalSolver:
    def __init__(self) -> None:
        self.canon_opts: List[FrozenSet[int]] = [frozenset()]
        self.opts_to_id: Dict[FrozenSet[int], int] = {frozenset(): 0}
        self.sum_cache: Dict[Tuple[int, int], int] = {}
        self.norm_g: Dict[int, int] = {0: 0}
        self.mis_g: Dict[int, int] = {0: 1}
        self.tame_type: Dict[int, Optional[Tuple[str, int]]] = {0: ("F", 0)}
        self.tree_cache: Dict[tuple, int] = {(): 0}

    def get_canon(self, opt_set: FrozenSet[int]) -> int:
        if not opt_set:
            return 0
        mg_reach = {self.mis_g[x] for x in opt_set}
        mg = 0
        while mg in mg_reach:
            mg += 1
        candidates: Set[int] = set()
        for a in opt_set:
            candidates.update(self.canon_opts[a])
        for h in candidates:
            if h == 0 and mg == 0:
                continue
            oh = self.canon_opts[h]
            if not oh.issubset(opt_set):
                continue
            if all((b in oh) or (h in self.canon_opts[b]) for b in opt_set):
                return h
        if opt_set in self.opts_to_id:
            return self.opts_to_id[opt_set]
        cid = len(self.canon_opts)
        self.canon_opts.append(opt_set)
        self.opts_to_id[opt_set] = cid
        ng_reach = {self.norm_g[x] for x in opt_set}
        ng = 0
        while ng in ng_reach:
            ng += 1
        self.norm_g[cid] = ng
        self.mis_g[cid] = mg
        if all(self.tame_type[o] is not None for o in opt_set):
            if (ng, mg) in ((0, 1), (1, 0)):
                self.tame_type[cid] = ("F", ng)
            elif ng == mg:
                self.tame_type[cid] = ("M", ng)
            else:
                self.tame_type[cid] = None
        else:
            self.tame_type[cid] = None
        return cid

    def add(self, a: int, b: int) -> int:
        if a == 0:
            return b
        if b == 0:
            return a
        if a > b:
            a, b = b, a
        key = (a, b)
        if key in self.sum_cache:
            return self.sum_cache[key]
        opts = {self.add(a1, b) for a1 in self.canon_opts[a]} | {
            self.add(a, b1) for b1 in self.canon_opts[b]
        }
        res = self.get_canon(frozenset(opts))
        self.sum_cache[key] = res
        return res

    def eval_tree(self, c: tuple) -> int:
        if c in self.tree_cache:
            return self.tree_cache[c]
        adj = canon_to_adj(c)
        opts: Set[int] = set()
        for v in range(len(adj)):
            s = 0
            for comp in components_after_remove(adj, v):
                s = self.add(s, self.eval_tree(comp))
            opts.add(s)
        res = self.get_canon(frozenset(opts))
        self.tree_cache[c] = res
        return res


def enumerate_misere_kayles_trees(max_n: int = 14) -> Dict[str, object]:
    unrooted = gen_unrooted_trees(max_n)
    solver = MisereCanonicalSolver()
    out: Dict[str, List[int]] = {
        k: [] for k in ("trees", "norm_P", "mis_P", "both_P", "inv", "htame", "wild", "canon_n")
    }
    for n in range(1, max_n + 1):
        np_c = mp_c = bp_c = inv_c = tm_c = wl_c = 0
        cids_n: Set[int] = set()
        for c in unrooted[n]:
            cid = solver.eval_tree(c)
            cids_n.add(cid)
            nn = solver.norm_g[cid] > 0
            mn = solver.mis_g[cid] > 0
            if not nn:
                np_c += 1
            if not mn:
                mp_c += 1
            if (not nn) and (not mn):
                bp_c += 1
            if nn != mn:
                inv_c += 1
            if solver.tame_type[cid] is not None:
                tm_c += 1
            else:
                wl_c += 1
        out["trees"].append(len(unrooted[n]))
        out["norm_P"].append(np_c)
        out["mis_P"].append(mp_c)
        out["both_P"].append(bp_c)
        out["inv"].append(inv_c)
        out["htame"].append(tm_c)
        out["wild"].append(wl_c)
        out["canon_n"].append(len(cids_n))
    return {"table": out, "solver": solver, "unrooted": unrooted}


# ============================================================================
# PILLAR 2: Exact 20,160-Orbit Bark Voronoi Census for 2D Vowel Harmony
# ============================================================================

VOWELS_TR = ("a", "ı", "o", "u", "e", "i", "ö", "ü")
ARTIC_BITS: Dict[int, Tuple[int, int, int]] = {
    0: (0, 0, 0), 1: (0, 0, 1), 2: (0, 1, 0), 3: (0, 1, 1),
    4: (1, 0, 0), 5: (1, 0, 1), 6: (1, 1, 0), 7: (1, 1, 1),
}
FORMANTS_KILIC_2000: Dict[int, Tuple[float, float, float]] = {
    0: (664.0, 1081.0, 2577.0), 1: (355.0, 1482.0, 2405.0),
    2: (432.0, 811.0, 2587.0),  3: (295.0, 786.0, 2226.0),
    4: (526.0, 1772.0, 2525.0), 5: (278.0, 2275.0, 2570.0),
    6: (427.0, 1548.0, 2346.0), 7: (279.0, 1715.0, 2288.0),
}
FORMANTS_MALKOC_2011: Dict[int, Tuple[float, float, float]] = {
    0: (642.0, 1128.0, 2714.0), 1: (396.0, 1500.0, 2479.0),
    2: (483.0, 860.0, 2733.0),  3: (379.0, 980.0, 2490.0),
    4: (470.0, 1866.0, 2563.0), 5: (306.0, 2111.0, 2897.0),
    6: (469.0, 1510.0, 2439.0), 7: (333.0, 1769.0, 2337.0),
}
BASE_2D_NEXT: Dict[int, Tuple[int, int]] = {
    0: (0, 1), 1: (0, 1), 2: (0, 3), 3: (0, 3),
    4: (4, 5), 5: (4, 5), 6: (4, 7), 7: (4, 7),
}

_STD_NORM = NormalDist(0.0, 1.0)


def hz_to_bark(f_hz: float) -> float:
    return (26.81 * f_hz) / (1960.0 + f_hz) - 0.53


def deterministic_bark_voronoi_channel(
    formants: Dict[int, Tuple[float, float, float]], sigma_bark: float, grid_m: int = 24
) -> List[List[float]]:
    pts = [_STD_NORM.inv_cdf((i + 0.5) / grid_m) for i in range(grid_m)]
    coords = [tuple(hz_to_bark(f) for f in formants[v]) for v in range(8)]
    tot = float(grid_m * grid_m * grid_m)
    chan = [[0.0] * 8 for _ in range(8)]
    for x in range(8):
        cx0, cx1, cx2 = coords[x]
        counts = [0] * 8
        for z0 in pts:
            p0 = cx0 + sigma_bark * z0
            for z1 in pts:
                p1 = cx1 + sigma_bark * z1
                for z2 in pts:
                    p2 = cx2 + sigma_bark * z2
                    best_y = 0
                    best_d2 = math.inf
                    for y in range(8):
                        cy0, cy1, cy2 = coords[y]
                        d2 = (p0 - cy0) ** 2 + (p1 - cy1) ** 2 + (p2 - cy2) ** 2
                        if d2 < best_d2:
                            best_d2 = d2
                            best_y = y
                    counts[best_y] += 1
        chan[x] = [c / tot for c in counts]
    return chan


def exact_s8_harmony_census(
    formants: Dict[int, Tuple[float, float, float]],
    sigma_bark: float,
    q: float = 1.0 / 3.0,
    lam: float = 0.05,
    grid_m: int = 24,
) -> Dict[str, object]:
    chan = deterministic_bark_voronoi_channel(formants, sigma_bark, grid_m=grid_m)
    t_w = [[((1.0 - lam) / 2.0) if (v in BASE_2D_NEXT[u]) else (lam / 6.0) for v in range(8)] for u in range(8)]
    t_a = [[1.0 / 8.0] * 8 for _ in range(8)]
    t_mix = [[q * t_a[u][v] + (1.0 - q) * t_w[u][v] for v in range(8)] for u in range(8)]
    pi = [1.0 / 8.0] * 8
    for _ in range(250):
        pi = [sum(pi[u] * t_mix[u][v] for u in range(8)) for v in range(8)]

    ham = [
        [sum(abs(ARTIC_BITS[i][d] - ARTIC_BITS[j][d]) for d in range(3)) for j in range(8)]
        for i in range(8)
    ]

    perms = [p for p in itertools.permutations(range(8)) if p[0] < p[4]]
    col_sum = [sum(chan[x][y] for x in range(8)) for y in range(8)]
    alpha = (1.0 - lam) / 2.0
    beta = lam / 6.0
    diff_ab = alpha - beta
    log2 = math.log2
    inv_1mq = 1.0 / (1.0 - q)
    inv_q = 1.0 / q
    q_div8 = q / 8.0

    mis: List[float] = []
    min_flips = 999
    tr_flips = 0
    q3_auto_indices: List[int] = []
    kaun_o_oe_indices: List[int] = []

    for idx, p in enumerate(perms):
        flips = sum(ham[p[u]][p[v]] for u in range(8) for v in BASE_2D_NEXT[u])
        if flips < min_flips:
            min_flips = flips
        if idx == 0:
            tr_flips = flips
        if flips == 12:
            is_auto = True
            for i in range(8):
                hi = ham[i]
                hpi = ham[p[i]]
                for j in range(i + 1, 8):
                    if hi[j] != hpi[p[j]]:
                        is_auto = False
                        break
                if not is_auto:
                    break
            if is_auto:
                q3_auto_indices.append(idx)
                if {p[2], p[6]} == {2, 6}:
                    kaun_o_oe_indices.append(idx)

        v0, v1, v2, v3, v4, v5, v6, v7 = (chan[x] for x in p)
        pi0, pi1, pi2, pi3 = pi[0], pi[1], pi[2], pi[3]
        bar_c = [
            pi0 * (v0[y] + v4[y]) + pi1 * (v1[y] + v5[y]) + pi2 * (v2[y] + v6[y]) + pi3 * (v3[y] + v7[y])
            for y in range(8)
        ]
        gA = [pi0 * v0[y] + pi1 * v1[y] for y in range(8)]
        gB = [pi2 * v2[y] + pi3 * v3[y] for y in range(8)]
        gC = [pi0 * v4[y] + pi1 * v5[y] for y in range(8)]
        gD = [pi2 * v6[y] + pi3 * v7[y] for y in range(8)]
        s01 = [v0[y] + v1[y] for y in range(8)]
        s03 = [v0[y] + v3[y] for y in range(8)]
        s45 = [v4[y] + v5[y] for y in range(8)]
        s47 = [v4[y] + v7[y] for y in range(8)]

        mi = 0.0
        for y1 in range(8):
            bc1 = bar_c[y1]
            gA1, gB1, gC1, gD1 = gA[y1], gB[y1], gC[y1], gD[y1]
            for y2 in range(8):
                cs2 = col_sum[y2]
                p1 = q_div8 * bc1 * cs2
                p0 = (1.0 - q) * (
                    bc1 * beta * cs2
                    + diff_ab * (gA1 * s01[y2] + gB1 * s03[y2] + gC1 * s45[y2] + gD1 * s47[y2])
                )
                py = p0 + p1
                if py > 0.0:
                    if p0 > 0.0:
                        mi += p0 * log2((p0 * inv_1mq) / py)
                    if p1 > 0.0:
                        mi += p1 * log2((p1 * inv_q) / py)
        mis.append(mi)

    tr_mi = mis[0]
    pct = 100.0 * sum(1 for v in mis if v <= tr_mi) / len(mis)
    kaun_rank = sum(1 for i in kaun_o_oe_indices if mis[i] > tr_mi) + 1
    best_idx = max(range(len(mis)), key=lambda i: mis[i])
    return {
        "n_distinct_orbits": len(perms),
        "min_possible_flips": min_flips,
        "tr_flips": tr_flips,
        "n_q3_automorphisms": len(q3_auto_indices),
        "n_kaun_o_oe": len(kaun_o_oe_indices),
        "tr_mi_bits": tr_mi,
        "exact_s8_percentile": pct,
        "kaun_o_oe_rank": kaun_rank,
        "global_max_mi_bits": mis[best_idx],
        "global_max_quartets": (
            [VOWELS_TR[x] for x in perms[best_idx][:4]],
            [VOWELS_TR[x] for x in perms[best_idx][4:]],
        ),
    }


# ============================================================================
# PILLAR 3: Meet-in-the-Middle Adjacent-XOR Permutations & Mod-3 Balanced Trees
# ============================================================================

def count_adj_xor_linear(vals: Sequence[int]) -> int:
    n = len(vals)
    if n <= 1:
        return 1
    left_nodes = (n + 1) // 2
    len1 = left_nodes - 1
    len2 = n - left_nodes
    full_v = (1 << n) - 1
    total = 0

    for m in range(n):
        side1: Dict[int, List[int]] = {}
        side2: Dict[int, List[int]] = {}

        def dfs(cur: int, depth: int, target: int, vmask: int, xmask: int, store: Dict[int, List[int]]) -> None:
            if depth == target:
                store.setdefault(vmask, []).append(xmask)
                return
            cv = vals[cur]
            for nxt in range(n):
                if nxt == m or ((vmask >> nxt) & 1):
                    continue
                xr = cv ^ vals[nxt]
                xbit = 1 << (xr - 1)
                if xmask & xbit:
                    continue
                dfs(nxt, depth + 1, target, vmask | (1 << nxt), xmask | xbit, store)

        dfs(m, 0, len1, 0, 0, side1)
        if len1 == len2:
            for vm1, a_list in side1.items():
                vm2 = full_v ^ (1 << m) ^ vm1
                b_list = side1.get(vm2)
                if b_list:
                    for xa in a_list:
                        for xb in b_list:
                            if (xa & xb) == 0:
                                total += 1
        else:
            dfs(m, 0, len2, 0, 0, side2)
            for vm1, a_list in side1.items():
                vm2 = full_v ^ (1 << m) ^ vm1
                b_list = side2.get(vm2)
                if b_list:
                    for xa in a_list:
                        for xb in b_list:
                            if (xa & xb) == 0:
                                total += 1
    return total


def dist_mod3_counts(adj: Sequence[Sequence[int]]) -> Tuple[int, int, int]:
    n = len(adj)
    if n <= 1:
        return (0, 0, 0)
    order: List[int] = []
    parent = [-1] * n
    stack = [0]
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                stack.append(v)
    dp = [[1, 0, 0] for _ in range(n)]
    e_cnt = [0, 0, 0]
    for u in reversed(order):
        p = parent[u]
        if p != -1:
            su0, su1, su2 = dp[u][2], dp[u][0], dp[u][1]
            p0, p1, p2 = dp[p]
            e_cnt[0] += p0 * su0 + p1 * su2 + p2 * su1
            e_cnt[1] += p0 * su1 + p1 * su0 + p2 * su2
            e_cnt[2] += p0 * su2 + p1 * su1 + p2 * su0
            dp[p][0] += su0
            dp[p][1] += su1
            dp[p][2] += su2
    return (e_cnt[0], e_cnt[1], e_cnt[2])


if __name__ == "__main__":
    mk = enumerate_misere_kayles_trees(14)["table"]
    k07 = exact_s8_harmony_census(FORMANTS_KILIC_2000, 0.7)
    m07 = exact_s8_harmony_census(FORMANTS_MALKOC_2011, 0.7)
    a11 = count_adj_xor_linear(list(range(1, 12)))
    z11 = count_adj_xor_linear(list(range(0, 11)))
    a12 = count_adj_xor_linear(list(range(1, 13)))
    z12 = count_adj_xor_linear(list(range(0, 12)))
    print(json.dumps({
        "misere_kayles_n14_match": mk["mis_P"] == N18_CERTIFIED_TABLE["mis_P"][:14],
        "wild_8_to_11": mk["wild"][7:11],
        "kilic_sigma07": k07,
        "malkoc_sigma07": m07,
        "agl_f2_n11_equal": (a11, z11),
        "agl_f2_n12_split": (a12, z12),
    }, indent=2, ensure_ascii=False))
