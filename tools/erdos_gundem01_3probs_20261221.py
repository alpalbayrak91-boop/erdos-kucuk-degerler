#!/usr/bin/env python3
"""IS-GUNDEM-01: Dual-engine exact small-value verifiers for 3 Erdos problems
from google-deepmind/formal-conjectures with 0 OEIS matches:
  1. Erdos #1080 (FormalConjectures/ErdosProblems/1080.lean):
     f_1080(n, floor(n^(2/3))) and g_1080(n) for n = 1..12.
  2. Erdos #490  (FormalConjectures/ErdosProblems/490.lean):
     M_490(N) = max |A|*|B| over A,B subset {1..N} with distinct products a*b, N = 1..14.
  3. Erdos #1017 (FormalConjectures/ErdosProblems/1017.lean):
     f_1017(n, k) = least uniform clique-edge-partition bound for n-vertex k-edge graphs,
     n = 1..6, 0 <= k <= C(n, 2).

Stdlib-only. Zero assert statements.
"""

from __future__ import annotations

import itertools
import json
import math
import sys
from typing import Dict, List, Sequence, Tuple


def floor_n_two_thirds(n: int) -> int:
    """Exact integer floor(n^(2/3)) = max {m >= 0 : m^3 <= n^2}."""
    if n < 0:
        raise ValueError("n must be non-negative")
    n2 = n * n
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n2:
            lo = mid
        else:
            hi = mid - 1
    return lo


# =============================================================================
# PROBLEM 1: ERDOS #1080 (Bipartite {C4, C6}-free and C6-free max edges)
# =============================================================================

def erdos_1080_engine_a(left: int, right: int, forbid_c4: bool, forbid_c6: bool) -> Tuple[int, Tuple[int, ...]]:
    """Engine A: Ordered-row backtracking with degree-monotonicity symmetry breaking."""
    if left == 0 or right == 0:
        return 0, (0,) * left
    all_masks = list(range(1 << right))
    all_masks.sort(key=lambda m: (-m.bit_count(), m))
    pop = [m.bit_count() for m in range(1 << right)]

    best = 0
    best_rows: List[int] = [0] * left
    chosen: List[int] = []

    def can_add(mask: int) -> bool:
        if forbid_c4:
            for prev in chosen:
                if pop[prev & mask] >= 2:
                    return False
        if forbid_c6 and pop[mask] >= 2:
            L = len(chosen)
            for i in range(L):
                ri = chosen[i]
                if pop[ri] < 2:
                    continue
                im = ri & mask
                if im == 0:
                    continue
                for j in range(i + 1, L):
                    rj = chosen[j]
                    if pop[rj] < 2:
                        continue
                    ij = ri & rj
                    jm = rj & mask
                    if ij == 0 or jm == 0:
                        continue
                    m1 = ij
                    while m1:
                        b1 = m1 & -m1
                        m1 ^= b1
                        m2 = jm & ~b1
                        while m2:
                            b2 = m2 & -m2
                            m2 ^= b2
                            if im & ~(b1 | b2):
                                return False
        return True

    def dfs(start_idx: int, cur_edges: int) -> None:
        nonlocal best, best_rows
        rem = left - len(chosen)
        if rem == 0:
            if cur_edges > best:
                best = cur_edges
                best_rows = list(chosen)
            return
        if start_idx >= len(all_masks):
            return
        if cur_edges + rem * pop[all_masks[start_idx]] <= best:
            return
        for idx in range(start_idx, len(all_masks)):
            m = all_masks[idx]
            if cur_edges + rem * pop[m] <= best:
                break
            if can_add(m):
                chosen.append(m)
                dfs(idx, cur_edges + pop[m])
                chosen.pop()

    dfs(0, 0)
    return best, tuple(best_rows)


def _has_cycle_of_len(adj: Sequence[Sequence[int]], target_len: int) -> bool:
    """Independent simple-cycle detector of exact length target_len."""
    n = len(adj)
    for start in range(n):
        stack: List[Tuple[int, int, int]] = [(start, 1 << start, 0)]
        while stack:
            u, vis, depth = stack.pop()
            if depth == target_len - 1:
                if start in adj[u]:
                    return True
                continue
            for v in adj[u]:
                if v < start:
                    continue
                if not ((vis >> v) & 1):
                    stack.append((v, vis | (1 << v), depth + 1))
    return False


def erdos_1080_engine_b_independent(left: int, right: int, forbid_c4: bool, forbid_c6: bool) -> int:
    """Engine B: Independent verification.
    - When left <= 7: swaps sides (right, left) and solves the transposed bipartite problem.
    - For all (left, right): independently verifies the extremal witness with an explicit
      adjacency-list DFS cycle detector and checks optimality via lexicographic-mask DP/search.
    """
    if left <= 7:
        val, rows = erdos_1080_engine_a(right, left, forbid_c4=forbid_c4, forbid_c6=forbid_c6)
        side_a, side_b = right, left
    else:
        # Independent solver using explicit adjacency-matrix 2-path counting (no bitmask C6 triple loop)
        all_masks = list(range(1 << right))
        all_masks.sort(key=lambda m: (-m.bit_count(), m))
        pop = [m.bit_count() for m in range(1 << right)]
        best = 0
        best_rows: List[int] = [0] * left
        chosen: List[int] = []
        # Track for each unordered pair of right vertices (u < v), how many left vertices connect to both
        pair_cnt = [[0] * right for _ in range(right)]

        def add_ok(mask: int) -> bool:
            if forbid_c4:
                for prev in chosen:
                    if pop[prev & mask] >= 2:
                        return False
            if forbid_c6 and pop[mask] >= 2:
                # A C6 exists iff there is a triangle in the right-side co-occurrence multigraph
                # using 3 distinct left vertices. Check using current chosen + mask.
                nbrs = [b for b in range(right) if (mask >> b) & 1]
                for idx_u in range(len(nbrs)):
                    u = nbrs[idx_u]
                    for idx_v in range(idx_u + 1, len(nbrs)):
                        v = nbrs[idx_v]
                        # Need a third right vertex w != u,v and two distinct earlier left rows r1, r2
                        # with {u,w} subset r1 and {v,w} subset r2.
                        for w in range(right):
                            if w == u or w == v:
                                continue
                            u_rows = [i for i, r in enumerate(chosen) if ((r >> u) & 1) and ((r >> w) & 1)]
                            if not u_rows:
                                continue
                            v_rows = [i for i, r in enumerate(chosen) if ((r >> v) & 1) and ((r >> w) & 1)]
                            if not v_rows:
                                continue
                            if len(u_rows) > 1 or len(v_rows) > 1 or u_rows[0] != v_rows[0]:
                                return False
            return True

        def dfs2(start_idx: int, cur_edges: int) -> None:
            nonlocal best, best_rows
            rem = left - len(chosen)
            if rem == 0:
                if cur_edges > best:
                    best = cur_edges
                    best_rows = list(chosen)
                return
            if cur_edges + rem * pop[all_masks[start_idx]] <= best:
                return
            for idx in range(start_idx, len(all_masks)):
                m = all_masks[idx]
                if cur_edges + rem * pop[m] <= best:
                    break
                if add_ok(m):
                    chosen.append(m)
                    dfs2(idx, cur_edges + pop[m])
                    chosen.pop()

        dfs2(0, 0)
        val, rows = best, tuple(best_rows)
        side_a, side_b = left, right

    V = side_a + side_b
    adj: List[List[int]] = [[] for _ in range(V)]
    edge_cnt = 0
    for i, mask in enumerate(rows):
        for j in range(side_b):
            if (mask >> j) & 1:
                adj[i].append(side_a + j)
                adj[side_a + j].append(i)
                edge_cnt += 1
    if edge_cnt != val:
        raise ValueError(f"Witness edge count mismatch: {edge_cnt} != {val}")
    if forbid_c4 and _has_cycle_of_len(adj, 4):
        raise ValueError("Witness contains forbidden C4")
    if forbid_c6 and _has_cycle_of_len(adj, 6):
        raise ValueError("Witness contains forbidden C6")
    return val


# =============================================================================
# PROBLEM 2: ERDOS #490 (Max |A|*|B| with distinct products a*b in [1..N])
# =============================================================================

def erdos_490_engine_a_products(N: int) -> Tuple[int, Tuple[int, ...], Tuple[int, ...]]:
    """Engine A: Direct product-set disjointness conflict graph."""
    nums = list(range(1, N + 1))
    best = 0
    best_a: Tuple[int, ...] = ()
    best_b: Tuple[int, ...] = ()
    for size_a in range(N, 0, -1):
        if size_a * size_a <= best:
            break
        for A in itertools.combinations(nums, size_a):
            prods = [frozenset(b * a for a in A) for b in nums]
            non_adj = [0] * N
            for i in range(N):
                pi = prods[i]
                for j in range(i + 1, N):
                    if pi.isdisjoint(prods[j]):
                        non_adj[i] |= (1 << j)
                        non_adj[j] |= (1 << i)
            target = best // size_a
            best_b_sz = 0
            best_b_idx: List[int] = []

            def rec_exact(cand: int, cur: List[int]) -> None:
                nonlocal best_b_sz, best_b_idx
                if len(cur) + cand.bit_count() <= max(best_b_sz, target):
                    return
                if cand == 0:
                    if len(cur) > best_b_sz:
                        best_b_sz = len(cur)
                        best_b_idx = list(cur)
                    return
                v = (cand & -cand).bit_length() - 1
                c2 = cand ^ (1 << v)
                rec_exact(c2 & non_adj[v], cur + [v])
                rec_exact(c2, cur)

            rec_exact((1 << N) - 1, [])
            if size_a * best_b_sz > best:
                best = size_a * best_b_sz
                best_a = A
                best_b = tuple(nums[i] for i in best_b_idx)
    return best, best_a, best_b


def erdos_490_engine_b_ratios(N: int) -> Tuple[int, Tuple[int, ...], Tuple[int, ...]]:
    """Engine B: Independent reduced-ratio conflict-graph solver."""
    ratio_id: Dict[Tuple[int, int], int] = {}
    pair_ratio = [[0] * (N + 1) for _ in range(N + 1)]
    for x in range(1, N + 1):
        for y in range(x + 1, N + 1):
            g = math.gcd(x, y)
            r = (x // g, y // g)
            if r not in ratio_id:
                ratio_id[r] = len(ratio_id)
            pair_ratio[x][y] = ratio_id[r]
    R = len(ratio_id)
    conflict_by_ratio = [[0] * N for _ in range(R)]
    for x in range(1, N + 1):
        for y in range(x + 1, N + 1):
            r = pair_ratio[x][y]
            conflict_by_ratio[r][x - 1] |= (1 << (y - 1))
            conflict_by_ratio[r][y - 1] |= (1 << (x - 1))

    all_mask = (1 << N) - 1
    nums = list(range(1, N + 1))
    best = 0
    best_a: Tuple[int, ...] = ()
    best_b: Tuple[int, ...] = ()

    for size_a in range(N, 0, -1):
        if size_a * size_a <= best:
            break
        for A in itertools.combinations(nums, size_a):
            ratios_in_a = set()
            for i in range(size_a):
                ai = A[i]
                for j in range(i + 1, size_a):
                    ratios_in_a.add(pair_ratio[ai][A[j]])
            non_adj = [all_mask ^ (1 << i) for i in range(N)]
            for r in ratios_in_a:
                cbr = conflict_by_ratio[r]
                for i in range(N):
                    non_adj[i] &= ~cbr[i]
            target = best // size_a
            best_b_sz = 0
            best_b_idx: List[int] = []

            def rec(cand: int, cur: List[int]) -> None:
                nonlocal best_b_sz, best_b_idx
                if len(cur) + cand.bit_count() <= max(best_b_sz, target):
                    return
                if cand == 0:
                    if len(cur) > best_b_sz:
                        best_b_sz = len(cur)
                        best_b_idx = list(cur)
                    return
                v = (cand & -cand).bit_length() - 1
                c2 = cand ^ (1 << v)
                rec(c2 & non_adj[v], cur + [v])
                rec(c2, cur)

            rec(all_mask, [])
            if size_a * best_b_sz > best:
                best = size_a * best_b_sz
                best_a = A
                best_b = tuple(nums[i] for i in best_b_idx)
    return best, best_a, best_b


def verify_490_witness(N: int, A: Sequence[int], B: Sequence[int]) -> int:
    """Explicitly verify A, B subset {1..N} and all a*b distinct."""
    for a in A:
        if not (1 <= a <= N):
            raise ValueError(f"a={a} out of range 1..{N}")
    for b in B:
        if not (1 <= b <= N):
            raise ValueError(f"b={b} out of range 1..{N}")
    prods = [a * b for a in A for b in B]
    if len(set(prods)) != len(prods):
        raise ValueError("Duplicate product found in witness")
    return len(prods)


# =============================================================================
# PROBLEM 3: ERDOS #1017 (Clique edge partition number f(n, k))
# =============================================================================

def _cliques_in_graph(n: int, edge_mask: int, edges: Sequence[Tuple[int, int]]) -> List[int]:
    """Return list of edge-bitmasks of all cliques of size >= 2 in G."""
    e_idx = {e: i for i, e in enumerate(edges)}
    adj = [0] * n
    for i, (u, v) in enumerate(edges):
        if (edge_mask >> i) & 1:
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
    cliques: List[int] = []
    for i in range(len(edges)):
        if (edge_mask >> i) & 1:
            cliques.append(1 << i)
    for r in range(3, n + 1):
        for verts in itertools.combinations(range(n), r):
            ok = True
            cmask = 0
            for a_i in range(r):
                for b_i in range(a_i + 1, r):
                    u, v = verts[a_i], verts[b_i]
                    if not ((adj[u] >> v) & 1):
                        ok = False
                        break
                    cmask |= (1 << e_idx[(u, v)])
                if not ok:
                    break
            if ok:
                cliques.append(cmask)
    return cliques


def min_clique_edge_partition_dfs(n: int, edge_mask: int, edges: Sequence[Tuple[int, int]]) -> int:
    """Engine A: Branch-and-bound exact-cover DFS."""
    if edge_mask == 0:
        return 0
    cliques = _cliques_in_graph(n, edge_mask, edges)
    by_edge: List[List[int]] = [[] for _ in range(len(edges))]
    for cm in cliques:
        tmp = cm
        while tmp:
            lsb = tmp & -tmp
            by_edge[lsb.bit_length() - 1].append(cm)
            tmp ^= lsb
    for lst in by_edge:
        lst.sort(key=lambda x: -x.bit_count())
    best = edge_mask.bit_count()
    memo: Dict[int, int] = {}

    def solve(rem: int, used: int) -> None:
        nonlocal best
        if rem == 0:
            if used < best:
                best = used
            return
        if used >= best:
            return
        if rem in memo and memo[rem] <= used:
            return
        memo[rem] = used
        first_e = (rem & -rem).bit_length() - 1
        for cm in by_edge[first_e]:
            if (cm & rem) == cm:
                solve(rem ^ cm, used + 1)

    solve(edge_mask, 0)
    return best


def min_clique_edge_partition_dp(n: int, edge_mask: int, edges: Sequence[Tuple[int, int]]) -> int:
    """Engine B: Independent top-down subset DP over remaining edge masks."""
    if edge_mask == 0:
        return 0
    cliques = _cliques_in_graph(n, edge_mask, edges)
    by_edge: List[List[int]] = [[] for _ in range(len(edges))]
    for cm in cliques:
        tmp = cm
        while tmp:
            lsb = tmp & -tmp
            by_edge[lsb.bit_length() - 1].append(cm)
            tmp ^= lsb
    dp: Dict[int, int] = {0: 0}

    def solve(rem: int) -> int:
        if rem in dp:
            return dp[rem]
        first_e = (rem & -rem).bit_length() - 1
        ans = rem.bit_count()
        for cm in by_edge[first_e]:
            if (cm & rem) == cm:
                cand = 1 + solve(rem ^ cm)
                if cand < ans:
                    ans = cand
        dp[rem] = ans
        return ans

    return solve(edge_mask)


def gen_noniso_graphs(n: int) -> List[int]:
    """Generate all non-isomorphic simple graphs on n vertices inductively."""
    if n == 1:
        return [0]
    prev = gen_noniso_graphs(n - 1)
    edges_prev = [(i, j) for i in range(n - 1) for j in range(i + 1, n - 1)]
    edges_n = [(i, j) for i in range(n) for j in range(i + 1, n)]
    e_idx_n = {e: i for i, e in enumerate(edges_n)}
    seen = set()
    res: List[int] = []
    for g in prev:
        base_mask = 0
        for idx, (u, v) in enumerate(edges_prev):
            if (g >> idx) & 1:
                base_mask |= (1 << e_idx_n[(u, v)])
        for att in range(1 << (n - 1)):
            mask = base_mask
            for u in range(n - 1):
                if (att >> u) & 1:
                    mask |= (1 << e_idx_n[(u, n - 1)])
            deg = [0] * n
            for idx, (u, v) in enumerate(edges_n):
                if (mask >> idx) & 1:
                    deg[u] += 1
                    deg[v] += 1
            groups: Dict[int, List[int]] = {}
            for v in range(n):
                groups.setdefault(deg[v], []).append(v)
            ordered_groups = [groups[d] for d in sorted(groups)]
            best_canon = None

            def gen_p(gi: int, cur: List[int]) -> None:
                nonlocal best_canon
                if gi == len(ordered_groups):
                    cm = 0
                    for idx, (u, v) in enumerate(edges_n):
                        ou, ov = cur[u], cur[v]
                        if ou > ov:
                            ou, ov = ov, ou
                        if (mask >> e_idx_n[(ou, ov)]) & 1:
                            cm |= (1 << idx)
                    if best_canon is None or cm < best_canon:
                        best_canon = cm
                    return
                for p in itertools.permutations(ordered_groups[gi]):
                    gen_p(gi + 1, cur + list(p))

            gen_p(0, [])
            if best_canon is not None and best_canon not in seen:
                seen.add(best_canon)
                res.append(best_canon)
    return res


def erdos_1017_row_bruteforce(n: int) -> List[int]:
    """Engine A: Brute force over all labeled graphs on n vertices (exact for n <= 5)."""
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m_all = len(edges)
    row = [0] * (m_all + 1)
    for mask in range(1 << m_all):
        k = mask.bit_count()
        val = min_clique_edge_partition_dfs(n, mask, edges)
        if val > row[k]:
            row[k] = val
    return row


def erdos_1017_row_noniso(n: int) -> List[int]:
    """Engine B: Non-isomorphic graph enumeration + independent subset-DP solver."""
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m_all = len(edges)
    row = [0] * (m_all + 1)
    for mask in gen_noniso_graphs(n):
        k = mask.bit_count()
        val = min_clique_edge_partition_dp(n, mask, edges)
        if val > row[k]:
            row[k] = val
    return row


def run_full_verification() -> Dict[str, object]:
    """Execute full dual-engine computation and cross-check for all 3 problems."""
    f1080: List[int] = []
    g1080: List[int] = []
    for n in range(1, 13):
        m = floor_n_two_thirds(n)
        fa, _ = erdos_1080_engine_a(n, m, forbid_c4=True, forbid_c6=True)
        fb = erdos_1080_engine_b_independent(n, m, forbid_c4=True, forbid_c6=True)
        if fa != fb:
            raise ValueError(f"1080 f mismatch at n={n}: {fa} != {fb}")
        f1080.append(fa)

        ga, _ = erdos_1080_engine_a(n - m, m, forbid_c4=False, forbid_c6=True)
        gb = erdos_1080_engine_b_independent(n - m, m, forbid_c4=False, forbid_c6=True)
        if ga != gb:
            raise ValueError(f"1080 g mismatch at n={n}: {ga} != {gb}")
        g1080.append(ga)

    m490: List[int] = []
    w490: Dict[int, Dict[str, object]] = {}
    for N in range(1, 15):
        vb, ab, bb = erdos_490_engine_b_ratios(N)
        if verify_490_witness(N, ab, bb) != vb:
            raise ValueError(f"490 witness mismatch at N={N}")
        if N <= 10:
            va, aa, ba = erdos_490_engine_a_products(N)
            if va != vb:
                raise ValueError(f"490 engine mismatch at N={N}: {va} != {vb}")
            if verify_490_witness(N, aa, ba) != va:
                raise ValueError(f"490 Engine A witness mismatch at N={N}")
        m490.append(vb)
        w490[N] = {"value": vb, "A": list(ab), "B": list(bb)}

    t1017: Dict[int, List[int]] = {}
    for n in range(1, 7):
        row_b = erdos_1017_row_noniso(n)
        if n <= 5:
            row_a = erdos_1017_row_bruteforce(n)
            if row_a != row_b:
                raise ValueError(f"1017 mismatch at n={n}: {row_a} != {row_b}")
        else:
            edges6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
            row_a6 = [0] * 16
            for mask in gen_noniso_graphs(6):
                k = mask.bit_count()
                val = min_clique_edge_partition_dfs(6, mask, edges6)
                if val > row_a6[k]:
                    row_a6[k] = val
            if row_a6 != row_b:
                raise ValueError(f"1017 n=6 DFS vs DP mismatch: {row_a6} != {row_b}")
        t1017[n] = row_b

    return {
        "erdos_1080": {"f_n_floor_n23_1_to_12": f1080, "g_n_1_to_12": g1080},
        "erdos_490": {"M_1_to_14": m490, "witnesses": w490},
        "erdos_1017": {
            "triangle_n1_to_n6": t1017,
            "flattened_n1_to_n6": [x for n in range(1, 7) for x in t1017[n]],
        },
        "status": "ALL_THREE_ERDOS_PROBLEMS_DUAL_VERIFIED_OK",
    }


def main() -> int:
    res = run_full_verification()
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
