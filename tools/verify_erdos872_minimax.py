"""Independent exact minimax / alpha-beta verifier for Erdos #872 (primitive-set saturation game).

References:
- teorth/erdosproblems Issue #708
- google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/872.lean
- formal/Erdos872MinimaxReductions.lean

Game definition on {2, ..., n}:
- Vertices are integers 2..n; two vertices a, b conflict iff a | b or b | a.
- Players alternate picking a remaining vertex u and removing u and all its neighbors.
- Prolonger maximizes total moves played; Shortener minimizes total moves played.
- L(n): optimal length when Prolonger starts.
- S(n): optimal length when Shortener starts.
"""

from __future__ import annotations

import json
import time
from functools import lru_cache
from typing import Dict, List, Optional, Tuple

ISSUE708_L_1_30: List[int] = [
    0, 1, 2, 2, 3, 3, 4, 4, 5, 5,
    6, 6, 7, 7, 7, 7, 8, 8, 9, 9,
    10, 10, 11, 11, 11, 11, 11, 12, 13, 13,
]

ISSUE708_S_1_30: List[int] = [
    0, 1, 2, 2, 3, 3, 4, 4, 4, 4,
    5, 5, 6, 6, 6, 6, 7, 7, 8, 8,
    8, 8, 9, 9, 10, 10, 10, 10, 11, 11,
]


def build_divisibility_graph(n: int) -> Tuple[int, List[int]]:
    """Return (num_vertices, closed_nbr_bitmasks) for {2, ..., n}."""
    m = max(0, n - 1)
    closed_nbr = [0] * m
    for i in range(m):
        a = i + 2
        mask = 1 << i
        for j in range(m):
            b = j + 2
            if a % b == 0 or b % a == 0:
                mask |= 1 << j
        closed_nbr[i] = mask
    return m, closed_nbr


def build_graph_from_edges(num_vertices: int, edges: List[Tuple[int, int]]) -> List[int]:
    """Build closed neighborhood bitmasks for an undirected graph on 0..num_vertices-1."""
    closed_nbr = [1 << i for i in range(num_vertices)]
    for u, v in edges:
        closed_nbr[u] |= 1 << v
        closed_nbr[v] |= 1 << u
    return closed_nbr


def solve_minimax_raw(num_vertices: int, closed_nbr: List[int]) -> Tuple[int, int]:
    """Exact unreduced memoized minimax returning (L(G), S(G))."""
    @lru_cache(maxsize=None)
    def dp(mask: int, is_prolonger: bool) -> int:
        if mask == 0:
            return 0
        if is_prolonger:
            best = -1
            rem = mask
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                val = 1 + dp(mask & ~closed_nbr[v], False)
                if val > best:
                    best = val
            return best
        best = num_vertices + 1
        rem = mask
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            val = 1 + dp(mask & ~closed_nbr[v], True)
            if val < best:
                best = val
        return best

    full = (1 << num_vertices) - 1
    return dp(full, True), dp(full, False)


def solve_minimax_reduced(num_vertices: int, closed_nbr: List[int]) -> Tuple[int, int]:
    """Exact alpha-beta minimax with Reduction 1 (isolated/clique pairs) and Reduction 2 (true twins).

    Reduction 1 (Isolated-Clique Pair Elimination):
      Every isolated vertex or isolated clique component C (where all u in C have
      N[u] & mask == C) behaves identically to a single isolated vertex. Pairing
      any two such components adds exactly +2 to the game value without changing
      whose turn it is, leaving at most one collapsed representative.

    Reduction 2 (True-Twin Deduplication):
      Vertices sharing the exact same closed neighborhood N[u] & mask induce
      identical successor states, so only one move per twin class is explored.
    """
    EXACT, LOWER, UPPER = 0, 1, 2
    tt: Dict[Tuple[int, bool], Tuple[int, int]] = {}

    def reduce_mask(mask: int) -> Tuple[int, int, List[int]]:
        rem = mask
        seen_cn: Dict[int, List[int]] = {}
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            cn = closed_nbr[v] & mask
            if cn not in seen_cn:
                seen_cn[cn] = [v]
            else:
                seen_cn[cn].append(v)

        iso_cliques: List[int] = []
        non_iso_reps: List[int] = []
        for cn, verts in seen_cn.items():
            if cn.bit_count() == len(verts):
                iso_cliques.append(cn)
            else:
                non_iso_reps.append(cn)

        pairs = len(iso_cliques) // 2
        bonus = 2 * pairs
        new_mask = mask
        for k in range(2 * pairs):
            new_mask &= ~iso_cliques[k]

        if len(iso_cliques) % 2 == 1:
            kept_cn = iso_cliques[2 * pairs]
            low = kept_cn & -kept_cn
            new_mask = (new_mask & ~kept_cn) | low
            reps = [low] + non_iso_reps
        else:
            reps = non_iso_reps
        return new_mask, bonus, reps

    def ab(mask: int, is_prolonger: bool, alpha: int, beta: int) -> int:
        if mask == 0:
            return 0
        rmask, bonus, reps = reduce_mask(mask)
        if rmask == 0:
            return bonus

        a_orig = alpha - bonus
        b_orig = beta - bonus
        a, b = a_orig, b_orig
        key = (rmask, is_prolonger)
        entry = tt.get(key)
        if entry is not None:
            val, flag = entry
            if flag == EXACT:
                return bonus + val
            if flag == LOWER and val > a:
                a = val
            elif flag == UPPER and val < b:
                b = val
            if a >= b:
                return bonus + val

        reps_ordered = sorted(reps, key=lambda c: c.bit_count(), reverse=(not is_prolonger))
        if is_prolonger:
            best = -1
            for cn in reps_ordered:
                val = 1 + ab(rmask & ~cn, False, a - 1, b - 1)
                if val > best:
                    best = val
                if best > a:
                    a = best
                if a >= b:
                    break
        else:
            best = num_vertices + 1
            for cn in reps_ordered:
                val = 1 + ab(rmask & ~cn, True, a - 1, b - 1)
                if val < best:
                    best = val
                if best < b:
                    b = best
                if a >= b:
                    break

        if best <= a_orig:
            tt[key] = (best, UPPER)
        elif best >= b_orig:
            tt[key] = (best, LOWER)
        else:
            tt[key] = (best, EXACT)
        return bonus + best

    full = (1 << num_vertices) - 1
    L = ab(full, True, -1, num_vertices + 1)
    S = ab(full, False, -1, num_vertices + 1)
    return L, S


def compute_erdos872_range(max_n: int = 35, raw_check_max_n: int = 20) -> Dict[str, object]:
    """Compute L(1..max_n) and S(1..max_n) and cross-check raw vs reduced up to raw_check_max_n."""
    t0 = time.perf_counter()
    L_vals: List[int] = []
    S_vals: List[int] = []
    raw_mismatches: List[int] = []

    for n in range(1, max_n + 1):
        m, adj = build_divisibility_graph(n)
        lv, sv = solve_minimax_reduced(m, adj)
        if n <= raw_check_max_n:
            lr, sr = solve_minimax_raw(m, adj)
            if (lr, sr) != (lv, sv):
                raw_mismatches.append(n)
        L_vals.append(lv)
        S_vals.append(sv)

    elapsed = time.perf_counter() - t0
    return {
        "max_n": max_n,
        "raw_check_max_n": raw_check_max_n,
        "raw_mismatches": raw_mismatches,
        "L": L_vals,
        "S": S_vals,
        "issue708_L_1_30_match": L_vals[:30] == ISSUE708_L_1_30,
        "issue708_S_1_30_match": S_vals[:30] == ISSUE708_S_1_30,
        "elapsed_sec": round(elapsed, 4),
    }


def check_general_graph_inequality(max_vertices: int = 6) -> Dict[str, object]:
    """Exhaustively check whether L(G) >= S(G) holds on all labeled graphs up to max_vertices."""
    counts: Dict[int, Dict[str, int]] = {}
    smallest_counterexample: Optional[Dict[str, object]] = None

    for nv in range(1, max_vertices + 1):
        edges = [(i, j) for i in range(nv) for j in range(i + 1, nv)]
        ne = len(edges)
        lt_count = 0
        total = 1 << ne
        for emask in range(total):
            adj = [1 << i for i in range(nv)]
            for idx, (u, v) in enumerate(edges):
                if (emask >> idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            lv, sv = solve_minimax_raw(nv, adj)
            if lv < sv:
                lt_count += 1
                if smallest_counterexample is None:
                    el = [edges[idx] for idx in range(ne) if (emask >> idx) & 1]
                    smallest_counterexample = {
                        "num_vertices": nv,
                        "edges": el,
                        "L": lv,
                        "S": sv,
                    }
        counts[nv] = {"L_lt_S": lt_count, "total_labeled_graphs": total}

    return {
        "max_vertices": max_vertices,
        "counts_by_n": counts,
        "smallest_counterexample": smallest_counterexample,
    }


def main() -> None:
    res = compute_erdos872_range(max_n=35, raw_check_max_n=20)
    gen = check_general_graph_inequality(max_vertices=6)
    print(json.dumps({"erdos872": res, "general_graphs": gen}, indent=2))


if __name__ == "__main__":
    main()
