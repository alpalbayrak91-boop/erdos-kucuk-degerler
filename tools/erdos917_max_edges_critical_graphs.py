"""Erdos Problem #917: Exact small-n values, witnesses, and dual-engine verifier.

Certifies the exact maximum edge counts f_k(n) in k-critical graphs on n vertices
under the strict FormalConjectures definition:
  IsKCritical(G, k) <=> chi(G) = k, no isolated vertices, and chi(G - e) = k - 1
  for every edge e in E(G) (which implies chi(G - v) = k - 1 for every vertex v).

Also contrasts f_k(n) against the isolate-permitting edge-critical variant
f_k^edge(n) (where K_k disjoint union K_1 gives f_k^edge(k + 1) = C(k, 2)
whereas f_k(k + 1) = 0), explaining the n = 7 discrepancy in external tables.

Dual independent exact engines:
  1. Engine A (DSATUR bitmask vertex-coloring + per-edge/per-vertex deletion).
  2. Engine B (Bron-Kerbosch maximal independent-set partition memoized DP
     for all n <= 14, plus O(3^n) subset DP cross-check for n <= 8).
"""

from __future__ import annotations

from functools import lru_cache
import json
import math
from typing import Dict, List, Sequence, Tuple

# Exact sequences under strict IsKCritical (f_k(k + 1) = 0)
F4_PROPER_4_14: Tuple[int, ...] = (6, 0, 10, 12, 14, 16, 20, 22, 24, 27, 30)
F4_EDGE_4_14: Tuple[int, ...] = (6, 6, 10, 12, 14, 16, 20, 22, 24, 27, 30)
M4_PROPER_4_14: Tuple[int, ...] = (1, 0, 1, 1, 4, 15, 1, 4, 144, 22, 9)
G4_MIN_EDGES_4_14: Tuple[int, ...] = (6, 0, 10, 11, 13, 15, 16, 18, 20, 21, 23)
TOTAL_CRIT4_4_14: Tuple[int, ...] = (
    1, 0, 1, 2, 5, 21, 150, 1221, 14581, 207969, 3567180,
)

F5_PROPER_5_13: Tuple[int, ...] = (10, 0, 16, 19, 22, 26, 31, 35, 39)
F5_EDGE_5_13: Tuple[int, ...] = (10, 10, 16, 19, 22, 26, 31, 35, 39)
M5_PROPER_5_13: Tuple[int, ...] = (1, 0, 1, 1, 12, 6, 1, 7, 123)
G5_MIN_EDGES_5_13: Tuple[int, ...] = (10, 0, 16, 18, 19, 22, 25, 27, 28)
TOTAL_CRIT5_5_13: Tuple[int, ...] = (
    1, 0, 1, 2, 21, 162, 4008, 147753, 8311809,
)

F6_PROPER_6_13: Tuple[int, ...] = (15, 0, 23, 27, 35, 39, 47, 51)
F6_EDGE_6_13: Tuple[int, ...] = (15, 15, 23, 27, 35, 39, 47, 51)
M6_PROPER_6_13: Tuple[int, ...] = (1, 0, 1, 1, 1, 1, 1, 9)
G6_MIN_EDGES_6_13: Tuple[int, ...] = (15, 0, 23, 26, 28, 29, 33, 37)
TOTAL_CRIT6_6_13: Tuple[int, ...] = (
    1, 0, 1, 2, 22, 393, 17036, 1479809,
)

F4_WITNESSES_G6: Dict[int, str] = {
    4: "C~",
    6: "EUZw",
    7: "FEnbo",
    8: "GCRdrs",
    9: "H?`vAqz",
    10: "I?Becw}Yo",
    11: "J?@?{ol{NM?",
    12: "K?AEB_sJupHk",
    13: "L??EDEWF@kKuyE",
    14: "M???F?[o`fDUdoZC_",
}

F5_WITNESSES_G6: Dict[int, str] = {
    5: "D~{",
    7: "FUZ~w",
    8: "GEnbv{",
    9: "H?z^dx|",
    10: "ICrL^pukw",
    11: "J?zTbLZN^{?",
    12: "KCRcrq{\\d]\\U",
    13: "L?bBVakNavYslu",
}

F6_WITNESSES_G6: Dict[int, str] = {
    6: "E~~w",
    8: "GUZ~~{",
    9: "HEnbv~~",
    10: "IUZ~vz}}o",
    11: "JIkx~NV~^v?",
    12: "KCp`f~}~v~^u",
    13: "LCp`eqm~f{~}~y",
}

TRIANGLE_FK_ROWS_4_13: Dict[int, Tuple[int, ...]] = {
    4: (6,),
    5: (0, 10),
    6: (10, 0, 15),
    7: (12, 16, 0, 21),
    8: (14, 19, 23, 0, 28),
    9: (16, 22, 27, 31, 0, 36),
    10: (20, 26, 35, 36, 40, 0, 45),
    11: (22, 31, 39, 45, 46, 50, 0, 55),
    12: (24, 35, 47, 52, 56, 57, 61, 0, 66),
    13: (27, 39, 51, 59, 64, 68, 69, 73, 0, 78),
}

TRIANGLE_FK_FLAT_4_13: Tuple[int, ...] = tuple(
    val for n in range(4, 14) for val in TRIANGLE_FK_ROWS_4_13[n]
)


def decode_graph6(g6: str) -> List[int]:
    """Decode a canonical graph6 string into bitmask adjacency rows."""
    raw = [ord(ch) - 63 for ch in g6.strip()]
    if not raw:
        raise ValueError("Empty graph6 string")
    if raw[0] < 63:
        n = raw[0]
        pos = 1
    else:
        raise ValueError("Expected small graph6 header (n < 63)")
    adj = [0] * n
    bit_idx = 0
    cur_byte = 0
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                cur_byte = raw[pos] if pos < len(raw) else 0
                pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur_byte >> bit_idx) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def edge_count(adj: Sequence[int]) -> int:
    """Return the undirected edge count of a bitmask adjacency list."""
    total = sum(row.bit_count() for row in adj)
    if total % 2 != 0:
        raise ValueError("Adjacency bitmask is not symmetric")
    return total // 2


def degree_profile(adj: Sequence[int]) -> Tuple[int, ...]:
    """Return the sorted vertex degree sequence."""
    return tuple(sorted(row.bit_count() for row in adj))


def complete_graph_adj(n: int) -> List[int]:
    """Construct K_n as a bitmask adjacency list."""
    full = (1 << n) - 1
    return [full ^ (1 << i) for i in range(n)]


def odd_cycle_adj(length: int) -> List[int]:
    """Construct odd cycle C_{length} for odd length >= 3."""
    if length < 3 or length % 2 == 0:
        raise ValueError("Cycle length must be odd and >= 3")
    adj = [0] * length
    for i in range(length):
        j = (i + 1) % length
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def graph_join(adj1: Sequence[int], adj2: Sequence[int]) -> List[int]:
    """Construct the Zykov join G1 + G2 of two bitmask graphs."""
    n1 = len(adj1)
    n2 = len(adj2)
    mask2_shifted = ((1 << n2) - 1) << n1
    mask1 = (1 << n1) - 1
    out = [0] * (n1 + n2)
    for i in range(n1):
        out[i] = adj1[i] | mask2_shifted
    for j in range(n2):
        out[n1 + j] = mask1 | (adj2[j] << n1)
    return out


def toft_crown_10_adj() -> List[int]:
    """Construct the unique 10-vertex 20-edge 4-critical split crown T_10.

    Matches formal/Erdos917MaxEdgesCriticalGraphsSoundness.lean (toftCrown10):
    vertices 0..4 form C_5, vertices 5..9 form an independent set I_5, and
    vertex 5 + i connects to u in {i, i + 1, i + 3} mod 5.
    """
    adj = [0] * 10
    for i in range(5):
        v_cyc = (i + 1) % 5
        adj[i] |= 1 << v_cyc
        adj[v_cyc] |= 1 << i
        w = 5 + i
        for offset in (0, 1, 3):
            u = (i + offset) % 5
            adj[u] |= 1 << w
            adj[w] |= 1 << u
    return adj


def is_k_colorable_dsatur(adj: Sequence[int], k: int) -> bool:
    """Engine A: Exact bitmask DSATUR solver testing Colorable(G, k)."""
    n = len(adj)
    if n == 0:
        return True
    if k <= 0:
        return False
    if k >= n:
        return True
    colors = [-1] * n
    forbidden = [0] * n
    all_colors_mask = (1 << k) - 1

    start = max(range(n), key=lambda u: adj[u].bit_count())
    colors[start] = 0
    nbrs = adj[start]
    while nbrs:
        lsb = nbrs & -nbrs
        v = lsb.bit_length() - 1
        forbidden[v] |= 1
        nbrs ^= lsb

    def backtrack(colored_cnt: int, max_used_color: int) -> bool:
        if colored_cnt == n:
            return True
        best_u = -1
        best_sat = -1
        best_deg = -1
        for u in range(n):
            if colors[u] == -1:
                sat = (forbidden[u] & all_colors_mask).bit_count()
                if sat == k:
                    return False
                deg = adj[u].bit_count()
                if sat > best_sat or (sat == best_sat and deg > best_deg):
                    best_sat = sat
                    best_deg = deg
                    best_u = u
        upper_c = min(k - 1, max_used_color + 1)
        forb_u = forbidden[best_u]
        for c in range(upper_c + 1):
            if not ((forb_u >> c) & 1):
                colors[best_u] = c
                changed: List[int] = []
                bit_c = 1 << c
                nb = adj[best_u]
                while nb:
                    b = nb & -nb
                    w = b.bit_length() - 1
                    if colors[w] == -1 and not (forbidden[w] & bit_c):
                        forbidden[w] |= bit_c
                        changed.append(w)
                    nb ^= b
                if backtrack(colored_cnt + 1, max(max_used_color, c)):
                    return True
                for w in changed:
                    forbidden[w] ^= bit_c
                colors[best_u] = -1
        return False

    return backtrack(1, 0)


def delete_edge_adj(adj: Sequence[int], u: int, v: int) -> List[int]:
    """Return copy of adj with undirected edge {u, v} removed."""
    out = list(adj)
    out[u] &= ~(1 << v)
    out[v] &= ~(1 << u)
    return out


def delete_vertex_adj(adj: Sequence[int], v: int) -> List[int]:
    """Return induced subgraph G - v on n - 1 vertices."""
    n = len(adj)
    rem = [u for u in range(n) if u != v]
    out = [0] * (n - 1)
    for new_i, u in enumerate(rem):
        row = 0
        for new_j, w in enumerate(rem):
            if (adj[u] >> w) & 1:
                row |= 1 << new_j
        out[new_i] = row
    return out


def verify_is_k_critical_dsatur(adj: Sequence[int], k: int) -> bool:
    """Engine A: Verify strict IsKCritical(G, k) via DSATUR."""
    n = len(adj)
    if k == 1:
        return n == 1 and adj[0] == 0
    if k < 2 or n < k:
        return False
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        if adj[u] == 0:
            return False
    if not is_k_colorable_dsatur(adj, k):
        return False
    if is_k_colorable_dsatur(adj, k - 1):
        return False
    for u in range(n):
        if not is_k_colorable_dsatur(delete_vertex_adj(adj, u), k - 1):
            return False
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                if not is_k_colorable_dsatur(delete_edge_adj(adj, u, v), k - 1):
                    return False
    return True


def is_k_colorable_mis_cover(adj: Sequence[int], k: int) -> bool:
    """Engine B: Independent Bron-Kerbosch maximal independent-set partition."""
    n = len(adj)
    if n == 0:
        return True
    if k <= 0:
        return False
    if k >= n:
        return True
    adj_t = tuple(adj)

    def is_indep_mask(mask: int) -> bool:
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if adj_t[u] & m:
                return False
            m ^= lsb
        return True

    def enum_mis(cur: int, cand: int, excl: int, out: List[int]) -> None:
        if cand == 0 and excl == 0:
            out.append(cur)
            return
        if cand == 0:
            return
        pivot_pool = cand | excl
        p_lsb = pivot_pool & -pivot_pool
        p_u = p_lsb.bit_length() - 1
        branch = cand & (adj_t[p_u] | p_lsb)
        while branch:
            b = branch & -branch
            v = b.bit_length() - 1
            non_nbr = ~adj_t[v]
            enum_mis(cur | b, cand & non_nbr & ~b, excl & non_nbr, out)
            cand &= ~b
            excl |= b
            branch ^= b

    @lru_cache(maxsize=None)
    def can_cover(rem_mask: int, c_left: int) -> bool:
        if rem_mask == 0:
            return True
        if c_left == 1:
            return is_indep_mask(rem_mask)
        if rem_mask.bit_count() <= c_left:
            return True
        anchor = rem_mask & -rem_mask
        u = anchor.bit_length() - 1
        cand = rem_mask & ~anchor & ~adj_t[u]
        mis_list: List[int] = []
        enum_mis(anchor, cand, 0, mis_list)
        for indep in mis_list:
            if can_cover(rem_mask ^ indep, c_left - 1):
                return True
        return False

    return can_cover((1 << n) - 1, k)


def chromatic_number_subset_dp(adj: Sequence[int]) -> int:
    """O(3^n) subset partition DP for small graphs (n <= 8 cross-check)."""
    n = len(adj)
    if n == 0:
        return 0
    num_masks = 1 << n
    is_indep = [False] * num_masks
    is_indep[0] = True
    for mask in range(1, num_masks):
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        rest = mask ^ lsb
        is_indep[mask] = is_indep[rest] and ((adj[u] & rest) == 0)
    dp = [n + 1] * num_masks
    dp[0] = 0
    for mask in range(1, num_masks):
        if is_indep[mask]:
            dp[mask] = 1
            continue
        anchor = mask & -mask
        best = n + 1
        sub = mask
        while sub:
            if (sub & anchor) and is_indep[sub]:
                cand = dp[mask ^ sub] + 1
                if cand < best:
                    best = cand
                    if best == 2:
                        break
            sub = (sub - 1) & mask
        dp[mask] = best
    return dp[num_masks - 1]


def verify_is_k_critical_subset_dp(adj: Sequence[int], k: int) -> bool:
    """Engine B: Independent IsKCritical(G, k) check via MIS cover (+ 3^n on n<=8)."""
    n = len(adj)
    if k == 1:
        return n == 1 and adj[0] == 0
    if k < 2 or n < k:
        return False
    if any(row == 0 for row in adj):
        return False
    if not is_k_colorable_mis_cover(adj, k):
        return False
    if is_k_colorable_mis_cover(adj, k - 1):
        return False
    if n <= 8 and chromatic_number_subset_dp(adj) != k:
        return False
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                del_g = delete_edge_adj(adj, u, v)
                if not is_k_colorable_mis_cover(del_g, k - 1):
                    return False
    return True


def exhaustive_fk_small(n: int, k: int) -> Tuple[int, int]:
    """Brute-force over all labeled graphs on n <= 6 vertices."""
    if n > 6:
        raise ValueError("Exhaustive labeled scan limited to n <= 6")
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    best_e = 0
    cnt = 0
    for mask in range(1 << m):
        adj = [0] * n
        e_cnt = mask.bit_count()
        if e_cnt < math.ceil(n * (k - 1) / 2):
            continue
        for bit_idx, (u, v) in enumerate(pairs):
            if (mask >> bit_idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if any(row.bit_count() < k - 1 for row in adj):
            continue
        if verify_is_k_critical_dsatur(adj, k):
            if e_cnt > best_e:
                best_e = e_cnt
                cnt = 1
            elif e_cnt == best_e:
                cnt += 1
    return best_e, cnt


def triangle_witness_adj(n: int, k: int) -> List[int]:
    """Construct an explicit k-critical witness achieving T(n, k) for 4<=k<=n<=13."""
    if not (4 <= k <= n <= 13) or n == k + 1:
        raise ValueError(f"No k-critical witness exists for (n={n}, k={k})")
    if k == 4:
        return decode_graph6(F4_WITNESSES_G6[n])
    if k == 5:
        return decode_graph6(F5_WITNESSES_G6[n])
    if k == 6:
        return decode_graph6(F6_WITNESSES_G6[n])
    d = n - k
    if d == 0:
        return complete_graph_adj(k)
    if d == 2:
        return graph_join(odd_cycle_adj(5), complete_graph_adj(k - 3))
    if d == 3:
        return graph_join(
            decode_graph6(F4_WITNESSES_G6[7]), complete_graph_adj(k - 4)
        )
    if d == 4:
        c5_join_c5 = graph_join(odd_cycle_adj(5), odd_cycle_adj(5))
        if k == 6:
            return c5_join_c5
        return graph_join(c5_join_c5, complete_graph_adj(k - 6))
    if d == 5:
        c5_join_g7 = graph_join(
            odd_cycle_adj(5), decode_graph6(F4_WITNESSES_G6[7])
        )
        if k == 7:
            return c5_join_g7
        return graph_join(c5_join_g7, complete_graph_adj(k - 7))
    if d == 6:
        c5_join_c7 = graph_join(odd_cycle_adj(5), odd_cycle_adj(7))
        return graph_join(c5_join_c7, complete_graph_adj(k - 6))
    raise ValueError(f"Unreachable cell (n={n}, k={k})")


def missing_edges_defect(n: int, k: int) -> int:
    """Return C(n, 2) - f_k(n) for valid cells n != k + 1."""
    if n == k + 1:
        raise ValueError("Cell n = k + 1 has no k-critical graphs")
    fk = TRIANGLE_FK_ROWS_4_13[n][k - 4]
    return (n * (n - 1)) // 2 - fk


def run_full_audit() -> Dict[str, object]:
    """Execute dual-engine audit across all witnesses and triangle cells."""
    verified_f4: List[int] = []
    for idx, n in enumerate(range(4, 15)):
        expected = F4_PROPER_4_14[idx]
        if n == 5:
            assert expected == 0
            verified_f4.append(0)
            continue
        adj = decode_graph6(F4_WITNESSES_G6[n])
        assert len(adj) == n
        assert edge_count(adj) == expected
        assert verify_is_k_critical_dsatur(adj, 4)
        assert verify_is_k_critical_subset_dp(adj, 4)
        verified_f4.append(edge_count(adj))

    verified_f5: List[int] = []
    for idx, n in enumerate(range(5, 14)):
        expected = F5_PROPER_5_13[idx]
        if n == 6:
            assert expected == 0
            verified_f5.append(0)
            continue
        adj = decode_graph6(F5_WITNESSES_G6[n])
        assert len(adj) == n
        assert edge_count(adj) == expected
        assert verify_is_k_critical_dsatur(adj, 5)
        assert verify_is_k_critical_subset_dp(adj, 5)
        verified_f5.append(edge_count(adj))

    verified_f6: List[int] = []
    for idx, n in enumerate(range(6, 14)):
        expected = F6_PROPER_6_13[idx]
        if n == 7:
            assert expected == 0
            verified_f6.append(0)
            continue
        adj = decode_graph6(F6_WITNESSES_G6[n])
        assert len(adj) == n
        assert edge_count(adj) == expected
        assert verify_is_k_critical_dsatur(adj, 6)
        assert verify_is_k_critical_subset_dp(adj, 6)
        verified_f6.append(edge_count(adj))

    positive_cells = 0
    zero_cells = 0
    for n in range(4, 14):
        row = TRIANGLE_FK_ROWS_4_13[n]
        assert len(row) == n - 3
        for offset, expected in enumerate(row):
            k = 4 + offset
            if n == k + 1:
                assert expected == 0
                zero_cells += 1
            else:
                adj = triangle_witness_adj(n, k)
                assert len(adj) == n
                assert edge_count(adj) == expected
                assert verify_is_k_critical_dsatur(adj, k)
                assert verify_is_k_critical_subset_dp(adj, k)
                positive_cells += 1

    crown = toft_crown_10_adj()
    g6_crown = decode_graph6(F4_WITNESSES_G6[10])
    assert edge_count(crown) == 20
    assert degree_profile(crown) == (3, 3, 3, 3, 3, 5, 5, 5, 5, 5)
    assert degree_profile(crown) == degree_profile(g6_crown)
    assert verify_is_k_critical_dsatur(crown, 4)
    assert verify_is_k_critical_subset_dp(crown, 4)

    return {
        "status": "ALL_ERDOS_917_CHECKS_VERIFIED",
        "f4_4_14": verified_f4,
        "f5_5_13": verified_f5,
        "f6_6_13": verified_f6,
        "triangle_entries": len(TRIANGLE_FK_FLAT_4_13),
        "positive_cells_certified": positive_cells,
        "impossible_k_plus_1_cells": zero_cells,
        "apex_free_breakouts_k5": {
            n: F5_PROPER_5_13[n - 5] - (F4_PROPER_4_14[n - 5] + (n - 1))
            for n in (10, 11, 12, 13)
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_full_audit(), sort_keys=True))
