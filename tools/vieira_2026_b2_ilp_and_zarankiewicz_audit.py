#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for GPT-FILO-20261207-D4B0F9-VIEIRA-KAYNAK
and GPT-FILO-20261207-D4B0F9-Z16-19-TANIK (Package FLEX-202612151734-9A839A).

Zero third-party dependencies (runs in offline stdlib hub_sandbox_python and under python3 -O).
"""

from __future__ import annotations

import json
import math
import sys
from typing import Dict, List, Optional, Sequence, Tuple


ZARANKIEWICZ_MATRICES: Dict[str, Tuple[str, ...]] = {
    "AMARO_16X19": (
        "0110100100100110110",
        "0001110100110010001",
        "1111001000100001001",
        "1010111100011001010",
        "0100011000011110101",
        "0001101001000011111",
        "0111010001010101010",
        "0101000110011010010",
        "0100011111100001100",
        "1000001011110110010",
        "1110100011010000101",
        "1001010110000100111",
        "1011010001101010100",
        "0001100010111101100",
        "0010000111001111001",
        "1101101101001100000",
    ),
    "FEDORENKO_16X19": (
        "1010011001110100100",
        "1100010111011000001",
        "1011000011000010110",
        "0001111011100010001",
        "1110101000101010010",
        "1000111100000001111",
        "0100000010101011101",
        "0011100100011110101",
        "0010100111110001010",
        "0101101001011001100",
        "1111110010000101000",
        "0110001101000111001",
        "0000011010011111010",
        "1001000001101101011",
        "0100110001000110110",
        "0101001110100100110",
    ),
    "ALPLAB_16X19": (
        "1000000111101011001",
        "0101011010100101000",
        "0011101001100011100",
        "0100011100100010111",
        "1110001000010111001",
        "1001111010011010010",
        "1011000110010000101",
        "1001001001001100111",
        "0010110000101101011",
        "0101100101010001011",
        "0001000110000111110",
        "1100100100111100100",
        "0010001111110100010",
        "0000110011010110101",
        "1110010011000001110",
        "0111010101001110000",
    ),
    "AMARO_14X20": (
        "00101000101011010111",
        "01000010001100111011",
        "00101111000101110001",
        "10100100010110001011",
        "10000111001010100110",
        "01000101100010011101",
        "01001110110101000110",
        "11010001011111000001",
        "11111010100010101000",
        "10010100110001111000",
        "00100011111100001100",
        "11100001010000110110",
        "00011011010010011010",
        "01110101001001001010",
    ),
    "FEDORENKO_14X20": (
        "01111000000100010111",
        "11110010110010101001",
        "01011001111001010000",
        "01000100011100011001",
        "11001010001111100100",
        "00100001001011111011",
        "10000001110110011110",
        "11000101101000000111",
        "00011110011000101110",
        "10010100010001010101",
        "00011111100111000001",
        "01100110100001011100",
        "10110100101100110000",
        "01100101010101100010",
    ),
}


CERTIFIED_CUBIC_WITNESSES: Dict[str, Tuple[int, ...]] = {
    "GP(3,2)": (0, 4, 2, 0),
    "GP(4,2)": (0, 6, 5, 3, 0),
    "GP(5,2)": (0, 2, 8, 9, 0),
    "GP(6,2)": (0, 2, 9, 10, 5),
    "GP(7,2)": (0, 2, 4, 12, 13, 0),
    "GP(8,2)": (0, 9, 13, 4, 10, 14),
    "GP(9,2)": (0, 2, 13, 7, 5, 12, 17),
    "GP(10,2)": (0, 2, 6, 15, 14, 19, 8, 0),
    "GP(11,2)": (0, 2, 14, 5, 17, 8, 20, 10),
    "GP(12,2)": (0, 2, 15, 5, 7, 9, 22, 16, 0),
    "GP(13,2)": (0, 15, 11, 9, 7, 19, 3, 14, 18),
    "GP(14,2)": (0, 2, 17, 5, 20, 23, 12, 10, 22, 0),
    "GP(15,2)": (0, 2, 18, 5, 7, 23, 10, 12, 28, 14),
    "GP(16,2)": (0, 2, 19, 5, 22, 14, 25, 12, 10, 24, 0),
    "GP(17,2)": (0, 2, 20, 21, 6, 27, 9, 31, 13, 28, 32),
    "GP(18,2)": (0, 2, 21, 22, 6, 28, 9, 32, 15, 31, 11, 0),
    "J_3": (6, 0, 7, 9, 10),
    "J_5": (4, 1, 2, 16, 8, 11, 14, 8),
    "J_7": (2, 13, 20, 16, 15, 14, 1, 8, 3, 4),
    "G_3": (6, 5, 17, 19, 13, 9, 2, 12, 17),
}


EXACT_GP_H2_VALUES: Dict[int, int] = {
    3: 4, 4: 5, 5: 5, 6: 5, 7: 6, 8: 6, 9: 7,
    10: 8, 11: 8, 12: 9, 13: 9, 14: 10, 15: 10,
}


def build_fan_graph(n: int) -> List[List[int]]:
    """Fan graph F_n = P_n join K_1 on n + 1 vertices (0 = hub, 1..n = path)."""
    if n < 1:
        raise ValueError("n must be >= 1")
    adj: List[List[int]] = [[] for _ in range(n + 1)]
    for i in range(1, n + 1):
        adj[0].append(i)
        adj[i].append(0)
        if i > 1:
            adj[i].append(i - 1)
        if i < n:
            adj[i].append(i + 1)
    return [sorted(nbrs) for nbrs in adj]


def build_wheel_graph(n: int) -> List[List[int]]:
    """Wheel graph W_n = C_n join K_1 on n + 1 vertices (n >= 3)."""
    if n < 3:
        raise ValueError("n must be >= 3")
    adj: List[List[int]] = [[] for _ in range(n + 1)]
    for i in range(1, n + 1):
        adj[0].append(i)
        adj[i].append(0)
        nxt = 1 if i == n else i + 1
        prv = n if i == 1 else i - 1
        adj[i].extend([prv, nxt])
    return [sorted(set(nbrs)) for nbrs in adj]


def build_generalized_petersen(h: int, k: int = 2) -> List[List[int]]:
    """Generalized Petersen graph GP(h, k) on 2*h vertices."""
    if h < 3 or k < 1 or k >= h:
        raise ValueError("Invalid GP(h, k) parameters")
    edges = set()
    for i in range(h):
        for u, v in ((i, (i + 1) % h), (i, h + i), (h + i, h + ((i + k) % h))):
            if u != v:
                edges.add((min(u, v), max(u, v)))
    adj: List[List[int]] = [[] for _ in range(2 * h)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return [sorted(nbrs) for nbrs in adj]


def build_flower_snark(m: int) -> List[List[int]]:
    """Isaacs Flower snark J_m (odd m >= 3) on 4*m vertices."""
    if m < 3 or m % 2 == 0:
        raise ValueError("Flower snark requires odd m >= 3")
    edges = set()
    for i in range(m):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        for u, v in ((a, b), (a, c), (a, d)):
            edges.add((min(u, v), max(u, v)))
        ni = (i + 1) % m
        nb, nc, nd = 4 * ni + 1, 4 * ni + 2, 4 * ni + 3
        edges.add((min(b, nb), max(b, nb)))
        if i < m - 1:
            edges.add((min(c, nc), max(c, nc)))
            edges.add((min(d, nd), max(d, nd)))
        else:
            edges.add((min(c, nd), max(c, nd)))
            edges.add((min(d, nc), max(d, nc)))
    adj: List[List[int]] = [[] for _ in range(4 * m)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return [sorted(nbrs) for nbrs in adj]


def build_goldberg_snark_g3() -> List[List[int]]:
    """Loupekine-Goldberg snark G_3 on 24 vertices."""
    adj_table = [
        [1, 3, 12], [0, 2, 5], [1, 4, 15], [0, 4, 6],
        [2, 3, 16], [1, 7, 14], [3, 7, 21], [5, 6, 18],
        [9, 11, 20], [8, 10, 13], [9, 12, 23], [8, 12, 14],
        [0, 10, 11], [9, 15, 22], [5, 11, 15], [2, 13, 14],
        [4, 17, 19], [16, 18, 21], [7, 17, 20], [16, 20, 22],
        [8, 18, 19], [6, 17, 23], [13, 19, 23], [10, 21, 22],
    ]
    return [sorted(nbrs) for nbrs in adj_table]


def fan_closed_form_b2(n: int) -> int:
    """Exact closed form for b_2(F_n), n >= 1."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if n == 1:
        return 2
    if n <= 4:
        return 3
    return math.isqrt(n + 5) + 1


def construct_fan_optimal_witness(n: int) -> List[int]:
    """Constructive optimal STRICT-UNBURNED 2-burning sequence for F_n."""
    target_t = fan_closed_form_b2(n)
    if n == 1:
        return [0, 1]
    if n == 2:
        return [0, 1, 2]
    if n == 3:
        return [0, 1, 3]
    if n == 4:
        return [0, 2, 4]
    adj = build_fan_graph(n)
    if n <= (target_t - 1) ** 2:
        radii = [target_t - 1 - j for j in range(1, target_t)]
        seq = [0]
        burned = [False] * (n + 1)
        burned[0] = True
        cursor = 1
        for r in radii:
            nxt_burned = burned[:]
            for u in range(n + 1):
                if not burned[u] and sum(1 for w in adj[u] if burned[w]) >= 2:
                    nxt_burned[u] = True
            while cursor <= n and burned[cursor]:
                cursor += 1
            if cursor <= n:
                c = min(n, cursor + r)
                while c > 1 and burned[c]:
                    c -= 1
                if burned[c]:
                    c = next(cand for cand in range(1, n + 1) if not burned[cand])
            else:
                c = next(cand for cand in range(n + 1) if not burned[cand])
            seq.append(c)
            nxt_burned[c] = True
            burned = nxt_burned
            cursor = max(cursor, c + r + 1)
        return seq

    radii = [target_t - 3, target_t - 3, target_t - 3] + [
        target_t - j for j in range(4, target_t + 1)
    ]
    seq = []
    burned = [False] * (n + 1)
    cursor = 1
    for r in radii:
        nxt_burned = burned[:]
        for u in range(n + 1):
            if not burned[u] and sum(1 for w in adj[u] if burned[w]) >= 2:
                nxt_burned[u] = True
        c = min(n, cursor + r)
        while c > 1 and burned[c]:
            c -= 1
        if burned[c]:
            c = next(cand for cand in range(n + 1) if not burned[cand])
        seq.append(c)
        nxt_burned[c] = True
        burned = nxt_burned
        cursor = c + r + 1
    return seq


def simulate_2burn(
    adj: Sequence[Sequence[int]],
    sources: Sequence[int],
    strict_unburned_activators: bool = False,
) -> Tuple[bool, List[int]]:
    """Simulates round-by-round 2-burning in strict-unburned or monotone mode."""
    v_count = len(adj)
    burned = [False] * v_count
    counts: List[int] = []
    for s in sources:
        if s < 0 or s >= v_count:
            return (False, counts)
        if strict_unburned_activators and burned[s]:
            return (False, counts)
        next_burned = burned[:]
        next_burned[s] = True
        for u in range(v_count):
            if not burned[u]:
                bn = 0
                for w in adj[u]:
                    if burned[w]:
                        bn += 1
                        if bn >= 2:
                            next_burned[u] = True
                            break
        burned = next_burned
        counts.append(sum(1 for b in burned if b))
    return (all(burned), counts)


def convert_monotone_to_strict_schedule(
    adj: Sequence[Sequence[int]],
    sources: Sequence[int],
) -> Optional[List[int]]:
    """Constructive Theorem A5 reducer: transforms any optimal monotone T-round
    2-burning schedule into a strict-unburned Vieira schedule."""
    v_count = len(adj)
    burned = [False] * v_count
    strict_seq: List[int] = []
    for s in sources:
        if all(burned):
            return None
        chosen = s
        if burned[chosen]:
            chosen = next(u for u in range(v_count) if not burned[u])
        strict_seq.append(chosen)
        next_burned = burned[:]
        next_burned[chosen] = True
        for u in range(v_count):
            if not burned[u] and sum(1 for w in adj[u] if burned[w]) >= 2:
                next_burned[u] = True
        burned = next_burned
    if not all(burned):
        return None
    return strict_seq


def boundary_potential_phi(adj: Sequence[Sequence[int]], mask: int) -> int:
    """Computes Phi(S) = |S| + |E(S, V minus S)| for bitmask S."""
    size_s = mask.bit_count()
    cut_edges = 0
    for u in range(len(adj)):
        if (mask >> u) & 1:
            for w in adj[u]:
                if not ((mask >> w) & 1):
                    cut_edges += 1
    return size_s + cut_edges


def subcubic_potential_lower_bound(num_vertices: int) -> int:
    """Universal subcubic (Delta <= 3, delta >= 1, |V| >= 2) lower bound ceil(|V|/4) + 1."""
    if num_vertices < 2:
        raise ValueError("Requires |V| >= 2")
    return (num_vertices + 3) // 4 + 1


def solve_b2_01_ilp_feasibility(
    adj: Sequence[Sequence[int]],
    rounds: int,
    strict_vieira_mode: bool,
) -> Optional[List[int]]:
    """Independent Engine 1: Explicit 0-1 ILP linear-inequality solver over binary
    (x_{v,t}, s_{v,t}) comparing Vieira strict-unburned vs JMT monotone formulations."""
    n = len(adj)
    degs = [len(nbrs) for nbrs in adj]
    x_prev = [0] * n
    memo_dead: set[Tuple[Tuple[int, ...], int]] = set()

    def backtrack(t: int, x_tm1: List[int], chosen_seq: List[int]) -> Optional[List[int]]:
        if t > rounds:
            return chosen_seq if all(val == 1 for val in x_tm1) else None
        key = (tuple(x_tm1), t)
        if key in memo_dead:
            return None

        if strict_vieira_mode:
            s_choices: List[Optional[int]] = [v for v in range(n) if x_tm1[v] == 0]
        else:
            s_choices = [v for v in range(n) if x_tm1[v] == 0] + [None]

        for sv in s_choices:
            x_t = [0] * n
            for v in range(n):
                s_val = 1 if sv == v else 0
                if strict_vieira_mode and not (s_val <= 1 - x_tm1[v]):
                    raise AssertionError("ILP constraint s <= 1 - x violated")
                nbr_sum = sum(x_tm1[u] for u in adj[v])
                valid_vals = []
                for cand in (0, 1):
                    if cand < x_tm1[v] or cand < s_val:
                        continue
                    if 2 * cand > 2 * x_tm1[v] + 2 * s_val + nbr_sum:
                        continue
                    if max(1, degs[v]) * cand < nbr_sum - 1:
                        continue
                    valid_vals.append(cand)
                if len(valid_vals) != 1:
                    raise AssertionError("Linear inequalities failed unique 0-1 propagation")
                x_t[v] = valid_vals[0]

            act_record = sv if sv is not None else 0
            res = backtrack(t + 1, x_t, chosen_seq + [act_record])
            if res is not None:
                return res

        memo_dead.add(key)
        return None

    return backtrack(1, x_prev, [])


def solve_b2_exact_bitmask(
    adj: Sequence[Sequence[int]],
    max_rounds: Optional[int] = None,
    root_orbits: Optional[Sequence[int]] = None,
) -> Tuple[int, List[int]]:
    """Independent Engine 2: Bitmask DFS + subcubic boundary-potential Phi pruning."""
    n = len(adj)
    if n == 0:
        return (0, [])
    if n == 1:
        return (1, [0])
    full_mask = (1 << n) - 1
    nbr_masks = [0] * n
    max_deg = 0
    min_deg = n
    for u, nbrs in enumerate(adj):
        m = 0
        for w in nbrs:
            m |= 1 << w
        nbr_masks[u] = m
        if len(nbrs) > max_deg:
            max_deg = len(nbrs)
        if len(nbrs) < min_deg:
            min_deg = len(nbrs)
    is_subcubic = max_deg <= 3 and min_deg >= 1

    def contagion_step(mask: int) -> int:
        nxt = mask
        rem = full_mask ^ mask
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            common = mask & nbr_masks[u]
            if common & (common - 1):
                nxt |= lsb
        return nxt

    def compute_phi(mask: int) -> int:
        s_cnt = mask.bit_count()
        cut = 0
        unb = full_mask ^ mask
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            cut += (nbr_masks[u] & unb).bit_count()
        return s_cnt + cut

    start_t = subcubic_potential_lower_bound(n) if is_subcubic else 1
    limit_t = max_rounds if max_rounds is not None else n

    for target_t in range(start_t, limit_t + 1):
        dead: set[Tuple[int, int]] = set()

        def dfs(mask: int, rem_rounds: int, path: List[int]) -> Optional[List[int]]:
            if mask == full_mask:
                return path + [0] * rem_rounds
            if rem_rounds == 0:
                return None
            if is_subcubic:
                phi = compute_phi(mask)
                if phi + 4 * (rem_rounds - 1) < n:
                    return None
            state = (mask, rem_rounds)
            if state in dead:
                return None

            spread = contagion_step(mask)
            if rem_rounds == 1:
                missing = full_mask ^ spread
                if missing == 0:
                    return path + [0]
                if (missing & (missing - 1)) == 0:
                    return path + [missing.bit_length() - 1]
                dead.add(state)
                return None

            if mask == 0 and root_orbits is not None:
                cand_vertices = list(root_orbits)
            else:
                unb_after = full_mask ^ spread
                cands = full_mask ^ mask
                scored: List[Tuple[int, int]] = []
                tmp = cands
                while tmp:
                    lsb = tmp & -tmp
                    u = lsb.bit_length() - 1
                    tmp ^= lsb
                    gain = (nbr_masks[u] & unb_after).bit_count()
                    scored.append((-gain, u))
                scored.sort()
                cand_vertices = [u for _, u in scored]

            for u in cand_vertices:
                res = dfs(spread | (1 << u), rem_rounds - 1, path + [u])
                if res is not None:
                    return res
            dead.add(state)
            return None

        ans = dfs(0, target_t, [])
        if ans is not None:
            return (target_t, ans)
    raise RuntimeError("No burning sequence found within max_rounds")


def analyze_zarankiewicz_matrix(rows: Sequence[str]) -> Dict[str, object]:
    """Computes dimensions, weight, K_{3,3} count, (K_{3,2}, K_{2,3}, C_4) invariants,
    and sorted row/column degree profiles of a 0/1 matrix."""
    m = len(rows)
    if m == 0:
        raise ValueError("Empty matrix")
    n = len(rows[0])
    row_masks: List[int] = []
    ones = 0
    row_degs: List[int] = []
    col_degs = [0] * n
    for r_str in rows:
        if len(r_str) != n or any(ch not in ("0", "1") for ch in r_str):
            raise ValueError("Invalid 0/1 row string")
        mask = 0
        rdeg = 0
        for j, ch in enumerate(r_str):
            if ch == "1":
                mask |= 1 << j
                rdeg += 1
                col_degs[j] += 1
        ones += rdeg
        row_degs.append(rdeg)
        row_masks.append(mask)

    c4 = 0
    k23 = 0
    for i1 in range(m):
        m1 = row_masks[i1]
        for i2 in range(i1 + 1, m):
            c = (m1 & row_masks[i2]).bit_count()
            if c >= 2:
                c4 += c * (c - 1) // 2
            if c >= 3:
                k23 += c * (c - 1) * (c - 2) // 6

    k33 = 0
    for i1 in range(m):
        m1 = row_masks[i1]
        for i2 in range(i1 + 1, m):
            m12 = m1 & row_masks[i2]
            if m12.bit_count() < 3:
                continue
            for i3 in range(i2 + 1, m):
                c = (m12 & row_masks[i3]).bit_count()
                if c >= 3:
                    k33 += c * (c - 1) * (c - 2) // 6

    col_masks = [0] * n
    for i, r_str in enumerate(rows):
        for j, ch in enumerate(r_str):
            if ch == "1":
                col_masks[j] |= 1 << i
    k32 = 0
    for j1 in range(n):
        cm1 = col_masks[j1]
        for j2 in range(j1 + 1, n):
            c = (cm1 & col_masks[j2]).bit_count()
            if c >= 3:
                k32 += c * (c - 1) * (c - 2) // 6

    return {
        "shape": (m, n),
        "ones": ones,
        "k33": k33,
        "k32": k32,
        "k23": k23,
        "c4": c4,
        "row_degrees_sorted": tuple(sorted(row_degs)),
        "col_degrees_sorted": tuple(sorted(col_degs)),
    }


def run_full_audit() -> Dict[str, object]:
    """Runs the complete dual-engine Vieira (2026) + Zarankiewicz audit and returns JSON summary."""
    ilp_equiv_checked = 0
    for n in range(1, 10):
        g = build_fan_graph(n)
        b_exact, mono_seq = solve_b2_exact_bitmask(g)
        if b_exact != fan_closed_form_b2(n):
            raise AssertionError(f"Fan closed-form mismatch at n={n}")
        if b_exact >= 2:
            if solve_b2_01_ilp_feasibility(g, b_exact - 1, strict_vieira_mode=True) is not None:
                raise AssertionError(f"Strict ILP falsely feasible at n={n}")
            if solve_b2_01_ilp_feasibility(g, b_exact - 1, strict_vieira_mode=False) is not None:
                raise AssertionError(f"Monotone ILP falsely feasible at n={n}")
        strict_sol = solve_b2_01_ilp_feasibility(g, b_exact, strict_vieira_mode=True)
        mono_sol = solve_b2_01_ilp_feasibility(g, b_exact, strict_vieira_mode=False)
        if strict_sol is None or mono_sol is None:
            raise AssertionError(f"ILP feasibility mismatch at optimal T={b_exact} for F_{n}")
        converted = convert_monotone_to_strict_schedule(g, mono_seq)
        if converted is None or not simulate_2burn(g, converted, strict_unburned_activators=True)[0]:
            raise AssertionError(f"Monotone->strict reducer failed at F_{n}")
        ilp_equiv_checked += 1

    # Also check Wheel graphs W_5..W_8 against Jacobs-Messinger-Trenk Theorem 3.3: ceil(sqrt(n+6))
    for n in range(5, 9):
        gw = build_wheel_graph(n)
        bw, _ = solve_b2_exact_bitmask(gw)
        expected_w = math.isqrt(n + 5) + 1
        if bw != expected_w:
            raise AssertionError(f"Wheel W_{n} mismatch: {bw} vs {expected_w}")
        ilp_equiv_checked += 1

    # Exact Fan sequence b_2(F_n) for n = 1..15 via bitmask solver (with path/hub symmetry root)
    fan_exact_1_15: List[int] = []
    for n in range(1, 16):
        g = build_fan_graph(n)
        # Symmetry: path reflection fixes 0 and reflects i <-> n+1-i
        roots = [0] + list(range(1, (n // 2) + 2))
        b_val, _ = solve_b2_exact_bitmask(g, root_orbits=roots)
        if b_val != fan_closed_form_b2(n):
            raise AssertionError(f"Fan exact mismatch at n={n}: {b_val}")
        fan_exact_1_15.append(b_val)

    fan_terms_1_31: List[int] = []
    for n in range(1, 32):
        g = build_fan_graph(n)
        w = construct_fan_optimal_witness(n)
        ok_strict, _ = simulate_2burn(g, w, strict_unburned_activators=True)
        if not ok_strict or len(w) != fan_closed_form_b2(n):
            raise AssertionError(f"Constructive strict Fan witness failed at n={n}: {w}")
        fan_terms_1_31.append(len(w))

    # Verify all 20 certified cubic witnesses + exact optimality on GP(3..9, 2) and J_3
    cubic_verified: Dict[str, int] = {}
    for h in range(3, 19):
        key = f"GP({h},2)"
        g = build_generalized_petersen(h, 2)
        w = CERTIFIED_CUBIC_WITNESSES[key]
        ok, _ = simulate_2burn(g, w, strict_unburned_activators=False)
        if not ok:
            raise AssertionError(f"Witness failed on {key}")
        # Also verify convertible to strict-unburned Vieira witness!
        w_strict = convert_monotone_to_strict_schedule(g, w)
        if w_strict is None or not simulate_2burn(g, w_strict, strict_unburned_activators=True)[0]:
            raise AssertionError(f"Strict conversion failed on {key}")
        cubic_verified[key] = len(w)
        if h <= 9:
            # Dihedral symmetry of GP(h, 2): every vertex is in orbit of 0 (outer) or h (inner)
            b_opt, _ = solve_b2_exact_bitmask(g, max_rounds=len(w), root_orbits=(0, h))
            if b_opt != EXACT_GP_H2_VALUES[h]:
                raise AssertionError(f"Exact GP({h},2) mismatch: {b_opt}")

    for m_snark, expected_len in ((3, 5), (5, 8), (7, 10)):
        key = f"J_{m_snark}"
        g = build_flower_snark(m_snark)
        w = CERTIFIED_CUBIC_WITNESSES[key]
        if len(w) != expected_len or not simulate_2burn(g, w)[0]:
            raise AssertionError(f"Witness failed on {key}")
        w_strict = convert_monotone_to_strict_schedule(g, w)
        if w_strict is None or not simulate_2burn(g, w_strict, strict_unburned_activators=True)[0]:
            raise AssertionError(f"Strict conversion failed on {key}")
        cubic_verified[key] = len(w)
    # J_3 orbits under rotational symmetry of 3 blocks: (0, 1, 2, 3)
    if solve_b2_exact_bitmask(build_flower_snark(3), root_orbits=(0, 1, 2, 3))[0] != 5:
        raise AssertionError("Exact J_3 != 5")

    g3 = build_goldberg_snark_g3()
    w_g3 = CERTIFIED_CUBIC_WITNESSES["G_3"]
    if len(w_g3) != 9 or not simulate_2burn(g3, w_g3)[0]:
        raise AssertionError("Witness failed on Goldberg G_3")
    w_g3_strict = convert_monotone_to_strict_schedule(g3, w_g3)
    if w_g3_strict is None or not simulate_2burn(g3, w_g3_strict, strict_unburned_activators=True)[0]:
        raise AssertionError("Strict conversion failed on Goldberg G_3")
    cubic_verified["G_3"] = len(w_g3)

    # Exhaustive 1023-state Phi monotonicity verification on GP(5,2)
    gp5 = build_generalized_petersen(5, 2)
    phi_monotone_states = 0
    for mask in range(1, 1 << 10):
        phi_before = boundary_potential_phi(gp5, mask)
        cont_mask = mask
        for u in range(10):
            if not ((mask >> u) & 1):
                if sum(1 for v in gp5[u] if (mask >> v) & 1) >= 2:
                    cont_mask |= 1 << u
        phi_after_cont = boundary_potential_phi(gp5, cont_mask)
        if phi_after_cont > phi_before:
            raise AssertionError("Subcubic contagion increased Phi on GP(5,2)")
        phi_monotone_states += 1

    # Zarankiewicz 5-matrix audit
    zar_report: Dict[str, Dict[str, object]] = {}
    for name, rows in ZARANKIEWICZ_MATRICES.items():
        info = analyze_zarankiewicz_matrix(rows)
        if info["k33"] != 0:
            raise AssertionError(f"Matrix {name} is NOT K_3,3-free!")
        zar_report[name] = info

    c4_16x19 = {
        zar_report["AMARO_16X19"]["c4"],
        zar_report["FEDORENKO_16X19"]["c4"],
        zar_report["ALPLAB_16X19"]["c4"],
    }
    if c4_16x19 != {672, 678, 679}:
        raise AssertionError(f"Unexpected 16x19 C4 invariants: {c4_16x19}")

    c4_14x20 = {
        zar_report["AMARO_14X20"]["c4"],
        zar_report["FEDORENKO_14X20"]["c4"],
    }
    if c4_14x20 != {578, 583}:
        raise AssertionError(f"Unexpected 14x20 C4 invariants: {c4_14x20}")

    return {
        "ilp_equivalence_graphs_verified": ilp_equiv_checked,
        "fan_exact_n1_15": fan_exact_1_15,
        "fan_oeis_candidate_n1_31": ",".join(str(x) for x in fan_terms_1_31),
        "gp5_exhaustive_phi_states_verified": phi_monotone_states,
        "cubic_witness_upper_bounds": cubic_verified,
        "zarankiewicz_invariants": {
            k: {
                "shape": list(v["shape"]),
                "ones": v["ones"],
                "k33": v["k33"],
                "k32": v["k32"],
                "k23": v["k23"],
                "c4": v["c4"],
            }
            for k, v in zar_report.items()
        },
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    _ = argv
    summary = run_full_audit()
    sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
