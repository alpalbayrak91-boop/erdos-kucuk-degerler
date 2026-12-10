"""Clean-room verifier for b_2(O_4) = b_2(KG(9, 4)) bounds (10 <= b_2(O_4) <= 13)
and the two-step pointwise charging lower bound on C_{2m}(1, m-1) ~= C_m[bar(K_2)].

Package: GOREV-B2-TWIN-LEAN-O4-20261210
"""

from __future__ import annotations

from collections import deque
from itertools import combinations, product
import json
from typing import Dict, List, Sequence, Set, Tuple

# Verified 13-round burning witnesses on O_4 = KG(9, 4) (lexicographic 4-subset indexing 0..125)
O4_WITNESS_A: List[int] = [0, 1, 4, 53, 88, 108, 76, 92, 35, 116, 60, 68, 43]
O4_WITNESS_B: List[int] = [0, 1, 2, 110, 12, 30, 90, 39, 13, 101, 79, 29, 0]

# Exact S_9-canonical orbit census from tools/o4_exact_s9_orbits_20261210.cpp
O4_EXACT_ORBIT_SUMMARY: Dict[str, object] = {
    "graph": "O_4 = KG(9, 4)",
    "n": 126,
    "degree": 5,
    "girth": 6,
    "diameter": 4,
    "orbits_by_round": {
        "1": {"orbits": 1, "max_burned": 1, "max_closure": 1},
        "2": {"orbits": 4, "max_burned": 2, "max_closure": 3},
        "3": {"orbits": 27, "max_burned": 4, "max_closure": 6},
        "4": {"orbits": 282, "max_burned": 7, "max_closure": 10},
        "5": {"orbits": 4393, "max_burned": 11, "max_closure": 15},
    },
    "round6_exhaustive_pairs": 520127,
    "exact_max_B6": 16,
    "exact_max_closure_B6": 21,
    "exact_max_B7": 22,
    "exact_max_spont2_B6": 21,
    "rigorous_B8_upper": 28,
    "rigorous_B9_upper": 99,
    "proved_lower_bound": 10,
    "proved_upper_bound": 13,
}


def build_o4() -> Tuple[List[Tuple[int, int, int, int]], List[List[int]]]:
    """Construct O_4 = KG(9, 4) with lexicographic 4-subset vertex indexing."""
    verts = list(combinations(range(9), 4))
    n = len(verts)
    masks = [sum(1 << x for x in v) for v in verts]
    adj: List[List[int]] = [[] for _ in range(n)]
    for i in range(n):
        mi = masks[i]
        for j in range(i + 1, n):
            if (mi & masks[j]) == 0:
                adj[i].append(j)
                adj[j].append(i)
    return verts, adj


def graph_invariants(adj: Sequence[Sequence[int]]) -> Dict[str, int]:
    """Compute n, edge count, min/max degree, diameter, and girth."""
    n = len(adj)
    degs = [len(nbrs) for nbrs in adj]
    edges = sum(degs) // 2
    diameter = 0
    girth = n + 1
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] > diameter:
                diameter = dist[u]
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < girth:
                        girth = cyc
    return {
        "n": n,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "diameter": diameter,
        "girth": girth,
    }


def spont_step(adj: Sequence[Sequence[int]], burned: Set[int]) -> Set[int]:
    """One spontaneous 2-neighbor bootstrap step."""
    nxt = set(burned)
    for v in range(len(adj)):
        if v not in burned:
            cnt = sum(1 for u in adj[v] if u in burned)
            if cnt >= 2:
                nxt.add(v)
    return nxt


def simulate_b2(adj: Sequence[Sequence[int]], seeds: Sequence[int]) -> List[int]:
    """Run T-round 2-neighbor burning; returns |B_t| for t = 1..len(seeds)."""
    burned: Set[int] = set()
    sizes: List[int] = []
    for s in seeds:
        burned = spont_step(adj, burned)
        burned.add(s)
        sizes.append(len(burned))
    return sizes


def verify_o4_lower_bound_arithmetic(
    n: int = 126,
    deg: int = 5,
    max_spont2_b6: int = 21,
) -> Dict[str, int | bool]:
    """Verify the rigorous perturbation + double-counting chain for b_2(O_4) >= 10."""
    b8_upper = max_spont2_b6 + (1 + deg) + 1
    spont_gain_upper = (deg * b8_upper) // 2
    b9_upper = b8_upper + spont_gain_upper + 1
    return {
        "b8_upper": b8_upper,
        "spont_gain_upper": spont_gain_upper,
        "b9_upper": b9_upper,
        "proves_b2_ge_10": b9_upper < n,
    }


def twin_spont(c: Tuple[int, ...]) -> Tuple[int, ...]:
    m = len(c)
    return tuple(2 if c[(i - 1) % m] + c[(i + 1) % m] >= 2 else c[i] for i in range(m))


def twin_seed(c: Tuple[int, ...], s: int) -> Tuple[int, ...]:
    lst = list(c)
    lst[s] = min(2, lst[s] + 1)
    return tuple(lst)


def twin_K(c: Tuple[int, ...]) -> int:
    m = len(c)
    e20 = sum(
        1
        for i in range(m)
        if (c[i] == 2 and c[(i + 1) % m] == 0) or (c[i] == 0 and c[(i + 1) % m] == 2)
    )
    u = sum(1 for x in c if x == 1)
    return e20 + u


def verify_twin_two_step_inequality(m_values: Sequence[int] = (3, 4, 5)) -> Dict[int, int]:
    """Exhaustively check W(spont(seed(spont(c), s))) <= W(c) + 4*K(c) + 1 on C_m[bar(K_2)]."""
    checked: Dict[int, int] = {}
    for m in m_values:
        count = 0
        for c in product((0, 1, 2), repeat=m):
            c1 = twin_spont(c)
            wc = sum(c)
            kc = twin_K(c)
            for s in range(m):
                c3 = twin_spont(twin_seed(c1, s))
                assert sum(c3) <= wc + 4 * kc + 1, (m, c, s, sum(c3), wc, kc)
                count += 1
        checked[m] = count
    return checked


def construct_twin_optimal_schedule(T: int) -> Tuple[int, List[int]]:
    """Construct the exact optimal twin-quotient schedule achieving m = T*(T-1)/2 in T rounds."""
    m = T * (T - 1) // 2
    r = T // 2
    seeds: List[int] = []
    pos = 0
    for k in range(r):
        rad = T - 2 * k - 2
        center = (pos + rad) % m
        seeds.append(center)
        seeds.append(center)
        pos += 2 * rad + 1
    if T % 2 == 1:
        seeds.append(0)
    return m, seeds


def verify_twin_tightness(T_values: Sequence[int] = range(3, 11)) -> Dict[int, bool]:
    """Verify m = T*(T-1)/2 is achieved for every T in T_values."""
    out: Dict[int, bool] = {}
    for T in T_values:
        m, seeds = construct_twin_optimal_schedule(T)
        c = (0,) * m
        for s in seeds:
            c = twin_seed(twin_spont(c), s)
        out[T] = all(x == 2 for x in c)
    return out


def main() -> None:
    _, adj = build_o4()
    inv = graph_invariants(adj)
    sizes_a = simulate_b2(adj, O4_WITNESS_A)
    sizes_b = simulate_b2(adj, O4_WITNESS_B)
    lb = verify_o4_lower_bound_arithmetic()
    twin_checked = verify_twin_two_step_inequality((3, 4, 5))
    twin_tight = verify_twin_tightness(range(3, 11))
    report = {
        "o4_invariants": inv,
        "o4_witness_a_sizes": sizes_a,
        "o4_witness_b_sizes": sizes_b,
        "o4_lower_bound_certificate": lb,
        "twin_two_step_checked_states": twin_checked,
        "twin_tightness_T3_to_T10": twin_tight,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
