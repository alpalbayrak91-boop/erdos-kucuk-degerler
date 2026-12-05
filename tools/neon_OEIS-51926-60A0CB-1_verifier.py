#!/usr/bin/env python3
"""Independent Neon Blind Referee Verifier for OEIS-51926-60A0CB-1.

Sequence: Terminal walk sequence s_m^{(7)} of the 14-regular circulant corridor
C_n^7 strip transfer operator (offset 1).
Account: veira8897 (COI=0; producer code never read or copied).

Dual-engine independent verification:
  - Engine A: Exact sparse strip transfer operator constructed from first principles
    on the k=7 active boundary window (1 free walk head, 0..3 disjoint arches,
    remaining vertices empty or degree-2 closed).
  - Engine B: Direct graph backtracking (DFS) counting valid simple corridor walks
    on vertices {0..k+m-2} starting at vertex k-1 with edges satisfying
    1 <= |u-v| <= k, max(u,v) >= k, and final endpoint in {m-1..k+m-2}, for m=1..5.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from itertools import combinations
from typing import Dict, List, Tuple

CLAIMED_TERMS: List[int] = [
    1,
    7,
    63,
    551,
    3953,
    22439,
    106111,
    559801,
    2665447,
    13123952,
    66801633,
    349683165,
    1866881973,
    10064300929,
    54217668848,
    288963919738,
]


def _perfect_matchings(vertices: List[int]):
    if not vertices:
        yield ()
        return
    first = vertices[0]
    tail = vertices[1:]
    for idx, partner in enumerate(tail):
        remaining = tail[:idx] + tail[idx + 1 :]
        for sub in _perfect_matchings(remaining):
            yield ((first, partner),) + sub


def engine_a_strip_transfer(k: int = 7, num_terms: int = 20) -> Dict[str, object]:
    """Build the exact strip transfer operator from first principles and compute s_m^{(k)}."""
    states: List[Tuple[int, Tuple[Tuple[int, int], ...], int]] = []
    for head in range(k):
        others = [v for v in range(k) if v != head]
        for arch_count in range((k - 1) // 2 + 1):
            for chosen in combinations(others, 2 * arch_count):
                chosen_set = set(chosen)
                rem = [v for v in others if v not in chosen_set]
                for matching in _perfect_matchings(list(chosen)):
                    canonical_arches = tuple(sorted(matching))
                    for bits in range(1 << len(rem)):
                        closed_mask = 0
                        for bit_pos, v in enumerate(rem):
                            if (bits >> bit_pos) & 1:
                                closed_mask |= 1 << v
                        states.append((head, canonical_arches, closed_mask))

    index_of = {st: idx for idx, st in enumerate(states)}
    n_states = len(states)
    adj: List[List[int]] = [[] for _ in range(n_states)]
    n_transitions = 0

    for sid, (head, arches, closed_mask) in enumerate(states):
        role: List[object] = ["E"] * k
        role[head] = "H"
        for u, v in arches:
            role[u] = ("A", v)
            role[v] = ("A", u)
        for v in range(k):
            if (closed_mask >> v) & 1:
                role[v] = "C"

        open_vertices = [v for v in range(k) if role[v] != "C"]

        # Degree 0 at new vertex k
        if role[0] in ("E", "C"):
            nxt = (
                head - 1,
                tuple(sorted((a - 1, b - 1) for a, b in arches)),
                closed_mask >> 1,
            )
            adj[sid].append(index_of[nxt])
            n_transitions += 1

        # Degree 1 at new vertex k (connect k to one vertex u in 0..k-1)
        for u in open_vertices:
            if u != 0 and role[0] not in ("E", "C"):
                continue
            if u == 0 and role[0] == "E":
                continue

            new_closed = closed_mask
            new_head = head
            new_arches = list(arches)
            ru = role[u]
            if ru == "E":
                new_arches.append((u, k))
            elif ru == "H":
                new_head = k
                new_closed |= 1 << u
            else:
                partner = ru[1]
                edge = (u, partner) if u < partner else (partner, u)
                new_arches.remove(edge)
                new_arches.append((partner, k))
                new_closed |= 1 << u

            nxt = (
                new_head - 1,
                tuple(sorted((a - 1, b - 1) for a, b in new_arches)),
                new_closed >> 1,
            )
            adj[sid].append(index_of[nxt])
            n_transitions += 1

        # Degree 2 at new vertex k (connect k to u < v in 0..k-1)
        for i in range(len(open_vertices)):
            u = open_vertices[i]
            ru = role[u]
            for j in range(i + 1, len(open_vertices)):
                v = open_vertices[j]
                rv = role[v]
                if 0 not in (u, v) and role[0] not in ("E", "C"):
                    continue
                if u == 0 and ru == "E":
                    continue
                if isinstance(ru, tuple) and ru[1] == v:
                    # Would form a closed cycle
                    continue

                new_closed = closed_mask | (1 << k)
                new_head = head
                new_arches = list(arches)

                if isinstance(ru, tuple):
                    p = ru[1]
                    new_arches.remove((u, p) if u < p else (p, u))
                    new_closed |= 1 << u
                elif ru == "H":
                    new_closed |= 1 << u

                if isinstance(rv, tuple):
                    p = rv[1]
                    new_arches.remove((v, p) if v < p else (p, v))
                    new_closed |= 1 << v
                elif rv == "H":
                    new_closed |= 1 << v

                end_u = u if ru == "E" else ("H" if ru == "H" else ru[1])
                end_v = v if rv == "E" else ("H" if rv == "H" else rv[1])

                if end_u == "H":
                    new_head = end_v
                elif end_v == "H":
                    new_head = end_u
                else:
                    a, b = (end_u, end_v) if end_u < end_v else (end_v, end_u)
                    new_arches.append((a, b))

                nxt = (
                    new_head - 1,
                    tuple(sorted((a - 1, b - 1) for a, b in new_arches)),
                    new_closed >> 1,
                )
                adj[sid].append(index_of[nxt])
                n_transitions += 1

    terminal_mask = [len(st[1]) == 0 for st in states]
    three_arch_count = sum(1 for st in states if len(st[1]) == 3)
    init_id = index_of[(k - 1, (), 0)]

    vec = [0] * n_states
    vec[init_id] = 1
    terms: List[int] = []
    for _ in range(num_terms):
        terms.append(sum(val for val, is_t in zip(vec, terminal_mask) if is_t))
        nxt_vec = [0] * n_states
        for sid, val in enumerate(vec):
            if val:
                for dst in adj[sid]:
                    nxt_vec[dst] += val
        vec = nxt_vec

    return {
        "k": k,
        "n_states": n_states,
        "n_transitions": n_transitions,
        "n_terminal": sum(terminal_mask),
        "n_three_arch": three_arch_count,
        "terms": terms,
    }


def engine_b_direct_dfs(k: int, m: int) -> int:
    """Directly count simple corridor walks on {0..k+m-2} without transfer matrices."""
    max_v = k + m - 2
    min_head = m - 1
    total = 0

    def dfs(u: int, visited: int) -> None:
        nonlocal total
        if u >= min_head:
            total += 1
        lo = 0 if u - k < 0 else u - k
        hi = max_v if u + k > max_v else u + k
        for v in range(lo, hi + 1):
            if v == u or ((visited >> v) & 1):
                continue
            if u < k and v < k:
                continue
            dfs(v, visited | (1 << v))

    dfs(k - 1, 1 << (k - 1))
    return total


def main() -> None:
    res_a = engine_a_strip_transfer(k=7, num_terms=20)
    terms_20: List[int] = res_a["terms"]  # type: ignore[assignment]
    terms_16 = terms_20[:16]

    assert res_a["n_states"] == 3493, f"Expected 3493 states, got {res_a['n_states']}"
    assert res_a["n_transitions"] == 30709, f"Expected 30709 transitions, got {res_a['n_transitions']}"
    assert res_a["n_terminal"] == 448, f"Expected 448 terminal states, got {res_a['n_terminal']}"
    assert res_a["n_three_arch"] == 105, f"Expected 105 three-arch states, got {res_a['n_three_arch']}"
    assert terms_16 == CLAIMED_TERMS, f"Mismatch: {terms_16} != {CLAIMED_TERMS}"

    dfs_terms = [engine_b_direct_dfs(7, m) for m in range(1, 6)]
    assert dfs_terms == terms_16[:5], f"Engine B mismatch: {dfs_terms} != {terms_16[:5]}"

    src_bytes = pathlib.Path(__file__).read_bytes()
    kod_sha256 = hashlib.sha256(src_bytes).hexdigest()
    terms_json = json.dumps(terms_16, separators=(",", ":"))
    terms_sha256 = hashlib.sha256(terms_json.encode("utf-8")).hexdigest()

    output = {
        "aday_id": "OEIS-51926-60A0CB-1",
        "offset": 1,
        "engine_a_stats": {
            "D_strip_7": res_a["n_states"],
            "E_sparse_7": res_a["n_transitions"],
            "terminal_states": res_a["n_terminal"],
            "three_arch_states": res_a["n_three_arch"],
        },
        "engine_b_dfs_m1_to_5": dfs_terms,
        "verified_terms_16": terms_16,
        "extra_terms_17_to_20": terms_20[16:],
        "ratio_s20_over_s19": terms_20[19] / terms_20[18],
        "exact_match_16_of_16": True,
        "kod_sha256": kod_sha256,
        "dogrulanan_terimler_sha256": terms_sha256,
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
