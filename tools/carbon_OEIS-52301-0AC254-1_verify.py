#!/usr/bin/env python3
"""Independent Carbon blind-referee verifier for OEIS-52301-0AC254-1 (S_STRIP_7).

Account: veira8897 (COI=0; producer account is alchengtang7@gmail.com; producer code NOT read).
Candidate: 14-regular C_n^7 strip transfer operator terminal path counts S_STRIP_7 (offset=1).
Claimed terms: [1, 7, 63, 551, 3953, 22439, 106111, 559801, 2665447, 13123952].

Two completely independent engines:
  - Engine A: Exact sparse transfer operator T_7 on all D_strip(7) = 3493 active frontier
    states (E_sparse(7) = 30709 transitions, 448 arch-free terminal states, 105 three-arch
    states), iterating from initial state ('0','0','0','0','0','0','F').
  - Engine B: Direct brute-force DFS enumeration of simple (self-avoiding) paths in the
    explicit graph G_m (V = {1..m+7}, E = {{u,v}: 1 <= v-u <= 7, max(u,v) >= 8}) starting
    at vertex 7 and ending in {m+1, ..., m+7}, verified for m = 0..5 (n = 1..6).
"""

from __future__ import annotations

import hashlib
import json
from itertools import combinations
from typing import Dict, List, Tuple, Union

Token = Union[str, int]
State = Tuple[Token, ...]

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
]


def canonicalize_frontier(raw: List[Token]) -> State:
    """Relabel arch pairs by order of first appearance (1, 2, 3, ...)."""
    remap: Dict[int, int] = {}
    nxt = 1
    out: List[Token] = []
    for tok in raw:
        if isinstance(tok, int):
            if tok not in remap:
                remap[tok] = nxt
                nxt += 1
            out.append(remap[tok])
        else:
            out.append(tok)
    return tuple(out)


def generate_strip_states(width: int) -> List[State]:
    """Generate all D_strip(width) = width * A005425(width - 1) frontier states."""
    found: List[State] = []

    def backtrack(
        pos: int,
        free_pos: int,
        cur: List[Token],
        open_arches: List[int],
        next_label: int,
    ) -> None:
        if pos == width:
            if not open_arches:
                found.append(canonicalize_frontier(cur))
            return
        if pos == free_pos:
            backtrack(pos + 1, free_pos, cur + ["F"], open_arches, next_label)
            return
        backtrack(pos + 1, free_pos, cur + ["0"], open_arches, next_label)
        backtrack(pos + 1, free_pos, cur + ["2"], open_arches, next_label)
        backtrack(
            pos + 1,
            free_pos,
            cur + [next_label],
            open_arches + [next_label],
            next_label + 1,
        )
        for arch_id in open_arches:
            remaining = [x for x in open_arches if x != arch_id]
            backtrack(pos + 1, free_pos, cur + [arch_id], remaining, next_label)

    for fp in range(width):
        backtrack(0, fp, [], [], 1)
    return sorted(set(found), key=str)


def build_transfer_graph(width: int) -> Tuple[List[State], Dict[State, int], List[List[int]], int]:
    """Construct exact sparse transition list for the width-r strip transfer operator."""
    states = generate_strip_states(width)
    index_of = {s: i for i, s in enumerate(states)}
    adj: List[List[int]] = [[] for _ in states]
    edge_count = 0

    for si, state in enumerate(states):
        open_positions = [j for j in range(width) if state[j] != "2"]
        candidate_subsets = (
            [()]
            + [(j,) for j in open_positions]
            + list(combinations(open_positions, 2))
        )
        for subset in candidate_subsets:
            buf: List[Token] = list(state) + ["0"]
            valid = True
            if len(subset) == 1:
                j = subset[0]
                tj = buf[j]
                if tj == "0":
                    buf[j] = 1000
                    buf[width] = 1000
                elif tj == "F":
                    buf[j] = "2"
                    buf[width] = "F"
                elif isinstance(tj, int):
                    buf[j] = "2"
                    buf[width] = tj
            elif len(subset) == 2:
                j1, j2 = subset
                t1, t2 = buf[j1], buf[j2]
                buf[width] = "2"
                if t1 == "0" and t2 == "0":
                    buf[j1] = 1000
                    buf[j2] = 1000
                elif t1 == "F" and t2 == "0":
                    buf[j1] = "2"
                    buf[j2] = "F"
                elif t1 == "0" and t2 == "F":
                    buf[j2] = "2"
                    buf[j1] = "F"
                elif isinstance(t1, int) and t2 == "0":
                    buf[j1] = "2"
                    buf[j2] = t1
                elif t1 == "0" and isinstance(t2, int):
                    buf[j2] = "2"
                    buf[j1] = t2
                elif t1 == "F" and isinstance(t2, int):
                    buf[j1] = "2"
                    buf[j2] = "2"
                    for k in range(width + 1):
                        if buf[k] == t2:
                            buf[k] = "F"
                            break
                elif isinstance(t1, int) and t2 == "F":
                    buf[j1] = "2"
                    buf[j2] = "2"
                    for k in range(width + 1):
                        if buf[k] == t1:
                            buf[k] = "F"
                            break
                elif isinstance(t1, int) and isinstance(t2, int):
                    if t1 == t2:
                        valid = False  # forbids closing a cycle
                    else:
                        buf[j1] = "2"
                        buf[j2] = "2"
                        for k in range(width + 1):
                            if buf[k] == t2:
                                buf[k] = t1
            if not valid:
                continue
            if buf[0] in ("0", "2"):
                nxt_state = canonicalize_frontier(buf[1:])
                if nxt_state in index_of:
                    adj[si].append(index_of[nxt_state])
                    edge_count += 1

    return states, index_of, adj, edge_count


def count_paths_engine_a(
    states: List[State],
    index_of: Dict[State, int],
    adj: List[List[int]],
    init_state: State,
    num_terms: int,
) -> List[int]:
    """Compute exact terminal path counts for n = 1..num_terms via matrix-vector iteration."""
    terminal_ids = [
        i for i, st in enumerate(states) if all(tok in ("F", "0", "2") for tok in st)
    ]
    vec = [0] * len(states)
    vec[index_of[init_state]] = 1
    out: List[int] = []
    for _ in range(num_terms):
        out.append(sum(vec[i] for i in terminal_ids))
        nxt_vec = [0] * len(states)
        for u, val in enumerate(vec):
            if val:
                for v in adj[u]:
                    nxt_vec[v] += val
        vec = nxt_vec
    return out


def count_paths_engine_b_dfs(steps_m: int, width: int = 7) -> int:
    """Engine B: Brute-force DFS of simple paths on G_m starting at vertex `width`
    and ending in {steps_m + 1, ..., steps_m + width}.
    """
    n_verts = steps_m + width
    graph: Dict[int, List[int]] = {v: [] for v in range(1, n_verts + 1)}
    for v in range(width + 1, n_verts + 1):
        for u in range(max(1, v - width), v):
            graph[u].append(v)
            graph[v].append(u)
    targets = set(range(steps_m + 1, n_verts + 1))
    seen = [False] * (n_verts + 1)
    seen[width] = True
    total = 0

    def dfs(u: int) -> None:
        nonlocal total
        if u in targets:
            total += 1
        for w in graph[u]:
            if not seen[w]:
                seen[w] = True
                dfs(w)
                seen[w] = False

    dfs(width)
    return total


def main() -> None:
    width = 7
    states, index_of, adj, edge_count = build_transfer_graph(width)
    terminal_count = sum(
        1 for st in states if all(tok in ("F", "0", "2") for tok in st)
    )
    three_arch_count = sum(
        1 for st in states if len({tok for tok in st if isinstance(tok, int)}) == 3
    )

    assert len(states) == 3493, f"Expected 3493 states, got {len(states)}"
    assert edge_count == 30709, f"Expected 30709 transitions, got {edge_count}"
    assert terminal_count == 448, f"Expected 448 terminal states, got {terminal_count}"
    assert three_arch_count == 105, f"Expected 105 3-arch states, got {three_arch_count}"

    init_open: State = ("0",) * 6 + ("F",)
    terms_20 = count_paths_engine_a(states, index_of, adj, init_open, 20)
    assert terms_20[:10] == CLAIMED_TERMS, (
        f"Mismatch with claimed terms: {terms_20[:10]} != {CLAIMED_TERMS}"
    )

    dfs_terms = [count_paths_engine_b_dfs(m, width=7) for m in range(6)]
    assert dfs_terms == terms_20[:6], (
        f"Engine B DFS mismatch: {dfs_terms} != {terms_20[:6]}"
    )

    init_blocked: State = ("2",) * 6 + ("F",)
    blocked_terms_10 = count_paths_engine_a(states, index_of, adj, init_blocked, 10)

    terms_60 = count_paths_engine_a(states, index_of, adj, init_open, 60)
    ratio_60 = terms_60[-1] / terms_60[-2]

    terms_sha256 = hashlib.sha256(
        json.dumps(CLAIMED_TERMS, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    result = {
        "aday_id": "OEIS-52301-0AC254-1",
        "width": width,
        "D_strip_7": len(states),
        "E_sparse_7": edge_count,
        "terminal_states": terminal_count,
        "three_arch_states": three_arch_count,
        "claimed_10_match": True,
        "verified_terms_10": terms_20[:10],
        "extended_terms_11_20": terms_20[10:20],
        "engine_b_dfs_1_6": dfs_terms,
        "engine_b_exact_match": True,
        "alt_blocked_init_222222F_1_10": blocked_terms_10,
        "ratio_a60_over_a59": round(ratio_60, 12),
        "verified_terms_10_sha256": terms_sha256,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
