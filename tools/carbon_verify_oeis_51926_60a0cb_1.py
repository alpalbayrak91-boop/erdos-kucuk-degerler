#!/usr/bin/env python3
"""Independent Carbon blind-referee verifier for OEIS-51926-60A0CB-1.

Computes the terminal walk sequence s_m^(7) (offset 1, m = 1..16) of the
14-regular circulant corridor C_n^7 strip transfer operator from scratch using
two independent engines:
  1. Engine A: Exact sparse strip transfer operator over the 3493 frontier states.
  2. Engine B: Direct brute-force simple-path DFS on G_{m,7} for m = 1..5.

Author: Carbon blind referee (taylanyaylan78), package OEIS-KOR-HAKEM-CARBON-51926-60A0CB.
"""

from __future__ import annotations

import hashlib
import json

CLAIMED_TERMS = [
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


def canonicalize_frontier(window: list[int]) -> tuple[int, ...]:
    """Relabel arch endpoints in order of first appearance while preserving -2, -1, 0."""
    relabel: dict[int, int] = {}
    next_arch = 1
    result: list[int] = []
    for cell in window:
        if cell <= 0:
            result.append(cell)
        else:
            if cell not in relabel:
                relabel[cell] = next_arch
                next_arch += 1
            result.append(relabel[cell])
    return tuple(result)


def enumerate_strip_states(width: int = 7) -> list[tuple[int, ...]]:
    """Generate all valid width-k frontier states with 1 active head and paired arches."""
    found: set[tuple[int, ...]] = set()

    def backtrack(
        pos: int,
        cur: list[int],
        head_placed: bool,
        open_arches: tuple[int, ...],
        next_arch: int,
    ) -> None:
        if pos == width:
            if head_placed and not open_arches:
                found.add(tuple(cur))
            return
        remaining = width - pos
        min_needed = len(open_arches) + (0 if head_placed else 1)
        if min_needed > remaining:
            return
        if min_needed <= remaining - 1:
            cur.append(-1)
            backtrack(pos + 1, cur, head_placed, open_arches, next_arch)
            cur.pop()
            cur.append(-2)
            backtrack(pos + 1, cur, head_placed, open_arches, next_arch)
            cur.pop()
        if not head_placed and len(open_arches) <= remaining - 1:
            cur.append(0)
            backtrack(pos + 1, cur, True, open_arches, next_arch)
            cur.pop()
        if min_needed + 1 <= remaining - 1:
            cur.append(next_arch)
            backtrack(pos + 1, cur, head_placed, open_arches + (next_arch,), next_arch + 1)
            cur.pop()
        for idx, arch_id in enumerate(open_arches):
            cur.append(arch_id)
            backtrack(
                pos + 1,
                cur,
                head_placed,
                open_arches[:idx] + open_arches[idx + 1 :],
                next_arch,
            )
            cur.pop()

    backtrack(0, [], False, (), 1)
    return sorted(found)


def build_transfer_graph(width: int = 7) -> tuple[list[tuple[int, ...]], list[list[int]], int]:
    """Construct the sparse directed transfer operator for corridor width k."""
    states = enumerate_strip_states(width)
    state_to_id = {st: i for i, st in enumerate(states)}
    transitions: list[list[int]] = [[] for _ in range(len(states))]
    total_edges = 0

    for sid, state in enumerate(states):
        # Degree 0 at incoming vertex (pos = width)
        if state[0] in (-1, -2):
            nxt = canonicalize_frontier(list(state[1:]) + [-1])
            transitions[sid].append(state_to_id[nxt])
            total_edges += 1

        open_slots = [u for u in range(width) if state[u] != -2]

        # Degree 1 at incoming vertex
        for u in open_slots:
            buf = list(state) + [0]
            su = buf[u]
            if su == -1:
                buf[u] = 99
                buf[width] = 99
            elif su == 0:
                buf[u] = -2
                buf[width] = 0
            else:
                buf[u] = -2
                buf[width] = su
            if buf[0] in (-1, -2):
                nxt = canonicalize_frontier(buf[1:])
                transitions[sid].append(state_to_id[nxt])
                total_edges += 1

        # Degree 2 at incoming vertex
        for i in range(len(open_slots)):
            u1 = open_slots[i]
            for j in range(i + 1, len(open_slots)):
                u2 = open_slots[j]
                s1, s2 = state[u1], state[u2]
                if s1 > 0 and s1 == s2:
                    continue  # Reject premature closed loop
                buf = list(state) + [-2]
                if s1 == -1 and s2 == -1:
                    buf[u1] = 99
                    buf[u2] = 99
                elif s1 == -1 and s2 == 0:
                    buf[u1] = 0
                    buf[u2] = -2
                elif s1 == 0 and s2 == -1:
                    buf[u2] = 0
                    buf[u1] = -2
                elif s1 == -1 and s2 > 0:
                    buf[u1] = s2
                    buf[u2] = -2
                elif s1 > 0 and s2 == -1:
                    buf[u2] = s1
                    buf[u1] = -2
                elif s1 == 0 and s2 > 0:
                    buf[u1] = -2
                    buf[u2] = -2
                    for p in range(width):
                        if buf[p] == s2:
                            buf[p] = 0
                elif s1 > 0 and s2 == 0:
                    buf[u1] = -2
                    buf[u2] = -2
                    for p in range(width):
                        if buf[p] == s1:
                            buf[p] = 0
                else:
                    buf[u1] = -2
                    buf[u2] = -2
                    for p in range(width):
                        if buf[p] == s2:
                            buf[p] = s1
                if buf[0] in (-1, -2):
                    nxt = canonicalize_frontier(buf[1:])
                    transitions[sid].append(state_to_id[nxt])
                    total_edges += 1

    return states, transitions, total_edges


def engine_a_transfer(n_terms: int = 16, width: int = 7) -> tuple[list[int], dict[str, int]]:
    states, transitions, total_edges = build_transfer_graph(width)
    state_to_id = {st: i for i, st in enumerate(states)}
    terminals = [i for i, st in enumerate(states) if max(st) == 0]
    three_arch = sum(1 for st in states if max(st) == 3)

    init_state = tuple([-1] * (width - 1) + [0])
    vec = [0] * len(states)
    vec[state_to_id[init_state]] = 1

    seq: list[int] = []
    for _ in range(n_terms):
        seq.append(sum(vec[t] for t in terminals))
        nxt_vec = [0] * len(states)
        for u, val in enumerate(vec):
            if val:
                for v in transitions[u]:
                    nxt_vec[v] += val
        vec = nxt_vec

    stats = {
        "states": len(states),
        "edges": total_edges,
        "terminals": len(terminals),
        "three_arch_states": three_arch,
    }
    return seq, stats


def engine_b_direct_dfs(max_m: int = 5, width: int = 7) -> list[int]:
    """Independent brute-force simple-path DFS on G_{m,k} for m = 1..max_m."""
    out: list[int] = []
    for m in range(1, max_m + 1):
        n_verts = m + width - 1
        adj: dict[int, list[int]] = {v: [] for v in range(1, n_verts + 1)}
        for v in range(width + 1, n_verts + 1):
            for u in range(max(1, v - width), v):
                adj[u].append(v)
                adj[v].append(u)
        visited = [False] * (n_verts + 1)
        visited[width] = True
        total = 0

        def dfs(curr: int) -> None:
            nonlocal total
            if curr >= m:
                total += 1
            for nxt in adj[curr]:
                if not visited[nxt]:
                    visited[nxt] = True
                    dfs(nxt)
                    visited[nxt] = False

        dfs(width)
        out.append(total)
    return out


def main() -> None:
    seq_a, stats = engine_a_transfer(16, 7)
    seq_b = engine_b_direct_dfs(5, 7)

    assert stats["states"] == 3493, f"Expected 3493 states, got {stats['states']}"
    assert stats["edges"] == 30709, f"Expected 30709 edges, got {stats['edges']}"
    assert stats["terminals"] == 448, f"Expected 448 terminals, got {stats['terminals']}"
    assert stats["three_arch_states"] == 105, f"Expected 105 3-arch states, got {stats['three_arch_states']}"
    assert seq_b == seq_a[:5], f"Engine B mismatch: {seq_b} vs {seq_a[:5]}"
    assert seq_a == CLAIMED_TERMS, f"Claimed mismatch: {seq_a} vs {CLAIMED_TERMS}"

    terms_sha = hashlib.sha256(json.dumps(seq_a).encode("utf-8")).hexdigest()
    print(json.dumps({
        "status": "OK",
        "stats": stats,
        "engine_a_16": seq_a,
        "engine_b_5": seq_b,
        "match_claimed_16_of_16": seq_a == CLAIMED_TERMS,
        "terms_sha256": terms_sha,
    }, indent=2))


if __name__ == "__main__":
    main()
