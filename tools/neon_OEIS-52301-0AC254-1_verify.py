#!/usr/bin/env python3
"""
Independent Blind Referee Verification (NEON) for OEIS-52301-0AC254-1.
Account: taylanyaylan78 | Package: OEIS-KOR-HAKEM-NEON-52301-0AC254
Sequence: S_STRIP_7 — Terminal path counts of the 14-regular C_n^7 strip transfer operator.

Dual-engine verification built from scratch (COI=0; producer code never read):
  - Engine A: Exact sparse frontier transfer operator over canonical partial-involution
    boundary states for window width r=7 (D=3493 states, E=30709 transitions, 448 terminal
    states, 105 three-arch states), iterated from initial state (U^6, Z).
  - Engine B: Direct graph-theoretic DFS enumeration of simple paths starting at vertex 0
    in the strip graph G_m on {-6, ..., m} with edges {u, v} (1 <= |u-v| <= 7, max(u,v) >= 1)
    and terminal endpoint in {m-6, ..., m}, cross-checked for m = 0..5.
"""

from collections import deque
import hashlib
import json

CLAIMED_TERMS = [1, 7, 63, 551, 3953, 22439, 106111, 559801, 2665447, 13123952]
CLAIMED_SHA256 = "9f84731768c3c5618b64b41feacab7f5a64d40d09fe1529ae8577c3f04596067"


def canonicalize_frontier(slots):
    """Canonicalize arch component IDs by order of first appearance."""
    id_map = {}
    next_id = 0
    result = []
    for item in slots:
        if isinstance(item, tuple):
            cid = item[1]
            if cid not in id_map:
                id_map[cid] = next_id
                next_id += 1
            result.append(("P", id_map[cid]))
        else:
            result.append(item)
    return tuple(result)


def build_strip_transfer_operator(r):
    """Build the reachable frontier transfer graph for width r (allow unvisited drops)."""
    start_i = tuple(["I"] * (r - 1) + ["Z"])
    state_to_idx = {start_i: 0}
    queue = deque([start_i])
    edges = []

    while queue:
        state = queue.popleft()
        u_idx = state_to_idx[state]
        open_slots = [idx for idx, val in enumerate(state) if val != "I"]

        candidate_subsets = [()]
        for idx in open_slots:
            candidate_subsets.append((idx,))
        for a in range(len(open_slots)):
            for b in range(a + 1, len(open_slots)):
                i, j = open_slots[a], open_slots[b]
                if isinstance(state[i], tuple) and state[i] == state[j]:
                    continue
                candidate_subsets.append((i, j))

        for subset in candidate_subsets:
            nxt = list(state)
            if len(subset) == 0:
                new_vertex = "U"
            elif len(subset) == 1:
                i = subset[0]
                si = nxt[i]
                if si == "U":
                    nxt[i] = ("P", -1)
                    new_vertex = ("P", -1)
                elif si == "Z":
                    nxt[i] = "I"
                    new_vertex = "Z"
                else:
                    nxt[i] = "I"
                    new_vertex = si
            else:
                i, j = subset
                si, sj = nxt[i], nxt[j]
                new_vertex = "I"
                if si == "U" and sj == "U":
                    nxt[i] = ("P", -1)
                    nxt[j] = ("P", -1)
                elif si == "U" and sj == "Z":
                    nxt[i] = "Z"
                    nxt[j] = "I"
                elif si == "Z" and sj == "U":
                    nxt[i] = "I"
                    nxt[j] = "Z"
                elif si == "U" and isinstance(sj, tuple):
                    nxt[i] = sj
                    nxt[j] = "I"
                elif isinstance(si, tuple) and sj == "U":
                    nxt[i] = "I"
                    nxt[j] = si
                elif si == "Z" and isinstance(sj, tuple):
                    cid = sj[1]
                    nxt[i] = "I"
                    nxt[j] = "I"
                    for k in range(r):
                        if nxt[k] == ("P", cid):
                            nxt[k] = "Z"
                            break
                elif isinstance(si, tuple) and sj == "Z":
                    cid = si[1]
                    nxt[i] = "I"
                    nxt[j] = "I"
                    for k in range(r):
                        if nxt[k] == ("P", cid):
                            nxt[k] = "Z"
                            break
                elif isinstance(si, tuple) and isinstance(sj, tuple):
                    ci, cj = si[1], sj[1]
                    nxt[i] = "I"
                    nxt[j] = "I"
                    for k in range(r):
                        if nxt[k] == ("P", cj):
                            nxt[k] = ("P", ci)
                            break

            if nxt[0] in ("I", "U"):
                shifted = canonicalize_frontier(nxt[1:] + [new_vertex])
                if shifted not in state_to_idx:
                    state_to_idx[shifted] = len(state_to_idx)
                    queue.append(shifted)
                edges.append((u_idx, state_to_idx[shifted]))

    return state_to_idx, edges


def engine_a_transfer_counts(r, num_terms):
    """Engine A: Compute S_STRIP_r(0..num_terms-1) via sparse transfer operator."""
    state_to_idx, edges = build_strip_transfer_operator(r)
    dim = len(state_to_idx)
    adj = [[] for _ in range(dim)]
    for u, v in edges:
        adj[u].append(v)

    is_terminal = [False] * dim
    three_arch_count = 0
    for st, idx in state_to_idx.items():
        arch_ids = {x[1] for x in st if isinstance(x, tuple)}
        if not arch_ids:
            is_terminal[idx] = True
        elif len(arch_ids) == 3:
            three_arch_count += 1

    init_u = tuple(["U"] * (r - 1) + ["Z"])
    vec = [0] * dim
    vec[state_to_idx[init_u]] = 1

    terms = []
    for _ in range(num_terms):
        terms.append(sum(vec[i] for i in range(dim) if is_terminal[i]))
        nxt_vec = [0] * dim
        for u in range(dim):
            val = vec[u]
            if val:
                for v in adj[u]:
                    nxt_vec[v] += val
        vec = nxt_vec

    meta = {
        "D_strip": dim,
        "E_sparse": len(edges),
        "terminal_states": sum(is_terminal),
        "three_arch_states": three_arch_count,
    }
    return terms, meta


def engine_b_direct_dfs(r, m):
    """Engine B: Direct DFS counting simple paths from 0 ending in [m-r+1, m]."""
    verts = list(range(-(r - 1), m + 1))
    adj = {v: [] for v in verts}
    for u in verts:
        for v in verts:
            if u != v and abs(u - v) <= r and max(u, v) >= 1:
                adj[u].append(v)

    min_end = m - r + 1
    visited = {0}
    total = 0

    def dfs(curr):
        nonlocal total
        if curr >= min_end:
            total += 1
        for nxt in adj[curr]:
            if nxt not in visited:
                visited.add(nxt)
                dfs(nxt)
                visited.remove(nxt)

    dfs(0)
    return total


def main():
    terms_20, meta = engine_a_transfer_counts(7, 20)
    first_10 = terms_20[:10]
    dfs_6 = [engine_b_direct_dfs(7, m) for m in range(6)]

    assert meta["D_strip"] == 3493, f"Expected D=3493, got {meta['D_strip']}"
    assert meta["E_sparse"] == 30709, f"Expected E=30709, got {meta['E_sparse']}"
    assert meta["terminal_states"] == 448, f"Expected 448 terminal states, got {meta['terminal_states']}"
    assert meta["three_arch_states"] == 105, f"Expected 105 three-arch states, got {meta['three_arch_states']}"
    assert first_10 == CLAIMED_TERMS, f"Mismatch: {first_10} != {CLAIMED_TERMS}"
    assert dfs_6 == CLAIMED_TERMS[:6], f"DFS mismatch: {dfs_6} != {CLAIMED_TERMS[:6]}"

    terms_sha256_csv = hashlib.sha256(",".join(map(str, first_10)).encode()).hexdigest()
    terms_sha256_json = hashlib.sha256(json.dumps(first_10, separators=(",", ":")).encode()).hexdigest()

    report = {
        "aday_id": "OEIS-52301-0AC254-1",
        "hakem_ailesi": "neon",
        "hesap": "taylanyaylan78",
        "karar": "ONAY",
        "meta": meta,
        "claimed_match": "10/10",
        "dfs_cross_check": "6/6",
        "first_10": first_10,
        "extended_20": terms_20,
        "terms_sha256_csv": terms_sha256_csv,
        "terms_sha256_json": terms_sha256_json,
        "claimed_sha256": CLAIMED_SHA256,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
