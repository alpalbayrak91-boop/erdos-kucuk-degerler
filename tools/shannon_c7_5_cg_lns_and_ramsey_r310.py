"""Shannon C_7^5 (Chvatal-Gomory fiber/torus CP-SAT LNS + C++17 Tabu) and Ramsey R(3,10) (bitmask Tabu + CP-SAT CEGAR).

Zero top-level external dependencies (bare Python 3.12 CI safe).
Paket: STRAT-9E2042626C | Konu: KONU-4-ONCU-ARGE-VITRIN
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import json
import random
from typing import Dict, List, Optional, Sequence, Tuple

MOD = 7
DIM = 5
N_C7_5 = MOD ** DIM  # 16807


def int_to_tuple(idx: int) -> Tuple[int, int, int, int, int]:
    if not (0 <= idx < N_C7_5):
        raise ValueError(f"Vertex index out of range: {idx}")
    coords = [0] * DIM
    x = idx
    for i in range(DIM - 1, -1, -1):
        coords[i] = x % MOD
        x //= MOD
    return (coords[0], coords[1], coords[2], coords[3], coords[4])


def tuple_to_int(t: Sequence[int]) -> int:
    if len(t) != DIM:
        raise ValueError(f"Expected 5-tuple, got length {len(t)}")
    idx = 0
    for c in t:
        idx = idx * MOD + (int(c) % MOD)
    return idx


def are_adjacent_c7_5(u: int, v: int) -> bool:
    if u == v:
        return False
    a, b = u, v
    for _ in range(DIM):
        d = abs((a % MOD) - (b % MOD))
        if 2 <= d <= MOD - 2:
            return False
        a //= MOD
        b //= MOD
    return True


def verify_independent_set_c7_5(words: Sequence[int]) -> Dict[str, object]:
    """Pure-Python exact verifier for an independent set in C_7^{\boxtimes 5}."""
    n = len(words)
    seen = set()
    for w in words:
        if isinstance(w, bool) or not isinstance(w, int):
            return {"valid": False, "size": n, "error": f"non-integer vertex: {w!r}"}
        if w < 0 or w >= N_C7_5:
            return {"valid": False, "size": n, "error": f"out-of-range vertex: {w}"}
        if w in seen:
            return {"valid": False, "size": n, "error": f"duplicate vertex: {w}"}
        seen.add(w)
    sorted_words = sorted(seen)
    coords = [int_to_tuple(w) for w in sorted_words]
    for i in range(n):
        ci = coords[i]
        for j in range(i + 1, n):
            cj = coords[j]
            adj = True
            for d in range(DIM):
                diff = abs(ci[d] - cj[d])
                if 2 <= diff <= MOD - 2:
                    adj = False
                    break
            if adj:
                return {"valid": False, "size": n, "error": f"adjacent pair: {sorted_words[i]}, {sorted_words[j]}"}
    sha256 = hashlib.sha256(json.dumps(sorted_words, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "valid": True,
        "size": n,
        "shannon_lower_bound": round(n ** (1.0 / DIM), 8),
        "beats_polak_schrijver_367": n >= 368,
        "sha256": sha256,
    }


def collect_cg_fiber_and_torus_cuts(candidates: Sequence[int]) -> Tuple[List[List[int]], List[List[int]]]:
    """Return non-trivial Chvatal-Gomory valid inequality index groups on candidate subset:
    - 1D C_7-fibers with > 3 candidates (valid cut: sum <= 3, since alpha(C_7) = 3)
    - 2D C_7^2-torus slices with > 10 candidates (valid cut: sum <= 10, since alpha(C_7^2) = 10)
    """
    coords = [int_to_tuple(v) for v in candidates]
    fiber_cuts: List[List[int]] = []
    for axis in range(DIM):
        groups = defaultdict(list)
        for i, c in enumerate(coords):
            key = tuple(c[k] for k in range(DIM) if k != axis)
            groups[key].append(i)
        for idxs in groups.values():
            if len(idxs) > 3:
                fiber_cuts.append(idxs)
    torus_cuts: List[List[int]] = []
    for a1 in range(DIM):
        for a2 in range(a1 + 1, DIM):
            groups = defaultdict(list)
            for i, c in enumerate(coords):
                key = tuple(c[k] for k in range(DIM) if k not in (a1, a2))
                groups[key].append(i)
            for idxs in groups.values():
                if len(idxs) > 10:
                    torus_cuts.append(idxs)
    return fiber_cuts, torus_cuts


def edges_to_bitmasks(n: int, edges: Sequence[Tuple[int, int]]) -> List[int]:
    adj = [0] * n
    for u, v in edges:
        ui, vi = int(u), int(v)
        if not (0 <= ui < n and 0 <= vi < n) or ui == vi:
            raise ValueError(f"Invalid edge ({ui}, {vi}) for n={n}")
        adj[ui] |= 1 << vi
        adj[vi] |= 1 << ui
    return adj


def bitmasks_to_edges(adj: Sequence[int]) -> List[Tuple[int, int]]:
    edges: List[Tuple[int, int]] = []
    for u, au in enumerate(adj):
        m = au >> (u + 1)
        v = u + 1
        while m:
            lsb = m & -m
            edges.append((u, v + lsb.bit_length() - 1))
            m ^= lsb
    return edges


def build_circulant_edges(n: int, distances: Sequence[int]) -> List[Tuple[int, int]]:
    edges = set()
    for u in range(n):
        for d in distances:
            v = (u + int(d)) % n
            if u != v:
                edges.add((min(u, v), max(u, v)))
    return sorted(edges)


def count_triangles(adj: Sequence[int]) -> int:
    total = 0
    for u, au in enumerate(adj):
        m = au >> (u + 1)
        v = u + 1
        while m:
            lsb = m & -m
            vv = v + lsb.bit_length() - 1
            total += ((au & adj[vv]) >> (vv + 1)).bit_count()
            m ^= lsb
    return total


def max_independent_set_exact(adj: Sequence[int], stop_at: Optional[int] = None) -> Tuple[int, List[int]]:
    """Exact bitmask Bron-Kerbosch with greedy clique-coloring upper bound."""
    n = len(adj)
    all_mask = (1 << n) - 1
    non_adj = [(all_mask ^ adj[i]) & ~(1 << i) for i in range(n)]
    best_size = 0
    best_set: List[int] = []
    found_target = False

    def greedy_color(cand: int) -> Tuple[List[int], List[int]]:
        order: List[int] = []
        bounds: List[int] = []
        rem = cand
        color = 0
        while rem:
            color += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                order.append(v)
                bounds.append(color)
                rem ^= lsb
                avail &= adj[v]
        return order, bounds

    def expand(cur: List[int], cand: int) -> None:
        nonlocal best_size, best_set, found_target
        if found_target:
            return
        if not cand:
            if len(cur) > best_size:
                best_size = len(cur)
                best_set = list(cur)
                if stop_at is not None and best_size >= stop_at:
                    found_target = True
            return
        if len(cur) + cand.bit_count() <= best_size:
            return
        order, bounds = greedy_color(cand)
        rem = cand
        for idx in range(len(order) - 1, -1, -1):
            if found_target or len(cur) + bounds[idx] <= best_size:
                return
            v = order[idx]
            cur.append(v)
            expand(cur, rem & non_adj[v])
            cur.pop()
            rem &= ~(1 << v)

    expand([], all_mask)
    return best_size, sorted(best_set)


def verify_ramsey_3_10(n: int, edges: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    """Independent exact verifier for a (3,10)-Ramsey graph on n vertices."""
    adj = edges_to_bitmasks(n, edges)
    tris = count_triangles(adj)
    alpha, mis = max_independent_set_exact(adj)
    degs = [a.bit_count() for a in adj]
    canon = bitmasks_to_edges(adj)
    sha256 = hashlib.sha256(json.dumps({"n": n, "edges": canon}, separators=(",", ":")).encode("utf-8")).hexdigest()
    valid = (tris == 0) and (alpha <= 9)
    return {
        "valid": valid,
        "n": n,
        "num_edges": len(canon),
        "triangles": tris,
        "alpha": alpha,
        "max_independent_set_witness": mis,
        "min_degree": min(degs) if degs else 0,
        "max_degree": max(degs) if degs else 0,
        "proves_lower_bound": (n + 1) if valid else None,
        "sha256": sha256,
    }
