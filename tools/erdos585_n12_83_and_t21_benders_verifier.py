#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Standalone verifier and Benders engine for Erdos Problem 585 (n = 12..83 lower bounds and T(21) chord cuts).

Verifies:
1. Canonical graph6 zero-padding roundtrip, vertex/edge counts, and improvements over the
   1 Dec 2026 n <= 80 baseline across all 72 vertex counts n = 12..83 (95 witness graphs,
   including two non-isomorphic 73-vertex, 334-edge witnesses).
2. Canonical T(15) (53 vertices, 227 edges, 40 girth-5 B-chords) and canonical T(21)
   (73 vertices, 317 edges, 189 girth-5 B-chords partitioned into 27 free Z_7 orbits),
   together with maximal asymmetric facets T(21)+10 (73:327, 91 remaining chords) and
   T(21)+12 (73:329, 70 remaining chords).
3. Exact 2/3/4-chord girth-5 conflict hyperedges (945 pairs, 924 triples, 154 quadruples)
   and pure-stdlib combinatorial verification of all 311 canonical 4-regular witness
   subgraphs generating 2,153 undominated Z_7-shifted Benders cuts on canonical T(21).
4. Optional --milp (SciPy HiGHS exact 4-regular-subgraph-free check) and --benders-k13
   (OR-Tools CP-SAT + SciPy HiGHS global k >= 13 Benders search with atomic checkpoints
   and exponential timeout backoff with deterministic seed rotation).
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
import json
import os
import pathlib
import tempfile
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import importlib.util

HAS_SCIPY = importlib.util.find_spec("scipy") is not None
HAS_ORTOOLS_CPSAT = importlib.util.find_spec("ortools") is not None

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
DEFAULT_DATA_JSON = REPO_ROOT / "data" / "erdos585_n12_83_witnesses_and_t21_benders_20261227.json"

Edge = Tuple[int, int]


def norm_edge(e: Sequence[int]) -> Edge:
    u, v = int(e[0]), int(e[1])
    return (u, v) if u < v else (v, u)


def dec_graph6(s: str) -> Tuple[int, List[Edge]]:
    s = s.strip()
    if not s:
        raise ValueError("Empty graph6 string")
    for ch in s:
        if not (63 <= ord(ch) <= 126):
            raise ValueError(f"Invalid graph6 character: {ch!r}")
    if ord(s[0]) == 126:
        if len(s) < 4:
            raise ValueError("Truncated extended graph6 header")
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
        body = s[4:]
    else:
        n = ord(s[0]) - 63
        body = s[1:]
    need_bits = n * (n - 1) // 2
    exp_len = (need_bits + 5) // 6
    if len(body) != exp_len:
        raise ValueError(f"graph6 body length mismatch for n={n}: {len(body)} != {exp_len}")
    bits = [(ord(c) - 63) >> (5 - k) & 1 for c in body for k in range(6)]
    if any(bits[need_bits:]):
        raise ValueError(f"Non-zero trailing padding bits in graph6 for n={n}")
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    return n, [p for p, b in zip(pairs, bits[:need_bits]) if b]


def enc_graph6(n: int, edges: Sequence[Sequence[int]]) -> str:
    es = {norm_edge(e) for e in edges if int(e[0]) != int(e[1])}
    bits = [1 if (i, j) in es else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * ((-len(bits)) % 6)
    if n <= 62:
        out = [chr(63 + n)]
    else:
        out = ["~", chr(63 + ((n >> 12) & 63)), chr(63 + ((n >> 6) & 63)), chr(63 + (n & 63))]
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k : k + 6]:
            val = (val << 1) | b
        out.append(chr(63 + val))
    return "".join(out)


def induced_girth(n: int, edges: Sequence[Edge], verts: Sequence[int]) -> int:
    _ = n
    vset = set(verts)
    adj: Dict[int, List[int]] = {v: [] for v in vset}
    for u, v in edges:
        if u in vset and v in vset:
            adj[u].append(v)
            adj[v].append(u)
    best = 999
    for s in vset:
        dist = {s: 0}
        par = {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] >= best:
                continue
            for nxt in adj[u]:
                if nxt not in dist:
                    dist[nxt] = dist[u] + 1
                    par[nxt] = u
                    q.append(nxt)
                elif par[u] != nxt:
                    best = min(best, dist[u] + dist[nxt] + 1)
    return best


def valid_b_chords(n: int, edges: Sequence[Edge], forb_set: set[int], b_verts: Sequence[int]) -> List[Edge]:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u not in forb_set and v not in forb_set:
            adj[u].add(v)
            adj[v].add(u)
    dist: Dict[int, Dict[int, int]] = {}
    for s in b_verts:
        d = {s: 0}
        q = deque([s])
        while q:
            x = q.popleft()
            if d[x] == 3:
                continue
            for y in adj[x]:
                if y not in d:
                    d[y] = d[x] + 1
                    q.append(y)
        dist[s] = d
    return [
        (b1, b2)
        for i, b1 in enumerate(b_verts)
        for b2 in b_verts[i + 1 :]
        if dist[b1].get(b2, 99) >= 4
    ]


def verify_four_regular_witness(
    n: int,
    base_edge_set: set[Edge],
    cand_edge_set: set[Edge],
    core_chords: Sequence[Sequence[int]],
    s_verts: Sequence[int],
    h_edges: Sequence[Sequence[int]],
) -> bool:
    """Pure-stdlib combinatorial verifier for a non-empty 4-regular subgraph H = (S, E(H))."""
    s_set = {int(v) for v in s_verts}
    if len(s_set) < 5 or len(s_set) != len(s_verts):
        return False
    if any(v < 0 or v >= n for v in s_set):
        return False
    core_set = {norm_edge(c) for c in core_chords}
    if not core_set.issubset(cand_edge_set):
        return False
    allowed = base_edge_set | core_set
    deg = {v: 0 for v in s_set}
    h_norm: set[Edge] = set()
    for e in h_edges:
        ne = norm_edge(e)
        if ne in h_norm or ne not in allowed:
            return False
        if ne[0] not in s_set or ne[1] not in s_set:
            return False
        h_norm.add(ne)
        deg[ne[0]] += 1
        deg[ne[1]] += 1
    if any(d != 4 for d in deg.values()):
        return False
    return (h_norm - base_edge_set) == core_set


def canonical_t21_z7_orbits(base_t21: Sequence[Edge]) -> List[List[Edge]]:
    e_set = {norm_edge(e) for e in base_t21}
    adj_a = {a: frozenset(v for u, v in e_set if u == a and v >= 31) for a in range(3, 31)}
    bset_to_a = {bs: a for a, bs in adj_a.items()}
    perm_b: Dict[int, int] = {}
    for i in range(21):
        perm_b[31 + i] = 31 + ((i + 3) % 21)
        perm_b[52 + i] = 52 + ((i + 3) % 21)
    perm: Dict[int, int] = {0: 0, 1: 1, 2: 2, **perm_b}
    for a, bs in adj_a.items():
        perm[a] = bset_to_a[frozenset(perm_b[b] for b in bs)]
    mapped = {norm_edge((perm[u], perm[v])) for u, v in e_set}
    if mapped != e_set:
        raise RuntimeError("Z_7 automorphism check failed on canonical T(21)")
    ch189 = valid_b_chords(73, base_t21, {0, 1, 2}, list(range(31, 73)))
    seen: set[Edge] = set()
    orbits: List[List[Edge]] = []
    for c in ch189:
        if c in seen:
            continue
        orb: set[Edge] = set()
        cur = c
        for _ in range(7):
            orb.add(norm_edge(cur))
            cur = (perm[cur[0]], perm[cur[1]])
        seen |= orb
        orbits.append(sorted(orb))
    return orbits


def canonical_t21_z7_perms(
    base_t21: Sequence[Edge], chords_189: Sequence[Edge]
) -> Tuple[List[Dict[int, int]], List[List[int]]]:
    base_set = {norm_edge(e) for e in base_t21}
    c2i = {c: idx for idx, c in enumerate(chords_189)}
    adj_a = {a: frozenset(v for u, v in base_set if u == a and v >= 31) for a in range(3, 31)}
    bset_to_a = {bs: a for a, bs in adj_a.items()}
    perm_b: Dict[int, int] = {}
    for i in range(21):
        perm_b[31 + i] = 31 + ((i + 3) % 21)
        perm_b[52 + i] = 52 + ((i + 3) % 21)
    vperm1: Dict[int, int] = {0: 0, 1: 1, 2: 2, **perm_b}
    for a, bs in adj_a.items():
        vperm1[a] = bset_to_a[frozenset(perm_b[b] for b in bs)]
    vperms: List[Dict[int, int]] = []
    cur_v = {v: v for v in range(73)}
    for _ in range(7):
        vperms.append(dict(cur_v))
        cur_v = {v: vperm1[cur_v[v]] for v in range(73)}
    if any(cur_v[v] != v for v in range(73)):
        raise RuntimeError("Z_7 vertex permutation failed order-7 check")
    cperms = [[c2i[norm_edge((vp[u], vp[v]))] for (u, v) in chords_189] for vp in vperms]
    return vperms, cperms


def exact_t21_girth5_hyperedges(
    base_t21: Sequence[Edge], chords_189: Sequence[Edge]
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int, int]], List[Tuple[int, int, int, int]]]:
    """Enumerate all minimal 2-, 3-, and 4-chord subsets creating a 3- or 4-cycle in R - w."""
    c2i = {c: idx for idx, c in enumerate(chords_189)}
    adj_base: Dict[int, set[int]] = {v: set() for v in range(3, 73)}
    for u, v in base_t21:
        if u >= 3 and v >= 3:
            adj_base[u].add(v)
            adj_base[v].add(u)
    dist2_base: Dict[int, set[int]] = {b: set() for b in range(31, 73)}
    for b in range(31, 73):
        for x in adj_base[b]:
            for y in adj_base[x]:
                if y != b and y >= 31:
                    dist2_base[b].add(y)

    g2: set[Tuple[int, int]] = set()
    for i in range(len(chords_189)):
        u1, v1 = chords_189[i]
        for j in range(i + 1, len(chords_189)):
            u2, v2 = chords_189[j]
            s = {u1, v1, u2, v2}
            bad = False
            if len(s) == 3:
                common = ({u1, v1} & {u2, v2}).pop()
                o1 = v1 if u1 == common else u1
                o2 = v2 if u2 == common else u2
                if o2 in adj_base[o1] or o2 in dist2_base[o1]:
                    bad = True
            elif (u2 in adj_base[u1] and v2 in adj_base[v1]) or (v2 in adj_base[u1] and u2 in adj_base[v1]):
                bad = True
            if bad:
                g2.add((i, j))

    comp_by_v: Dict[int, List[Tuple[int, int]]] = {b: [] for b in range(31, 73)}
    for i, (u, v) in enumerate(chords_189):
        comp_by_v[u].append((v, i))
        comp_by_v[v].append((u, i))

    g3: set[Tuple[int, int, int]] = set()
    for b1 in range(31, 73):
        for b2, i1 in comp_by_v[b1]:
            for b3, i2 in comp_by_v[b2]:
                if b3 == b1 or ((i1, i2) if i1 < i2 else (i2, i1)) in g2:
                    continue
                for b4, i3 in comp_by_v[b3]:
                    if b4 == b2 or i3 in (i1, i2):
                        continue
                    if ((i1, i3) if i1 < i3 else (i3, i1)) in g2 or ((i2, i3) if i2 < i3 else (i3, i2)) in g2:
                        continue
                    if b4 == b1 or b4 in adj_base[b1]:
                        t3 = tuple(sorted((i1, i2, i3)))
                        g3.add((t3[0], t3[1], t3[2]))

    g4: set[Tuple[int, int, int, int]] = set()
    for b1 in range(31, 73):
        for b2, i1 in comp_by_v[b1]:
            if b2 <= b1:
                continue
            for b3, i2 in comp_by_v[b2]:
                if b3 <= b1 or ((i1, i2) if i1 < i2 else (i2, i1)) in g2:
                    continue
                for b4, i3 in comp_by_v[b3]:
                    if b4 <= b2 or ((i1, i3) if i1 < i3 else (i3, i1)) in g2 or ((i2, i3) if i2 < i3 else (i3, i2)) in g2:
                        continue
                    i4 = c2i.get(norm_edge((b4, b1)))
                    if i4 is None:
                        continue
                    q4 = tuple(sorted((i1, i2, i3, i4)))
                    quad = (q4[0], q4[1], q4[2], q4[3])
                    if any((quad[a], quad[b]) in g2 for a in range(4) for b in range(a + 1, 4)):
                        continue
                    if any((quad[a], quad[b], quad[c]) in g3 for a in range(4) for b in range(a + 1, 4) for c in range(b + 1, 4)):
                        continue
                    g4.add(quad)

    return sorted(g2), sorted(g3), sorted(g4)


def audit_dataset_combinatorial(data_path: pathlib.Path = DEFAULT_DATA_JSON) -> Dict[str, Any]:
    """Verify all 95 n=12..83 witnesses, T(15)/T(21) chord structures, and 311/2153 Benders witnesses."""
    dataset = json.loads(data_path.read_text(encoding="utf-8"))
    rows = dataset["lower_bounds_n12_83"]
    if len(rows) != 72:
        raise RuntimeError(f"Expected 72 n-rows (12..83), found {len(rows)}")

    total_witnesses = 0
    cum_gain_12_80 = 0
    improved_12_80 = 0
    deg_73_334: List[List[int]] = []

    for row in rows:
        n = int(row["n"])
        m = int(row["edges"])
        g6_list = list(row["witnesses_graph6"])
        if len(g6_list) != int(row["witness_count"]) or len(set(g6_list)) != len(g6_list):
            raise RuntimeError(f"Duplicate or mismatched witness count at n={n}")
        for g6 in g6_list:
            nd, edges = dec_graph6(g6)
            if nd != n or len(edges) != m or enc_graph6(nd, edges) != g6:
                raise RuntimeError(f"graph6 roundtrip failed at n={n}")
            total_witnesses += 1
            if n == 73 and m == 334:
                deg = sorted(sum(1 for e in edges if v in e) for v in range(n))
                deg_73_334.append(deg)
        base_m = row["baseline_20261201_edges"]
        if base_m is not None:
            gain = m - int(base_m)
            if gain != int(row["edge_gain_vs_20261201"]):
                raise RuntimeError(f"Edge gain mismatch at n={n}")
            if gain > 0:
                improved_12_80 += 1
            cum_gain_12_80 += gain

    if len(deg_73_334) != 2 or deg_73_334[0] == deg_73_334[1]:
        raise RuntimeError("Expected two non-isomorphic 73:334 witnesses with distinct degree distributions")

    ext = dataset["canonical_chord_extensions"]
    t15_info = ext["canonical_T15"]
    n15, e15 = dec_graph6(t15_info["graph6"])
    if (n15, len(e15)) != (53, 227):
        raise RuntimeError("Canonical T(15) size mismatch")
    ch15 = valid_b_chords(53, e15, {0, 1, 2}, list(range(23, 53)))
    if len(ch15) != 40:
        raise RuntimeError(f"Expected 40 valid B-chords on T(15), got {len(ch15)}")

    t21_info = ext["canonical_T21"]
    n21, base_t21 = dec_graph6(t21_info["graph6"])
    base_t21 = sorted(norm_edge(e) for e in base_t21)
    if (n21, len(base_t21)) != (73, 317):
        raise RuntimeError("Canonical T(21) size mismatch")
    orbits = canonical_t21_z7_orbits(base_t21)
    if len(orbits) != 27 or any(len(o) != 7 for o in orbits):
        raise RuntimeError("Canonical T(21) Z_7 orbit structure mismatch")
    chords_189 = [c for orb in orbits for c in orb]

    for facet in t21_info["asymmetric_maximal_facets"]:
        nf, ef = dec_graph6(facet["graph6"])
        if nf != 73 or len(ef) != int(facet["edges"]) or enc_graph6(nf, ef) != facet["graph6"]:
            raise RuntimeError(f"Facet {facet['name']} roundtrip failed")
        if induced_girth(73, ef, list(range(3, 73))) < 5:
            raise RuntimeError(f"Facet {facet['name']} violated girth(R-w) >= 5")
        rem = valid_b_chords(73, ef, {0, 1, 2}, list(range(31, 73)))
        if len(rem) != int(facet["remaining_girth5_b_chords"]):
            raise RuntimeError(f"Facet {facet['name']} remaining chord count mismatch")

    g2, g3, g4 = exact_t21_girth5_hyperedges(base_t21, chords_189)
    if (len(g2), len(g3), len(g4)) != (945, 924, 154):
        raise RuntimeError(f"Unexpected girth-5 hyperedge counts: {(len(g2), len(g3), len(g4))}")

    bank = dataset["t21_benders_witness_bank"]
    base_set = set(base_t21)
    cand_all_set = set(chords_189)
    _, cperms = canonical_t21_z7_perms(base_t21, chords_189)
    cores = bank["undominated_canonical_cores"]
    all_tr: set[frozenset[int]] = set()
    for rec in cores:
        c_idx = tuple(int(i) for i in rec["core_indices"])
        mask_int = int(rec["base_mask_hex"], 16)
        core_chords = [chords_189[i] for i in c_idx]
        h_edges = [base_t21[k] for k in range(317) if (mask_int >> k) & 1] + core_chords
        s_verts = sorted({u for e in h_edges for u in e})
        if len(c_idx) != int(rec["core_len"]) or len(s_verts) != int(rec["s_len"]):
            raise RuntimeError(f"Witness metadata mismatch on {rec['source_tag']}")
        if not verify_four_regular_witness(73, base_set, cand_all_set, core_chords, s_verts, h_edges):
            raise RuntimeError(f"Witness failed 4-regular verification: {rec['source_tag']}")
        for t in range(7):
            cp = cperms[t]
            all_tr.add(frozenset(cp[i] for i in c_idx))

    sorted_tr = sorted(all_tr, key=lambda s: (len(s), sorted(s)))
    undom_tr: List[frozenset[int]] = []
    for tr in sorted_tr:
        if any(prev.issubset(tr) for prev in undom_tr):
            continue
        undom_tr.append(tr)
    if len(cores) != 311 or len(undom_tr) != 2153:
        raise RuntimeError(f"Expected 311 canonical cores / 2153 Z_7 cuts, got {len(cores)} / {len(undom_tr)}")

    return {
        "distinct_n": len(rows),
        "total_witnesses": total_witnesses,
        "improved_12_80": improved_12_80,
        "cum_gain_12_80": cum_gain_12_80,
        "t15_chords": len(ch15),
        "t21_orbits": len(orbits),
        "girth5_hyperedges": (len(g2), len(g3), len(g4)),
        "canonical_benders_orbits": len(cores),
        "undominated_z7_cuts": len(undom_tr),
    }


def check_tight_highs(
    n: int, edges: Sequence[Edge], force_edges: Sequence[Edge] = (), tl: float = 120.0
) -> int:
    """Return 0 when G has no non-empty 4-regular subgraph (INFEASIBLE), or 1 when one exists."""
    if not HAS_SCIPY:
        raise RuntimeError("scipy is required for --milp")
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    m = len(edges)
    fset = {norm_edge(e) for e in force_edges}
    a = lil_matrix((n + 2 * m + 1, m + n))
    lo = np.zeros(n + 2 * m + 1)
    hi = np.zeros(n + 2 * m + 1)
    lb = np.zeros(m + n)
    ub = np.ones(m + n)
    for k, (u, v) in enumerate(edges):
        a[u, k] = 1
        a[v, k] = 1
        r1 = n + 2 * k
        a[r1, k] = 1
        a[r1, m + u] = -1
        lo[r1] = -np.inf
        r2 = n + 2 * k + 1
        a[r2, k] = 1
        a[r2, m + v] = -1
        lo[r2] = -np.inf
        if norm_edge((u, v)) in fset:
            lb[k] = 1.0
            lb[m + u] = 1.0
            lb[m + v] = 1.0
    for v in range(n):
        a[v, m + v] = -4
        a[n + 2 * m, m + v] = 1
    lo[n + 2 * m] = 5
    hi[n + 2 * m] = n
    res = milp(
        c=np.zeros(m + n),
        constraints=LinearConstraint(a.tocsc(), lo, hi),
        integrality=np.ones(m + n),
        bounds=Bounds(lb, ub),
        options={"presolve": True, "time_limit": tl},
    )
    if res.status == 2:
        return 0
    if res.status == 0:
        return 1
    raise RuntimeError(f"Unexpected HiGHS status {res.status}")


def extract_chord_core_highs(
    n: int,
    base_edges: Sequence[Edge],
    cand_chords: Sequence[Edge],
    shrink: bool = True,
    hub_verts: Sequence[int] = (0, 1, 2),
    tl: float = 90.0,
) -> Tuple[int, Optional[Dict[str, Any]]]:
    """Extract and shrink a 4-regular witness subgraph H <= G_base U cand_chords."""
    if not HAS_SCIPY:
        raise RuntimeError("scipy is required for Benders subproblems")
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    base_set = {norm_edge(e) for e in base_edges}
    cand_set = {norm_edge(c) for c in cand_chords} - base_set
    edges = sorted(base_set | cand_set)
    m = len(edges)
    a = lil_matrix((n + 2 * m + 1, m + n))
    lo = np.zeros(n + 2 * m + 1)
    hi = np.zeros(n + 2 * m + 1)
    for k, (u, v) in enumerate(edges):
        a[u, k] = 1
        a[v, k] = 1
        r1 = n + 2 * k
        a[r1, k] = 1
        a[r1, m + u] = -1
        lo[r1] = -np.inf
        r2 = n + 2 * k + 1
        a[r2, k] = 1
        a[r2, m + v] = -1
        lo[r2] = -np.inf
    for v in range(n):
        a[v, m + v] = -4
        a[n + 2 * m, m + v] = 1
    lo[n + 2 * m] = 5
    hi[n + 2 * m] = n
    res = milp(
        c=np.zeros(m + n),
        constraints=LinearConstraint(a.tocsc(), lo, hi),
        integrality=np.ones(m + n),
        bounds=Bounds(np.zeros(m + n), np.ones(m + n)),
        options={"presolve": True, "time_limit": tl},
    )
    if res.status == 2:
        return 0, None
    if res.status != 0 or res.x is None:
        raise RuntimeError(f"Unexpected HiGHS status {res.status}")
    xv = res.x
    h0 = [edges[k] for k in range(m) if xv[k] > 0.5]
    s0 = [v for v in range(n) if xv[m + v] > 0.5]
    core0 = sorted(e for e in h0 if e in cand_set)
    raw_len = len(core0)
    if not verify_four_regular_witness(n, base_set, cand_set, core0, s0, h0):
        raise RuntimeError("Stage-1 HiGHS witness failed combinatorial verification")
    if shrink and len(core0) > 1:
        vlist = sorted(set(s0) | {v for v in hub_verts if 0 <= v < n})
        v2i = {v: idx for idx, v in enumerate(vlist)}
        ns = len(vlist)
        core0_set = set(core0)
        sub_edges = [e for e in sorted(base_set | core0_set) if e[0] in v2i and e[1] in v2i]
        ms = len(sub_edges)
        a2 = lil_matrix((ns + 2 * ms + 1, ms + ns))
        lo2 = np.zeros(ns + 2 * ms + 1)
        hi2 = np.zeros(ns + 2 * ms + 1)
        c2 = np.zeros(ms + ns)
        for k, (u, v) in enumerate(sub_edges):
            iu, iv = v2i[u], v2i[v]
            a2[iu, k] = 1
            a2[iv, k] = 1
            r1 = ns + 2 * k
            a2[r1, k] = 1
            a2[r1, ms + iu] = -1
            lo2[r1] = -np.inf
            r2 = ns + 2 * k + 1
            a2[r2, k] = 1
            a2[r2, ms + iv] = -1
            lo2[r2] = -np.inf
            if (u, v) in core0_set:
                c2[k] = 100.0
        for idx in range(ns):
            a2[idx, ms + idx] = -4
            a2[ns + 2 * ms, ms + idx] = 1
            c2[ms + idx] = 1.0
        lo2[ns + 2 * ms] = 5
        hi2[ns + 2 * ms] = ns
        res2 = milp(
            c=c2,
            constraints=LinearConstraint(a2.tocsc(), lo2, hi2),
            integrality=np.ones(ms + ns),
            bounds=Bounds(np.zeros(ms + ns), np.ones(ms + ns)),
            options={"presolve": True, "time_limit": 2.5},
        )
        if res2.x is not None:
            xv2 = res2.x
            h1 = [sub_edges[k] for k in range(ms) if xv2[k] > 0.5]
            s1 = [vlist[idx] for idx in range(ns) if xv2[ms + idx] > 0.5]
            core1 = sorted(e for e in h1 if e in core0_set)
            if len(core1) < len(core0) and verify_four_regular_witness(n, base_set, cand_set, core1, s1, h1):
                core0, s0, h0 = core1, s1, h1
    return 1, {"core_chords": core0, "s_verts": s0, "h_edges": h0, "raw_len": raw_len}


def compute_cpsat_backoff_and_seed(
    base_seed: int, total_master_calls: int, consecutive_timeouts: int, cpsat_max_sec: float
) -> Tuple[int, float]:
    """Deterministic seed rotation and 2^c timeout cap escalation for identical-CLI checkpoint resume."""
    cur_seed = int(base_seed) + 104729 * int(total_master_calls)
    escalated_cap = float(cpsat_max_sec) * (2.0 ** min(int(consecutive_timeouts), 12))
    return cur_seed, escalated_cap


def _atomic_write_json(target_path: pathlib.Path, obj: Dict[str, Any]) -> None:
    target_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_e585_", suffix=".json", dir=str(target_path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(obj, fh, indent=2)
            fh.write(chr(10))
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, target_path)
    finally:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)


def run_benders_k13(
    data_path: pathlib.Path = DEFAULT_DATA_JSON,
    max_rounds: int = 10,
    budget_sec: float = 230.0,
    workers: int = 2,
    save_json_path: Optional[pathlib.Path] = None,
    target_k: int = 13,
    cpsat_max_sec: float = 600.0,
    base_seed: int = 1,
    subproblem_fn: Optional[Callable[[List[Edge]], Tuple[int, Optional[Dict[str, Any]]]]] = None,
) -> Dict[str, Any]:
    """Run global asymmetric k-chord Benders search on canonical T(21) over all 189 girth-5 B-chords."""
    if not HAS_ORTOOLS_CPSAT:
        raise RuntimeError("ortools is required for --benders-k13")
    from ortools.sat.python import cp_model
    dataset = json.loads(data_path.read_text(encoding="utf-8"))
    t21_g6 = dataset["canonical_chord_extensions"]["canonical_T21"]["graph6"]
    _, base_raw = dec_graph6(t21_g6)
    base_t21 = sorted(norm_edge(e) for e in base_raw)
    base_idx = {e: idx for idx, e in enumerate(base_t21)}
    orbits = canonical_t21_z7_orbits(base_t21)
    chords_189 = [c for orb in orbits for c in orb]
    c2i = {c: idx for idx, c in enumerate(chords_189)}
    vperms, cperms = canonical_t21_z7_perms(base_t21, chords_189)
    g2, g3, g4 = exact_t21_girth5_hyperedges(base_t21, chords_189)

    bank = dataset["t21_benders_witness_bank"]
    canon_orbits: Dict[Tuple[int, ...], Dict[str, Any]] = {}
    all_tr: set[frozenset[int]] = set()
    for rec in bank["undominated_canonical_cores"]:
        rep = tuple(int(i) for i in rec["core_indices"])
        canon_orbits[rep] = dict(rec)
        for t in range(7):
            cp = cperms[t]
            all_tr.add(frozenset(cp[i] for i in rep))
    undom_tr: List[frozenset[int]] = []
    for tr in sorted(all_tr, key=lambda s: (len(s), sorted(s))):
        if any(prev.issubset(tr) for prev in undom_tr):
            continue
        undom_tr.append(tr)

    prev_run = bank.get("benders_k13_run", {})
    all_rounds = [dict(r) for r in prev_run.get("rounds", [])]
    prev_elapsed = float(prev_run.get("elapsed_sec", 0.0))
    base_round_no = int(all_rounds[-1]["round"]) if all_rounds else 0
    total_master_calls = int(prev_run.get("total_master_calls", base_round_no))
    consecutive_timeouts = int(prev_run.get("consecutive_cpsat_timeouts", 0))
    timeout_events = [dict(ev) for ev in prev_run.get("timeout_events", [])]
    last_cpsat_seed = prev_run.get("last_cpsat_seed")

    adj_g2 = [set() for _ in range(189)]
    for u, v in g2:
        adj_g2[u].add(v)
        adj_g2[v].add(u)
    rem_g2 = set(g2)
    cliques: List[List[int]] = []
    while rem_g2:
        u, v = max(rem_g2, key=lambda e: len(adj_g2[e[0]] & adj_g2[e[1]]))
        clq = [u, v]
        for w in sorted(adj_g2[u] & adj_g2[v], key=lambda x: -len(adj_g2[x])):
            if all(w in adj_g2[x] for x in clq):
                clq.append(w)
        cliques.append(clq)
        for a in range(len(clq)):
            for b in range(a + 1, len(clq)):
                p = (clq[a], clq[b]) if clq[a] < clq[b] else (clq[b], clq[a])
                rem_g2.discard(p)

    model = cp_model.CpModel()
    z = [model.NewBoolVar(f"z{i}") for i in range(189)]
    model.Add(sum(z) == int(target_k))
    for t in range(1, 7):
        pi = cperms[t]
        eq = [model.NewConstant(1)] + [model.NewBoolVar(f"eq_{t}_{i+1}") for i in range(189)]
        for i in range(189):
            j = pi[i]
            if i == j:
                model.Add(eq[i + 1] == eq[i])
                continue
            model.Add(z[i] >= z[j]).OnlyEnforceIf(eq[i])
            model.Add(eq[i + 1] == 0).OnlyEnforceIf(eq[i].Not())
            model.Add(eq[i + 1] == 1).OnlyEnforceIf([eq[i], z[i], z[j]])
            model.Add(eq[i + 1] == 1).OnlyEnforceIf([eq[i], z[i].Not(), z[j].Not()])
            model.Add(eq[i + 1] == 0).OnlyEnforceIf([eq[i], z[i], z[j].Not()])

    for clq in cliques:
        model.AddAtMostOne([z[i] for i in clq])
    for i, j, k in g3:
        model.Add(z[i] + z[j] + z[k] <= 2)
    for i, j, k, l in g4:
        model.Add(z[i] + z[j] + z[k] + z[l] <= 3)
    active_cuts = set(undom_tr)
    for tr in undom_tr:
        model.Add(sum(z[i] for i in tr) <= len(tr) - 1)

    eval_sub = subproblem_fn or (lambda c_ch: extract_chord_core_highs(73, base_t21, c_ch, shrink=True, tl=90.0))

    def flush_ckpt(status_str: str, cum_el: float, consec: int, seed_val: Optional[int],
                   found_ch: Optional[List[Edge]] = None, found_g6: Optional[str] = None) -> None:
        tr_to_rep: Dict[frozenset[int], Tuple[int, ...]] = {}
        cur_all: set[frozenset[int]] = set()
        for rk in canon_orbits:
            for t_i in range(7):
                cp_i = cperms[t_i]
                tr_i = frozenset(cp_i[x] for x in rk)
                cur_all.add(tr_i)
                if tr_i not in tr_to_rep or len(rk) < len(tr_to_rep[tr_i]):
                    tr_to_rep[tr_i] = rk
        undom_out: List[frozenset[int]] = []
        for tr_i in sorted(cur_all, key=lambda s: (len(s), sorted(s))):
            if any(prev.issubset(tr_i) for prev in undom_out):
                continue
            undom_out.append(tr_i)
        undom_reps = sorted({tr_to_rep[tr_i] for tr_i in undom_out}, key=lambda r: (len(r), r))
        bank["cut_statistics"]["final_total_unique_z7_orbits"] = len(canon_orbits)
        bank["cut_statistics"]["final_undominated_z7_orbits"] = len(undom_reps)
        bank["cut_statistics"]["final_undominated_z7_cuts"] = len(undom_out)
        bank["cut_statistics"]["final_undominated_cut_size_dist"] = [
            [sz, cnt] for sz, cnt in sorted(Counter(len(x) for x in undom_out).items())
        ]
        bank["benders_k13_run"] = {
            "status": status_str,
            "elapsed_sec": round(float(cum_el), 2),
            "total_master_calls": int(total_master_calls),
            "consecutive_cpsat_timeouts": int(consec),
            "last_cpsat_seed": seed_val,
            "timeout_events": list(timeout_events),
            "rounds": list(all_rounds),
            "found_k13_chords": [list(e) for e in found_ch] if found_ch else None,
            "found_k13_g6": found_g6,
        }
        bank["undominated_canonical_cores"] = [canon_orbits[r] for r in undom_reps]
        if save_json_path is not None:
            _atomic_write_json(save_json_path, dataset)

    t0 = time.time()
    for step_idx in range(1, max_rounds + 1):
        rem_budget = budget_sec - (time.time() - t0)
        if rem_budget <= 0.0:
            break
        cum_round = (int(all_rounds[-1]["round"]) if all_rounds else 0) + 1
        total_master_calls += 1
        cur_seed, escalated_cap = compute_cpsat_backoff_and_seed(
            base_seed, total_master_calls, consecutive_timeouts, cpsat_max_sec
        )
        last_cpsat_seed = cur_seed
        cur_cap = min(escalated_cap, max(0.001, rem_budget))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = max(1, int(workers))
        solver.parameters.random_seed = cur_seed
        solver.parameters.max_time_in_seconds = cur_cap
        t_cp = time.time()
        st = solver.Solve(model)
        dt_cp = time.time() - t_cp
        cum_elapsed = prev_elapsed + (time.time() - t0)
        if st == cp_model.INFEASIBLE:
            status_str = f"PROVED_INFEASIBLE_K{int(target_k)}"
            flush_ckpt(status_str, cum_elapsed, 0, cur_seed)
            return bank["benders_k13_run"]
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            consecutive_timeouts += 1
            timeout_events.append({
                "round": cum_round,
                "master_call": total_master_calls,
                "cpsat_seed": cur_seed,
                "cpsat_cap_sec": round(cur_cap, 4),
                "cpsat_sec": round(dt_cp, 3),
                "consecutive_timeouts": consecutive_timeouts,
            })
            flush_ckpt(f"CPSAT_TIMEOUT_AT_ROUND_{cum_round}", cum_elapsed, consecutive_timeouts, cur_seed)
            rem_after = budget_sec - (time.time() - t0)
            _, next_cap = compute_cpsat_backoff_and_seed(
                base_seed, total_master_calls + 1, consecutive_timeouts, cpsat_max_sec
            )
            if step_idx < max_rounds and rem_after >= min(next_cap, max(0.05, float(cpsat_max_sec))):
                continue
            return bank["benders_k13_run"]

        consecutive_timeouts = 0
        cand_idx = [i for i in range(189) if solver.Value(z[i]) == 1]
        cand_chords = [chords_189[i] for i in cand_idx]
        t_hi = time.time()
        ans, payload = eval_sub(cand_chords)
        dt_hi = time.time() - t_hi
        cum_elapsed = prev_elapsed + (time.time() - t0)
        if ans == 0 or payload is None:
            g6_found = enc_graph6(73, base_t21 + cand_chords)
            flush_ckpt(f"FOUND_VALID_T21_PLUS_{int(target_k)}", cum_elapsed, 0, cur_seed, cand_chords, g6_found)
            return bank["benders_k13_run"]

        raw_idx = tuple(sorted(c2i[norm_edge(c)] for c in payload["core_chords"]))
        best_rep = raw_idx
        best_t = 0
        for t_i in range(1, 7):
            cp_i = cperms[t_i]
            cand_rep = tuple(sorted(cp_i[x] for x in raw_idx))
            if cand_rep < best_rep:
                best_rep = cand_rep
                best_t = t_i
        vp_best = vperms[best_t]
        base_set_t21 = set(base_t21)
        mask_int = 0
        for u, v in payload["h_edges"]:
            ne = norm_edge((vp_best[u], vp_best[v]))
            if ne in base_set_t21:
                mask_int |= 1 << base_idx[ne]
        rec_new = {
            "source_tag": f"benders_k{int(target_k)}_r{cum_round}",
            "raw_len": int(payload["raw_len"]),
            "core_len": len(best_rep),
            "s_len": len(payload["s_verts"]),
            "core_indices": list(best_rep),
            "base_mask_hex": format(mask_int, "080x"),
        }
        if best_rep not in canon_orbits:
            canon_orbits[best_rep] = rec_new
        added = 0
        for t_i in range(7):
            tr_i = frozenset(cperms[t_i][x] for x in best_rep)
            if tr_i not in active_cuts:
                active_cuts.add(tr_i)
                model.Add(sum(z[x] for x in tr_i) <= len(tr_i) - 1)
                added += 1
        all_rounds.append({
            "round": cum_round,
            "cpsat_seed": cur_seed,
            "cpsat_cap_sec": round(cur_cap, 3),
            "cpsat_sec": round(dt_cp, 3),
            "highs_sec": round(dt_hi, 3),
            "raw_core_len": int(payload["raw_len"]),
            "shrunk_core_len": len(best_rep),
            "new_z7_cuts_added": added,
        })
        flush_ckpt("IN_PROGRESS_CHECKPOINT", cum_elapsed, 0, cur_seed)

    cum_elapsed = prev_elapsed + (time.time() - t0)
    end_round = (int(all_rounds[-1]["round"]) if all_rounds else 0) + 1
    end_status = f"CPSAT_TIMEOUT_AT_ROUND_{end_round}" if consecutive_timeouts > 0 else "OPEN_BUDGET_REACHED"
    flush_ckpt(end_status, cum_elapsed, consecutive_timeouts, last_cpsat_seed)
    return bank["benders_k13_run"]


def main() -> None:
    ap = argparse.ArgumentParser(description="Erdos Problem 585 n=12..83 and T(21) Benders verifier")
    ap.add_argument("--data-json", type=pathlib.Path, default=DEFAULT_DATA_JSON)
    ap.add_argument("--milp", action="store_true", help="Run SciPy HiGHS 4-regular-free verification")
    ap.add_argument("--n-max", type=int, default=83, help="Maximum n to check under --milp")
    ap.add_argument("--benders-k13", action="store_true", help="Run global k >= 13 Benders rounds on T(21)")
    ap.add_argument("--benders-rounds", type=int, default=5)
    ap.add_argument("--benders-budget", type=float, default=180.0)
    ap.add_argument("--cpsat-max-sec", type=float, default=600.0)
    ap.add_argument("--cpsat-seed", type=int, default=1)
    ap.add_argument("--save-data-json", type=pathlib.Path, default=None)
    ap.add_argument("--workers", type=int, default=2)
    args = ap.parse_args()

    summary = audit_dataset_combinatorial(args.data_json)
    print(
        f"PASS_ERDOS585_COMBINATORIAL: n_rows={summary['distinct_n']} witnesses={summary['total_witnesses']} "
        f"gain_n12_80=+{summary['cum_gain_12_80']} benders_orbits={summary['canonical_benders_orbits']} "
        f"z7_cuts={summary['undominated_z7_cuts']}"
    )

    if args.milp:
        if check_tight_highs(*dec_graph6("D~{")) != 1 or check_tight_highs(*dec_graph6("D~w")) != 0:
            raise RuntimeError("HiGHS polarity self-test failed on K_5 / K_5-e")
        dataset = json.loads(args.data_json.read_text(encoding="utf-8"))
        checked = 0
        for row in dataset["lower_bounds_n12_83"]:
            if int(row["n"]) > args.n_max:
                continue
            for g6 in row["witnesses_graph6"]:
                n, edges = dec_graph6(g6)
                if check_tight_highs(n, edges) != 0:
                    raise RuntimeError(f"HiGHS found a 4-regular subgraph in witness at n={n}")
                checked += 1
        print(f"PASS_ERDOS585_HIGHS_MILP: verified_witnesses={checked} (n <= {args.n_max})")

    if args.benders_k13:
        res = run_benders_k13(
            data_path=args.data_json,
            max_rounds=args.benders_rounds,
            budget_sec=args.benders_budget,
            workers=args.workers,
            save_json_path=args.save_data_json,
            cpsat_max_sec=args.cpsat_max_sec,
            base_seed=args.cpsat_seed,
        )
        print(f"BENDERS_K13_STATUS: {res['status']} rounds={len(res['rounds'])}")


if __name__ == "__main__":
    main()
