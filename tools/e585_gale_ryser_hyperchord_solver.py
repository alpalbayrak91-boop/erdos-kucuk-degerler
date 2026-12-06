#!/usr/bin/env python3
"""Erdos Problem 585 — 5-Mode Heterogeneous 2-Hub Gale-Ryser Exact Solver & Type-I/II Hyper-Chord Analyzer.

Package: DALGA-E585-120605-fsporkulub (IS-E585-ARAMA-01, Cost: 0.0000 USD)
Implements in pure Python 3 the exact algorithmic reductions formalized in
`formal/Erdos585TwoHubGaleRyserAndHyperChordSoundness.lean`:
1. Exact `graph6` codec for `0 <= n <= 62`.
2. Fast bitmask `K_5` (common-hub triangle) and `K_{2,2,2}` (common-hub 4-cycle) detectors.
3. Exact 5-mode heterogeneous 2-Hub Gale-Ryser bitmask + slack-tightening solver
   `has_4reg_two_hub_gale_ryser(n, edges)` returning `(has_4reg, S_vertices, H_edges)` with
   self-certifying 4-regularity check on every witness.
4. Algebraic Type-I mixed `(k = 3, k = 2)` hyper-chord builder over Generalized Petersen `GP(m, k)`.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from typing import Iterable, List, Optional, Sequence, Tuple

Edge = Tuple[int, int]


def decode_graph6(g6: str) -> Tuple[int, List[Edge]]:
    s = "".join(ch for ch in g6.strip() if ord(ch) > 32)
    if not s:
        raise ValueError("Empty graph6 string")
    if ord(s[0]) == 126:
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
        idx = 4
    else:
        n = ord(s[0]) - 63
        idx = 1
    bits: List[int] = []
    for ch in s[idx:]:
        val = ord(ch) - 63
        for k in range(5, -1, -1):
            bits.append((val >> k) & 1)
    edges: List[Edge] = []
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if pos < len(bits) and bits[pos]:
                edges.append((i, j))
            pos += 1
    return n, edges


def encode_graph6(n: int, edges: Iterable[Edge]) -> str:
    if not (0 <= n <= 62):
        raise ValueError("encode_graph6 supports 0 <= n <= 62")
    eset = {(min(u, v), max(u, v)) for u, v in edges if u != v}
    bits = [1 if (i, j) in eset else 0 for j in range(1, n) for i in range(j)]
    while len(bits) % 6 != 0:
        bits.append(0)
    header = chr(n + 63)
    body = "".join(
        chr(sum(bits[idx + k] << (5 - k) for k in range(6)) + 63)
        for idx in range(0, len(bits), 6)
    )
    return header + body


def is_valid_four_regular_witness(
    n: int, graph_edges: Iterable[Edge], s_verts: Sequence[int], h_edges: Sequence[Edge]
) -> bool:
    if len(s_verts) < 5 or len(set(s_verts)) != len(s_verts):
        return False
    gset = {(min(u, v), max(u, v)) for u, v in graph_edges if u != v}
    sset = set(s_verts)
    if any(v < 0 or v >= n for v in sset):
        return False
    deg = {v: 0 for v in sset}
    seen = set()
    for u, v in h_edges:
        e = (min(u, v), max(u, v))
        if u == v or e in seen or e not in gset or u not in sset or v not in sset:
            return False
        seen.add(e)
        deg[u] += 1
        deg[v] += 1
    return all(d == 4 for d in deg.values())


def two_hub_gale_ryser_realizable(n2: int, a1: int, a2: int, a12: int, k: int) -> Optional[Tuple[int, int]]:
    """Exact constructive split matching `two_hub_gale_ryser_iff` in Lean 4."""
    if 2 * n2 + a1 + a2 + a12 != 2 * k:
        return None
    if n2 + a1 > k or n2 + a2 > k:
        return None
    s1 = k - (n2 + a1)
    s2 = k - (n2 + a2)
    assert s1 >= 0 and s2 >= 0 and s1 + s2 == a12
    return s1, s2


def check_common_hub_girth5(
    n: int, edges: Iterable[Edge], u1: int, u2: int
) -> Optional[Tuple[List[int], List[Edge]]]:
    """Detects `K_5` (triangle in `N(u1) & N(u2)` when `u1-u2 in E`) or `K_{2,2,2}` (`C_4` in `N(u1) & N(u2)`)."""
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    common = adj[u1] & adj[u2]
    hub_edge = bool((adj[u1] >> u2) & 1)
    verts: List[int] = []
    m = common
    while m:
        lsb = m & -m
        verts.append(lsb.bit_length() - 1)
        m ^= lsb
    for i, a in enumerate(verts):
        na = adj[a] & common
        for b in verts[i + 1 :]:
            cab = na & adj[b]
            if hub_edge and ((adj[a] >> b) & 1) and cab:
                c = (cab & -cab).bit_length() - 1
                s5 = sorted([u1, u2, a, b, c])
                he = [(x, y) for idx_x, x in enumerate(s5) for y in s5[idx_x + 1 :]]
                return s5, he
            if cab.bit_count() >= 2:
                lsb1 = cab & -cab
                c = lsb1.bit_length() - 1
                cab2 = cab ^ lsb1
                d = (cab2 & -cab2).bit_length() - 1
                s6 = sorted([u1, u2, a, b, c, d])
                cyc = [(a, c), (c, b), (b, d), (d, a)]
                he = [(min(x, y), max(x, y)) for x, y in cyc]
                for p in (a, b, c, d):
                    he.append((min(u1, p), max(u1, p)))
                    he.append((min(u2, p), max(u2, p)))
                return s6, he
    return None


def has_4reg_two_hub_gale_ryser(
    n: int, edges: Sequence[Edge]
) -> Tuple[bool, List[int], List[Edge]]:
    """100% exact 5-mode heterogeneous 2-Hub Gale-Ryser solver for `0 <= n <= 64`."""
    if n < 5:
        return False, [], []
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    order = sorted(range(n), key=lambda v: -adj[v].bit_count())
    u1, u2 = order[0], order[1]

    fast_hit = check_common_hub_girth5(n, edges, u1, u2)
    if fast_hit is not None:
        s_verts, h_edges = fast_hit
        assert is_valid_four_regular_witness(n, edges, s_verts, h_edges)
        return True, s_verts, h_edges

    orig_v = [v for v in range(n) if v not in (u1, u2)]
    m_v = len(orig_v)
    map_to = {v: rv for rv, v in enumerate(orig_v)}
    adj_r = [0] * m_v
    for rv, v in enumerate(orig_v):
        nb = adj[v]
        mask = 0
        while nb:
            lsb = nb & -nb
            w = lsb.bit_length() - 1
            nb ^= lsb
            if w in map_to:
                mask |= 1 << map_to[w]
        adj_r[rv] = mask

    u1u2 = bool((adj[u1] >> u2) & 1)
    all_v = (1 << m_v) - 1

    for md in (3, 4, 1, 2, 0):
        if md == 3 and not u1u2:
            continue
        k_hub = 0 if md == 0 else (3 if md == 3 else 4)
        total_def_req = 0 if md == 0 else (4 if md <= 2 else (6 if md == 3 else 8))
        c1 = [1 if (md == 1 or md >= 3) and ((adj[u1] >> orig_v[rv]) & 1) else 0 for rv in range(m_v)]
        c2 = [1 if (md == 2 or md >= 3) and ((adj[u2] >> orig_v[rv]) & 1) else 0 for rv in range(m_v)]
        csum = [c1[rv] + c2[rv] for rv in range(m_v)]

        def prop(
            in_s: int, out_s: int, deg: List[int], avail: List[int], used_r: List[int], dirty: int
        ) -> Optional[Tuple[int, int]]:
            while True:
                while dirty:
                    lsb = dirty & -dirty
                    v = lsb.bit_length() - 1
                    dirty ^= lsb
                    av = avail[v]
                    rem = av.bit_count()
                    min_deg_v = 4 - csum[v]
                    if (out_s >> v) & 1:
                        if deg[v] > 0:
                            return None
                        if av:
                            avail[v] = 0
                            t = av
                            while t:
                                b = t & -t
                                w = b.bit_length() - 1
                                t ^= b
                                avail[w] &= ~(1 << v)
                                dirty |= 1 << w
                    elif (in_s >> v) & 1:
                        if deg[v] > 4 or deg[v] + rem < min_deg_v:
                            return None
                        if deg[v] == 4 and av:
                            avail[v] = 0
                            t = av
                            while t:
                                b = t & -t
                                w = b.bit_length() - 1
                                t ^= b
                                avail[w] &= ~(1 << v)
                                dirty |= 1 << w
                        elif rem > 0 and deg[v] + rem == min_deg_v:
                            avail[v] = 0
                            deg[v] += rem
                            used_r[v] |= av
                            t = av
                            while t:
                                b = t & -t
                                w = b.bit_length() - 1
                                t ^= b
                                if (out_s >> w) & 1:
                                    return None
                                avail[w] &= ~(1 << v)
                                used_r[w] |= 1 << v
                                deg[w] += 1
                                if deg[w] > 4:
                                    return None
                                in_s |= 1 << w
                                dirty |= 1 << w
                    else:
                        if rem < min_deg_v:
                            out_s |= 1 << v
                            if av:
                                avail[v] = 0
                                t = av
                                while t:
                                    b = t & -t
                                    w = b.bit_length() - 1
                                    t ^= b
                                    avail[w] &= ~(1 << v)
                                    dirty |= 1 << w

                min_pos_def = 0
                closed_def = 0
                n2_lb = 0
                a1_lb = 0
                a2_lb = 0
                m = in_s
                while m:
                    b = m & -m
                    v = b.bit_length() - 1
                    m ^= b
                    rem = avail[v].bit_count()
                    lb = 4 - min(4, deg[v] + rem)
                    min_pos_def += lb
                    if rem == 0:
                        closed_def += lb
                    if lb == 2:
                        n2_lb += 1
                    elif lb == 1:
                        if c1[v] and not c2[v]:
                            a1_lb += 1
                        elif not c1[v] and c2[v]:
                            a2_lb += 1
                if min_pos_def > total_def_req or closed_def > total_def_req:
                    return None
                if md >= 3 and (n2_lb + a1_lb > k_hub or n2_lb + a2_lb > k_hub):
                    return None

                rem_slack = total_def_req - min_pos_def
                undec = all_v & ~in_s & ~out_s
                while undec:
                    b = undec & -undec
                    z = b.bit_length() - 1
                    undec ^= b
                    lb_z = max(0, 4 - avail[z].bit_count())
                    kill = lb_z > rem_slack
                    if not kill and md >= 3 and lb_z == 2:
                        if n2_lb + 1 + a1_lb > k_hub or n2_lb + 1 + a2_lb > k_hub:
                            kill = True
                    if kill:
                        out_s |= 1 << z
                        dirty |= 1 << z

                m = in_s
                while m:
                    b = m & -m
                    v = b.bit_length() - 1
                    m ^= b
                    av = avail[v]
                    if not av:
                        continue
                    rem = av.bit_count()
                    lb = max(0, 4 - (deg[v] + rem))
                    ub_def = min(csum[v], lb + rem_slack)
                    if md >= 3 and ub_def == 2 and lb < 2:
                        if n2_lb + 1 + a1_lb > k_hub or n2_lb + 1 + a2_lb > k_hub:
                            ub_def = 1
                    req_deg = 4 - ub_def
                    if deg[v] + rem < req_deg:
                        return None
                    if deg[v] + rem == req_deg:
                        avail[v] = 0
                        deg[v] += rem
                        used_r[v] |= av
                        t = av
                        while t:
                            bw = t & -t
                            w = bw.bit_length() - 1
                            t ^= bw
                            if (out_s >> w) & 1:
                                return None
                            avail[w] &= ~(1 << v)
                            used_r[w] |= 1 << v
                            deg[w] += 1
                            if deg[w] > 4:
                                return None
                            in_s |= 1 << w
                            dirty |= 1 << w
                if not dirty:
                    break
            return in_s, out_s

        def build_witness(in_s: int, deg: List[int], used_r: List[int]) -> Optional[Tuple[List[int], List[Edge]]]:
            if md == 0 and in_s == 0:
                return None
            sum_def = 0
            v_d2: List[int] = []
            v_a1: List[int] = []
            v_a2: List[int] = []
            v_a12: List[int] = []
            m = in_s
            while m:
                b = m & -m
                v = b.bit_length() - 1
                m ^= b
                df = 4 - deg[v]
                if df < 0 or df > csum[v]:
                    return None
                sum_def += df
                if df == 2:
                    v_d2.append(v)
                elif df == 1:
                    if c1[v] and c2[v]:
                        v_a12.append(v)
                    elif c1[v]:
                        v_a1.append(v)
                    else:
                        v_a2.append(v)
            if sum_def != total_def_req:
                return None
            if md >= 3 and two_hub_gale_ryser_realizable(len(v_d2), len(v_a1), len(v_a2), len(v_a12), k_hub) is None:
                return None

            s_set = set()
            h_edges: List[Edge] = []
            m = in_s
            while m:
                b = m & -m
                rv = b.bit_length() - 1
                m ^= b
                ov = orig_v[rv]
                s_set.add(ov)
                ur = used_r[rv]
                while ur:
                    bw = ur & -ur
                    rw = bw.bit_length() - 1
                    ur ^= bw
                    ow = orig_v[rw]
                    if ov < ow:
                        h_edges.append((ov, ow))

            def link(a: int, b: int) -> None:
                s_set.add(a)
                s_set.add(b)
                h_edges.append((min(a, b), max(a, b)))

            if md == 1:
                for rv in v_a1 + v_a12:
                    link(u1, orig_v[rv])
            elif md == 2:
                for rv in v_a2 + v_a12:
                    link(u2, orig_v[rv])
            elif md >= 3:
                if md == 3:
                    link(u1, u2)
                for rv in v_d2:
                    link(u1, orig_v[rv])
                    link(u2, orig_v[rv])
                for rv in v_a1:
                    link(u1, orig_v[rv])
                for rv in v_a2:
                    link(u2, orig_v[rv])
                split = two_hub_gale_ryser_realizable(len(v_d2), len(v_a1), len(v_a2), len(v_a12), k_hub)
                assert split is not None
                s1, _ = split
                for idx_v, rv in enumerate(v_a12):
                    link(u1 if idx_v < s1 else u2, orig_v[rv])
            return sorted(s_set), h_edges

        def dfs(
            in_s: int, out_s: int, deg: List[int], avail: List[int], used_r: List[int], dirty: int
        ) -> Optional[Tuple[List[int], List[Edge]]]:
            while True:
                pr = prop(in_s, out_s, deg, avail, used_r, dirty)
                if pr is None:
                    return None
                in_s, out_s = pr
                best_v = -1
                best_rem = 999
                m = in_s
                while m:
                    b = m & -m
                    v = b.bit_length() - 1
                    m ^= b
                    if avail[v]:
                        r = avail[v].bit_count()
                        if r < best_rem:
                            best_rem = r
                            best_v = v
                            if r == 1:
                                break
                if best_v != -1:
                    av = avail[best_v]
                    best_w = -1
                    best_sc = 9999
                    t = av
                    while t:
                        bw = t & -t
                        w = bw.bit_length() - 1
                        t ^= bw
                        sc = (0 if ((in_s >> w) & 1) else 100) + avail[w].bit_count()
                        if sc < best_sc:
                            best_sc = sc
                            best_w = w
                    if deg[best_v] < 4 and deg[best_w] < 4 and not ((out_s >> best_w) & 1):
                        deg2 = deg[:]
                        avail2 = avail[:]
                        used2 = used_r[:]
                        avail2[best_v] &= ~(1 << best_w)
                        avail2[best_w] &= ~(1 << best_v)
                        used2[best_v] |= 1 << best_w
                        used2[best_w] |= 1 << best_v
                        deg2[best_v] += 1
                        deg2[best_w] += 1
                        res = dfs(in_s | (1 << best_w), out_s, deg2, avail2, used2, (1 << best_v) | (1 << best_w))
                        if res is not None:
                            return res
                    avail[best_v] &= ~(1 << best_w)
                    avail[best_w] &= ~(1 << best_v)
                    dirty = (1 << best_v) | (1 << best_w)
                    continue

                wit = build_witness(in_s, deg, used_r)
                if wit is not None:
                    return wit
                undec = all_v & ~in_s & ~out_s
                if not undec:
                    return None
                piv = -1
                best_d = -1
                cm = undec
                while cm:
                    b = cm & -cm
                    v = b.bit_length() - 1
                    cm ^= b
                    d = avail[v].bit_count()
                    if d > best_d:
                        best_d = d
                        piv = v
                res = dfs(in_s | (1 << piv), out_s, deg[:], avail[:], used_r[:], 1 << piv)
                if res is not None:
                    return res
                out_s |= 1 << piv
                dirty = 1 << piv

        ans = dfs(0, 0, [0] * m_v, adj_r[:], [0] * m_v, all_v)
        if ans is not None:
            s_verts, h_edges = ans
            assert is_valid_four_regular_witness(n, edges, s_verts, h_edges)
            return True, s_verts, h_edges

    return False, [], []


def build_type1_hyperchord_gp(
    m: int,
    k: int,
    blocks_a3: Sequence[Tuple[int, int, int]],
    blocks_a2: Sequence[Tuple[int, int]],
    extra_b_chords: Sequence[Edge] = (),
) -> Tuple[int, List[Edge]]:
    """Constructs a Type-I mixed hyper-chord graph over Generalized Petersen `GP(m, k)` (`|B| = 2*m`)."""
    b = 2 * m
    a3 = len(blocks_a3)
    a2 = len(blocks_a2)
    n = a3 + a2 + b + 3
    u1, u2, w = n - 3, n - 2, n - 1
    edges = {(u1, u2), (u1, w)}
    for v in range(b + a3 + a2):
        edges.add((v, u1))
        edges.add((v, u2))
    for i in range(m):
        edges.add((min(i, (i + 1) % m), max(i, (i + 1) % m)))
        edges.add((i, m + i))
        u, v = m + i, m + ((i + k) % m)
        edges.add((min(u, v), max(u, v)))
    for u, v in extra_b_chords:
        if u != v:
            edges.add((min(u, v), max(u, v)))
    for idx, tri in enumerate(blocks_a3):
        av = b + idx
        edges.add((av, w))
        for bv in tri:
            edges.add((bv, av))
    for idx, pair in enumerate(blocks_a2):
        av = b + a3 + idx
        edges.add((av, w))
        for bv in pair:
            edges.add((bv, av))
    return n, sorted(edges)


def cross_verify_with_dort_duzenli(g6: str, script_path: Optional[Path] = None) -> Tuple[bool, str]:
    if script_path is None:
        script_path = Path("/home/alp/workspace/agent-hub/projects/e585/dort_duzenli.py")
    proc = subprocess.run(
        [sys.executable, str(script_path)],
        input=g6.strip() + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    out = proc.stdout.strip()
    return "four_regular_subgraph=0" in out, out


if __name__ == "__main__":
    for sample in ("D~{", "D~w"):
        nv, es = decode_graph6(sample)
        has4, sv, _ = has_4reg_two_hub_gale_ryser(nv, es)
        print(f"{sample}: n={nv} m={len(es)} four_regular_subgraph={int(has4)} S={sv}")
