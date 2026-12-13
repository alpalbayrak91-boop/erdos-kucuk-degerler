#!/usr/bin/env python3
"""
COI=0 Clean-Room Carbon Verifier and Absorbing-Subtree Ray-Bitmask Extender
through n = 26 (447,672,594 Unlabeled Free Trees) for Single-Chord Geodetic
Perturbation on Trees (IS-BLG-95FD2ED1, KONU-10-DISIPLINLERARASI-BILIM).

Python -O compliant: zero ast.Assert nodes, zero chr(36) symbols.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
import time
from collections import deque
from itertools import combinations
from typing import Dict, List, Tuple


EXPECTED_D2_3_26: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 1, 3, 16, 55, 189, 580, 1735,
    4952, 13896, 38156, 103783, 279657, 750459, 2007521, 5366550,
    14347122, 38404197, 102974654, 276719272,
)

EXPECTED_D1_ONLY_3_26: Tuple[int, ...] = (
    0, 0, 1, 4, 8, 20, 41, 87, 177, 360, 716, 1422,
    2786, 5420, 10469, 20082, 38293, 72604, 136979, 257202,
    480949, 895698, 1662229, 3074175,
)

EXPECTED_NODROP_3_26: Tuple[int, ...] = (
    1, 2, 2, 2, 3, 2, 3, 3, 3, 2, 5, 2,
    3, 4, 4, 2, 5, 2, 5, 4, 3, 2, 7, 3,
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def otter_a000081_a000055(max_n: int) -> Tuple[List[int], List[int]]:
    require(max_n >= 1, "max_n must be >= 1")
    a81 = [0] * (max_n + 1)
    a81[1] = 1
    for n in range(2, max_n + 1):
        acc = 0
        for j in range(1, n):
            div_sum = sum(d * a81[d] for d in range(1, j + 1) if j % d == 0)
            acc += div_sum * a81[n - j]
        require(acc % (n - 1) == 0, "Otter integrality check failed")
        a81[n] = acc // (n - 1)

    a55 = [0] * (max_n + 1)
    a55[0] = 1
    for n in range(1, max_n + 1):
        pair_sum = sum(a81[i] * a81[n - i] for i in range(1, n))
        even_term = a81[n // 2] if (n % 2 == 0) else 0
        a55[n] = a81[n] - (pair_sum - even_term) // 2
    return a81, a55


def nodrop_closed_form(n: int) -> int:
    require(n >= 3, "NoDrop closed form requires n >= 3")
    m = n - 1
    tau = sum(1 for d in range(1, m + 1) if m % d == 0)
    return tau - (1 if (m % 2 == 0) else 0)


def _tree_path_from_parent(u: int, v: int, par: List[int], dep: List[int]) -> List[int]:
    a, b = u, v
    pa: List[int] = []
    pb: List[int] = []
    while dep[a] > dep[b]:
        pa.append(a)
        a = par[a]
    while dep[b] > dep[a]:
        pb.append(b)
        b = par[b]
    while a != b:
        pa.append(a)
        pb.append(b)
        a = par[a]
        b = par[b]
    pa.append(a)
    pb.reverse()
    pa.extend(pb)
    return pa


def geodetic_number_bfs_setcover(adj: List[List[int]]) -> int:
    n = len(adj)
    dist: List[List[int]] = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = du
                    q.append(w)
        dist.append(d)

    intervals = [[0] * n for _ in range(n)]
    for u in range(n):
        du = dist[u]
        for v in range(u, n):
            dv = dist[v]
            duv = du[v]
            mask = 0
            for x in range(n):
                if du[x] + dv[x] == duv:
                    mask |= (1 << x)
            intervals[u][v] = mask
            intervals[v][u] = mask

    full_mask = (1 << n) - 1
    simplicial_leaves = [v for v in range(n) if len(adj[v]) == 1]
    candidates = [v for v in range(n) if len(adj[v]) > 1]

    base_mask = 0
    for idx, a in enumerate(simplicial_leaves):
        base_mask |= (1 << a)
        for b in simplicial_leaves[idx + 1:]:
            base_mask |= intervals[a][b]
    if simplicial_leaves and base_mask == full_mask:
        return len(simplicial_leaves)

    for k in range(1, len(candidates) + 1):
        for comb in combinations(candidates, k):
            m = base_mask
            chosen = simplicial_leaves + list(comb)
            for a in comb:
                m |= (1 << a)
                for b in chosen:
                    m |= intervals[a][b]
            if m == full_mask:
                return len(chosen)
    return n


def chord_delta_unicyclic(L: int, anchor_count: int, max_gap: int, leaf_endpoints: int) -> int:
    if anchor_count == 0:
        extra = 2 if (L % 2 == 0) else 3
    elif anchor_count == 1:
        extra = 1 if (L % 2 == 0) else 2
    else:
        extra = 1 if max_gap > (L // 2) else 0
    return extra - leaf_endpoints


def min_delta_g_all_chords_adj(adj: List[List[int]]) -> int:
    n = len(adj)
    deg = [len(a) for a in adj]
    adj_sets = [set(a) for a in adj]
    par = [-1] * n
    dep = [0] * n
    par[0] = 0
    q = [0]
    for u in q:
        for w in adj[u]:
            if par[w] == -1:
                par[w] = u
                dep[w] = dep[u] + 1
                q.append(w)

    min_dg = 99
    for u in range(n - 1):
        du1 = 1 if deg[u] == 1 else 0
        au = adj_sets[u]
        for v in range(u + 1, n):
            if v in au:
                continue
            dv1 = 1 if deg[v] == 1 else 0
            path = _tree_path_from_parent(u, v, par, dep)
            L = len(path)
            anchors = [
                idx for idx, nd in enumerate(path)
                if (deg[nd] + (1 if (nd == u or nd == v) else 0)) >= 3
            ]
            kA = len(anchors)
            max_gap = 0
            if kA >= 2:
                max_gap = L - anchors[-1] + anchors[0]
                for i in range(kA - 1):
                    g = anchors[i + 1] - anchors[i]
                    if g > max_gap:
                        max_gap = g
            dg = chord_delta_unicyclic(L, kA, max_gap, du1 + dv1)
            if dg < min_dg:
                min_dg = dg
                if min_dg == -2:
                    return -2
    return min_dg


def is_path_or_equilateral_spider_adj(adj: List[List[int]]) -> bool:
    n = len(adj)
    branches = [u for u in range(n) if len(adj[u]) >= 3]
    if len(branches) == 0:
        return True
    if len(branches) > 1:
        return False
    c = branches[0]
    d = len(adj[c])
    if (n - 1) % d != 0:
        return False
    target = (n - 1) // d
    for nb in adj[c]:
        prev = c
        curr = nb
        length = 1
        while len(adj[curr]) == 2:
            nxt = adj[curr][1] if adj[curr][0] == prev else adj[curr][0]
            prev = curr
            curr = nxt
            length += 1
        if len(adj[curr]) != 1 or length != target:
            return False
    return True


def run_absorbing_census(
    max_n: int = 26,
    raw_crosscheck_max_n: int = 16,
    bf_max_n: int = 9,
    adj_max_n: int = 12,
) -> Dict[str, object]:
    require(max_n >= 3, "max_n must be >= 3")
    t0 = time.perf_counter()
    max_m = max_n // 2
    a81, a55 = otter_a000081_a000055(max_n)
    _comb = math.comb

    sizes: List[int] = [1]
    children: List[Tuple[int, ...]] = [()]
    by_size: Dict[int, List[int]] = {1: [0]}
    for m in range(2, max_m + 1):
        ids_m: List[int] = []
        acc: List[int] = []

        def rec(rem: int, max_sz: int, min_pos: int) -> None:
            if rem == 0:
                tid = len(sizes)
                sizes.append(m)
                children.append(tuple(acc))
                ids_m.append(tid)
                return
            hi = rem if rem < max_sz else max_sz
            for s in range(hi, 0, -1):
                cand = by_size[s]
                st = min_pos if s == max_sz else 0
                for pos in range(st, len(cand)):
                    acc.append(cand[pos])
                    rec(rem - s, s, pos)
                    acc.pop()

        rec(m - 1, m - 1, 0)
        by_size[m] = ids_m
        require(len(ids_m) == a81[m], f"A000081 mismatch at m={m}")

    def materialize_rooted(tid: int, adj: List[List[int]]) -> int:
        r = len(adj)
        adj.append([])
        for cid in children[tid]:
            cr = materialize_rooted(cid, adj)
            adj[r].append(cr)
            adj[cr].append(r)
        return r

    nt = len(sizes)
    is_pp = [False] * nt
    int_d2 = [False] * nt
    ray_masks = [0] * nt
    ray_vocab: Dict[Tuple[bool, int, int, int, int, int], int] = {}
    ray_list: List[Tuple[bool, int, int, int, int, int]] = []

    for tid in range(nt):
        ch = children[tid]
        if len(ch) == 0 or (len(ch) == 1 and is_pp[ch[0]]):
            is_pp[tid] = True
        if any(int_d2[cid] for cid in ch):
            int_d2[tid] = True
            continue
        adj: List[List[int]] = []
        root = materialize_rooted(tid, adj)
        m = len(adj)
        deg = [len(adj[u]) + (1 if u == root else 0) for u in range(m)]
        par = [-1] * m
        dep = [0] * m
        par[root] = root
        q = [root]
        for u in q:
            for w in adj[u]:
                if par[w] == -1:
                    par[w] = u
                    dep[w] = dep[u] + 1
                    q.append(w)
        leaves = [u for u in range(m) if deg[u] == 1]
        hd2 = False
        for i in range(len(leaves)):
            if hd2:
                break
            u = leaves[i]
            for j in range(i + 1, len(leaves)):
                p = _tree_path_from_parent(u, leaves[j], par, dep)
                L = len(p)
                anc = [idx for idx in range(1, L - 1) if deg[p[idx]] >= 3]
                if len(anc) >= 2:
                    mg = L - anc[-1] + anc[0]
                    for k in range(len(anc) - 1):
                        df = anc[k + 1] - anc[k]
                        if df > mg:
                            mg = df
                    if mg <= (L // 2):
                        hd2 = True
                        break
        int_d2[tid] = hd2
        if not hd2:
            rmask = 0
            for lf in leaves:
                chain: List[int] = []
                cur = lf
                while True:
                    chain.append(cur)
                    if cur == root:
                        break
                    cur = par[cur]
                tot = len(chain)
                bp = [idx for idx, nd in enumerate(chain) if deg[nd] >= 3]
                if not bp:
                    rt = (False, 0, 0, 0, 0, tot)
                else:
                    gin = max([bp[k + 1] - bp[k] for k in range(len(bp) - 1)], default=0)
                    rt = (True, bp[0], bp[-1] - bp[0], gin, tot - bp[-1], tot)
                rid = ray_vocab.get(rt)
                if rid is None:
                    rid = len(ray_list)
                    ray_vocab[rt] = rid
                    ray_list.append(rt)
                rmask |= (1 << rid)
            ray_masks[tid] = rmask

    nr = len(ray_list)
    rk3_mask = [0] * nr
    rb2_mask = [0] * nr
    rb1_mask = [0] * nr
    for i in range(nr):
        hb1, a1, din1, gin1, h1, len1 = ray_list[i]
        for j in range(i, nr):
            hb2, a2, din2, gin2, h2, len2 = ray_list[j]
            if (not hb1) and (not hb2):
                continue
            if hb1 and (not hb2):
                D, G, ab = din1 + h1, max(gin1, h1), a1 + len2
                if 2 * G - D - 1 <= ab <= D - 1:
                    rk3_mask[i] |= (1 << j)
                    rk3_mask[j] |= (1 << i)
                if din1 > 0:
                    ab2 = a1 + h1 + len2
                    if 2 * gin1 - din1 - 1 <= ab2 <= din1 - 1:
                        rb2_mask[i] |= (1 << j)
                        rb2_mask[j] |= (1 << i)
                    if 2 * gin1 - din1 - 1 <= ab2 - 1 <= din1 - 1:
                        rb1_mask[i] |= (1 << j)
                        rb1_mask[j] |= (1 << i)
            elif (not hb1) and hb2:
                D, G, ab = din2 + h2, max(gin2, h2), len1 + a2
                if 2 * G - D - 1 <= ab <= D - 1:
                    rk3_mask[i] |= (1 << j)
                    rk3_mask[j] |= (1 << i)
                if din2 > 0:
                    ab2 = len1 + h2 + a2
                    if 2 * gin2 - din2 - 1 <= ab2 <= din2 - 1:
                        rb2_mask[i] |= (1 << j)
                        rb2_mask[j] |= (1 << i)
                    if 2 * gin2 - din2 - 1 <= ab2 - 1 <= din2 - 1:
                        rb1_mask[i] |= (1 << j)
                        rb1_mask[j] |= (1 << i)
            else:
                D, G, ab = din1 + h1 + h2 + din2, max(gin1, h1, h2, gin2), a1 + a2
                if 2 * G - D - 1 <= ab <= D - 1:
                    rk3_mask[i] |= (1 << j)
                    rk3_mask[j] |= (1 << i)
                gm2 = h1 + h2
                D2 = din1 + gm2 + din2
                G2 = max(gin1, gm2, gin2)
                if 2 * G2 - D2 - 1 <= ab <= D2 - 1:
                    rb2_mask[i] |= (1 << j)
                    rb2_mask[j] |= (1 << i)
                gm1 = h1 + h2 - 1
                D1 = din1 + gm1 + din2
                G1 = max(gin1, gm1, gin2)
                if 2 * G1 - D1 - 1 <= ab <= D1 - 1:
                    rb1_mask[i] |= (1 << j)
                    rb1_mask[j] |= (1 << i)

    def mask_to_trig(rm: int, table: List[int]) -> int:
        acc = 0
        tmp = rm
        while tmp:
            lsb = tmp & -tmp
            acc |= table[lsb.bit_length() - 1]
            tmp ^= lsb
        return acc

    c_pp: List[bool] = []
    c_rm: List[int] = []
    c_tk3: List[int] = []
    c_tb2: List[int] = []
    c_tb1: List[int] = []
    c_sk3: List[bool] = []
    c_mult: List[int] = []
    cls_by_sz: Dict[int, List[int]] = {s: [] for s in range(1, max_m + 1)}
    tid_to_cls = [-1] * nt
    for s in range(1, max_m + 1):
        mp: Dict[Tuple[bool, int], int] = {}
        for tid in by_size[s]:
            if int_d2[tid]:
                continue
            rm = ray_masks[tid]
            key = (is_pp[tid], rm)
            if key not in mp:
                cid = len(c_pp)
                mp[key] = cid
                tk3 = mask_to_trig(rm, rk3_mask)
                c_pp.append(is_pp[tid])
                c_rm.append(rm)
                c_tk3.append(tk3)
                c_tb2.append(mask_to_trig(rm, rb2_mask))
                c_tb1.append(mask_to_trig(rm, rb1_mask))
                c_sk3.append((rm & tk3) != 0)
                c_mult.append(1)
                cls_by_sz[s].append(cid)
                tid_to_cls[tid] = cid
            else:
                cid = mp[key]
                c_mult[cid] += 1
                tid_to_cls[tid] = cid

    bf_chords = 0
    tier2_trees = 0
    raw_trees = 0
    rows: List[Dict[str, int]] = []

    for n in range(3, max_n + 1):
        tn0 = time.perf_counter()
        no_d2 = 0
        nd_cnt = 0
        max_b = (n - 1) // 2

        if (n - 1) % 2 == 0:
            cands = cls_by_sz[(n - 1) // 2]
            for i in range(len(cands)):
                ci = cands[i]
                m1 = c_mult[ci]
                if (c_rm[ci] & c_tb2[ci]) == 0:
                    w = m1 * (m1 + 1) // 2
                    no_d2 += w
                    if c_pp[ci]:
                        nd_cnt += w
                for j in range(i + 1, len(cands)):
                    cj = cands[j]
                    if (c_rm[ci] & c_tb2[cj]) == 0:
                        w = m1 * c_mult[cj]
                        no_d2 += w
                        if c_pp[ci] and c_pp[cj]:
                            nd_cnt += w

        box = [0, 0]

        def dfs3(
            rem: int,
            max_sz: int,
            min_idx: int,
            tot_br: int,
            u_rmask: int,
            all_paths: bool,
            distinct_cls: int,
            cur_ways: int,
        ) -> None:
            if rem == 0:
                if tot_br >= 3:
                    box[0] += cur_ways
                    if all_paths and distinct_cls == 1:
                        box[1] += cur_ways
                return
            if tot_br + rem < 3:
                return
            hi = rem if rem < max_sz else max_sz
            for s in range(hi, 0, -1):
                cands = cls_by_sz[s]
                st = min_idx if s == max_sz else 0
                last_s1 = (s == 1)
                clen_m1 = len(cands) - 1
                for idx in range(st, len(cands)):
                    cid = cands[idx]
                    if (u_rmask & c_tk3[cid]) != 0:
                        continue
                    max_c = 1 if c_sk3[cid] else (rem // s)
                    min_c = rem if (last_s1 and idx == clen_m1) else 1
                    if min_c > max_c:
                        continue
                    mult = c_mult[cid]
                    n_rmask = u_rmask | c_rm[cid]
                    n_ap = all_paths and c_pp[cid]
                    for cnt in range(min_c, max_c + 1):
                        if tot_br + cnt + (rem - cnt * s) < 3:
                            continue
                        dfs3(
                            rem - cnt * s,
                            s,
                            idx + 1,
                            tot_br + cnt,
                            n_rmask,
                            n_ap,
                            distinct_cls + 1,
                            cur_ways * _comb(mult + cnt - 1, cnt),
                        )

        dfs3(n - 1, max_b, 0, 0, 0, True, 0, 1)
        no_d2 += box[0]
        nd_cnt += box[1]

        if n % 2 == 0:
            cands = cls_by_sz[n // 2]
            for i in range(len(cands)):
                ci = cands[i]
                m1 = c_mult[ci]
                if (c_rm[ci] & c_tb1[ci]) == 0:
                    w = m1 * (m1 + 1) // 2
                    no_d2 += w
                    if c_pp[ci]:
                        nd_cnt += w
                for j in range(i + 1, len(cands)):
                    cj = cands[j]
                    if (c_rm[ci] & c_tb1[cj]) == 0:
                        w = m1 * c_mult[cj]
                        no_d2 += w
                        if c_pp[ci] and c_pp[cj]:
                            nd_cnt += w

        d2 = a55[n] - no_d2
        d1 = no_d2 - nd_cnt
        require(nd_cnt == nodrop_closed_form(n), f"NoDrop formula mismatch at n={n}")

        if n <= raw_crosscheck_max_n:
            raw_box = [0, 0, 0, 0]
            ch_t: List[int] = []

            def verify_tree_adj(adj_t: List[List[int]], fast_cls: int) -> None:
                nonlocal bf_chords, tier2_trees
                tier2_trees += 1
                min_all = min_delta_g_all_chords_adj(adj_t)
                all_cls = -2 if min_all == -2 else (-1 if min_all == -1 else 0)
                require(all_cls == fast_cls, f"Tier-2 all-chords mismatch at n={n}")
                require(
                    (min_all >= 0) == is_path_or_equilateral_spider_adj(adj_t),
                    f"NoDrop spider characterization mismatch at n={n}",
                )
                if n <= bf_max_n:
                    g_tree = sum(1 for a in adj_t if len(a) == 1)
                    require(geodetic_number_bfs_setcover(adj_t) == g_tree, "Tree geodetic number != leaves")
                    min_bf = 99
                    for u0 in range(n - 1):
                        for v0 in range(u0 + 1, n):
                            if v0 in adj_t[u0]:
                                continue
                            adj_u = [a[:] for a in adj_t]
                            adj_u[u0].append(v0)
                            adj_u[v0].append(u0)
                            dg = geodetic_number_bfs_setcover(adj_u) - g_tree
                            require(dg in (-2, -1, 0, 1), f"Out-of-band Delta g={dg}")
                            bf_chords += 1
                            if dg < min_bf:
                                min_bf = dg
                    require(min_bf == min_all, f"Tier-1 BFS mismatch at n={n}")

            def gen_raw(
                rem: int,
                max_sz: int,
                min_pos: int,
                k_br: int,
                u_rm: int,
                hk3: bool,
                ap: bool,
                ft: int,
                aeq: bool,
            ) -> None:
                if rem == 0:
                    raw_box[0] += 1
                    if k_br == 2:
                        t1, t2 = ch_t[0], ch_t[1]
                        is_d2 = int_d2[t1] or int_d2[t2] or (
                            (c_rm[tid_to_cls[t1]] & c_tb2[tid_to_cls[t2]]) != 0
                        )
                        is_nd = is_pp[t1] and is_pp[t2]
                    else:
                        is_d2 = hk3
                        is_nd = ap and aeq
                    if is_d2:
                        raw_box[1] += 1
                        fcls = -2
                    elif is_nd:
                        raw_box[3] += 1
                        fcls = 0
                    else:
                        raw_box[2] += 1
                        fcls = -1
                    if n <= adj_max_n:
                        adj_t: List[List[int]] = [[]]
                        for tid0 in ch_t:
                            r0 = materialize_rooted(tid0, adj_t)
                            adj_t[0].append(r0)
                            adj_t[r0].append(0)
                        verify_tree_adj(adj_t, fcls)
                    return
                hi = rem if rem < max_sz else max_sz
                for s in range(hi, 0, -1):
                    cand = by_size[s]
                    st = min_pos if s == max_sz else 0
                    for pos in range(st, len(cand)):
                        tid = cand[pos]
                        if int_d2[tid]:
                            nk3 = True
                            nrm = u_rm
                        else:
                            ct = tid_to_cls[tid]
                            nk3 = hk3 or ((u_rm & c_tk3[ct]) != 0)
                            nrm = u_rm | c_rm[ct]
                        nft = tid if k_br == 0 else ft
                        ch_t.append(tid)
                        gen_raw(rem - s, s, pos, k_br + 1, nrm, nk3, ap and is_pp[tid], nft, aeq and (tid == nft))
                        ch_t.pop()

            gen_raw(n - 1, max_b, 0, 0, 0, False, True, -1, True)
            if n % 2 == 0:
                cand = by_size[n // 2]
                for i in range(len(cand)):
                    t1 = cand[i]
                    for j in range(i, len(cand)):
                        t2 = cand[j]
                        raw_box[0] += 1
                        is_d2 = int_d2[t1] or int_d2[t2] or (
                            (c_rm[tid_to_cls[t1]] & c_tb1[tid_to_cls[t2]]) != 0
                        )
                        is_nd = is_pp[t1] and is_pp[t2]
                        if is_d2:
                            raw_box[1] += 1
                            fcls = -2
                        elif is_nd:
                            raw_box[3] += 1
                            fcls = 0
                        else:
                            raw_box[2] += 1
                            fcls = -1
                        if n <= adj_max_n:
                            adj_t = []
                            r1 = materialize_rooted(t1, adj_t)
                            r2 = materialize_rooted(t2, adj_t)
                            adj_t[r1].append(r2)
                            adj_t[r2].append(r1)
                            verify_tree_adj(adj_t, fcls)

            raw_trees += raw_box[0]
            require(raw_box == [a55[n], d2, d1, nd_cnt], f"Raw vs Absorbing-DP mismatch at n={n}: {raw_box}")

        if n <= 26:
            idx26 = n - 3
            require(d2 == EXPECTED_D2_3_26[idx26], f"Expected D_2 mismatch at n={n}: {d2}")
            require(d1 == EXPECTED_D1_ONLY_3_26[idx26], f"Expected D_1_only mismatch at n={n}: {d1}")
            require(nd_cnt == EXPECTED_NODROP_3_26[idx26], f"Expected NoDrop mismatch at n={n}: {nd_cnt}")

        rows.append({
            "n": n,
            "A000055": a55[n],
            "D_2": d2,
            "D_1_only": d1,
            "NoDrop": nd_cnt,
            "elapsed_ms": int(round((time.perf_counter() - tn0) * 1000)),
        })

    result: Dict[str, object] = {
        "max_n": max_n,
        "rooted_catalog_size": nt,
        "non_absorbing_rooted_trees": sum(1 for x in int_d2 if not x),
        "distinct_ray_vocabulary": nr,
        "signature_equivalence_classes": len(c_pp),
        "bf_chords_checked": bf_chords,
        "tier2_trees_checked": tier2_trees,
        "raw_trees_crosschecked": raw_trees,
        "total_free_trees_classified": sum(r["A000055"] for r in rows),
        "D_2_3_max": [r["D_2"] for r in rows],
        "D_1_only_3_max": [r["D_1_only"] for r in rows],
        "NoDrop_3_max": [r["NoDrop"] for r in rows],
        "rows": rows,
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
    }
    canonical = json.dumps(
        {
            "D_2": result["D_2_3_max"],
            "D_1_only": result["D_1_only_3_max"],
            "NoDrop": result["NoDrop_3_max"],
        },
        sort_keys=True,
    )
    result["terms_sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="Absorbing-Subtree Carbon verifier through n=26")
    parser.add_argument("--max-n", type=int, default=26)
    parser.add_argument("--raw-max-n", type=int, default=16)
    parser.add_argument("--bf-max-n", type=int, default=9)
    parser.add_argument("--adj-max-n", type=int, default=12)
    args = parser.parse_args()
    res = run_absorbing_census(
        max_n=args.max_n,
        raw_crosscheck_max_n=args.raw_max_n,
        bf_max_n=args.bf_max_n,
        adj_max_n=args.adj_max_n,
    )
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
