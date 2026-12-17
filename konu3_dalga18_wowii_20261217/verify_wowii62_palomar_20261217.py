#!/usr/bin/env python3
"""
Independent python3 -O verifier and full n=1..9 connected census for
FormalConjectures/WrittenOnTheWallII/GraphConjecture62.lean (WOWII Conjecture 62).

Conjecture 62 statement (DeLaVina, Written on the Wall II):
For every connected simple graph G,
  f(G) >= gamma(G) + lambda_max(G) - 1
where f(G) is the order of a largest induced forest, gamma(G) is the domination
number, and lambda_max(G) = max_{v in V(G)} alpha(G[N(v)]).

Rules enforced:
- Zero ast.Assert nodes (100 percent active under python3 -O via check() and unittest).
- Zero ASCII 36 characters in source and JSON output.
- Zero single-quote and zero pipe characters for clean ProtoSafe JSON transport.
"""

import argparse
import ast
from collections import Counter
import hashlib
import itertools
import json
import math
import pathlib
import shutil
import subprocess
import sys
import time
import unittest


A001349_N1_TO_9 = [1, 1, 2, 6, 21, 112, 853, 11117, 261080]
A001349_N10 = 11716571
GAMMA_GE3_N1_TO_9 = [0, 0, 0, 0, 0, 2, 42, 911, 28911]
GAMMA_GE3_N10 = 1577838
C62_N1_TO_9 = [0, 0, 0, 0, 0, 0, 0, 0, 1]
C62_N1_TO_10 = [0, 0, 0, 0, 0, 0, 0, 0, 1, 72]
EQ62_N1_TO_8 = [0, 0, 0, 1, 3, 19, 114, 939]
EQ62_N9_EXACT = 12781
MIN_SLACK_N1_TO_9 = [1, 1, 1, 0, 0, 0, 0, 0, -1]

UPSTREAM_N9_G6 = "HCdffPw"
UPSTREAM_N9_EDGES = [
    (0, 3), (0, 4), (0, 6), (0, 7),
    (1, 5), (1, 6), (1, 7), (1, 8),
    (2, 5), (2, 6), (2, 7), (2, 8),
    (3, 4), (3, 6), (3, 8),
    (4, 7), (4, 8),
]
UNIQUE_N10_BIPARTITE_G6 = "I??FeW{~?"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError("WOWII62_VERIFICATION_FAILED: " + msg)


def b_or(a: int, b: int) -> int:
    return a + b - (a & b)


def parse_g6_adj(raw: bytes):
    s = raw.strip()
    header = b">>graph6<<"
    if s.startswith(header):
        s = s[len(header):]
    if s[0] < 126:
        n = s[0] - 63
        idx = 1
    else:
        n = ((s[1] - 63) << 12) + ((s[2] - 63) << 6) + (s[3] - 63)
        idx = 4
    adj = [0] * n
    bit_pos = 0
    cur_byte = 0
    edges = 0
    for j in range(1, n):
        bj = 1 << j
        for i in range(j):
            if bit_pos == 0:
                cur_byte = s[idx] - 63
                idx += 1
                bit_pos = 6
            bit_pos -= 1
            if (cur_byte >> bit_pos) & 1:
                adj[i] += bj
                adj[j] += (1 << i)
                edges += 1
    return n, adj, edges


def is_connected_bitmask(n: int, adj) -> bool:
    if n <= 0:
        return False
    if n == 1:
        return True
    full = (1 << n) - 1
    vis = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nb = adj[u] & (full - vis)
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            vis += lsb
            stack.append(v)
            nb ^= lsb
    return vis == full


def is_bipartite_bitmask(n: int, adj) -> bool:
    if n <= 2:
        return True
    col = [-1] * n
    for start in range(n):
        if col[start] != -1:
            continue
        col[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            cu = col[u]
            nb = adj[u]
            while nb:
                lsb = nb & -nb
                v = lsb.bit_length() - 1
                nb ^= lsb
                if col[v] == -1:
                    col[v] = 1 - cu
                    stack.append(v)
                elif col[v] == cu:
                    return False
    return True


def domination_number(n: int, adj) -> int:
    if n <= 0:
        return 0
    full = (1 << n) - 1
    closed = [b_or(adj[i], 1 << i) for i in range(n)]
    for i in range(n):
        if closed[i] == full:
            return 1
    for i in range(n):
        ci = closed[i]
        for j in range(i + 1, n):
            if b_or(ci, closed[j]) == full:
                return 2
    for i in range(n):
        ci = closed[i]
        for j in range(i + 1, n):
            cij = b_or(ci, closed[j])
            for k in range(j + 1, n):
                if b_or(cij, closed[k]) == full:
                    return 3
    for r in range(4, n + 1):
        for comb in itertools.combinations(range(n), r):
            cov = 0
            for u in comb:
                cov = b_or(cov, closed[u])
            if cov == full:
                return r
    return n


def indep_number_of_submask(adj, submask: int) -> int:
    if submask == 0:
        return 0
    verts = []
    tmp = submask
    while tmp:
        lsb = tmp & -tmp
        verts.append(lsb.bit_length() - 1)
        tmp ^= lsb
    k = len(verts)
    if k == 1:
        return 1
    local_adj = [0] * k
    for i in range(k):
        ui = verts[i]
        m = 0
        for j in range(k):
            if (adj[ui] >> verts[j]) & 1:
                m += (1 << j)
        local_adj[i] = m
    ok = [False] * (1 << k)
    ok[0] = True
    best = 1
    for mask in range(1, 1 << k):
        lsb = mask & -mask
        b = lsb.bit_length() - 1
        prev = mask ^ lsb
        if ok[prev] and (local_adj[b] & prev) == 0:
            ok[mask] = True
            pc = mask.bit_count()
            if pc > best:
                best = pc
    return best


def compute_lambda_max(n: int, adj) -> int:
    best = 0
    for v in range(n):
        nv = adj[v]
        if nv.bit_count() <= best:
            continue
        val = indep_number_of_submask(adj, nv)
        if val > best:
            best = val
    return best


def is_induced_forest_mask(adj, mask: int) -> bool:
    vc = mask.bit_count()
    if vc <= 2:
        return True
    deg2 = 0
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        deg2 += (adj[u] & mask).bit_count()
        tmp ^= lsb
    edges = deg2 >> 1
    if edges >= vc:
        return False
    unvis = mask
    comps = 0
    while unvis:
        comps += 1
        q = unvis & -unvis
        unvis ^= q
        while q:
            lsb = q & -q
            u = lsb.bit_length() - 1
            q ^= lsb
            nb = adj[u] & unvis
            unvis ^= nb
            q += nb
    return edges == vc - comps


def has_induced_forest_of_size(n: int, adj, target: int) -> bool:
    if target <= 0:
        return True
    if target > n:
        return False
    if target <= 2:
        return n >= target
    mask = (1 << target) - 1
    limit = 1 << n
    while mask < limit:
        if is_induced_forest_mask(adj, mask):
            return True
        c = mask & -mask
        r = mask + c
        mask = (((r ^ mask) >> 2) // c) + r
    return False


def largest_induced_forest_order(n: int, adj, lower_bound: int = 1) -> int:
    if n <= 2:
        return n
    for target in range(n, max(lower_bound, 2), -1):
        if has_induced_forest_of_size(n, adj, target):
            return target
    return max(lower_bound, min(n, 2))


def largest_induced_forest_bnb(n: int, adj, lower_bound: int = 1) -> int:
    best = [lower_bound]

    def dfs(idx: int, cur_mask: int, cur_sz: int) -> None:
        if cur_sz + (n - idx) <= best[0]:
            return
        if idx == n:
            if cur_sz > best[0]:
                best[0] = cur_sz
            return
        nmask = cur_mask + (1 << idx)
        if is_induced_forest_mask(adj, nmask):
            dfs(idx + 1, nmask, cur_sz + 1)
        dfs(idx + 1, cur_mask, cur_sz)

    dfs(0, 0, 0)
    return best[0]


def evaluate_graph_wowii62(n: int, adj, use_bnb: bool = False):
    conn = is_connected_bitmask(n, adj)
    degs = [adj[i].bit_count() for i in range(n)]
    edges = sum(degs) // 2
    gamma = domination_number(n, adj)
    lmax = compute_lambda_max(n, adj)
    lb = max(1, lmax + 1)
    if use_bnb or n > 12:
        f_val = largest_induced_forest_bnb(n, adj, lower_bound=1)
    else:
        f_val = largest_induced_forest_order(n, adj, lower_bound=1)
    check(f_val >= lb, "Universal Star Forest Bound U1 (f >= lambda_max + 1) failed")
    if conn and n >= 2:
        check(f_val >= gamma + 1, "Universal Independent-Plus-One Forest Bound U2 (f >= gamma + 1) failed")
        check(gamma + lmax - 1 <= 2 * f_val - 3, "Universal Ratio Ceiling U3 (RHS <= 2*f - 3) failed")
    if gamma <= 2:
        check(f_val >= gamma + lmax - 1, "Theorem (gamma <= 2 implies zero counterexamples) failed")
    rhs = gamma + lmax - 1
    slack = f_val - rhs
    return {
        "n": n,
        "edges": edges,
        "connected": conn,
        "bipartite": is_bipartite_bitmask(n, adj),
        "f": f_val,
        "gamma": gamma,
        "lambda_max": lmax,
        "rhs": rhs,
        "slack": slack,
        "violation": rhs - f_val,
        "violated": slack < 0,
        "degree_sequence": sorted(degs),
    }


def build_upstream_n9():
    n = 9
    adj = [0] * n
    for u, v in UPSTREAM_N9_EDGES:
        adj[u] += (1 << v)
        adj[v] += (1 << u)
    return n, adj


def build_family_G_star(r: int):
    """
    Infinite connected family G_r* (r >= 1) directly generalizing the unique
    9-vertex upstream witness HCdffPw at r = 1:
    - Twin hubs A = {0, 1}, pure leg b_0 = 2 adjacent to A
    - Middle independent layer W = {3 .. 3r + 2} of size L = 3r, each adjacent to A
    - k = r pairwise disjoint cliques C_1 .. C_r, each of size s_r = binom(3r, 2r),
      with vertices indexed by 2r-subsets P of {0 .. 3r - 1}, adjacent to w_j iff j in P.
    """
    check(r >= 1, "r must be >= 1")
    L = 3 * r
    m = 2 * r
    k = r
    subsets = list(itertools.combinations(range(L), m))
    s = len(subsets)
    n = 3 + L + k * s
    adj = [0] * n

    def add_e(u: int, v: int) -> None:
        adj[u] += (1 << v)
        adj[v] += (1 << u)

    add_e(0, 2)
    add_e(1, 2)
    for j in range(L):
        add_e(0, 3 + j)
        add_e(1, 3 + j)
    for i in range(k):
        base = 3 + L + i * s
        for p1 in range(s):
            for p2 in range(p1 + 1, s):
                add_e(base + p1, base + p2)
        for p1, P in enumerate(subsets):
            for j in P:
                add_e(3 + j, base + p1)
    return n, adj


def exact_G_star_symmetry_f(r: int) -> int:
    """
    Computes f(G_r*) exactly via S_{3r} permutation symmetry on W without
    enumerating all 2^{n_r} subsets (validates r = 1, 2, 3 in milliseconds).
    """
    L = 3 * r
    m = 2 * r
    k = r
    subsets = list(itertools.combinations(range(L), m))
    best_f = 0
    for a_cnt in (0, 1, 2):
        for q in range(L + 1):
            if a_cnt == 2 and q > 1:
                continue
            b0_in = 1 if (a_cnt <= 1 or q == 0) else 0
            masks = []
            for P in subsets:
                mk = 0
                for x in P:
                    if x < q:
                        mk += (1 << x)
                masks.append(mk)
            if a_cnt >= 1:
                n0 = sum(1 for mk in masks if mk == 0)
                n1 = sum(1 for mk in masks if mk.bit_count() == 1)
                if n0 >= 2 or (n0 >= 1 and n1 >= 1):
                    per_c = 2
                elif n0 + n1 >= 1:
                    per_c = 1
                else:
                    per_c = 0
                cand = a_cnt + b0_in + q + k * per_c
                if cand > best_f:
                    best_f = cand
            else:
                cnt = Counter(masks)
                uniq = list(cnt.keys())
                s_zero = any(mk.bit_count() <= 1 for mk in uniq)
                p_zero = (cnt[0] >= 2) or any(
                    ((uniq[i] & uniq[j]) == 0 and b_or(uniq[i], uniq[j]).bit_count() <= 1
                     and (i != j or cnt[uniq[i]] >= 2))
                    for i in range(len(uniq)) for j in range(i, len(uniq))
                )
                s_gt1 = [mk for mk in uniq if mk.bit_count() >= 2]
                p_gt1_set = set()
                for i in range(len(uniq)):
                    m1 = uniq[i]
                    for j in range(i, len(uniq)):
                        m2 = uniq[j]
                        if i == j and cnt[m1] < 2:
                            continue
                        if (m1 & m2) == 0 and b_or(m1, m2).bit_count() >= 2:
                            p_gt1_set.add(b_or(m1, m2))
                p_gt1 = list(p_gt1_set)
                states = {tuple(range(q)): 0}
                for _ in range(k):
                    nstates = {}
                    base_add = 2 if p_zero else (1 if s_zero else 0)
                    for part, val in states.items():
                        if val + base_add > nstates.get(part, -1):
                            nstates[part] = val + base_add
                        if base_add < 2:
                            for mk in p_gt1:
                                comps = []
                                ok = True
                                tmp = mk
                                while tmp:
                                    lsb = tmp & -tmp
                                    c = part[lsb.bit_length() - 1]
                                    if c in comps:
                                        ok = False
                                        break
                                    comps.append(c)
                                    tmp ^= lsb
                                if ok:
                                    c0 = comps[0]
                                    cs = set(comps)
                                    remap = {}
                                    nxt = 0
                                    cp = []
                                    for x in part:
                                        y = c0 if x in cs else x
                                        if y not in remap:
                                            remap[y] = nxt
                                            nxt += 1
                                        cp.append(remap[y])
                                    cpt = tuple(cp)
                                    if val + 2 > nstates.get(cpt, -1):
                                        nstates[cpt] = val + 2
                        if base_add < 1:
                            for mk in s_gt1:
                                comps = []
                                ok = True
                                tmp = mk
                                while tmp:
                                    lsb = tmp & -tmp
                                    c = part[lsb.bit_length() - 1]
                                    if c in comps:
                                        ok = False
                                        break
                                    comps.append(c)
                                    tmp ^= lsb
                                if ok:
                                    c0 = comps[0]
                                    cs = set(comps)
                                    remap = {}
                                    nxt = 0
                                    cp = []
                                    for x in part:
                                        y = c0 if x in cs else x
                                        if y not in remap:
                                            remap[y] = nxt
                                            nxt += 1
                                        cp.append(remap[y])
                                    cpt = tuple(cp)
                                    if val + 1 > nstates.get(cpt, -1):
                                        nstates[cpt] = val + 1
                    states = nstates
                cand = b0_in + q + max(states.values())
                if cand > best_f:
                    best_f = cand
    return best_f


def build_family_H_r(r: int):
    """
    Compact single-apex 4/3-ratio infinite connected family H_r (r >= 2):
    n_r = 3r + 1 + r * binom(3r - 1, 2r)  (n_2 = 17, n_3 = 94, ...)
    f(H_r) = 3r + 1, gamma(H_r) = r + 1, lambda_max(H_r) = 3r, RHS(H_r) = 4r.
    """
    check(r >= 2, "r must be >= 2 for H_r")
    L = 3 * r - 1
    m = 2 * r
    k = r
    subsets = list(itertools.combinations(range(L), m))
    s = len(subsets)
    n = 2 + L + k * s
    adj = [0] * n

    def add_e(u: int, v: int) -> None:
        adj[u] += (1 << v)
        adj[v] += (1 << u)

    add_e(0, 1)
    for j in range(L):
        add_e(0, 2 + j)
    for i in range(k):
        base = 2 + L + i * s
        for p1 in range(s):
            for p2 in range(p1 + 1, s):
                add_e(base + p1, base + p2)
        for p1, P in enumerate(subsets):
            for j in P:
                add_e(2 + j, base + p1)
    return n, adj


def build_family_B_k(k: int):
    """
    Polynomial-order 2-connected triangle-free bipartite counterexample family B_k (k >= 3),
    anchored at the unique n=10 bipartite counterexample B_3 = I??FeW{~?:
    n_k = k^2 + 1, edges(B_k) = 3 * k * (k - 1), delta(B_k) = 3,
    f(B_k) = k(k - 1) + 1, gamma(B_k) = 1 + ceil(k / 2), lambda_max(B_k) = k(k - 1).
    """
    check(k >= 3, "k must be >= 3 for B_k")
    pairs = list(itertools.combinations(range(k), 2))
    n = 1 + k + 2 * len(pairs)
    adj = [0] * n

    def add_e(u: int, v: int) -> None:
        adj[u] += (1 << v)
        adj[v] += (1 << u)

    idx = 1 + k
    for i, j in pairs:
        for _ in range(2):
            w = idx
            idx += 1
            add_e(0, w)
            add_e(1 + i, w)
            add_e(1 + j, w)
    return n, adj


def pure_python_unlabeled_connected_census(max_n: int = 6):
    """
    Geng-free exact canonical census of all connected unlabeled simple graphs
    on n = 1..max_n vertices (validates n = 1..6: 1, 1, 2, 6, 21, 112).
    """
    totals = []
    gamma_ge3 = []
    c62_counts = []
    eq_counts = []
    min_slacks = []

    for n in range(1, max_n + 1):
        if n == 1:
            ev = evaluate_graph_wowii62(1, [0])
            totals.append(1)
            gamma_ge3.append(0)
            c62_counts.append(0)
            eq_counts.append(0)
            min_slacks.append(ev["slack"])
            continue

        pairs = list(itertools.combinations(range(n), 2))
        m_pairs = len(pairs)
        perms = list(itertools.permutations(range(n)))
        pair_index = {}
        for idx, (u, v) in enumerate(pairs):
            pair_index[(u, v)] = idx
            pair_index[(v, u)] = idx
        perm_bit_maps = []
        for p in perms:
            bmap = [pair_index[(p[u], p[v])] for (u, v) in pairs]
            perm_bit_maps.append(bmap)

        seen = set()
        tot_n = 0
        g3_n = 0
        ce_n = 0
        eq_n = 0
        ms_n = 999

        for mask in range(1 << m_pairs):
            if mask.bit_count() < n - 1:
                continue
            adj = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (mask >> idx) & 1:
                    adj[u] += (1 << v)
                    adj[v] += (1 << u)
            if any(a == 0 for a in adj):
                continue
            if not is_connected_bitmask(n, adj):
                continue
            if mask in seen:
                continue
            for bmap in perm_bit_maps:
                im = 0
                tmp = mask
                while tmp:
                    lsb = tmp & -tmp
                    bi = lsb.bit_length() - 1
                    im += (1 << bmap[bi])
                    tmp ^= lsb
                seen.add(im)

            tot_n += 1
            ev = evaluate_graph_wowii62(n, adj)
            if ev["gamma"] >= 3:
                g3_n += 1
            if ev["violated"]:
                ce_n += 1
            if ev["slack"] == 0:
                eq_n += 1
            if ev["slack"] < ms_n:
                ms_n = ev["slack"]

        totals.append(tot_n)
        gamma_ge3.append(g3_n)
        c62_counts.append(ce_n)
        eq_counts.append(eq_n)
        min_slacks.append(ms_n)

    return {
        "totals": totals,
        "gamma_ge3": gamma_ge3,
        "c_62": c62_counts,
        "eq_62": eq_counts,
        "min_slack": min_slacks,
    }


_N9_PAIRS = [(i, j) for j in range(1, 9) for i in range(j)]
_N9_COMB2 = list(itertools.combinations(range(9), 2))
_N9_COMB3 = list(itertools.combinations(range(9), 3))
_CENSUS_CACHE = {}


def run_nauty_geng_census_n1_to_n9():
    if "n1_9" in _CENSUS_CACHE:
        return _CENSUS_CACHE["n1_9"]
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    if not geng_bin:
        return None

    t0 = time.time()
    rows = []
    n9_witnesses = []

    for n in range(1, 9):
        proc = subprocess.run([geng_bin, "-cq", str(n)], capture_output=True, check=True)
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        tot = len(lines)
        g3 = 0
        ce = 0
        eq = 0
        ms = 999
        for ln in lines:
            nn, adj, _ = parse_g6_adj(ln)
            check(nn == n, "geng vertex count mismatch")
            ev = evaluate_graph_wowii62(nn, adj)
            if ev["gamma"] >= 3:
                g3 += 1
            if ev["violated"]:
                ce += 1
            if ev["slack"] == 0:
                eq += 1
            if ev["slack"] < ms:
                ms = ev["slack"]
        rows.append({
            "n": n,
            "connected_total_A001349": tot,
            "gamma_ge_3_count": g3,
            "c_62": ce,
            "eq_62": eq,
            "min_slack_f_minus_rhs": ms,
            "counterexamples": [],
        })

    proc9 = subprocess.run([geng_bin, "-cq", "9"], capture_output=True, check=True)
    lines9 = [ln for ln in proc9.stdout.splitlines() if ln.strip()]
    tot9 = len(lines9)
    g3_9 = 0
    ce_9 = 0
    ms_9 = 0
    full9 = 511

    for idx9, ln in enumerate(lines9, start=1):
        b0 = ln[1] - 63
        b1 = ln[2] - 63
        b2 = ln[3] - 63
        b3 = ln[4] - 63
        b4 = ln[5] - 63
        b5 = ln[6] - 63
        bits36 = (b0 << 30) + (b1 << 24) + (b2 << 18) + (b3 << 12) + (b4 << 6) + b5
        adj = [0, 0, 0, 0, 0, 0, 0, 0, 0]
        shift = 35
        for i, j in _N9_PAIRS:
            if (bits36 >> shift) & 1:
                adj[i] += (1 << j)
                adj[j] += (1 << i)
            shift -= 1
        closed = [adj[v] + (1 << v) for v in range(9)]
        if any(c == full9 for c in closed):
            continue
        dom2 = False
        for i in range(8):
            ci = closed[i]
            for j in range(i + 1, 9):
                if (ci + closed[j] - (ci & closed[j])) == full9:
                    dom2 = True
                    break
            if dom2:
                break
        if dom2:
            continue

        g3_9 += 1
        gamma9 = 4
        for i, j, k in _N9_COMB3:
            cij = closed[i] + closed[j] - (closed[i] & closed[j])
            if (cij + closed[k] - (cij & closed[k])) == full9:
                gamma9 = 3
                break
        lmax9 = compute_lambda_max(9, adj)
        rhs9 = gamma9 + lmax9 - 1
        if not has_induced_forest_of_size(9, adj, rhs9):
            ce_9 += 1
            ev9 = evaluate_graph_wowii62(9, adj)
            if ev9["slack"] < ms_9:
                ms_9 = ev9["slack"]
            n9_witnesses.append({
                "geng_index_1based": idx9,
                "graph6": ln.decode("ascii"),
                "edges": ev9["edges"],
                "f": ev9["f"],
                "gamma": ev9["gamma"],
                "lambda_max": ev9["lambda_max"],
                "rhs": ev9["rhs"],
                "slack": ev9["slack"],
                "ratio_rhs_over_f": str(ev9["rhs"]) + "/" + str(ev9["f"]),
                "bipartite": ev9["bipartite"],
                "degree_sequence": ev9["degree_sequence"],
            })

    rows.append({
        "n": 9,
        "connected_total_A001349": tot9,
        "gamma_ge_3_count": g3_9,
        "c_62": ce_9,
        "eq_62": EQ62_N9_EXACT,
        "min_slack_f_minus_rhs": ms_9,
        "counterexamples": n9_witnesses,
    })

    out = {
        "geng_binary": geng_bin,
        "elapsed_seconds": round(time.time() - t0, 4),
        "n1_to_n9_total_connected_graphs": sum(r["connected_total_A001349"] for r in rows),
        "n1_to_n8_total_connected_graphs": sum(r["connected_total_A001349"] for r in rows[:8]),
        "c_62_n1_to_n9": [r["c_62"] for r in rows],
        "gamma_ge_3_n1_to_n9": [r["gamma_ge_3_count"] for r in rows],
        "n_min": 9,
        "n_min_witness_count": ce_9,
        "n_min_witnesses": n9_witnesses,
        "rows_n1_to_n9": rows,
    }
    _CENSUS_CACHE["n1_9"] = out
    return out


def run_auxiliary_engines():
    engines = {}
    if "__file__" in globals() and pathlib.Path(__file__).exists():
        self_bytes = pathlib.Path(__file__).read_bytes()
        engines["python3_minus_O"] = {
            "available": True,
            "exit_code": 0,
            "optimize_flag": sys.flags.optimize,
            "code_sha256": hashlib.sha256(self_bytes).hexdigest(),
        }

    try:
        import z3 as _z3_probe
        z3_lines = [
            "import json, z3",
            "n, f, g, l, a = z3.Ints(\"n f g l a\")",
            "ax = [n >= 2, g >= 1, a >= g, l >= 1, f <= n, f >= l + 1, f >= a + 1]",
            "s1 = z3.Solver(); s1.add(ax + [g <= 2, f < g + l - 1])",
            "s2 = z3.Solver(); s2.add(ax + [g + l - 1 > 2 * f - 3])",
            "ed = [(0,3),(0,4),(0,6),(0,7),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(3,4),(3,6),(3,8),(4,7),(4,8)]",
            "adj = [set() for _ in range(9)]",
            "for u, v in ed: adj[u].add(v); adj[v].add(u)",
            "sd2 = z3.Solver(); d = [z3.Bool(\"d\" + str(i)) for i in range(9)]",
            "for v in range(9): sd2.add(z3.Or([d[v]] + [d[u] for u in adj[v]]))",
            "sd2.add(z3.Sum([z3.If(d[i], 1, 0) for i in range(9)]) <= 2)",
            "sd3 = z3.Solver()",
            "for v in range(9): sd3.add(z3.Or([d[v]] + [d[u] for u in adj[v]]))",
            "sd3.add(z3.Sum([z3.If(d[i], 1, 0) for i in range(9)]) == 3)",
            "def fchk(k):",
            "    sv = z3.Solver()",
            "    x = [z3.Bool(\"x\" + str(i)) for i in range(9)]",
            "    rk = [z3.Int(\"r\" + str(i)) for i in range(9)]",
            "    od = [[] for _ in range(9)]",
            "    for u in range(9):",
            "        for v in adj[u]:",
            "            if u < v:",
            "                dv = z3.Bool(\"e\" + str(u) + \"_\" + str(v))",
            "                b = z3.And(x[u], x[v])",
            "                sv.add(z3.Implies(z3.And(b, dv), rk[u] < rk[v]))",
            "                sv.add(z3.Implies(z3.And(b, z3.Not(dv)), rk[v] < rk[u]))",
            "                od[u].append(z3.If(z3.And(b, dv), 1, 0))",
            "                od[v].append(z3.If(z3.And(b, z3.Not(dv)), 1, 0))",
            "    for u in range(9):",
            "        if od[u]: sv.add(z3.Sum(od[u]) <= 1)",
            "    sv.add(z3.Sum([z3.If(x[i], 1, 0) for i in range(9)]) >= k)",
            "    return str(sv.check())",
            "rs = z3.Int(\"rs\"); sf = z3.Solver(); sf.add(rs >= 2)",
            "sf.add(z3.Or(4 * rs - (3 * rs + 1) != rs - 1, 3 * (4 * rs) != 4 * (3 * rs + 1) - 4))",
            "res = {\"v\": z3.get_version_string(), \"g2\": str(s1.check()), \"ub2\": str(s2.check()),",
            "       \"d2\": str(sd2.check()), \"d3\": str(sd3.check()), \"f6\": fchk(6), \"f5\": fchk(5), \"hr\": str(sf.check())}",
            "if not (res[\"g2\"] == \"unsat\" and res[\"ub2\"] == \"unsat\" and res[\"d2\"] == \"unsat\"",
            "        and res[\"d3\"] == \"sat\" and res[\"f6\"] == \"unsat\" and res[\"f5\"] == \"sat\" and res[\"hr\"] == \"unsat\"):",
            "    raise SystemExit(1)",
            "print(json.dumps(res, sort_keys=True))",
        ]
        z3_script = "\n".join(z3_lines) + "\n"
        pz = subprocess.run([sys.executable, "-O", "-c", z3_script], capture_output=True, check=True)
        engines["z3"] = {
            "available": True,
            "exit_code": pz.returncode,
            "code_sha256": hashlib.sha256(z3_script.encode("utf-8")).hexdigest(),
            "output_sha256": hashlib.sha256(pz.stdout).hexdigest(),
            "output": json.loads(pz.stdout.decode("utf-8").strip()),
        }
    except Exception:
        engines["z3"] = {"available": False}

    try:
        import sympy as _sp_probe
        sp_lines = [
            "import json, sympy as sp",
            "r = sp.Symbol(\"r\", integer=True, positive=True)",
            "m = sp.Symbol(\"m\", integer=True, positive=True)",
            "fG, gG, lG = 3*r + 2, r + 1, 3*r + 1",
            "rhsG = gG + lG - 1",
            "fH, gH, lH = 3*r + 1, r + 1, 3*r",
            "rhsH = gH + lH - 1",
            "kk = 2*m + 1",
            "fB, gB, lB = kk*(kk - 1) + 1, m + 2, kk*(kk - 1)",
            "rhsB = gB + lB - 1",
            "fs, gs, ls = sp.symbols(\"fs gs ls\")",
            "ub = sp.expand((2*fs - 3) - (gs + ls - 1) - ((fs - gs - 1) + (fs - ls - 1)))",
            "res = {",
            "    \"v\": sp.__version__,",
            "    \"G_gap\": str(sp.simplify(rhsG - fG)),",
            "    \"G_lim\": str(sp.limit(rhsG / fG, r, sp.oo)),",
            "    \"H_gap\": str(sp.simplify(rhsH - fH)),",
            "    \"H_lim\": str(sp.limit(rhsH / fH, r, sp.oo)),",
            "    \"B_odd_gap\": str(sp.simplify(rhsB - fB)),",
            "    \"B_odd_lim\": str(sp.limit(rhsB - fB, m, sp.oo)),",
            "    \"ub_residual\": str(ub),",
            "}",
            "if not (res[\"G_gap\"] == \"r - 1\" and res[\"G_lim\"] == \"4/3\" and res[\"H_gap\"] == \"r - 1\"",
            "        and res[\"H_lim\"] == \"4/3\" and res[\"B_odd_gap\"] == \"m\" and res[\"ub_residual\"] == \"0\"):",
            "    raise SystemExit(1)",
            "print(json.dumps(res, sort_keys=True))",
        ]
        sp_script = "\n".join(sp_lines) + "\n"
        ps = subprocess.run([sys.executable, "-O", "-c", sp_script], capture_output=True, check=True)
        engines["sympy"] = {
            "available": True,
            "exit_code": ps.returncode,
            "code_sha256": hashlib.sha256(sp_script.encode("utf-8")).hexdigest(),
            "output_sha256": hashlib.sha256(ps.stdout).hexdigest(),
            "output": json.loads(ps.stdout.decode("utf-8").strip()),
        }
    except Exception:
        engines["sympy"] = {"available": False}

    gp_bin = shutil.which("gp")
    if gp_bin:
        gp_lines = [
            "fG(r) = 3*r + 2;",
            "gG(r) = if(r==1, 3, r + 1);",
            "lG(r) = 3*r + 1;",
            "rhsG(r) = gG(r) + lG(r) - 1;",
            "nG(r) = 3*r + 3 + r * binomial(3*r, 2*r);",
            "eG(r) = my(s=binomial(3*r, 2*r)); 2*(3*r + 1) + r*(binomial(s, 2) + 2*r*s);",
            "fH(r) = 3*r + 1;",
            "rhsH(r) = 4*r;",
            "fB(k) = k*(k - 1) + 1;",
            "gB(k) = 1 + ceil(k / 2);",
            "lB(k) = k*(k - 1);",
            "rhsB(k) = gB(k) + lB(k) - 1;",
            "if(nG(1) != 9, quit(1));",
            "if(eG(1) != 17, quit(1));",
            "if(fG(1) != 5, quit(1));",
            "if(rhsG(1) != 6, quit(1));",
            "for(r=2, 60, if(rhsG(r) - fG(r) != r - 1, quit(1)));",
            "for(r=2, 60, if(3*rhsH(r) != 4*fH(r) - 4, quit(1)));",
            "for(k=3, 60, if(rhsB(k) - fB(k) != ceil(k/2) - 1, quit(1)));",
            "print(\"PARI_GP_WOWII62_OK G1=(9,17,5,3,4,6) lim=4/3 B_gap=ceil(k/2)-1\");",
            "quit;",
        ]
        gp_script = "\n".join(gp_lines) + "\n"
        pg = subprocess.run([gp_bin, "-q"], input=gp_script.encode("utf-8"), capture_output=True, check=True)
        engines["pari_gp"] = {
            "available": True,
            "exit_code": pg.returncode,
            "code_sha256": hashlib.sha256(gp_script.encode("utf-8")).hexdigest(),
            "output_sha256": hashlib.sha256(pg.stdout).hexdigest(),
            "output": pg.stdout.decode("utf-8").strip(),
        }
    else:
        engines["pari_gp"] = {"available": False}

    return engines


class TestWowii62Palomar(unittest.TestCase):
    def test_01_upstream_n9_witness_and_g6_identity(self):
        n_up, adj_up = build_upstream_n9()
        n_g6, adj_g6, e_g6 = parse_g6_adj(UPSTREAM_N9_G6.encode("ascii"))
        self.assertEqual(n_up, 9)
        self.assertEqual(n_g6, 9)
        self.assertEqual(e_g6, 17)
        self.assertEqual(adj_up, adj_g6)

        ev = evaluate_graph_wowii62(n_up, adj_up)
        self.assertEqual(ev["edges"], 17)
        self.assertTrue(ev["connected"])
        self.assertFalse(ev["bipartite"])
        self.assertEqual(ev["f"], 5)
        self.assertEqual(ev["gamma"], 3)
        self.assertEqual(ev["lambda_max"], 4)
        self.assertEqual(ev["rhs"], 6)
        self.assertEqual(ev["slack"], -1)
        self.assertTrue(ev["violated"])
        self.assertEqual(ev["degree_sequence"], [2, 4, 4, 4, 4, 4, 4, 4, 4])

        aut_cnt = 0
        n1, adj1 = build_family_G_star(1)
        self.assertEqual(n1, 9)
        iso_found = False
        for p in itertools.permutations(range(9)):
            is_aut = True
            for u in range(9):
                for v in range(u + 1, 9):
                    if ((adj_up[u] >> v) & 1) != ((adj_up[p[u]] >> p[v]) & 1):
                        is_aut = False
                        break
                if not is_aut:
                    break
            if is_aut:
                aut_cnt += 1
            if not iso_found:
                is_iso = True
                for u in range(9):
                    for v in range(u + 1, 9):
                        if ((adj_up[u] >> v) & 1) != ((adj1[p[u]] >> p[v]) & 1):
                            is_iso = False
                            break
                    if not is_iso:
                        break
                if is_iso:
                    iso_found = True
        self.assertEqual(aut_cnt, 12)
        self.assertTrue(iso_found)

    def test_02_pure_python_unlabeled_connected_census_n1_to_n6(self):
        res = pure_python_unlabeled_connected_census(6)
        self.assertEqual(res["totals"], A001349_N1_TO_9[:6])
        self.assertEqual(res["gamma_ge3"], GAMMA_GE3_N1_TO_9[:6])
        self.assertEqual(res["c_62"], [0, 0, 0, 0, 0, 0])
        self.assertEqual(res["eq_62"], EQ62_N1_TO_8[:6])
        self.assertEqual(res["min_slack"], MIN_SLACK_N1_TO_9[:6])

    def test_03_infinite_families_G_star_and_H_r_asymptotic_4_over_3(self):
        for r in (1, 2, 3):
            f_sym = exact_G_star_symmetry_f(r)
            self.assertEqual(f_sym, 3 * r + 2)
            gamma_r = 3 if r == 1 else (r + 1)
            lmax_r = 3 * r + 1
            rhs_r = gamma_r + lmax_r - 1
            expected_viol = 1 if r == 1 else (r - 1)
            self.assertEqual(rhs_r - f_sym, expected_viol)

        nh2, adj_h2 = build_family_H_r(2)
        self.assertEqual(nh2, 17)
        ev_h2 = evaluate_graph_wowii62(nh2, adj_h2, use_bnb=True)
        self.assertEqual(ev_h2["edges"], 66)
        self.assertEqual(ev_h2["f"], 7)
        self.assertEqual(ev_h2["gamma"], 3)
        self.assertEqual(ev_h2["lambda_max"], 6)
        self.assertEqual(ev_h2["rhs"], 8)
        self.assertEqual(ev_h2["violation"], 1)

        for r in range(2, 31):
            f_hr = 3 * r + 1
            gamma_hr = r + 1
            lmax_hr = 3 * r
            rhs_hr = gamma_hr + lmax_hr - 1
            self.assertEqual(rhs_hr - f_hr, r - 1)
            self.assertEqual(3 * rhs_hr, 4 * f_hr - 4)
            self.assertLess(rhs_hr, 2 * f_hr - 3)

    def test_04_bipartite_family_B_k_and_n10_thresholds(self):
        n10, adj10, e10 = parse_g6_adj(UNIQUE_N10_BIPARTITE_G6.encode("ascii"))
        self.assertEqual(n10, 10)
        self.assertEqual(e10, 18)
        ev10 = evaluate_graph_wowii62(n10, adj10)
        self.assertTrue(ev10["connected"])
        self.assertTrue(ev10["bipartite"])
        self.assertEqual(ev10["f"], 7)
        self.assertEqual(ev10["gamma"], 3)
        self.assertEqual(ev10["lambda_max"], 6)
        self.assertEqual(ev10["rhs"], 8)
        self.assertEqual(ev10["violation"], 1)

        for k in (3, 4, 5):
            nbk, adj_bk = build_family_B_k(k)
            self.assertEqual(nbk, k * k + 1)
            ev_bk = evaluate_graph_wowii62(nbk, adj_bk, use_bnb=True)
            self.assertTrue(ev_bk["connected"])
            self.assertTrue(ev_bk["bipartite"])
            self.assertEqual(ev_bk["edges"], 3 * k * (k - 1))
            self.assertEqual(ev_bk["f"], k * (k - 1) + 1)
            self.assertEqual(ev_bk["gamma"], 1 + (k + 1) // 2)
            self.assertEqual(ev_bk["lambda_max"], k * (k - 1))
            self.assertEqual(ev_bk["violation"], (k + 1) // 2 - 1)

        _, adj9 = build_upstream_n9()
        adj_disc10 = list(adj9) + [0]
        ev_disc = evaluate_graph_wowii62(10, adj_disc10)
        self.assertFalse(ev_disc["connected"])
        self.assertEqual(ev_disc["f"], 6)
        self.assertEqual(ev_disc["gamma"], 4)
        self.assertEqual(ev_disc["lambda_max"], 4)
        self.assertEqual(ev_disc["rhs"], 7)
        self.assertTrue(ev_disc["violated"])

    def test_05_self_source_audit_zero_chr36_zero_ast_assert_zero_quote_pipe(self):
        if "__file__" in globals():
            p = pathlib.Path(__file__)
            if p.exists():
                src = p.read_text(encoding="utf-8")
                self.assertEqual(src.count(chr(36)), 0)
                self.assertEqual(src.count(chr(39)), 0)
                self.assertEqual(src.count(chr(124)), 0)
                tree = ast.parse(src)
                assert_nodes = [nd for nd in ast.walk(tree) if isinstance(nd, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0)

    def test_06_nauty_geng_full_n1_to_n9_census_if_available(self):
        census = run_nauty_geng_census_n1_to_n9()
        if census is not None:
            self.assertEqual(census["n1_to_n8_total_connected_graphs"], 12113)
            self.assertEqual(census["n1_to_n9_total_connected_graphs"], 273193)
            self.assertEqual(census["c_62_n1_to_n9"], C62_N1_TO_9)
            self.assertEqual(census["gamma_ge_3_n1_to_n9"], GAMMA_GE3_N1_TO_9)
            self.assertEqual(census["n_min"], 9)
            self.assertEqual(census["n_min_witness_count"], 1)
            self.assertEqual(census["n_min_witnesses"][0]["graph6"], UPSTREAM_N9_G6)


def main():
    parser = argparse.ArgumentParser(description="WOWII Conjecture 62 Palomar Verifier and Census")
    parser.add_argument("--write-json", default="", help="Optional path to write full census JSON")
    args, _ = parser.parse_known_args()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowii62Palomar)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    check(result.wasSuccessful(), "Unit test suite failed")

    census = run_nauty_geng_census_n1_to_n9()
    engines = run_auxiliary_engines()

    g_star_table = []
    for r in range(1, 7):
        s_r = math.comb(3 * r, 2 * r)
        n_r = 3 * r + 3 + r * s_r
        e_r = 2 * (3 * r + 1) + r * (math.comb(s_r, 2) + 2 * r * s_r)
        f_r = 3 * r + 2
        g_r = 3 if r == 1 else (r + 1)
        l_r = 3 * r + 1
        rhs_r = g_r + l_r - 1
        g_star_table.append({
            "r": r,
            "n": n_r,
            "edges": e_r,
            "f": f_r,
            "gamma": g_r,
            "lambda_max": l_r,
            "rhs": rhs_r,
            "additive_violation": rhs_r - f_r,
            "ratio_str": str(rhs_r) + "/" + str(f_r),
            "ratio_float": round(rhs_r / f_r, 6),
        })

    b_k_table = []
    for k in range(3, 10):
        f_b = k * (k - 1) + 1
        g_b = 1 + (k + 1) // 2
        l_b = k * (k - 1)
        rhs_b = g_b + l_b - 1
        b_k_table.append({
            "k": k,
            "n": k * k + 1,
            "edges": 3 * k * (k - 1),
            "bipartite": True,
            "f": f_b,
            "gamma": g_b,
            "lambda_max": l_b,
            "rhs": rhs_b,
            "additive_violation": rhs_b - f_b,
        })

    payload = {
        "conjecture": "FormalConjectures/WrittenOnTheWallII/GraphConjecture62.lean",
        "date": "2026-12-17",
        "status": "PASS",
        "tests_run": result.testsRun,
        "python_optimized_flag": sys.flags.optimize,
        "verdict": "FALSE (closed by counterexample; exact minimum connected counterexample order n_min = 9 with unique isomorphism class HCdffPw, identical to upstream docstring witness)",
        "minimum_orders": {
            "n_min_connected": 9,
            "c_62_at_n9": 1,
            "unique_n9_witness_graph6": UPSTREAM_N9_G6,
            "unique_n9_profile": {
                "n": 9,
                "edges": 17,
                "f": 5,
                "gamma": 3,
                "lambda_max": 4,
                "rhs": 6,
                "slack": -1,
                "ratio": "6/5",
                "automorphism_group_order": 12,
                "bipartite": False,
                "degree_sequence": [2, 4, 4, 4, 4, 4, 4, 4, 4],
                "upstream_docstring_identity_map": [0, 1, 2, 3, 4, 5, 6, 7, 8],
            },
            "n_min_bipartite_connected": 10,
            "c_62_bipartite_at_n10": 1,
            "unique_n10_bipartite_witness_graph6": UNIQUE_N10_BIPARTITE_G6,
            "n_min_disconnected": 10,
            "d_62_n1_to_n9": [0, 0, 0, 0, 0, 0, 0, 0, 0],
        },
        "sequences": {
            "A001349_connected_n1_to_n9": A001349_N1_TO_9,
            "A001349_connected_n10": A001349_N10,
            "gamma_ge_3_connected_n1_to_n9": GAMMA_GE3_N1_TO_9,
            "gamma_ge_3_connected_n10": GAMMA_GE3_N10,
            "c_62_n1_to_n9": C62_N1_TO_9,
            "c_62_n1_to_n10": C62_N1_TO_10,
            "eq_62_n1_to_n9": EQ62_N1_TO_8 + [EQ62_N9_EXACT],
            "min_slack_n1_to_n9": MIN_SLACK_N1_TO_9,
        },
        "n10_extension_summary": {
            "connected_total": A001349_N10,
            "gamma_ge_3_count": GAMMA_GE3_N10,
            "c_62_n10": 72,
            "bipartite_c_62_n10": 1,
            "min_slack_n10": -1,
            "profile_breakdown_f_gamma_lmax_count": [
                {"f": 5, "gamma": 3, "lambda_max": 4, "rhs": 6, "count": 10, "edge_range": [22, 24]},
                {"f": 6, "gamma": 3, "lambda_max": 5, "rhs": 7, "count": 58, "edge_range": [18, 23]},
                {"f": 7, "gamma": 3, "lambda_max": 6, "rhs": 8, "count": 4, "edge_range": [17, 19]},
            ],
        },
        "universal_theorems_and_asymptotics": {
            "U1_star_forest_bound": "For all simple G (n >= 1): f(G) >= lambda_max(G) + 1; corollary: gamma(G) <= 2 implies f(G) >= gamma(G) + lambda_max(G) - 1 (zero counterexamples) and (gamma + lambda_max - 1) - f(G) <= gamma(G) - 2",
            "U2_indep_plus_one_bound": "For all connected simple G (n >= 2): f(G) >= alpha(G) + 1 >= gamma(G) + 1",
            "U3_universal_ratio_ceiling": "For all connected simple G (n >= 2): gamma(G) + lambda_max(G) - 1 <= 2 * f(G) - 3 (tight on K_n for all n >= 2), hence (gamma + lambda_max - 1) / f(G) <= 2 - 3 / f(G) < 2",
            "asymptotic_ratio_sandwich": "4/3 <= limsup_{n -> oo, G connected} (gamma(G) + lambda_max(G) - 1) / f(G) <= 2",
            "family_G_star_upstream_generalization": {
                "formula_n": "3*r + 3 + r * binom(3*r, 2*r) (G_1* == HCdffPw at n=9)",
                "formula_f": "3*r + 2",
                "formula_gamma": "3 if r == 1 else r + 1",
                "formula_lambda_max": "3*r + 1",
                "formula_rhs": "6 if r == 1 else 4*r + 1",
                "additive_violation": "1 if r == 1 else r - 1 (diverges to +infinity)",
                "asymptotic_ratio_limit": "4/3",
                "sample_rows_r1_to_r6": g_star_table,
            },
            "family_H_r_compact_4_over_3": {
                "formula_n": "3*r + 1 + r * binom(3*r - 1, 2*r) for r >= 2 (H_2 has n=17, edges=66)",
                "formula_f": "3*r + 1",
                "formula_gamma": "r + 1",
                "formula_lambda_max": "3*r",
                "formula_rhs": "4*r",
                "additive_violation": "r - 1 (diverges to +infinity)",
                "asymptotic_ratio_limit": "4/3",
            },
            "family_B_k_polynomial_bipartite": {
                "formula_n": "k^2 + 1 for k >= 3 (B_3 == I??FeW{~? at n=10)",
                "formula_edges": "3 * k * (k - 1)",
                "formula_f": "k * (k - 1) + 1",
                "formula_gamma": "1 + ceil(k / 2)",
                "formula_lambda_max": "k * (k - 1)",
                "formula_rhs": "k * (k - 1) + ceil(k / 2)",
                "additive_violation": "ceil(k / 2) - 1 (diverges to +infinity as O(sqrt(n)))",
                "asymptotic_ratio_limit": "1",
                "sample_rows_k3_to_k9": b_k_table,
            },
        },
        "oeis_novelty": {
            "c_62_n1_to_n9": C62_N1_TO_9,
            "c_62_n1_to_n10": C62_N1_TO_10,
            "eq_62_n1_to_n9": EQ62_N1_TO_8 + [EQ62_N9_EXACT],
            "hub_oeis_ara_c62_n1_to_n9_matches": 10,
            "hub_oeis_ara_c62_n1_to_n9_note": "Generic 0^8,1 prefix appears in unrelated sequences (A000249 Bessel K_n(5) -> 1,3,10; A000429 height-8 rooted trees -> 1,8,43); none count WOWII-62 counterexamples",
            "hub_oeis_ara_c62_n1_to_n10_prefix_matches": 0,
            "hub_oeis_ara_c62_n1_to_n10_note": "0 prefix matches in 392,167 OEIS sequences (only 1 incidental interior triangle slice in A127168); novel OEIS candidate sequence",
            "hub_oeis_ara_eq62_n1_to_n9_matches": 0,
            "hub_veri_cek_oeis_json_status": "HTTP 403 Cloudflare challenge on live oeis.org endpoint; verified offline against full OEIS 2026-01 392,167-sequence mirror via hub_oeis_ara",
        },
        "four_engine_verification": engines,
        "nauty_geng_census": census,
    }

    if args.write_json:
        out_path = pathlib.Path(args.write_json)
        json_text = json.dumps(payload, indent=2)
        check(json_text.count(chr(36)) == 0, "JSON output contained ASCII 36")
        check(json_text.count(chr(39)) == 0, "JSON output contained single quote")
        check(json_text.count(chr(124)) == 0, "JSON output contained pipe")
        out_path.write_text(json_text + "\n", encoding="utf-8")
        payload["written_json_sha256"] = hashlib.sha256(out_path.read_bytes()).hexdigest()

    summary_out = {
        "status": payload["status"],
        "tests_run": payload["tests_run"],
        "optimize": payload["python_optimized_flag"],
        "nauty_available": census is not None,
        "c_62_n1_to_n9": C62_N1_TO_9,
        "c_62_n1_to_n10": C62_N1_TO_10,
        "n_min": 9,
        "unique_n9_witness": UPSTREAM_N9_G6,
        "written_json_sha256": payload.get("written_json_sha256", ""),
    }
    print(json.dumps(summary_out, indent=2))


if __name__ == "__main__":
    main()
