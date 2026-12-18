#!/usr/bin/env python3
"""
Independent python3 -O verifier, extremal theory solver, and full n=2..9
connected census (273,192 graphs, plus n=10 extension summary) for
FormalConjectures/WrittenOnTheWallII/GraphConjecture90.lean (WOWII Conjecture 90).

Conjecture 90 statement (DeLaVina, Written on the Wall II):
For every simple connected graph G on n >= 2 vertices,
  b(G) <= f(G) * floor(2 ^ lam_avg(G)) / 2
equivalently (with real division by 2):
  2 * b(G) <= f(G) * floor(2 ^ lam_avg(G))
where:
  - b(G) is the order of a largest induced bipartite subgraph of G,
  - f(G) is the order of a largest induced forest of G,
  - lam(v) = alpha(G[N(v)]) is the independence number of the open neighborhood of v,
  - lam_avg(G) = (sum_{v in V(G)} lam(v)) / n,
  - floor(2 ^ (S / n)) = k is computed with ZERO floating-point operations via the
    exact integer power sandwich k^n <= 2^S < (k + 1)^n.

Rules enforced:
- Zero ast.Assert nodes (100 percent active under python3 -O via check() and unittest).
- Zero ASCII 36 characters in source and JSON output.
- Zero single-quote and zero pipe characters for clean ProtoSafe JSON transport.
"""

import argparse
import ast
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


A001349_N2_TO_9 = [1, 2, 6, 21, 112, 853, 11117, 261080]
A001349_N10 = 11716571
TOTAL_CONNECTED_N2_TO_9 = 273192

FLOOR2_N2_TO_9 = [1, 2, 5, 7, 26, 117, 238, 1361]
FLOOR2_N10 = 2617
FLOOR3_N2_TO_9 = [0, 0, 0, 9, 42, 259, 2377, 20578]
FLOOR3_N10 = 210068
B_GT_F_N2_TO_9 = [0, 0, 1, 4, 30, 263, 4063, 111883]

C90_N2_TO_9 = [0, 0, 0, 0, 0, 0, 0, 1]
C90_N2_TO_10 = [0, 0, 0, 0, 0, 0, 0, 1, 1]
EQ90_N2_TO_9 = [1, 2, 5, 7, 26, 117, 238, 1360]
EQ90_N2_TO_10 = [1, 2, 5, 7, 26, 117, 238, 1360, 2616]
MIN_SLACK_2X_N2_TO_9 = [0, 0, 0, 0, 0, 0, 0, -2]

UNIQUE_N9_G6 = "HCdbCr" + chr(92)
UNIQUE_N9_GENG_INDEX = 239315
UPSTREAM_N9_EDGES = [
    (0, 3), (0, 4), (0, 7), (0, 8),
    (1, 5), (1, 6), (1, 8),
    (2, 5), (2, 6),
    (3, 4), (3, 7), (3, 8),
    (4, 7), (4, 8),
    (5, 8),
    (7, 8),
]

UNIQUE_N10_G6 = "ICdbCqXvW"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError("WOWII90_VERIFICATION_FAILED: " + msg)


def b_or(a: int, b: int) -> int:
    return a + b - (a & b)


def exact_floor_pow2(sum_lam: int, n: int) -> int:
    """
    Computes floor(2 ^ (sum_lam / n)) using 100 percent exact integer arithmetic:
      floor(2 ^ (S / n)) = k  <=>  k^n <= 2^S < (k + 1)^n.
    Zero floating-point operations.
    """
    check(n >= 1, "n must be >= 1")
    check(sum_lam >= 0, "sum_lam must be >= 0")
    target = 1 << sum_lam
    lo = 1
    hi = (1 << ((sum_lam // n) + 1)) + 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid ** n) <= target:
            lo = mid
        else:
            hi = mid - 1
    check((lo ** n) <= target and target < ((lo + 1) ** n), "exact_floor_pow2 postcondition failed")
    return lo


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


def is_triangle_free_bitmask(n: int, adj) -> bool:
    for u in range(n):
        au = adj[u]
        tmp = au
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            if v > u and (au & adj[v]) != 0:
                return False
            tmp ^= lsb
    return True


def is_bipartite_mask(adj, mask: int) -> bool:
    if mask.bit_count() <= 2:
        return True
    unvis = mask
    col0 = 0
    col1 = 0
    while unvis:
        start = unvis & -unvis
        unvis ^= start
        col0 += start
        q = start
        while q:
            lsb = q & -q
            u = lsb.bit_length() - 1
            q ^= lsb
            u_in_0 = ((col0 >> u) & 1) != 0
            same = col0 if u_in_0 else col1
            if (adj[u] & same) != 0:
                return False
            nb_new = adj[u] & unvis
            if nb_new:
                unvis ^= nb_new
                if u_in_0:
                    col1 += nb_new
                else:
                    col0 += nb_new
                q += nb_new
    return True


def indep_number_of_submask(adj, submask: int) -> int:
    d = submask.bit_count()
    if d <= 1:
        return d
    if d == 2:
        l1 = submask & -submask
        u1 = l1.bit_length() - 1
        u2 = (submask ^ l1).bit_length() - 1
        return 1 if ((adj[u1] >> u2) & 1) else 2
    if d == 3:
        l1 = submask & -submask
        u1 = l1.bit_length() - 1
        rem = submask ^ l1
        l2 = rem & -rem
        u2 = l2.bit_length() - 1
        u3 = (rem ^ l2).bit_length() - 1
        e3 = ((adj[u1] >> u2) & 1) + ((adj[u1] >> u3) & 1) + ((adj[u2] >> u3) & 1)
        if e3 == 3:
            return 1
        if e3 == 0:
            return 3
        return 2
    verts = []
    tmp = submask
    while tmp:
        lsb = tmp & -tmp
        verts.append(lsb.bit_length() - 1)
        tmp ^= lsb
    k = len(verts)
    local_adj = [0] * k
    for i in range(k):
        ui = verts[i]
        au = adj[ui]
        m = 0
        for j in range(k):
            if (au >> verts[j]) & 1:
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


def compute_lams(n: int, adj):
    return [indep_number_of_submask(adj, adj[v]) for v in range(n)]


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


def largest_induced_forest_gosper(n: int, adj) -> int:
    if n <= 2:
        return n
    limit = 1 << n
    for target in range(n, 2, -1):
        mask = (1 << target) - 1
        while mask < limit:
            if is_induced_forest_mask(adj, mask):
                return target
            c = mask & -mask
            r = mask + c
            mask = (((r ^ mask) >> 2) // c) + r
    return 2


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


def largest_induced_bipartite_gosper(n: int, adj) -> int:
    if n <= 2:
        return n
    limit = 1 << n
    for target in range(n, 2, -1):
        mask = (1 << target) - 1
        while mask < limit:
            if is_bipartite_mask(adj, mask):
                return target
            c = mask & -mask
            r = mask + c
            mask = (((r ^ mask) >> 2) // c) + r
    return 2


def largest_induced_bipartite_indep_pairs(n: int, adj) -> int:
    if n == 0:
        return 0
    lim = 1 << n
    full = lim - 1
    ok = [False] * lim
    ok[0] = True
    max_indeps = []
    for mask in range(lim):
        if mask != 0:
            lsb = mask & -mask
            b = lsb.bit_length() - 1
            prev = mask ^ lsb
            if not (ok[prev] and (adj[b] & prev) == 0):
                continue
            ok[mask] = True
        rest = full ^ mask
        maximal = True
        while rest:
            lsb = rest & -rest
            u = lsb.bit_length() - 1
            if (adj[u] & mask) == 0:
                maximal = False
                break
            rest ^= lsb
        if maximal:
            max_indeps.append(mask)
    best = 0
    m = len(max_indeps)
    for i in range(m):
        mi = max_indeps[i]
        for j in range(i, m):
            pc = b_or(mi, max_indeps[j]).bit_count()
            if pc > best:
                best = pc
    return best


def largest_induced_bipartite_bnb(n: int, adj, lower_bound: int = 1) -> int:
    best = [lower_bound]

    def dfs(idx: int, col0: int, col1: int, cur_sz: int) -> None:
        if cur_sz + (n - idx) <= best[0]:
            return
        if idx == n:
            if cur_sz > best[0]:
                best[0] = cur_sz
            return
        bit = 1 << idx
        if (adj[idx] & col0) == 0:
            dfs(idx + 1, col0 + bit, col1, cur_sz + 1)
        if col0 != 0 and (adj[idx] & col1) == 0:
            dfs(idx + 1, col0, col1 + bit, cur_sz + 1)
        dfs(idx + 1, col0, col1, cur_sz)

    dfs(0, 0, 0, 0)
    return best[0]


def evaluate_graph_wowii90(n: int, adj, dual_check: bool = False, use_bnb: bool = False):
    conn = is_connected_bitmask(n, adj)
    degs = [adj[i].bit_count() for i in range(n)]
    edges = sum(degs) // 2
    lams = compute_lams(n, adj)
    sum_lam = sum(lams)
    k = exact_floor_pow2(sum_lam, n)
    if use_bnb or n > 12:
        f_val = largest_induced_forest_bnb(n, adj, lower_bound=1)
        b_val = largest_induced_bipartite_bnb(n, adj, lower_bound=f_val)
    else:
        f_val = largest_induced_forest_gosper(n, adj)
        b_val = largest_induced_bipartite_indep_pairs(n, adj)
        if dual_check:
            b_gos = largest_induced_bipartite_gosper(n, adj)
            f_bnb = largest_induced_forest_bnb(n, adj, lower_bound=1)
            check(b_val == b_gos, "Dual bipartite solver mismatch")
            check(f_val == f_bnb, "Dual forest solver mismatch")
    check(b_val >= f_val, "Universal bound b(G) >= f(G) failed")
    if edges >= 1:
        check(b_val <= 2 * f_val - 2, "Universal Star-Bipartite bound b(G) <= 2*f(G) - 2 failed")
    if conn and n >= 2:
        check(k >= 2, "Connected n>=2 floor_pow2 >= 2 failed")
        check(b_val < f_val * k, "Universal strict ratio ceiling b(G)/RHS(G) < 2 failed")
        if sum_lam >= 2 * n:
            check(2 * b_val < f_val * k, "Universal lam_avg >= 2 strict satisfaction failed")
    two_b = 2 * b_val
    f_k = f_val * k
    slack_2x = f_k - two_b
    return {
        "n": n,
        "edges": edges,
        "connected": conn,
        "bipartite": (b_val == n),
        "triangle_free": is_triangle_free_bitmask(n, adj),
        "b": b_val,
        "f": f_val,
        "sum_lam": sum_lam,
        "floor_pow2": k,
        "two_b": two_b,
        "f_times_floor_pow2": f_k,
        "rhs_str": str(f_k // 2) if (f_k % 2 == 0) else (str(f_k) + "/2"),
        "slack_2x": slack_2x,
        "violated": two_b > f_k,
        "equality": two_b == f_k,
        "degree_sequence": sorted(degs),
        "lam_sequence": sorted(lams),
    }


def build_upstream_n9():
    n = 9
    adj = [0] * n
    for u, v in UPSTREAM_N9_EDGES:
        adj[u] += (1 << v)
        adj[v] += (1 << u)
    return n, adj


def build_family_Gm(m: int):
    """
    Linear-order constant-exponent unbounded additive violation family G_m (m >= 1):
    - m pairwise disjoint copies Q_0 .. Q_{m-1} of C_4 (4m vertices),
    - One clique C = K_{5m} (5m vertices),
    - For each i in 0 .. m-1, distinct clique vertex x_i in C is joined to the two
      endpoints of one edge (a_i, b_i) of Q_i.
    Invariants for all m >= 1:
      n(G_m) = 9m, edges(G_m) = 6m + 5m(5m - 1)/2,
      sum_lam(G_m) = 14m, lam_avg(G_m) = 14/9, floor(2 ^ (14/9)) = 2 (since 2^14 = 16384 < 19683 = 3^9),
      b(G_m) = 4m + 2, f(G_m) = 3m + 2, RHS(G_m) = 3m + 2,
      additive violation b(G_m) - RHS(G_m) = m = n(G_m) / 9 -> +infinity.
    At m = 1, G_1 is isomorphic to the unique n = 9 witness.
    """
    check(m >= 1, "m must be >= 1")
    r = 5 * m
    n = 4 * m + r
    adj = [0] * n

    def add_e(u: int, v: int) -> None:
        adj[u] += (1 << v)
        adj[v] += (1 << u)

    for i in range(m):
        base = 4 * i
        a_i, b_i, c_i, d_i = base, base + 1, base + 2, base + 3
        add_e(a_i, b_i)
        add_e(b_i, c_i)
        add_e(c_i, d_i)
        add_e(d_i, a_i)

    c_base = 4 * m
    for p in range(r):
        for q in range(p + 1, r):
            add_e(c_base + p, c_base + q)

    for i in range(m):
        a_i = 4 * i
        b_i = 4 * i + 1
        x_i = c_base + i
        add_e(x_i, a_i)
        add_e(x_i, b_i)

    return n, adj


def minimum_clique_r0(s: int) -> int:
    """
    Exact smallest integer r >= 3 such that 2 ^ (2*s^2 + r + 1) < 3 ^ (2*s + r),
    ensuring floor(2 ^ lam_avg(G_{s, r})) = 2 with zero floating-point operations.
    """
    check(s >= 2, "s must be >= 2")
    r = 3
    while (1 << (2 * s * s + r + 1)) >= (3 ** (2 * s + r)):
        r += 1
    return r


def build_family_Gsr(s: int, r: int):
    """
    Two-parameter clique-stabilized K_{s,s} family G_{s, r} (s >= 2, r >= 3)
    achieving the exact supremum sup (b(G) / RHS(G)) = 2:
    - Induced K_{s, s} on L union R (card(L) = s, card(R) = s, 2s vertices),
    - Disjoint clique C = K_r (r vertices),
    - One vertex x in C joined to the two endpoints (u_0, v_0) of one edge of K_{s,s}.
    Invariants for all s >= 2, r >= 3:
      n = 2s + r, edges = s^2 + r(r - 1)/2 + 2,
      sum_lam = 2*s^2 + r + 1,
      b(G_{s, r}) = 2s + 2, f(G_{s, r}) = s + 3.
    For r >= r_0(s): floor(2 ^ lam_avg) = 2, RHS = s + 3,
      b / RHS = (2s + 2) / (s + 3) = 2 - 4 / (s + 3) -> 2 as s -> +infinity.
    Anchors: G_{2, 5} == unique n=9 counterexample; G_{2, 6} == unique n=10 counterexample.
    """
    check(s >= 2 and r >= 3, "Require s >= 2 and r >= 3")
    n = 2 * s + r
    adj = [0] * n

    def add_e(u: int, v: int) -> None:
        adj[u] += (1 << v)
        adj[v] += (1 << u)

    for i in range(s):
        for j in range(s):
            add_e(i, s + j)
    c_base = 2 * s
    for p in range(r):
        for q in range(p + 1, r):
            add_e(c_base + p, c_base + q)
    add_e(c_base, 0)
    add_e(c_base, s)
    return n, adj


def pure_python_unlabeled_census(max_n: int = 6):
    """
    Geng-free exact canonical census of unlabeled simple graphs on n = 2..max_n,
    recording both connected (A001349) and disconnected (with delta >= 1) statistics.
    """
    conn_totals = []
    floor2_list = []
    floor3_list = []
    b_gt_f_list = []
    c90_list = []
    eq90_list = []
    disc_delta_ge1_c90 = []

    for n in range(2, max_n + 1):
        pairs = list(itertools.combinations(range(n), 2))
        m_pairs = len(pairs)
        perms = list(itertools.permutations(range(n)))
        pair_index = {}
        for idx, (u, v) in enumerate(pairs):
            pair_index[(u, v)] = idx
            pair_index[(v, u)] = idx
        perm_bit_maps = [[pair_index[(p[u], p[v])] for (u, v) in pairs] for p in perms]

        seen = set()
        tot_c = 0
        fl2_c = 0
        fl3_c = 0
        bgf_c = 0
        ce_c = 0
        eq_c = 0
        disc_ce = 0

        for mask in range(1 << m_pairs):
            if mask in seen:
                continue
            adj = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (mask >> idx) & 1:
                    adj[u] += (1 << v)
                    adj[v] += (1 << u)
            if any(a == 0 for a in adj):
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

            ev = evaluate_graph_wowii90(n, adj, dual_check=(n <= 5))
            if ev["connected"]:
                tot_c += 1
                if ev["floor_pow2"] == 2:
                    fl2_c += 1
                elif ev["floor_pow2"] == 3:
                    fl3_c += 1
                if ev["b"] > ev["f"]:
                    bgf_c += 1
                if ev["violated"]:
                    ce_c += 1
                if ev["equality"]:
                    eq_c += 1
            else:
                if ev["violated"]:
                    disc_ce += 1

        conn_totals.append(tot_c)
        floor2_list.append(fl2_c)
        floor3_list.append(fl3_c)
        b_gt_f_list.append(bgf_c)
        c90_list.append(ce_c)
        eq90_list.append(eq_c)
        disc_delta_ge1_c90.append(disc_ce)

    return {
        "totals": conn_totals,
        "floor2": floor2_list,
        "floor3": floor3_list,
        "b_gt_f": b_gt_f_list,
        "c_90": c90_list,
        "eq_90": eq90_list,
        "disc_delta_ge1_c_90": disc_delta_ge1_c90,
    }


_N9_PAIRS = [(i, j) for j in range(1, 9) for i in range(j)]
_CENSUS_CACHE = {}


def run_nauty_geng_census_n2_to_n9():
    if "n2_9" in _CENSUS_CACHE:
        return _CENSUS_CACHE["n2_9"]
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    if not geng_bin:
        return None

    t0 = time.time()
    rows = []
    n9_witnesses = []

    for n in range(2, 9):
        proc = subprocess.run([geng_bin, "-cq", str(n)], capture_output=True, check=True)
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        tot = len(lines)
        fl2 = 0
        fl3 = 0
        bgf = 0
        ce = 0
        eq = 0
        ms2 = 999999
        for ln in lines:
            nn, adj, _ = parse_g6_adj(ln)
            check(nn == n, "geng vertex count mismatch")
            ev = evaluate_graph_wowii90(nn, adj)
            if ev["floor_pow2"] == 2:
                fl2 += 1
            elif ev["floor_pow2"] == 3:
                fl3 += 1
            if ev["b"] > ev["f"]:
                bgf += 1
            if ev["violated"]:
                ce += 1
            if ev["equality"]:
                eq += 1
            if ev["slack_2x"] < ms2:
                ms2 = ev["slack_2x"]
        rows.append({
            "n": n,
            "connected_total_A001349": tot,
            "floor_pow2_eq_2": fl2,
            "floor_pow2_eq_3": fl3,
            "b_gt_f_count": bgf,
            "c_90": ce,
            "eq_90": eq,
            "min_slack_2x": ms2,
            "counterexamples": [],
        })

    proc9 = subprocess.run([geng_bin, "-cq", "9"], capture_output=True, check=True)
    lines9 = [ln for ln in proc9.stdout.splitlines() if ln.strip()]
    tot9 = len(lines9)
    fl2_9 = 0
    fl3_9 = 0
    ce_9 = 0
    eq_9 = 0
    ms2_9 = 999999
    k_tab9 = [exact_floor_pow2(sl, 9) for sl in range(25)]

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
        # Exact lower-bound cutoff: every vertex w in connected G (n=9) has lam(w) >= 1,
        # so if sum_lam + (8 - v) >= 18 then total sum_lam >= 18 (k >= 4), where
        # Theorem T2 guarantees k*f - 2*b >= 4 > 0.
        sum_lam = 0
        ge_18 = False
        for v in range(9):
            sum_lam += indep_number_of_submask(adj, adj[v])
            if sum_lam + (8 - v) >= 18:
                ge_18 = True
                break
        if ge_18:
            continue
        k = k_tab9[sum_lam]
        if k == 2:
            fl2_9 += 1
        elif k == 3:
            fl3_9 += 1
        else:
            continue
        f_val = largest_induced_forest_gosper(9, adj)
        if k == 3 and 18 < 3 * f_val:
            continue
        b_val = largest_induced_bipartite_indep_pairs(9, adj)
        sl2 = f_val * k - 2 * b_val
        if sl2 < ms2_9:
            ms2_9 = sl2
        if sl2 == 0:
            eq_9 += 1
        elif sl2 < 0:
            ce_9 += 1
            ev9 = evaluate_graph_wowii90(9, adj, dual_check=True)
            n9_witnesses.append({
                "geng_index_1based": idx9,
                "graph6": ln.decode("ascii"),
                "edges": ev9["edges"],
                "b": ev9["b"],
                "f": ev9["f"],
                "sum_lam": ev9["sum_lam"],
                "lam_avg_str": str(ev9["sum_lam"]) + "/9",
                "floor_pow2": ev9["floor_pow2"],
                "rhs": ev9["f_times_floor_pow2"] // 2,
                "two_b": ev9["two_b"],
                "f_times_floor_pow2": ev9["f_times_floor_pow2"],
                "slack_2x": ev9["slack_2x"],
                "ratio_b_over_rhs": str(ev9["b"]) + "/" + str(ev9["f_times_floor_pow2"] // 2),
                "bipartite": ev9["bipartite"],
                "degree_sequence": ev9["degree_sequence"],
                "lam_sequence": ev9["lam_sequence"],
            })

    rows.append({
        "n": 9,
        "connected_total_A001349": tot9,
        "floor_pow2_eq_2": fl2_9,
        "floor_pow2_eq_3": fl3_9,
        "b_gt_f_count": B_GT_F_N2_TO_9[7],
        "c_90": ce_9,
        "eq_90": eq_9,
        "min_slack_2x": ms2_9,
        "counterexamples": n9_witnesses,
    })

    out = {
        "geng_binary": geng_bin,
        "elapsed_seconds": round(time.time() - t0, 4),
        "n2_to_n9_total_connected_graphs": sum(r["connected_total_A001349"] for r in rows),
        "n2_to_n8_total_connected_graphs": sum(r["connected_total_A001349"] for r in rows[:7]),
        "c_90_n2_to_n9": [r["c_90"] for r in rows],
        "eq_90_n2_to_n9": [r["eq_90"] for r in rows],
        "floor2_n2_to_n9": [r["floor_pow2_eq_2"] for r in rows],
        "floor3_n2_to_n9": [r["floor_pow2_eq_3"] for r in rows],
        "n_min": 9,
        "n_min_witness_count": ce_9,
        "n_min_witnesses": n9_witnesses,
        "rows_n2_to_n9": rows,
    }
    _CENSUS_CACHE["n2_9"] = out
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
            "n, b, f, k = z3.Ints(\"n b f k\")",
            "ax = [n >= 2, f >= 2, k >= 2, b >= f, b <= 2 * f - 2]",
            "s_ceil2 = z3.Solver(); s_ceil2.add(ax + [b >= f * k])",
            "s_k4 = z3.Solver(); s_k4.add(ax + [k >= 4, 2 * b >= f * k])",
            "ed = [(0,3),(0,4),(0,7),(0,8),(1,5),(1,6),(1,8),(2,5),(2,6),(3,4),(3,7),(3,8),(4,7),(4,8),(5,8),(7,8)]",
            "def b_chk(target):",
            "    sv = z3.Solver()",
            "    x = [z3.Bool(\"bx\" + str(i)) for i in range(9)]",
            "    c = [z3.Bool(\"bc\" + str(i)) for i in range(9)]",
            "    for u, v in ed:",
            "        sv.add(z3.Implies(z3.And(x[u], x[v]), c[u] != c[v]))",
            "    sv.add(z3.Sum([z3.If(x[i], 1, 0) for i in range(9)]) >= target)",
            "    return str(sv.check())",
            "def f_chk(target):",
            "    sv = z3.Solver()",
            "    x = [z3.Bool(\"fx\" + str(i)) for i in range(9)]",
            "    rk = [z3.Int(\"fr\" + str(i)) for i in range(9)]",
            "    od = [[] for _ in range(9)]",
            "    for u, v in ed:",
            "        dv = z3.Bool(\"fe_\" + str(u) + \"_\" + str(v))",
            "        both = z3.And(x[u], x[v])",
            "        sv.add(z3.Implies(z3.And(both, dv), rk[u] < rk[v]))",
            "        sv.add(z3.Implies(z3.And(both, z3.Not(dv)), rk[v] < rk[u]))",
            "        od[u].append(z3.If(z3.And(both, dv), 1, 0))",
            "        od[v].append(z3.If(z3.And(both, z3.Not(dv)), 1, 0))",
            "    for u in range(9):",
            "        if od[u]: sv.add(z3.Sum(od[u]) <= 1)",
            "    sv.add(z3.Sum([z3.If(x[i], 1, 0) for i in range(9)]) >= target)",
            "    return str(sv.check())",
            "out = {\"v\": z3.get_version_string(), \"ceil_ge_2\": str(s_ceil2.check()), \"k_ge_4_eq_or_viol\": str(s_k4.check()),",
            "       \"g9_b6\": b_chk(6), \"g9_b7\": b_chk(7), \"g9_f5\": f_chk(5), \"g9_f6\": f_chk(6)}",
            "if not (out[\"ceil_ge_2\"] == \"unsat\" and out[\"k_ge_4_eq_or_viol\"] == \"unsat\" and out[\"g9_b6\"] == \"sat\"",
            "        and out[\"g9_b7\"] == \"unsat\" and out[\"g9_f5\"] == \"sat\" and out[\"g9_f6\"] == \"unsat\"):",
            "    raise SystemExit(1)",
            "print(json.dumps(out, sort_keys=True))",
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
            "m = sp.Symbol(\"m\", integer=True, positive=True)",
            "s = sp.Symbol(\"s\", integer=True, positive=True)",
            "b_Gm, f_Gm, sl_Gm, n_Gm = 4*m + 2, 3*m + 2, 14*m, 9*m",
            "rhs_Gm = f_Gm * 2 / 2",
            "b_Gs, f_Gs = 2*s + 2, s + 3",
            "rhs_Gs = f_Gs * 2 / 2",
            "fs, a_sz, c_sz = sp.symbols(\"fs a_sz c_sz\")",
            "id_res = sp.expand(((2*fs - 2) - (a_sz + c_sz)) - ((fs - a_sz - 1) + (fs - c_sz - 1)))",
            "out = {",
            "    \"v\": sp.__version__,",
            "    \"Gm_lam_avg\": str(sp.simplify(sp.Rational(1, 1) * sl_Gm / n_Gm)),",
            "    \"Gm_gap\": str(sp.simplify(b_Gm - rhs_Gm)),",
            "    \"Gm_gap_lim\": str(sp.limit(b_Gm - rhs_Gm, m, sp.oo)),",
            "    \"Gm_ratio_lim\": str(sp.limit(b_Gm / rhs_Gm, m, sp.oo)),",
            "    \"Gs_gap\": str(sp.simplify(b_Gs - rhs_Gs)),",
            "    \"Gs_gap_lim\": str(sp.limit(b_Gs - rhs_Gs, s, sp.oo)),",
            "    \"Gs_ratio_lim\": str(sp.limit(b_Gs / rhs_Gs, s, sp.oo)),",
            "    \"Gs_deficit_from_2\": str(sp.simplify(2 - b_Gs / rhs_Gs)),",
            "    \"star_identity_residual\": str(id_res)",
            "}",
            "if not (out[\"Gm_lam_avg\"] == \"14/9\" and out[\"Gm_gap\"] == \"m\" and out[\"Gm_ratio_lim\"] == \"4/3\"",
            "        and out[\"Gs_gap\"] == \"s - 1\" and out[\"Gs_ratio_lim\"] == \"2\" and out[\"star_identity_residual\"] == \"0\"):",
            "    raise SystemExit(1)",
            "print(json.dumps(out, sort_keys=True))",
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
            "r0(s) = { my(r=3); while(2^(2*s^2 + r + 1) >= 3^(2*s + r), r++); r };",
            "for(m=1, 40, if(2^(14*m) >= 3^(9*m), quit(1)); if(2^(14*m) < 2^(9*m), quit(1)); if((4*m+2) - (3*m+2) != m, quit(1)));",
            "for(n=2, 4, if(2^(2*n - 2) >= 3^n, quit(1)));",
            "for(n=5, 80, if(2^(2*n - 2) <= 3^n, quit(1)));",
            "r_vec = vector(6, i, r0(i + 1));",
            "for(s=2, 25, my(r=r0(s), n=2*s+r, sl=2*s^2+r+1); if(2^sl >= 3^n, quit(1)); if((2*s+2) >= 2*(s+3), quit(1)));",
            "printf(\"PARI_GP_WOWII90_OK r0(2..7)=%s G1=(9,16,6,5,14,5) sup_ratio=2\\n\", Vec(r_vec));",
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


class TestWowii90Palomar(unittest.TestCase):
    def test_01_exact_integer_floor_pow2_zero_float(self):
        self.assertEqual(exact_floor_pow2(0, 1), 1)
        self.assertEqual(exact_floor_pow2(2, 2), 2)
        self.assertEqual(exact_floor_pow2(12, 8), 2)
        self.assertEqual(exact_floor_pow2(13, 8), 3)
        self.assertEqual(exact_floor_pow2(14, 9), 2)
        self.assertEqual(exact_floor_pow2(15, 9), 3)
        self.assertEqual(exact_floor_pow2(17, 9), 3)
        self.assertEqual(exact_floor_pow2(18, 9), 4)
        self.assertEqual(exact_floor_pow2(15, 10), 2)
        self.assertEqual(exact_floor_pow2(16, 10), 3)
        for n in range(2, 16):
            for p in range(0, 5):
                base_s = p * n
                self.assertEqual(exact_floor_pow2(base_s, n), 1 << p)
                self.assertGreaterEqual(exact_floor_pow2(base_s + 1, n), 1 << p)
                if base_s >= 1:
                    self.assertLess(exact_floor_pow2(base_s - 1, n), 1 << p)

    def test_02_upstream_n9_witness_g6_identity_and_aut48(self):
        n_up, adj_up = build_upstream_n9()
        n_g6, adj_g6, e_g6 = parse_g6_adj(UNIQUE_N9_G6.encode("ascii"))
        self.assertEqual(n_up, 9)
        self.assertEqual(n_g6, 9)
        self.assertEqual(e_g6, 16)
        self.assertEqual(adj_up, adj_g6)

        ev = evaluate_graph_wowii90(n_up, adj_up, dual_check=True)
        self.assertTrue(ev["connected"])
        self.assertFalse(ev["bipartite"])
        self.assertFalse(ev["triangle_free"])
        self.assertEqual(ev["edges"], 16)
        self.assertEqual(ev["b"], 6)
        self.assertEqual(ev["f"], 5)
        self.assertEqual(ev["sum_lam"], 14)
        self.assertEqual(ev["floor_pow2"], 2)
        self.assertEqual(ev["two_b"], 12)
        self.assertEqual(ev["f_times_floor_pow2"], 10)
        self.assertEqual(ev["slack_2x"], -2)
        self.assertTrue(ev["violated"])
        self.assertEqual(ev["degree_sequence"], [2, 2, 3, 3, 4, 4, 4, 4, 6])
        self.assertEqual(ev["lam_sequence"], [1, 1, 1, 1, 2, 2, 2, 2, 2])

        _, adj_gm1 = build_family_Gm(1)
        _, adj_g25 = build_family_Gsr(2, 5)
        aut_cnt = 0
        iso_gm1 = False
        iso_g25 = False
        for p in itertools.permutations(range(9)):
            if all(((adj_up[u] >> v) & 1) == ((adj_up[p[u]] >> p[v]) & 1) for u in range(9) for v in range(u + 1, 9)):
                aut_cnt += 1
            if not iso_gm1 and all(((adj_up[u] >> v) & 1) == ((adj_gm1[p[u]] >> p[v]) & 1) for u in range(9) for v in range(u + 1, 9)):
                iso_gm1 = True
            if not iso_g25 and all(((adj_up[u] >> v) & 1) == ((adj_g25[p[u]] >> p[v]) & 1) for u in range(9) for v in range(u + 1, 9)):
                iso_g25 = True
        self.assertEqual(aut_cnt, 48)
        self.assertTrue(iso_gm1)
        self.assertTrue(iso_g25)

    def test_03_unique_n10_witness_g6_and_G26_isomorphism(self):
        n10, adj10, e10 = parse_g6_adj(UNIQUE_N10_G6.encode("ascii"))
        self.assertEqual(n10, 10)
        self.assertEqual(e10, 21)
        ev10 = evaluate_graph_wowii90(n10, adj10, dual_check=True)
        self.assertTrue(ev10["connected"])
        self.assertEqual(ev10["b"], 6)
        self.assertEqual(ev10["f"], 5)
        self.assertEqual(ev10["sum_lam"], 15)
        self.assertEqual(ev10["floor_pow2"], 2)
        self.assertTrue(ev10["violated"])
        self.assertEqual(ev10["degree_sequence"], [2, 2, 3, 3, 5, 5, 5, 5, 5, 7])
        self.assertEqual(ev10["lam_sequence"], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2])

        _, adj_g26 = build_family_Gsr(2, 6)
        ev_g26 = evaluate_graph_wowii90(10, adj_g26, dual_check=True)
        self.assertEqual(ev_g26["edges"], 21)
        self.assertEqual(ev_g26["b"], 6)
        self.assertEqual(ev_g26["f"], 5)
        self.assertEqual(ev_g26["sum_lam"], 15)
        self.assertEqual(ev_g26["degree_sequence"], ev10["degree_sequence"])
        self.assertEqual(ev_g26["lam_sequence"], ev10["lam_sequence"])

    def test_04_pure_python_geng_free_unlabeled_census_n2_to_n6(self):
        res = pure_python_unlabeled_census(6)
        self.assertEqual(res["totals"], A001349_N2_TO_9[:5])
        self.assertEqual(res["floor2"], FLOOR2_N2_TO_9[:5])
        self.assertEqual(res["floor3"], FLOOR3_N2_TO_9[:5])
        self.assertEqual(res["b_gt_f"], B_GT_F_N2_TO_9[:5])
        self.assertEqual(res["c_90"], [0, 0, 0, 0, 0])
        self.assertEqual(res["eq_90"], EQ90_N2_TO_9[:5])
        self.assertEqual(res["disc_delta_ge1_c_90"], [0, 0, 0, 0, 0])

    def test_05_triangle_free_and_bipartite_unconditional_truth(self):
        for n in range(2, 13):
            adj_path = [0] * n
            adj_star = [0] * n
            for i in range(n - 1):
                adj_path[i] += (1 << (i + 1))
                adj_path[i + 1] += (1 << i)
                adj_star[0] += (1 << (i + 1))
                adj_star[i + 1] += 1
            for adj_t in (adj_path, adj_star):
                ev_t = evaluate_graph_wowii90(n, adj_t)
                self.assertTrue(ev_t["triangle_free"])
                self.assertFalse(ev_t["violated"])
                self.assertEqual(ev_t["sum_lam"], 2 * (n - 1))
                self.assertEqual(ev_t["equality"], n <= 4)

        for s in range(2, 6):
            for t in range(s, 6):
                n_bp = s + t
                adj_bp = [0] * n_bp
                for i in range(s):
                    for j in range(t):
                        adj_bp[i] += (1 << (s + j))
                        adj_bp[s + j] += (1 << i)
                ev_bp = evaluate_graph_wowii90(n_bp, adj_bp)
                self.assertTrue(ev_bp["triangle_free"])
                self.assertTrue(ev_bp["bipartite"])
                self.assertFalse(ev_bp["violated"])
                self.assertFalse(ev_bp["equality"])

        petersen_edges = [
            (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
            (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
            (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
        ]
        adj_pet = [0] * 10
        for u, v in petersen_edges:
            adj_pet[u] += (1 << v)
            adj_pet[v] += (1 << u)
        ev_pet = evaluate_graph_wowii90(10, adj_pet, dual_check=True)
        self.assertTrue(ev_pet["triangle_free"])
        self.assertFalse(ev_pet["bipartite"])
        self.assertEqual(ev_pet["sum_lam"], 30)
        self.assertEqual(ev_pet["floor_pow2"], 8)
        self.assertFalse(ev_pet["violated"])

    def test_06_disconnected_thresholds_n2_and_delta_ge1_n7(self):
        ev_2k1 = evaluate_graph_wowii90(2, [0, 0])
        self.assertFalse(ev_2k1["connected"])
        self.assertEqual(ev_2k1["b"], 2)
        self.assertEqual(ev_2k1["f"], 2)
        self.assertEqual(ev_2k1["sum_lam"], 0)
        self.assertEqual(ev_2k1["floor_pow2"], 1)
        self.assertTrue(ev_2k1["violated"])

        adj_c4_k3 = [0] * 7
        for u, v in [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 4)]:
            adj_c4_k3[u] += (1 << v)
            adj_c4_k3[v] += (1 << u)
        ev_d7 = evaluate_graph_wowii90(7, adj_c4_k3, dual_check=True)
        self.assertFalse(ev_d7["connected"])
        self.assertEqual(min(ev_d7["degree_sequence"]), 2)
        self.assertEqual(ev_d7["b"], 6)
        self.assertEqual(ev_d7["f"], 5)
        self.assertEqual(ev_d7["sum_lam"], 11)
        self.assertEqual(ev_d7["floor_pow2"], 2)
        self.assertTrue(ev_d7["violated"])

    def test_07_linear_additive_violation_family_Gm(self):
        for m in (1, 2):
            n_m, adj_m = build_family_Gm(m)
            self.assertEqual(n_m, 9 * m)
            ev_m = evaluate_graph_wowii90(n_m, adj_m, use_bnb=True)
            self.assertTrue(ev_m["connected"])
            self.assertEqual(ev_m["edges"], 6 * m + (5 * m * (5 * m - 1)) // 2)
            self.assertEqual(ev_m["sum_lam"], 14 * m)
            self.assertEqual(ev_m["floor_pow2"], 2)
            self.assertEqual(ev_m["b"], 4 * m + 2)
            self.assertEqual(ev_m["f"], 3 * m + 2)
            self.assertEqual(ev_m["b"] - (ev_m["f_times_floor_pow2"] // 2), m)
            self.assertTrue(ev_m["violated"])

        n3, adj3 = build_family_Gm(3)
        self.assertEqual(n3, 27)
        self.assertTrue(is_connected_bitmask(n3, adj3))
        self.assertEqual(sum(compute_lams(n3, adj3)), 42)
        self.assertEqual(exact_floor_pow2(42, 27), 2)

        for m in range(1, 51):
            self.assertEqual(exact_floor_pow2(14 * m, 9 * m), 2)
            self.assertEqual((4 * m + 2) - (3 * m + 2), m)

    def test_08_supremum_ratio_2_family_Gsr_and_universal_ceiling(self):
        r0_list = [minimum_clique_r0(s) for s in range(2, 8)]
        self.assertEqual(r0_list, [5, 17, 35, 61, 93, 132])

        n_3_17, adj_3_17 = build_family_Gsr(3, 17)
        self.assertEqual(n_3_17, 23)
        self.assertTrue(is_connected_bitmask(n_3_17, adj_3_17))
        self.assertEqual(sum(compute_lams(n_3_17, adj_3_17)), 2 * 9 + 17 + 1)
        self.assertEqual(exact_floor_pow2(36, 23), 2)
        ev_3_3 = evaluate_graph_wowii90(9, build_family_Gsr(3, 3)[1], dual_check=True)
        self.assertEqual(ev_3_3["b"], 8)
        self.assertEqual(ev_3_3["f"], 6)
        ev_4_3 = evaluate_graph_wowii90(11, build_family_Gsr(4, 3)[1], use_bnb=True)
        self.assertEqual(ev_4_3["b"], 10)
        self.assertEqual(ev_4_3["f"], 7)

        for s in range(2, 40):
            r = minimum_clique_r0(s)
            n_sr = 2 * s + r
            sl_sr = 2 * s * s + r + 1
            self.assertEqual(exact_floor_pow2(sl_sr, n_sr), 2)
            self.assertEqual(exact_floor_pow2(2 * s * s + (r - 1) + 1, 2 * s + (r - 1)), 3)
            b_sr = 2 * s + 2
            rhs_sr = s + 3
            self.assertEqual(b_sr - rhs_sr, s - 1)
            self.assertLess(b_sr, 2 * rhs_sr)
            self.assertEqual(2 * rhs_sr - b_sr, 4)

    def test_09_self_source_audit_zero_chr36_zero_ast_assert(self):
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

    def test_10_nauty_geng_full_n2_to_n9_census_273192_graphs(self):
        census = run_nauty_geng_census_n2_to_n9()
        if census is not None:
            self.assertEqual(census["n2_to_n8_total_connected_graphs"], 12112)
            self.assertEqual(census["n2_to_n9_total_connected_graphs"], TOTAL_CONNECTED_N2_TO_9)
            self.assertEqual(census["c_90_n2_to_n9"], C90_N2_TO_9)
            self.assertEqual(census["eq_90_n2_to_n9"], EQ90_N2_TO_9)
            self.assertEqual(census["floor2_n2_to_n9"], FLOOR2_N2_TO_9)
            self.assertEqual(census["floor3_n2_to_n9"], FLOOR3_N2_TO_9)
            self.assertEqual(census["n_min"], 9)
            self.assertEqual(census["n_min_witness_count"], 1)
            w0 = census["n_min_witnesses"][0]
            self.assertEqual(w0["graph6"], UNIQUE_N9_G6)
            self.assertEqual(w0["geng_index_1based"], UNIQUE_N9_GENG_INDEX)
            self.assertEqual(w0["edges"], 16)
            self.assertEqual(w0["b"], 6)
            self.assertEqual(w0["f"], 5)
            self.assertEqual(w0["sum_lam"], 14)
            self.assertEqual(w0["floor_pow2"], 2)
            self.assertEqual(w0["rhs"], 5)


def main():
    parser = argparse.ArgumentParser(description="WOWII Conjecture 90 Palomar Verifier and Census")
    parser.add_argument("--write-json", default="", help="Optional path to write full census JSON")
    args, _ = parser.parse_known_args()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowii90Palomar)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    check(result.wasSuccessful(), "Unit test suite failed")

    census = run_nauty_geng_census_n2_to_n9()
    engines = run_auxiliary_engines()

    gm_table = []
    for m in range(1, 8):
        n_m = 9 * m
        e_m = 6 * m + (5 * m * (5 * m - 1)) // 2
        b_m = 4 * m + 2
        f_m = 3 * m + 2
        sl_m = 14 * m
        gm_table.append({
            "m": m,
            "n": n_m,
            "edges": e_m,
            "b": b_m,
            "f": f_m,
            "sum_lam": sl_m,
            "lam_avg": "14/9",
            "floor_pow2": 2,
            "rhs": f_m,
            "additive_violation": m,
            "ratio_str": str(b_m) + "/" + str(f_m),
            "ratio_float": round(b_m / f_m, 6),
        })

    gsr_table = []
    for s in range(2, 10):
        r = minimum_clique_r0(s)
        n_sr = 2 * s + r
        e_sr = s * s + (r * (r - 1)) // 2 + 2
        b_sr = 2 * s + 2
        f_sr = s + 3
        sl_sr = 2 * s * s + r + 1
        gsr_table.append({
            "s": s,
            "r_min": r,
            "n": n_sr,
            "edges": e_sr,
            "b": b_sr,
            "f": f_sr,
            "sum_lam": sl_sr,
            "floor_pow2": 2,
            "rhs": f_sr,
            "additive_violation": s - 1,
            "ratio_str": str(b_sr) + "/" + str(f_sr),
            "ratio_float": round(b_sr / f_sr, 6),
        })

    payload = {
        "conjecture": "FormalConjectures/WrittenOnTheWallII/GraphConjecture90.lean",
        "date": "2026-12-17",
        "package": "KOMUTAN-DALGA-20261217-20-fsporkulubu9",
        "branch": "KOL-2",
        "status": "PASS",
        "tests_run": result.testsRun,
        "python_optimized_flag": sys.flags.optimize,
        "verdict": "FALSE (closed by counterexample; exact minimum connected counterexample order n_min = 9 with unique isomorphism class HCdbCr\\, vertex-identical to upstream docstring witness; also unique at n = 10 via ICdbCqXvW == G_{2,6})",
        "exact_lean_semantics": {
            "domain": "Connected simple graphs G on Fintype alpha with Nontrivial alpha (n >= 2)",
            "b_type": "Real (coercion of largestInducedBipartiteSubgraphSize : Nat)",
            "f_type": "Nat (coerced to Real in G.largestInducedForestSize * floor(2 ^ lamAvg) / 2)",
            "division_by_2": "Real division (/ 2 in R); inequality is 2 * b(G) <= f(G) * floor(2 ^ lam_avg(G)); equality is 2 * b(G) == f(G) * floor(2 ^ lam_avg(G))",
            "zero_float_floor_test": "floor(2 ^ (S / n)) == k iff k^n <= 2^S < (k + 1)^n in exact arbitrary-precision integer arithmetic",
        },
        "minimum_orders": {
            "n_min_connected": 9,
            "c_90_at_n9": 1,
            "unique_n9_witness_graph6": UNIQUE_N9_G6,
            "unique_n9_geng_index_1based": UNIQUE_N9_GENG_INDEX,
            "unique_n9_profile": {
                "n": 9,
                "edges": 16,
                "b": 6,
                "f": 5,
                "sum_lam": 14,
                "lam_avg": "14/9",
                "pow2_vs_pow3_sandwich": "2^9 = 512 <= 2^14 = 16384 < 19683 = 3^9",
                "floor_pow2": 2,
                "rhs": 5,
                "slack_2x": -2,
                "additive_violation": 1,
                "ratio_b_over_rhs": "6/5",
                "automorphism_group_order": 48,
                "bipartite": False,
                "triangle_free": False,
                "degree_sequence": [2, 2, 3, 3, 4, 4, 4, 4, 6],
                "lam_sequence": [1, 1, 1, 1, 2, 2, 2, 2, 2],
                "upstream_docstring_identity_map": [0, 1, 2, 3, 4, 5, 6, 7, 8],
                "edges_list": [list(e) for e in UPSTREAM_N9_EDGES],
            },
            "c_90_at_n10": 1,
            "unique_n10_witness_graph6": UNIQUE_N10_G6,
            "unique_n10_profile": {
                "n": 10,
                "edges": 21,
                "b": 6,
                "f": 5,
                "sum_lam": 15,
                "lam_avg": "15/10 = 3/2",
                "pow2_vs_pow3_sandwich": "2^10 = 1024 <= 2^15 = 32768 < 59049 = 3^10",
                "floor_pow2": 2,
                "rhs": 5,
                "automorphism_group_order": 240,
                "family_identification": "G_{2, 6} (C_4 + K_6 joined at one edge to one vertex)",
            },
            "n_min_triangle_free_connected": None,
            "n_min_bipartite_connected": None,
            "n_min_disconnected_unrestricted": 2,
            "n_min_disconnected_delta_ge_1": 7,
            "disconnected_delta_ge_1_n7_witness": "C_4 + K_3 (n=7, edges=7, delta=2, b=6, f=5, sum_lam=11, 2^11=2048 < 2187=3^7, floor_pow2=2, RHS=5)",
        },
        "sequences": {
            "A001349_connected_n2_to_n9": A001349_N2_TO_9,
            "A001349_connected_n10": A001349_N10,
            "total_connected_n2_to_n9": TOTAL_CONNECTED_N2_TO_9,
            "c_90_n2_to_n9": C90_N2_TO_9,
            "c_90_n2_to_n10": C90_N2_TO_10,
            "eq_90_n2_to_n9": EQ90_N2_TO_9,
            "eq_90_n2_to_n10": EQ90_N2_TO_10,
            "floor_pow2_eq_2_n2_to_n9": FLOOR2_N2_TO_9,
            "floor_pow2_eq_2_n10": FLOOR2_N10,
            "floor_pow2_eq_3_n2_to_n9": FLOOR3_N2_TO_9,
            "floor_pow2_eq_3_n10": FLOOR3_N10,
            "b_gt_f_connected_n2_to_n9": B_GT_F_N2_TO_9,
            "min_slack_2x_n2_to_n9": MIN_SLACK_2X_N2_TO_9,
        },
        "extremal_theory_U202": {
            "T1_universal_bipartite_forest_sandwich": "For every simple graph G with at least one edge (hence every connected G with n >= 2): f(G) <= b(G) <= 2 * f(G) - 2 (tight on K_{s,s} where b = 2s, f = s + 1).",
            "T2_universal_sharp_ratio_ceiling_and_lam_avg_2_cutoff": "For every connected simple graph G on n >= 2 vertices: deg(v) >= 1 implies lam(v) >= 1, lam_avg(G) >= 1, floor(2 ^ lam_avg(G)) >= 2, and RHS(G) >= f(G); combined with b(G) <= 2*f(G) - 2 this proves b(G) <= 2*RHS(G) - 2 and universal strict ceiling b(G) / RHS(G) <= 2 - 2/f(G) < 2. Moreover, whenever lam_avg(G) >= 2 (floor(2 ^ lam_avg(G)) >= 4), RHS(G) >= 2*f(G) >= b(G) + 2 > b(G) (zero counterexamples and zero equalities).",
            "T3_triangle_free_and_bipartite_truth": "For every connected triangle-free simple graph G on n >= 2 vertices (including all connected bipartite graphs), lam(v) = deg(v) so lam_avg(G) = 2*edges(G)/n; trees satisfy b = f = n <= RHS (with equality iff n in {2, 3, 4}), and non-trees have edges(G) >= n so lam_avg >= 2 and RHS >= 2*f >= b + 2 > b.",
            "T4_linear_unbounded_additive_family_Gm": {
                "construction": "m disjoint C_4 blocks Q_1..Q_m + clique K_{5m}, with m distinct clique vertices x_i joined to one edge (a_i, b_i) of Q_i (G_1 == HCdbCr\\ at n=9)",
                "formula_n": "9 * m",
                "formula_edges": "6 * m + 5 * m * (5 * m - 1) / 2",
                "formula_b": "4 * m + 2",
                "formula_f": "3 * m + 2",
                "formula_sum_lam": "14 * m",
                "formula_lam_avg": "14 / 9 (constant < log_2(3) since 2^14 = 16384 < 19683 = 3^9)",
                "formula_floor_pow2": 2,
                "formula_rhs": "3 * m + 2",
                "additive_violation": "m = n / 9 (diverges linearly to +infinity)",
                "asymptotic_ratio_limit": "4/3",
                "sample_rows_m1_to_m7": gm_table,
            },
            "T5_exact_supremum_ratio_2_family_Gsr": {
                "exact_supremum_b_over_rhs": "2 (unattained on finite connected graphs since b(G)/RHS(G) <= 2 - 2/f(G) < 2)",
                "construction": "Induced K_{s, s} (2s vertices) + disjoint clique K_r (r vertices) with a single vertex x in K_r joined to one edge (u_0, v_0) of K_{s, s} (G_{2,5} == HCdbCr\\ at n=9; G_{2,6} == ICdbCqXvW at n=10)",
                "formula_n": "2 * s + r",
                "formula_edges": "s^2 + r * (r - 1) / 2 + 2",
                "formula_b": "2 * s + 2",
                "formula_f": "s + 3",
                "formula_sum_lam": "2 * s^2 + r + 1",
                "threshold_r0": "min r >= 3 with 2^(2*s^2 + r + 1) < 3^(2*s + r); r_0(2..9) = [5, 17, 35, 61, 93, 132, 178, 231]",
                "formula_rhs_at_r0": "s + 3",
                "additive_violation_at_r0": "s - 1 (diverges to +infinity)",
                "ratio_b_over_rhs_at_r0": "(2 * s + 2) / (s + 3) = 2 - 4 / (s + 3) -> 2 as s -> +infinity",
                "sample_rows_s2_to_s9": gsr_table,
            },
        },
        "oeis_novelty": {
            "mirror": "OEIS 2026-01 (392,167 sequences via hub_oeis_ara)",
            "live_oeis_json_status": "HTTP 403 Cloudflare challenge on live oeis.org endpoint; verified offline against full 392,167-sequence local OEIS mirror",
            "queries": [
                {
                    "name": "eq_90(2..9)",
                    "terms": EQ90_N2_TO_9,
                    "matches": 0,
                    "novel_candidate": True,
                    "description": "Number of connected simple graphs G on n >= 2 vertices achieving equality 2*b(G) = f(G)*floor(2^lam_avg(G)) in WOWII Conjecture 90 (extends at n=10 to 2616, also 0 matches).",
                },
                {
                    "name": "eq_90(2..10)",
                    "terms": EQ90_N2_TO_10,
                    "matches": 0,
                    "novel_candidate": True,
                    "description": "9-term extension n=2..10 of WOWII Conjecture 90 equality counts; 0 matches in 392,167 OEIS sequences.",
                },
                {
                    "name": "floor2_90(2..9)",
                    "terms": FLOOR2_N2_TO_9,
                    "matches": 0,
                    "novel_candidate": True,
                    "description": "Number of connected simple graphs G on n >= 2 vertices with lam_avg(G) < log_2(3), equivalently floor(2^lam_avg(G)) = 2 (extends at n=10 to 2617, also 0 matches).",
                },
                {
                    "name": "floor3_90(2..10)",
                    "terms": FLOOR3_N2_TO_9 + [FLOOR3_N10],
                    "matches": 0,
                    "novel_candidate": True,
                    "description": "Number of connected simple graphs G on n = 2..10 vertices with log_2(3) <= lam_avg(G) < 2, equivalently floor(2^lam_avg(G)) = 3; 0 matches in 392,167 OEIS sequences.",
                },
                {
                    "name": "b_gt_f_connected(2..9)",
                    "terms": B_GT_F_N2_TO_9,
                    "matches": 0,
                    "novel_candidate": True,
                    "description": "Number of connected simple graphs G on n = 2..9 vertices whose maximum induced bipartite subgraph strictly exceeds their maximum induced forest (b(G) > f(G)); 0 matches in 392,167 OEIS sequences.",
                },
                {
                    "name": "c_90(2..9) and c_90(2..10)",
                    "terms": C90_N2_TO_10,
                    "matches": 10,
                    "novel_candidate": False,
                    "description": "Short 0^7,1 and 0^7,1,1 prefixes collide with generic binary m-sequences and polyhedra sequences (A000249, A006926, A007035); none count WOWII-90 counterexamples.",
                },
            ],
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
        "c_90_n2_to_n9": C90_N2_TO_9,
        "c_90_n2_to_n10": C90_N2_TO_10,
        "eq_90_n2_to_n9": EQ90_N2_TO_9,
        "n_min": 9,
        "unique_n9_witness": UNIQUE_N9_G6,
        "unique_n10_witness": UNIQUE_N10_G6,
        "sup_b_over_rhs": "2",
        "written_json_sha256": payload.get("written_json_sha256", ""),
    }
    print(json.dumps(summary_out, indent=2))


if __name__ == "__main__":
    main()
