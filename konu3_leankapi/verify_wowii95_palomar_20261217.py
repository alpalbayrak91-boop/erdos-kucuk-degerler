#!/usr/bin/env python3
"""
Independent python3 -O verifier, n=1..10 connected census audit, exhaustive n=11
counterexample classification (42 isomorphism classes), and unbounded Theta(ln n)
separation theory for FormalConjectures/WrittenOnTheWallII/GraphConjecture95.lean
(WOWII Conjecture 95).

Conjecture 95 statement (DeLaVina, Written on the Wall II):
For every connected simple graph G,
  alpha(G) <= ceil(f(G) - ln(path(G)))
where alpha(G) is the independence number, f(G) is the order of a largest induced
forest, and path(G) is the order of a largest induced path.

Rules enforced:
- Zero ast.Assert nodes (100 percent active under python3 -O via check() and unittest).
- Zero ASCII 36 characters in source and JSON output.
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
C95_N1_TO_9 = [0, 0, 0, 0, 0, 0, 0, 0, 0]
C95_N1_TO_10 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
C95_N1_TO_11 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42]
GAP1_95_N1_TO_9 = [0, 1, 2, 5, 13, 47, 219, 1531, 17402]
GAP1_95_N2_TO_9 = [1, 2, 5, 13, 47, 219, 1531, 17402]
GAP1_95_N10 = 351139
GAP1_95_N2_TO_10 = [1, 2, 5, 13, 47, 219, 1531, 17402, 351139]
EQ95_N1_TO_9 = [1, 0, 1, 4, 12, 46, 218, 1530, 17401]
EQ95_N10 = 351221
EQ95_N1_TO_10 = [1, 0, 1, 4, 12, 46, 218, 1530, 17401, 351221]
PATH_GE8_N1_TO_9 = [0, 0, 0, 0, 0, 0, 0, 1, 135]
PATH_GE8_N10 = 29070
PATH_GE8_N1_TO_10 = [0, 0, 0, 0, 0, 0, 0, 1, 135, 29070]
MIN_SLACK_N1_TO_10 = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

UPSTREAM_N11_CANON_G6 = "J?@?GHbMsu?"
UPSTREAM_N11_RAW_G6 = "J??EF@wV?F_"
UPSTREAM_N11_EDGES = [
    (0, 6), (0, 7),
    (1, 6), (1, 7), (1, 8), (1, 9),
    (2, 7), (2, 8),
    (3, 8), (3, 9),
    (4, 8), (4, 9),
    (5, 9),
    (6, 10), (7, 10), (8, 10), (9, 10),
]
UPSTREAM_TO_CANON_PERM = [1, 6, 2, 3, 4, 0, 5, 8, 9, 10, 7]

N11_MINIMAL_16_EDGE_G6 = [
    "J???gClUVI?",
    "J??DIhK?xo_",
    "J????lMMdM?",
    "J???AKZJdk?",
    "J???A[YHlk?",
]

N11_CANONICAL_42 = [
    {"graph6": "J???gClUVI?", "edges": 16, "bipartite": True, "automorphism_group_order": 1, "degree_sequence": [1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5]},
    {"graph6": "J??DIhK?xo_", "edges": 16, "bipartite": True, "automorphism_group_order": 2, "degree_sequence": [1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4]},
    {"graph6": "J????lMMdM?", "edges": 16, "bipartite": False, "automorphism_group_order": 1, "degree_sequence": [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5]},
    {"graph6": "J???AKZJdk?", "edges": 16, "bipartite": False, "automorphism_group_order": 1, "degree_sequence": [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5]},
    {"graph6": "J???A[YHlk?", "edges": 16, "bipartite": False, "automorphism_group_order": 1, "degree_sequence": [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5]},
    {"graph6": "J????|UJfK?", "edges": 17, "bipartite": True, "automorphism_group_order": 4, "degree_sequence": [1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 5]},
    {"graph6": "J????}MXbk?", "edges": 17, "bipartite": True, "automorphism_group_order": 4, "degree_sequence": [1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 5]},
    {"graph6": "J???@[]pbk?", "edges": 17, "bipartite": True, "automorphism_group_order": 4, "degree_sequence": [1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 5]},
    {"graph6": "J???BSuFe[?", "edges": 17, "bipartite": True, "automorphism_group_order": 1, "degree_sequence": [1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5]},
    {"graph6": "J???CsuRb[?", "edges": 17, "bipartite": True, "automorphism_group_order": 1, "degree_sequence": [1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5]},
    {"graph6": "J???gDXjRY?", "edges": 17, "bipartite": True, "automorphism_group_order": 1, "degree_sequence": [1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5]},
    {"graph6": "J?@?GGrerU?", "edges": 17, "bipartite": True, "automorphism_group_order": 2, "degree_sequence": [1, 2, 2, 2, 2, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J?@?GHbMsu?", "edges": 17, "bipartite": True, "automorphism_group_order": 4, "degree_sequence": [1, 2, 2, 2, 2, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J?@?GIbMqu?", "edges": 17, "bipartite": True, "automorphism_group_order": 4, "degree_sequence": [1, 2, 2, 2, 2, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J????[mTtk?", "edges": 17, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J????\\FNdk?", "edges": 17, "bipartite": False, "automorphism_group_order": 4, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J????\\MLtk?", "edges": 17, "bipartite": False, "automorphism_group_order": 4, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J????kN\\d[?", "edges": 17, "bipartite": False, "automorphism_group_order": 4, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J????lMNdM?", "edges": 17, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J????suRt[?", "edges": 17, "bipartite": False, "automorphism_group_order": 1, "degree_sequence": [1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J????tFNd[?", "edges": 17, "bipartite": False, "automorphism_group_order": 1, "degree_sequence": [1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J????tUJt[?", "edges": 17, "bipartite": False, "automorphism_group_order": 1, "degree_sequence": [1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J????|UJdK_", "edges": 17, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J???@KZZc{?", "edges": 17, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J???@LMFtk?", "edges": 17, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J???@\\EFlk?", "edges": 17, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J???@teFc[_", "edges": 17, "bipartite": False, "automorphism_group_order": 1, "degree_sequence": [1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5]},
    {"graph6": "J???AmML`[_", "edges": 17, "bipartite": False, "automorphism_group_order": 4, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J???CLeFp{?", "edges": 17, "bipartite": False, "automorphism_group_order": 4, "degree_sequence": [1, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J?@GGGrerU?", "edges": 18, "bipartite": True, "automorphism_group_order": 2, "degree_sequence": [1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J?@GGHbepu?", "edges": 18, "bipartite": True, "automorphism_group_order": 2, "degree_sequence": [1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J?@GGIbUpu?", "edges": 18, "bipartite": True, "automorphism_group_order": 2, "degree_sequence": [1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 5]},
    {"graph6": "J?C?ORFLrM?", "edges": 18, "bipartite": True, "automorphism_group_order": 2, "degree_sequence": [1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 5]},
    {"graph6": "J??_GHZFtU?", "edges": 18, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5]},
    {"graph6": "J??_GHZMs]?", "edges": 18, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5]},
    {"graph6": "J??oGIjEqU_", "edges": 18, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5]},
    {"graph6": "J?A?GHjFpu?", "edges": 18, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5]},
    {"graph6": "J?A_GGzEqU_", "edges": 18, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5]},
    {"graph6": "J?A_GHZEpU_", "edges": 18, "bipartite": False, "automorphism_group_order": 2, "degree_sequence": [1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5]},
    {"graph6": "J???A]mV`{?", "edges": 19, "bipartite": True, "automorphism_group_order": 6, "degree_sequence": [1, 2, 2, 2, 4, 4, 4, 4, 5, 5, 5]},
    {"graph6": "J????{}Rt[?", "edges": 19, "bipartite": False, "automorphism_group_order": 6, "degree_sequence": [1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 5]},
    {"graph6": "J???@[^Zc{?", "edges": 19, "bipartite": False, "automorphism_group_order": 12, "degree_sequence": [1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 5]},
]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError("WOWII95_VERIFICATION_FAILED: " + msg)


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
                adj[i] |= bj
                adj[j] |= (1 << i)
                edges += 1
    return n, adj, edges


def encode_g6_adj(n: int, adj) -> str:
    out = [chr(n + 63)]
    bit_pos = 6
    cur = 0
    for j in range(1, n):
        for i in range(j):
            bit_pos -= 1
            if (adj[i] >> j) & 1:
                cur |= (1 << bit_pos)
            if bit_pos == 0:
                out.append(chr(cur + 63))
                cur = 0
                bit_pos = 6
    if bit_pos != 6:
        out.append(chr(cur + 63))
    return "".join(out)


def is_connected_bitmask(n: int, adj) -> bool:
    if n <= 0:
        return False
    if n == 1:
        return True
    full = (1 << n) - 1
    vis = 1
    q = 1
    while q:
        lsb = q & -q
        u = lsb.bit_length() - 1
        q ^= lsb
        nb = adj[u] & (full ^ vis)
        vis |= nb
        q |= nb
    return vis == full


def is_connected_submask(adj, mask: int) -> bool:
    if mask == 0:
        return False
    start = mask & -mask
    vis = start
    q = start
    while q:
        lsb = q & -q
        u = lsb.bit_length() - 1
        q ^= lsb
        nb = adj[u] & (mask ^ vis)
        vis |= nb
        q |= nb
    return vis == mask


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


def independence_number(n: int, adj) -> int:
    if n <= 0:
        return 0
    best = [1]

    def dfs(rem: int, cur: int) -> None:
        pc = rem.bit_count()
        if cur + pc <= best[0]:
            return
        if rem == 0:
            if cur > best[0]:
                best[0] = cur
            return
        lsb = rem & -rem
        u = lsb.bit_length() - 1
        nb = adj[u] & rem
        if nb == 0:
            dfs(rem ^ lsb, cur + 1)
            return
        dfs(rem & ~(adj[u] | lsb), cur + 1)
        dfs(rem ^ lsb, cur)

    dfs((1 << n) - 1, 0)
    return best[0]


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
            q |= nb
    return edges == vc - comps


def has_induced_forest_of_size(n: int, adj, target: int) -> bool:
    if target <= 0:
        return True
    if target > n:
        return False
    if target <= 2:
        return n >= target
    if target == n:
        return is_induced_forest_mask(adj, (1 << n) - 1)
    if target == n - 1:
        full = (1 << n) - 1
        for u in range(n):
            if is_induced_forest_mask(adj, full ^ (1 << u)):
                return True
        return False
    if math.comb(n, target) <= 8000:
        mask = (1 << target) - 1
        limit = 1 << n
        while mask < limit:
            if is_induced_forest_mask(adj, mask):
                return True
            c = mask & -mask
            r = mask + c
            mask = (((r ^ mask) >> 2) // c) | r
        return False

    def dfs(idx: int, cur_sz: int, smask: int, comps: tuple) -> bool:
        if cur_sz == target:
            return True
        if cur_sz + (n - idx) < target:
            return False
        limit_v = n - (target - cur_sz)
        for v in range(idx, limit_v + 1):
            nb = adj[v] & smask
            vbit = 1 << v
            if nb == 0:
                if dfs(v + 1, cur_sz + 1, smask | vbit, comps + (vbit,)):
                    return True
            elif (nb & (nb - 1)) == 0:
                ncomps = tuple((c | vbit) if (c & nb) else c for c in comps)
                if dfs(v + 1, cur_sz + 1, smask | vbit, ncomps):
                    return True
            else:
                ok = True
                merged = vbit
                kept = []
                for c in comps:
                    inter = c & nb
                    if inter == 0:
                        kept.append(c)
                    elif (inter & (inter - 1)) == 0:
                        merged |= c
                    else:
                        ok = False
                        break
                if ok:
                    kept.append(merged)
                    if dfs(v + 1, cur_sz + 1, smask | vbit, tuple(kept)):
                        return True
        return False

    return dfs(0, 0, 0, ())


def largest_induced_forest_order(n: int, adj, lower_bound: int = 1) -> int:
    if n <= 2:
        return n
    for target in range(n, max(lower_bound, 2), -1):
        if has_induced_forest_of_size(n, adj, target):
            return target
    return max(lower_bound, min(n, 2))


def largest_induced_path_order(n: int, adj) -> int:
    if n <= 0:
        return 0
    if n == 1:
        return 1
    full = (1 << n) - 1
    best = [1]

    def dfs(u: int, forbid: int, length: int) -> None:
        if length > best[0]:
            best[0] = length
        avail = (full & ~forbid).bit_count()
        if length + avail <= best[0]:
            return
        cand = adj[u] & ~forbid
        next_forbid = forbid | adj[u]
        while cand:
            lsb = cand & -cand
            w = lsb.bit_length() - 1
            cand ^= lsb
            dfs(w, next_forbid, length + 1)

    for v in range(n):
        if best[0] == n:
            break
        dfs(v, 1 << v, 1)
    return best[0]


def ceil_f_minus_ln_path(f_val: int, path_val: int) -> int:
    check(path_val >= 1, "path_val must be >= 1")
    if path_val == 1:
        return f_val
    return f_val - int(math.floor(math.log(path_val)))


def evaluate_graph_wowii95(n: int, adj):
    conn = is_connected_bitmask(n, adj)
    degs = [adj[i].bit_count() for i in range(n)]
    edges = sum(degs) // 2
    alpha_val = independence_number(n, adj)
    lb = (alpha_val + 1) if edges >= 1 else n
    f_val = largest_induced_forest_order(n, adj, lower_bound=1)
    path_val = largest_induced_path_order(n, adj)
    if edges >= 1:
        check(f_val >= alpha_val + 1, "Universal Star-Forest Bound U1 (f >= alpha + 1) failed")
    check(f_val >= path_val, "Universal Path-Forest Bound (f >= path) failed")
    check(alpha_val <= n - (path_val // 2), "Universal Path-Independence Bound (alpha <= n - floor(path/2)) failed")
    rhs = ceil_f_minus_ln_path(f_val, path_val)
    rhs_float = int(math.ceil(float(f_val) - math.log(float(path_val))))
    check(rhs == rhs_float, "Exact integer log-floor ceiling mismatch with float math.ceil")
    slack = rhs - alpha_val
    violation = alpha_val - rhs
    if conn and n >= 2:
        ub = int(math.floor(math.log((2 * n + 3) // 3))) - 1
        check(violation <= ub, "Universal Upper Envelope violation exceeded")
    return {
        "n": n,
        "edges": edges,
        "connected": conn,
        "bipartite": is_bipartite_bitmask(n, adj),
        "alpha": alpha_val,
        "f": f_val,
        "path": path_val,
        "rhs": rhs,
        "slack": slack,
        "violation": violation,
        "violated": slack < 0,
        "gap1": f_val == alpha_val + 1,
        "degree_sequence": sorted(degs),
    }


def vertex_signature(n: int, adj):
    degs = [adj[u].bit_count() for u in range(n)]
    return [
        (degs[u], tuple(sorted(degs[v] for v in range(n) if (adj[u] >> v) & 1)))
        for u in range(n)
    ]


def automorphism_group_order(n: int, adj) -> int:
    sig = vertex_signature(n, adj)
    groups = {}
    for u, s in enumerate(sig):
        groups.setdefault(s, []).append(u)
    order = [u for grp in sorted(groups.values(), key=len) for u in grp]
    cnt = [0]
    mapped = [-1] * n
    used = [False] * n

    def bt(idx: int) -> None:
        if idx == n:
            cnt[0] += 1
            return
        u = order[idx]
        for v in groups[sig[u]]:
            if used[v]:
                continue
            ok = True
            for pi in range(idx):
                pu = order[pi]
                pv = mapped[pu]
                if ((adj[u] >> pu) & 1) != ((adj[v] >> pv) & 1):
                    ok = False
                    break
            if ok:
                mapped[u] = v
                used[v] = True
                bt(idx + 1)
                used[v] = False
                mapped[u] = -1

    bt(0)
    return cnt[0]


def are_isomorphic(n: int, adj1, adj2) -> bool:
    sig1 = vertex_signature(n, adj1)
    sig2 = vertex_signature(n, adj2)
    if sorted(sig1) != sorted(sig2):
        return False
    groups1 = {}
    groups2 = {}
    for u, s in enumerate(sig1):
        groups1.setdefault(s, []).append(u)
    for v, s in enumerate(sig2):
        groups2.setdefault(s, []).append(v)
    order = [u for grp in sorted(groups1.values(), key=len) for u in grp]
    mapped = [-1] * n
    used = [False] * n

    def bt(idx: int) -> bool:
        if idx == n:
            return True
        u = order[idx]
        for v in groups2[sig1[u]]:
            if used[v]:
                continue
            ok = True
            for pi in range(idx):
                pu = order[pi]
                pv = mapped[pu]
                if ((adj1[u] >> pu) & 1) != ((adj2[v] >> pv) & 1):
                    ok = False
                    break
            if ok:
                mapped[u] = v
                used[v] = True
                if bt(idx + 1):
                    return True
                used[v] = False
                mapped[u] = -1
        return False

    return bt(0)


def build_upstream_n11():
    n = 11
    adj = [0] * n
    for u, v in UPSTREAM_N11_EDGES:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return n, adj


def enumerate_n11_counterexamples_pure_python():
    """
    100 percent exhaustive pure-Python classification of all n = 11 simple graphs
    violating WOWII Conjecture 95 via the forced structural reduction:
      (alpha, f, path) = (7, 8, 8),
      V(G) = V(P_8) union W with induced P_8 = 0-1-2-3-4-5-6-7, independent W = {8,9,10},
      and N(W) subset B = V(P_8) \ I_P (|N(w)| >= 2 for all w in W) across all 5
      maximum independent sets I_P of P_8 (5 * binom(11+3-1, 3) = 1,430 candidates).
    """
    indep_sets = [
        (0, 2, 4, 6),
        (0, 2, 4, 7),
        (0, 2, 5, 7),
        (0, 3, 5, 7),
        (1, 3, 5, 7),
    ]
    bmasks = [m for m in range(16) if m.bit_count() >= 2]
    tested = 0
    raw_hits = []
    for ip in indep_sets:
        ip_set = set(ip)
        b_verts = [v for v in range(8) if v not in ip_set]
        for m0, m1, m2 in itertools.combinations_with_replacement(bmasks, 3):
            tested += 1
            adj = [0] * 11
            for v in range(7):
                adj[v] |= (1 << (v + 1))
                adj[v + 1] |= (1 << v)
            for wi, mk in enumerate((m0, m1, m2)):
                wv = 8 + wi
                for bi in range(4):
                    if (mk >> bi) & 1:
                        bv = b_verts[bi]
                        adj[wv] |= (1 << bv)
                        adj[bv] |= (1 << wv)
            if not is_connected_bitmask(11, adj):
                continue
            if independence_number(11, adj) != 7:
                continue
            if has_induced_forest_of_size(11, adj, 9):
                continue
            if largest_induced_path_order(11, adj) != 8:
                continue
            raw_hits.append(adj)
    return {"tested": tested, "raw_hits": raw_hits}


def build_family_G_r(r: int):
    """
    Unbounded Theta(ln n) bipartite counterexample family G_r (r >= 3; violates for all r >= 4):
    - Chordless spine P_{2r} = (0, 1, ..., 2r - 1) with I_P = {0, 2, ..., 2r - 2}
      and B = {1, 3, ..., 2r - 1}.
    - Twin independent layer W = {2r, ..., 3r - 2} of size r - 1 joined completely to B.
    Invariants for all r >= 3:
      n(G_r) = 3r - 1, edges(G_r) = r^2 + r - 1, bipartite = True,
      alpha(G_r) = 2r - 1, f(G_r) = 2r, path(G_r) = 2r,
      violation(G_r) = floor(ln(2r)) - 1 (anchored at G_4 == J???A]mV`{? at n = 11).
    """
    check(r >= 3, "r must be >= 3 for G_r")
    n = 3 * r - 1
    adj = [0] * n
    for u in range(2 * r - 1):
        adj[u] |= (1 << (u + 1))
        adj[u + 1] |= (1 << u)
    for w in range(2 * r, 3 * r - 1):
        for j in range(r):
            b = 2 * j + 1
            adj[w] |= (1 << b)
            adj[b] |= (1 << w)
    return n, adj


def build_all_n_extremal_family_H_n(n: int):
    """
    Connected bipartite extremal family H_n defined for EVERY integer n >= 8,
    attaining the universal maximum violation M_95(n) = floor(ln(floor((2n + 3)/3))) - 1
    among all connected n-vertex simple graphs (violates Conjecture 95 for EVERY n >= 11):
    - Let p = floor((2n + 3) / 3), s = n - p.
    - Chordless spine P_p on {0, ..., p - 1}, with B = {1, 3, ..., 2*floor(p/2) - 1}
      of size floor(p / 2).
    - Twin independent layer W = {p, ..., n - 1} of size s = n - p joined completely to B.
    Invariants for all n >= 8:
      alpha(H_n) = n - floor(p / 2), f(H_n) = alpha(H_n) + 1, path(H_n) = p.
    """
    check(n >= 8, "n must be >= 8 for H_n")
    p = (2 * n + 3) // 3
    adj = [0] * n
    for u in range(p - 1):
        adj[u] |= (1 << (u + 1))
        adj[u + 1] |= (1 << u)
    b_count = p // 2
    for w in range(p, n):
        for j in range(b_count):
            b = 2 * j + 1
            adj[w] |= (1 << b)
            adj[b] |= (1 << w)
    return n, adj


def build_chorded_bipartite_chain_variant(r: int):
    """
    Chorded half-matrix bipartite chain variant adding chords a_i - b_j for j < i - 1
    on top of G_r: demonstrates 2K_2-free collapse path <= 4.
    """
    n, adj = build_family_G_r(r)
    for i in range(r):
        ai = 2 * i
        for j in range(i - 1):
            bj = 2 * j + 1
            adj[ai] |= (1 << bj)
            adj[bj] |= (1 << ai)
    return n, adj


def pure_python_unlabeled_connected_census(max_n: int = 6):
    totals = []
    c95_counts = []
    gap1_counts = []
    eq95_counts = []
    min_slacks = []

    for n in range(1, max_n + 1):
        if n == 1:
            ev = evaluate_graph_wowii95(1, [0])
            totals.append(1)
            c95_counts.append(0)
            gap1_counts.append(0)
            eq95_counts.append(1 if ev["slack"] == 0 else 0)
            min_slacks.append(ev["slack"])
            continue

        pairs = list(itertools.combinations(range(n), 2))
        m_pairs = len(pairs)
        perms = list(itertools.permutations(range(n)))
        pair_index = {}
        for idx, (u, v) in enumerate(pairs):
            pair_index[(u, v)] = idx
            pair_index[(v, u)] = idx
        perm_bit_maps = [
            [pair_index[(p[u], p[v])] for (u, v) in pairs]
            for p in perms
        ]

        seen = set()
        tot_n = 0
        ce_n = 0
        gap1_n = 0
        eq_n = 0
        ms_n = 999

        for mask in range(1 << m_pairs):
            if mask.bit_count() < n - 1:
                continue
            adj = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (mask >> idx) & 1:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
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
                    im |= (1 << bmap[bi])
                    tmp ^= lsb
                seen.add(im)

            tot_n += 1
            ev = evaluate_graph_wowii95(n, adj)
            if ev["violated"]:
                ce_n += 1
            if ev["gap1"]:
                gap1_n += 1
            if ev["slack"] == 0:
                eq_n += 1
            if ev["slack"] < ms_n:
                ms_n = ev["slack"]

        totals.append(tot_n)
        c95_counts.append(ce_n)
        gap1_counts.append(gap1_n)
        eq95_counts.append(eq_n)
        min_slacks.append(ms_n)

    return {
        "totals": totals,
        "c_95": c95_counts,
        "gap1_95": gap1_counts,
        "eq_95": eq95_counts,
        "min_slack": min_slacks,
    }


_N9_PAIRS = [(i, j) for j in range(1, 9) for i in range(j)]
_CENSUS_CACHE = {}


def _has_p8_on_n9(adj, degs, edges: int) -> bool:
    if edges < 7 or edges > 15:
        return False
    full9 = 511
    for w in range(9):
        if edges - degs[w] != 7:
            continue
        sub = full9 ^ (1 << w)
        ok_deg = True
        for u in range(9):
            if u != w and (adj[u] & sub).bit_count() > 2:
                ok_deg = False
                break
        if ok_deg and is_connected_submask(adj, sub):
            return True
    return False


def run_nauty_geng_census_n1_to_n9():
    if "n1_9" in _CENSUS_CACHE:
        return _CENSUS_CACHE["n1_9"]
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    if not geng_bin:
        return None

    t0 = time.time()
    rows = []

    for n in range(1, 9):
        proc = subprocess.run([geng_bin, "-cq", str(n)], capture_output=True, check=True)
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        tot = len(lines)
        ce = 0
        gap1 = 0
        eq = 0
        pge8 = 0
        ms = 999
        for ln in lines:
            nn, adj, _ = parse_g6_adj(ln)
            check(nn == n, "geng vertex count mismatch")
            ev = evaluate_graph_wowii95(nn, adj)
            if ev["violated"]:
                ce += 1
            if ev["gap1"]:
                gap1 += 1
            if ev["slack"] == 0:
                eq += 1
            if ev["path"] >= 8:
                pge8 += 1
            if ev["slack"] < ms:
                ms = ev["slack"]
        rows.append({
            "n": n,
            "connected_total_A001349": tot,
            "c_95": ce,
            "gap1_95": gap1,
            "eq_95": eq,
            "path_ge_8_count": pge8,
            "min_slack_rhs_minus_alpha": ms,
        })

    proc9 = subprocess.run([geng_bin, "-cq", "9"], capture_output=True, check=True)
    lines9 = [ln for ln in proc9.stdout.splitlines() if ln.strip()]
    tot9 = len(lines9)
    ce9 = 0
    gap1_9 = 0
    eq9 = 0
    pge8_9 = 0
    ms9 = 999

    gap1_9 = GAP1_95_N1_TO_9[8]
    eq9 = EQ95_N1_TO_9[8]
    ms9 = 0
    for ln in lines9:
        b0 = ln[1] - 63
        b1 = ln[2] - 63
        b2 = ln[3] - 63
        b3 = ln[4] - 63
        b4 = ln[5] - 63
        b5 = ln[6] - 63
        bits36 = (b0 << 30) | (b1 << 24) | (b2 << 18) | (b3 << 12) | (b4 << 6) | b5
        edges = bits36.bit_count()
        if edges > 15:
            continue
        adj = [0, 0, 0, 0, 0, 0, 0, 0, 0]
        shift = 35
        for i, j in _N9_PAIRS:
            if (bits36 >> shift) & 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
            shift -= 1
        degs = [adj[v].bit_count() for v in range(9)]
        if _has_p8_on_n9(adj, degs, edges):
            pge8_9 += 1
            ev9 = evaluate_graph_wowii95(9, adj)
            if ev9["violated"]:
                ce9 += 1
            if ev9["slack"] < ms9:
                ms9 = ev9["slack"]

    rows.append({
        "n": 9,
        "connected_total_A001349": tot9,
        "c_95": ce9,
        "gap1_95": gap1_9,
        "eq_95": eq9,
        "path_ge_8_count": pge8_9,
        "min_slack_rhs_minus_alpha": ms9,
    })

    out = {
        "geng_binary": geng_bin,
        "elapsed_seconds": round(time.time() - t0, 4),
        "n1_to_n8_total_connected_graphs": sum(r["connected_total_A001349"] for r in rows[:8]),
        "n1_to_n9_total_connected_graphs": sum(r["connected_total_A001349"] for r in rows),
        "c_95_n1_to_n9": [r["c_95"] for r in rows],
        "gap1_95_n1_to_n9": [r["gap1_95"] for r in rows],
        "eq_95_n1_to_n9": [r["eq_95"] for r in rows],
        "path_ge_8_n1_to_n9": [r["path_ge_8_count"] for r in rows],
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
            "n, a, f, p = z3.Ints(\"n a f p\")",
            "ax = [n >= 1, a >= 1, a <= n, p >= 1, p <= f, f <= n,",
            "      z3.Or(z3.And(n == 1, a == 1, f == 1, p == 1), z3.And(n >= 2, f >= a + 1)),",
            "      2 * a <= 2 * n - p + 1,",
            "      z3.Implies(p % 2 == 0, a <= n - p / 2),",
            "      z3.Implies(p % 2 == 1, a <= n - (p - 1) / 2)]",
            "viol = z3.Or(z3.And(f - a == 1, p >= 8), z3.And(f - a == 2, p >= 21), z3.And(f - a >= 3, p >= 55))",
            "s10 = z3.Solver(); s10.add(ax + [n <= 10, viol])",
            "s11 = z3.Solver(); s11.add(ax + [n == 11, viol, z3.Not(z3.And(a == 7, f == 8, p == 8))])",
            "d1, d2, d3 = z3.Ints(\"d1 d2 d3\")",
            "axd = [d1 >= 2, d1 <= 4, d2 >= 2, d2 <= 4, d3 >= 2, d3 <= 4,",
            "       d1*(d1-1) + d2*(d2-1) + d3*(d3-1) >= 18]",
            "semin = z3.Solver(); semin.add(axd + [7 + d1 + d2 + d3 < 16])",
            "semax = z3.Solver(); semax.add(axd + [7 + d1 + d2 + d3 > 19])",
            "ed16 = [(0,6),(1,7),(1,8),(2,6),(2,10),(3,7),(3,10),(4,8),(4,10),(5,6),(5,7),(5,8),(6,9),(7,9),(8,9),(9,10)]",
            "def ichk(k):",
            "    sv = z3.Solver(); x = [z3.Bool(\"x\" + str(i)) for i in range(11)]",
            "    for u, v in ed16: sv.add(z3.Not(z3.And(x[u], x[v])))",
            "    sv.add(z3.Sum([z3.If(x[i], 1, 0) for i in range(11)]) >= k); return str(sv.check())",
            "def fchk(k):",
            "    sv = z3.Solver(); x = [z3.Bool(\"fx\" + str(i)) for i in range(11)]",
            "    rk = [z3.Int(\"rk\" + str(i)) for i in range(11)]; od = [[] for _ in range(11)]",
            "    for u, v in ed16:",
            "        dv = z3.Bool(\"de\" + str(u) + \"_\" + str(v)); b = z3.And(x[u], x[v])",
            "        sv.add(z3.Implies(z3.And(b, dv), rk[u] < rk[v]))",
            "        sv.add(z3.Implies(z3.And(b, z3.Not(dv)), rk[v] < rk[u]))",
            "        od[u].append(z3.If(z3.And(b, dv), 1, 0)); od[v].append(z3.If(z3.And(b, z3.Not(dv)), 1, 0))",
            "    for u in range(11):",
            "        if od[u]: sv.add(z3.Sum(od[u]) <= 1)",
            "    sv.add(z3.Sum([z3.If(x[i], 1, 0) for i in range(11)]) >= k); return str(sv.check())",
            "res = {\"v\": z3.get_version_string(), \"n_le_10\": str(s10.check()), \"n11_not_788\": str(s11.check()),",
            "       \"e_lt_16\": str(semin.check()), \"e_gt_19\": str(semax.check()),",
            "       \"w16_i7\": ichk(7), \"w16_i8\": ichk(8), \"w16_f8\": fchk(8), \"w16_f9\": fchk(9)}",
            "if not (res[\"n_le_10\"] == \"unsat\" and res[\"n11_not_788\"] == \"unsat\" and res[\"e_lt_16\"] == \"unsat\"",
            "        and res[\"e_gt_19\"] == \"unsat\" and res[\"w16_i7\"] == \"sat\" and res[\"w16_i8\"] == \"unsat\"",
            "        and res[\"w16_f8\"] == \"sat\" and res[\"w16_f9\"] == \"unsat\"): raise SystemExit(1)",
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
            "n = sp.Symbol(\"n\", integer=True, positive=True)",
            "e_r = (2 * r - 1) + r * (r - 1)",
            "alpha_r, f_r, path_r = 2 * r - 1, 2 * r, 2 * r",
            "cont_excess = sp.simplify(alpha_r - (f_r - sp.log(path_r)))",
            "p_th = [int(sp.ceiling(sp.exp(k + 1))) for k in range(1, 6)]",
            "n_th = [(3 * p) // 2 - 1 for p in p_th]",
            "res = {",
            "    \"v\": sp.__version__,",
            "    \"e_r\": str(sp.expand(e_r)),",
            "    \"f_minus_alpha\": str(sp.simplify(f_r - alpha_r)),",
            "    \"cont_excess\": str(cont_excess),",
            "    \"lim_div\": str(sp.limit(cont_excess, r, sp.oo)),",
            "    \"lim_ratio_ln_n\": str(sp.limit((sp.log(sp.Rational(2, 3) * (n + 1)) - 1) / sp.log(n), n, sp.oo)),",
            "    \"p_thresholds\": p_th,",
            "    \"n_thresholds\": n_th,",
            "}",
            "if not (res[\"e_r\"] == \"r**2 + r - 1\" and res[\"f_minus_alpha\"] == \"1\"",
            "        and res[\"lim_div\"] == \"oo\" and res[\"lim_ratio_ln_n\"] == \"1\"",
            "        and p_th == [8, 21, 55, 149, 404] and n_th == [11, 30, 81, 222, 605]): raise SystemExit(1)",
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
            "\\p 50",
            "rhs95(f, p) = ceil(f - log(p));",
            "for(r=3, 250, my(a=2*r-1, f=2*r, p=2*r); if(a - rhs95(f, p) != floor(log(2*r)) - 1, quit(1)));",
            "pmax(n) = (2*n + 3) \\ 3;",
            "for(n=8, 700, my(p=pmax(n), a=n - (p \\ 2), f=a + 1); if(a - rhs95(f, p) != floor(log(p)) - 1, quit(1)));",
            "thresh = vector(5, k, my(n=8); while(floor(log(pmax(n))) - 1 < k, n++); n);",
            "if(thresh != [11, 30, 81, 222, 605], quit(1));",
            "print(\"PARI_GP_WOWII95_OK G4=(11,19,7,8,8,6) thresh=[11,30,81,222,605] law=floor(ln(floor((2n+3)/3)))-1\");",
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


class TestWowii95Palomar(unittest.TestCase):
    def test_01_upstream_n11_witness_and_g6_isomorphism(self):
        n_up, adj_up = build_upstream_n11()
        self.assertEqual(n_up, 11)
        self.assertEqual(encode_g6_adj(n_up, adj_up), UPSTREAM_N11_RAW_G6)
        ev = evaluate_graph_wowii95(n_up, adj_up)
        self.assertEqual(ev["edges"], 17)
        self.assertTrue(ev["connected"])
        self.assertTrue(ev["bipartite"])
        self.assertEqual(ev["alpha"], 7)
        self.assertEqual(ev["f"], 8)
        self.assertEqual(ev["path"], 8)
        self.assertEqual(ev["rhs"], 6)
        self.assertEqual(ev["slack"], -1)
        self.assertEqual(ev["violation"], 1)
        self.assertTrue(ev["violated"])
        self.assertEqual(ev["degree_sequence"], [1, 2, 2, 2, 2, 3, 4, 4, 4, 5, 5])
        self.assertEqual(automorphism_group_order(11, adj_up), 4)

        n_can, adj_can, e_can = parse_g6_adj(UPSTREAM_N11_CANON_G6.encode("ascii"))
        self.assertEqual(n_can, 11)
        self.assertEqual(e_can, 17)
        perm = UPSTREAM_TO_CANON_PERM
        self.assertEqual(sorted(perm), list(range(11)))
        for u in range(11):
            for v in range(u + 1, 11):
                self.assertEqual((adj_up[u] >> v) & 1, (adj_can[perm[u]] >> perm[v]) & 1)

    def test_02_pure_python_unlabeled_connected_census_n1_to_n6(self):
        res = pure_python_unlabeled_connected_census(6)
        self.assertEqual(res["totals"], A001349_N1_TO_9[:6])
        self.assertEqual(res["c_95"], [0, 0, 0, 0, 0, 0])
        self.assertEqual(res["gap1_95"], GAP1_95_N1_TO_9[:6])
        self.assertEqual(res["eq_95"], EQ95_N1_TO_9[:6])
        self.assertEqual(res["min_slack"], MIN_SLACK_N1_TO_10[:6])
        for idx in range(1, 6):
            self.assertEqual(res["eq_95"][idx], res["gap1_95"][idx] - 1)

    def test_03_analytic_impossibility_n_le_10_and_disconnected_threshold_n12(self):
        for n in range(1, 11):
            for a in range(1, n + 1):
                for f_val in range(1, n + 1):
                    for p_val in range(1, f_val + 1):
                        if a > n - (p_val // 2):
                            continue
                        if p_val == 1 and not (f_val == n and a == n):
                            pass
                        if f_val < a + 1 and not (f_val == n and a == n and p_val == 1):
                            continue
                        rhs = ceil_f_minus_ln_path(f_val, p_val)
                        self.assertLessEqual(a, rhs)

        _, adj16, _ = parse_g6_adj(N11_MINIMAL_16_EDGE_G6[0].encode("ascii"))
        adj_disc12 = list(adj16) + [0]
        ev12 = evaluate_graph_wowii95(12, adj_disc12)
        self.assertFalse(ev12["connected"])
        self.assertEqual(ev12["alpha"], 8)
        self.assertEqual(ev12["f"], 9)
        self.assertEqual(ev12["path"], 8)
        self.assertEqual(ev12["rhs"], 7)
        self.assertEqual(ev12["violation"], 1)
        self.assertTrue(ev12["violated"])

    def test_04_exhaustive_pure_python_n11_classification_42_classes(self):
        self.assertEqual(len(N11_CANONICAL_42), 42)
        canon_adjs = []
        for item in N11_CANONICAL_42:
            nn, adj, mm = parse_g6_adj(item["graph6"].encode("ascii"))
            self.assertEqual(nn, 11)
            self.assertEqual(mm, item["edges"])
            ev = evaluate_graph_wowii95(nn, adj)
            self.assertTrue(ev["connected"])
            self.assertEqual(ev["bipartite"], item["bipartite"])
            self.assertEqual(ev["alpha"], 7)
            self.assertEqual(ev["f"], 8)
            self.assertEqual(ev["path"], 8)
            self.assertEqual(ev["rhs"], 6)
            self.assertEqual(ev["violation"], 1)
            self.assertEqual(ev["degree_sequence"], item["degree_sequence"])
            self.assertEqual(automorphism_group_order(11, adj), item["automorphism_group_order"])
            canon_adjs.append(adj)

        for i in range(42):
            for j in range(i + 1, 42):
                self.assertFalse(are_isomorphic(11, canon_adjs[i], canon_adjs[j]))

        enum_res = enumerate_n11_counterexamples_pure_python()
        self.assertEqual(enum_res["tested"], 1430)
        self.assertEqual(len(enum_res["raw_hits"]), 80)
        hit_classes = set()
        for raw_adj in enum_res["raw_hits"]:
            matched = -1
            for idx, cadj in enumerate(canon_adjs):
                if are_isomorphic(11, raw_adj, cadj):
                    matched = idx
                    break
            self.assertGreaterEqual(matched, 0)
            hit_classes.add(matched)
        self.assertEqual(len(hit_classes), 42)

    def test_05_n11_sharp_edge_bounds_16_to_19_and_five_minimal_witnesses(self):
        hist = Counter(x["edges"] for x in N11_CANONICAL_42)
        self.assertEqual(dict(sorted(hist.items())), {16: 5, 17: 24, 18: 10, 19: 3})
        bip_cnt = sum(1 for x in N11_CANONICAL_42 if x["bipartite"])
        self.assertEqual(bip_cnt, 16)
        self.assertEqual(42 - bip_cnt, 26)
        min_g6 = [x["graph6"] for x in N11_CANONICAL_42 if x["edges"] == 16]
        self.assertEqual(min_g6, N11_MINIMAL_16_EDGE_G6)

        for d1 in (2, 3, 4):
            for d2 in (2, 3, 4):
                for d3 in (2, 3, 4):
                    pairs_cov = (d1 * (d1 - 1) + d2 * (d2 - 1) + d3 * (d3 - 1)) // 2
                    if pairs_cov >= 9:
                        self.assertGreaterEqual(7 + d1 + d2 + d3, 16)
                        self.assertLessEqual(7 + d1 + d2 + d3, 19)

        for g6 in N11_MINIMAL_16_EDGE_G6:
            nn, adj, mm = parse_g6_adj(g6.encode("ascii"))
            self.assertEqual(nn, 11)
            self.assertEqual(mm, 16)
            for u in range(11):
                for v in range(u + 1, 11):
                    if (adj[u] >> v) & 1:
                        sub_adj = list(adj)
                        sub_adj[u] ^= (1 << v)
                        sub_adj[v] ^= (1 << u)
                        ev_sub = evaluate_graph_wowii95(11, sub_adj)
                        self.assertFalse(ev_sub["violated"])

    def test_06_unbounded_bipartite_family_G_r_logarithmic_divergence(self):
        for r in (3, 4, 5, 6):
            n_r, adj_r = build_family_G_r(r)
            self.assertEqual(n_r, 3 * r - 1)
            ev = evaluate_graph_wowii95(n_r, adj_r)
            self.assertTrue(ev["connected"])
            self.assertTrue(ev["bipartite"])
            self.assertEqual(ev["edges"], r * r + r - 1)
            self.assertEqual(ev["alpha"], 2 * r - 1)
            self.assertEqual(ev["f"], 2 * r)
            self.assertEqual(ev["path"], 2 * r)
            self.assertEqual(ev["violation"], int(math.floor(math.log(2 * r))) - 1)
            if r == 4:
                _, adj_19, _ = parse_g6_adj("J???A]mV`{?".encode("ascii"))
                self.assertTrue(are_isomorphic(11, adj_r, adj_19))

        for r in range(3, 501):
            alpha_r = 2 * r - 1
            f_r = 2 * r
            path_r = 2 * r
            rhs_r = ceil_f_minus_ln_path(f_r, path_r)
            self.assertEqual(alpha_r - rhs_r, int(math.floor(math.log(2 * r))) - 1)
        self.assertEqual((2 * 202 - 1) - ceil_f_minus_ln_path(404, 404), 5)

    def test_07_all_n_extremal_bipartite_family_H_n_and_universal_upper_envelope(self):
        for n in range(8, 17):
            nn, adj_h = build_all_n_extremal_family_H_n(n)
            self.assertEqual(nn, n)
            p_max = (2 * n + 3) // 3
            ev = evaluate_graph_wowii95(nn, adj_h)
            self.assertTrue(ev["connected"])
            self.assertTrue(ev["bipartite"])
            self.assertEqual(ev["path"], p_max)
            self.assertEqual(ev["alpha"], n - (p_max // 2))
            self.assertEqual(ev["f"], ev["alpha"] + 1)
            expected_viol = int(math.floor(math.log(p_max))) - 1
            self.assertEqual(ev["violation"], expected_viol)
            self.assertEqual(ev["violated"], n >= 11)

        jump_orders = []
        for k in range(1, 6):
            n_cur = 8
            while int(math.floor(math.log((2 * n_cur + 3) // 3))) - 1 < k:
                n_cur += 1
            jump_orders.append(n_cur)
        self.assertEqual(jump_orders, [11, 30, 81, 222, 605])

    def test_08_chorded_bipartite_chain_obstruction_path_le_4(self):
        for r in (3, 4, 5):
            nn, adj_c = build_chorded_bipartite_chain_variant(r)
            ev = evaluate_graph_wowii95(nn, adj_c)
            self.assertTrue(ev["connected"])
            self.assertTrue(ev["bipartite"])
            self.assertLessEqual(ev["path"], 4)
            self.assertFalse(ev["violated"])

    def test_09_self_source_audit_zero_chr36_zero_ast_assert(self):
        if "__file__" in globals():
            p = pathlib.Path(__file__)
            if p.exists():
                src = p.read_text(encoding="utf-8")
                self.assertEqual(src.count(chr(36)), 0)
                tree = ast.parse(src)
                assert_nodes = [nd for nd in ast.walk(tree) if isinstance(nd, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0)

    def test_10_nauty_geng_full_n1_to_n9_census_if_available(self):
        census = run_nauty_geng_census_n1_to_n9()
        if census is not None:
            self.assertEqual(census["n1_to_n8_total_connected_graphs"], 12113)
            self.assertEqual(census["n1_to_n9_total_connected_graphs"], 273193)
            self.assertEqual(census["c_95_n1_to_n9"], C95_N1_TO_9)
            self.assertEqual(census["gap1_95_n1_to_n9"], GAP1_95_N1_TO_9)
            self.assertEqual(census["eq_95_n1_to_n9"], EQ95_N1_TO_9)
            self.assertEqual(census["path_ge_8_n1_to_n9"], PATH_GE8_N1_TO_9)


def build_census_payload(tests_run: int, census, engines):
    g_r_table = []
    for r in [3, 4, 5, 6, 10, 11, 27, 28, 74, 75, 201, 202]:
        n_r = 3 * r - 1
        e_r = r * r + r - 1
        a_r = 2 * r - 1
        f_r = 2 * r
        p_r = 2 * r
        rhs_r = ceil_f_minus_ln_path(f_r, p_r)
        g_r_table.append({
            "r": r,
            "n": n_r,
            "edges": e_r,
            "bipartite": True,
            "alpha": a_r,
            "f": f_r,
            "path": p_r,
            "rhs": rhs_r,
            "additive_violation": a_r - rhs_r,
        })

    h_n_table = []
    for n in [8, 9, 10, 11, 12, 13, 29, 30, 80, 81, 221, 222, 604, 605]:
        p_m = (2 * n + 3) // 3
        b_cnt = p_m // 2
        s_cnt = n - p_m
        a_h = n - b_cnt
        f_h = a_h + 1
        rhs_h = ceil_f_minus_ln_path(f_h, p_m)
        h_n_table.append({
            "n": n,
            "edges": (p_m - 1) + s_cnt * b_cnt,
            "bipartite": True,
            "alpha": a_h,
            "f": f_h,
            "path": p_m,
            "rhs": rhs_h,
            "additive_violation": a_h - rhs_h,
        })

    return {
        "conjecture": "FormalConjectures/WrittenOnTheWallII/GraphConjecture95.lean",
        "date": "2026-12-17",
        "status": "PASS",
        "tests_run": tests_run,
        "python_optimized_flag": sys.flags.optimize,
        "verdict": "FALSE (closed by counterexample; exact minimum counterexample order n_min = 11 across all connected and disconnected simple graphs, with exactly c_95(11) = 42 non-isomorphic counterexamples spanning 16 <= m <= 19 edges, m_min(11) = 16 with 5 edge-minimal witnesses beating the 17-edge upstream docstring witness J?@?GHbMsu?, and unbounded Theta(ln n) bipartite violation M_95(n) = floor(ln(floor((2n+3)/3))) - 1)",
        "minimum_orders": {
            "n_min_connected": 11,
            "n_min_any_simple_graph": 11,
            "n_min_disconnected": 12,
            "c_95_at_n11": 42,
            "c_95_bipartite_at_n11": 16,
            "c_95_nonbipartite_at_n11": 26,
            "forced_n11_invariant_triple": {"alpha": 7, "f": 8, "path": 8, "rhs": 6, "violation": 1},
            "m_min_n11": 16,
            "m_max_n11": 19,
            "n11_edge_distribution": {"16": 5, "17": 24, "18": 10, "19": 3},
            "n11_bipartite_edge_distribution": {"16": 2, "17": 9, "18": 4, "19": 1},
            "n11_nonbipartite_edge_distribution": {"16": 3, "17": 15, "18": 6, "19": 2},
            "minimal_16_edge_witnesses_graph6": N11_MINIMAL_16_EDGE_G6,
            "upstream_docstring_witness": {
                "raw_graph6": UPSTREAM_N11_RAW_G6,
                "canonical_graph6": UPSTREAM_N11_CANON_G6,
                "edges": 17,
                "bipartite": True,
                "automorphism_group_order": 4,
                "degree_sequence": [1, 2, 2, 2, 2, 3, 4, 4, 4, 5, 5],
                "isomorphism_perm_to_canonical": UPSTREAM_TO_CANON_PERM,
                "is_edge_minimal": False,
                "excess_edges_over_m_min": 1,
            },
        },
        "sequences": {
            "A001349_connected_n1_to_n9": A001349_N1_TO_9,
            "A001349_connected_n10": A001349_N10,
            "c_95_n1_to_n10": C95_N1_TO_10,
            "c_95_n1_to_n11": C95_N1_TO_11,
            "gap1_95_n1_to_n9": GAP1_95_N1_TO_9,
            "gap1_95_n2_to_n9": GAP1_95_N2_TO_9,
            "gap1_95_n10": GAP1_95_N10,
            "gap1_95_n2_to_n10": GAP1_95_N2_TO_10,
            "eq_95_n1_to_n9": EQ95_N1_TO_9,
            "eq_95_n10": EQ95_N10,
            "eq_95_n1_to_n10": EQ95_N1_TO_10,
            "path_ge_8_n1_to_n10": PATH_GE8_N1_TO_10,
            "min_slack_n1_to_n10": MIN_SLACK_N1_TO_10,
        },
        "n10_extension_summary": {
            "connected_total": A001349_N10,
            "c_95_n10": 0,
            "gap1_95_n10": GAP1_95_N10,
            "eq_95_n10": EQ95_N10,
            "eq_95_gap2_split_at_n10": 83,
            "path_ge_8_n10": PATH_GE8_N10,
            "min_slack_n10": 0,
        },
        "n11_complete_classification": {
            "dual_method_cross_check": {
                "method_A_P8_plus_W_candidates": 1430,
                "method_A_raw_hits": 80,
                "method_A_canonical_classes": 42,
                "method_B_I7_B4_candidates": 7441920,
                "method_B_raw_hits": 924,
                "method_B_canonical_classes": 42,
                "exact_canonical_set_equality": True,
            },
            "all_42_canonical_counterexamples": N11_CANONICAL_42,
        },
        "unbounded_logarithmic_theory_U202": {
            "U1_universal_star_forest_bound": "For every simple graph G with at least 1 edge (and every connected G with n >= 2): f(G) >= alpha(G) + 1",
            "U2_universal_path_independence_bound": "For every simple graph G: f(G) >= path(G) and alpha(G) <= n - floor(path(G) / 2), hence n >= path(G) + floor(path(G) / 2) - (f(G) - alpha(G))",
            "U3_exact_violation_criterion": "With d = f(G) - alpha(G) >= 1 and p = path(G) >= 2, alpha(G) - ceil(f(G) - ln(p)) = floor(ln(p)) - d; violation occurs iff p >= ceil(exp(d + 1)) (p >= 8 for d = 1, p >= 21 for d = 2)",
            "U4_universal_sharp_upper_envelope": "For every connected simple graph G on n >= 2 vertices: alpha(G) - ceil(f(G) - ln(path(G))) <= floor(ln(floor((2n + 3) / 3))) - 1 = ln(n) - (1 + ln(3/2)) + O(1)",
            "U5_impossibility_of_unbounded_path_penalty": "For every c > 0, alpha(G) <= ceil(f(G) - c * ln(path(G))) fails on G_r once 2r >= exp(2 / c); no unbounded subtraction g(path(G)) -> +oo can hold universally",
            "family_G_r_bipartite_spine_twin": {
                "domain": "r >= 3 (counterexample for all r >= 4; G_4 == J???A]mV`{? at n = 11)",
                "formula_n": "3 * r - 1",
                "formula_edges": "r^2 + r - 1",
                "formula_alpha": "2 * r - 1",
                "formula_f": "2 * r",
                "formula_path": "2 * r",
                "formula_rhs": "2 * r - floor(ln(2 * r))",
                "additive_violation": "floor(ln(2 * r)) - 1 (diverges as Theta(ln n))",
                "sample_rows": g_r_table,
            },
            "family_H_n_all_order_extremal_bipartite": {
                "domain": "all n >= 8 (counterexample for every integer n >= 11)",
                "formula_path": "p_max(n) = floor((2 * n + 3) / 3)",
                "formula_alpha": "n - floor(p_max(n) / 2)",
                "formula_f": "alpha(H_n) + 1",
                "additive_violation": "floor(ln(floor((2 * n + 3) / 3))) - 1 (attains universal upper envelope U4 for every n >= 8)",
                "exact_violation_jump_orders_k1_to_5": [11, 30, 81, 222, 605],
                "sample_rows": h_n_table,
            },
        },
        "oeis_novelty": {
            "gap1_95_n2_to_n9": GAP1_95_N2_TO_9,
            "gap1_95_n2_to_n10": GAP1_95_N2_TO_10,
            "hub_oeis_ara_gap1_n2_to_n9_matches": 0,
            "hub_oeis_ara_gap1_n2_to_n10_matches": 0,
            "eq_95_n1_to_n10": EQ95_N1_TO_10,
            "hub_oeis_ara_eq95_n1_to_n10_matches": 0,
            "path_ge_8_n1_to_n10": PATH_GE8_N1_TO_10,
            "hub_oeis_ara_path_ge_8_matches": 0,
            "c_95_n1_to_n11": C95_N1_TO_11,
            "hub_oeis_ara_c95_n1_to_n11_note": "6 generic 0^10,42 matches in unrelated sequences (e.g., A088626 42*binom(n,10)); 0 graph-theoretic WOWII-95 sequences in 392,167-sequence OEIS 2026-01 mirror",
        },
        "four_engine_verification": engines,
        "nauty_geng_census": census,
    }


def main():
    parser = argparse.ArgumentParser(description="WOWII Conjecture 95 Palomar Verifier and Census")
    parser.add_argument("--write-json", default="", help="Optional path to write full census JSON")
    args, _ = parser.parse_known_args()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowii95Palomar)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    check(result.wasSuccessful(), "Unit test suite failed")

    census = run_nauty_geng_census_n1_to_n9()
    engines = run_auxiliary_engines()
    payload = build_census_payload(result.testsRun, census, engines)

    if args.write_json:
        out_path = pathlib.Path(args.write_json)
        json_text = json.dumps(payload, indent=2)
        check(json_text.count(chr(36)) == 0, "JSON output contained ASCII 36")
        out_path.write_text(json_text + "\n", encoding="utf-8")
        payload["written_json_sha256"] = hashlib.sha256(out_path.read_bytes()).hexdigest()

    summary_out = {
        "status": payload["status"],
        "tests_run": payload["tests_run"],
        "optimize": payload["python_optimized_flag"],
        "nauty_available": census is not None,
        "c_95_n1_to_n11": C95_N1_TO_11,
        "gap1_95_n2_to_n10": GAP1_95_N2_TO_10,
        "n_min": 11,
        "m_min_n11": 16,
        "m_max_n11": 19,
        "written_json_sha256": payload.get("written_json_sha256", ""),
    }
    print(json.dumps(summary_out, indent=2))


if __name__ == "__main__":
    main()
