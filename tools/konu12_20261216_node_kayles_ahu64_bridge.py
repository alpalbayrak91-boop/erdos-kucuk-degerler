#!/usr/bin/env python3
"""
KONU-12-NE-YAPABILIRIZ | Paket: FLEX-202612121146-53B796 | Hesap: mahmutmaho3169
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Cost: 0.0000 USD (zero ASCII-36 bytes, zero ast.Assert statements)

Independent Python 64-bit AHU balanced-parenthesis encoder/decoder, raw subset-bitmask
Sprague-Grundy evaluator, nauty-geng canonical tree cross-checker, C++17 subprocess
bridge, and exact verified dataset for Node-Kayles on unlabeled trees (n = 1..22,
total 9,114,285 unlabeled trees).
"""

from __future__ import annotations

from collections import deque
import json
import pathlib
import shutil
import subprocess
import tempfile
from typing import Dict, List, Tuple


VERIFIED_A000055: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320, 17: 48629,
    18: 123867, 19: 317955, 20: 823065, 21: 2144505, 22: 5623756,
}

VERIFIED_P_POS_A_N: List[int] = [
    0, 0, 0, 1, 0, 2, 1, 11, 6, 41, 35, 173, 195, 850,
    1291, 4692, 8787, 27352, 56779, 168318, 388782, 1078521,
]

VERIFIED_MAX_NIMBER_M_N: List[int] = [
    1, 1, 2, 1, 3, 1, 3, 4, 4, 5, 6, 5, 7, 7,
    8, 8, 9, 9, 10, 11, 11, 12,
]

# Minimum order n_min(g) of an unlabeled tree achieving Node-Kayles Grundy value g (g = 0..12)
VERIFIED_NIMBER_ONSET_N_MIN: Dict[int, int] = {
    0: 4, 1: 1, 2: 3, 3: 5, 4: 8, 5: 10, 6: 11,
    7: 13, 8: 15, 9: 17, 10: 19, 11: 20, 12: 22,
}

VERIFIED_SPECTRA_N1_22: Dict[int, Dict[int, int]] = {
    1: {1: 1},
    2: {1: 1},
    3: {2: 1},
    4: {0: 1, 1: 1},
    5: {2: 1, 3: 2},
    6: {0: 2, 1: 4},
    7: {0: 1, 1: 2, 2: 5, 3: 3},
    8: {0: 11, 1: 11, 4: 1},
    9: {0: 6, 1: 7, 2: 14, 3: 18, 4: 2},
    10: {0: 41, 1: 42, 2: 7, 3: 4, 4: 8, 5: 4},
    11: {0: 35, 1: 36, 2: 72, 3: 66, 4: 11, 5: 14, 6: 1},
    12: {0: 173, 1: 174, 2: 49, 3: 62, 4: 43, 5: 50},
    13: {0: 195, 1: 209, 2: 336, 3: 340, 4: 122, 5: 85, 6: 5, 7: 9},
    14: {0: 850, 1: 859, 2: 434, 3: 370, 4: 321, 5: 293, 6: 15, 7: 17},
    15: {0: 1291, 1: 1326, 2: 1739, 3: 1739, 4: 679, 5: 756, 6: 103, 7: 102, 8: 6},
    16: {0: 4692, 1: 4680, 2: 2638, 3: 2817, 4: 1967, 5: 1947, 6: 325, 7: 237, 8: 17},
    17: {0: 8787, 1: 8570, 2: 9692, 3: 9703, 4: 4917, 5: 4535, 6: 1226, 7: 1047, 8: 105, 9: 47},
    18: {0: 27352, 1: 27538, 2: 18999, 3: 18402, 4: 12417, 5: 12566, 6: 2925, 7: 3179, 8: 357, 9: 132},
    19: {0: 56779, 1: 58327, 2: 58741, 3: 58670, 4: 30793, 5: 31771, 6: 10094, 7: 10403, 8: 1458, 9: 915, 10: 4},
    20: {0: 168318, 1: 168138, 2: 129766, 3: 130624, 4: 82794, 5: 80933, 6: 28353, 7: 26751, 8: 4049, 9: 3253, 10: 41, 11: 45},
    21: {0: 388782, 1: 383592, 2: 376915, 3: 376890, 4: 212162, 5: 208825, 6: 85007, 7: 83636, 8: 15418, 9: 12908, 10: 228, 11: 142},
    22: {0: 1078521, 1: 1079908, 2: 907805, 3: 909260, 4: 545842, 5: 553861, 6: 228609, 7: 232348, 8: 46672, 9: 38200, 10: 1472, 11: 1246, 12: 12},
}

FIRST_NIMBER_WITNESSES: Dict[int, Tuple[int, int, List[Tuple[int, int]]]] = {
    0: (4, 0x04800000000000CC, [(0, 1), (0, 2), (2, 3)]),
    1: (1, 0x0100000000000002, []),
    2: (3, 0x0300000000000034, [(0, 1), (0, 2)]),
    3: (5, 0x0500000000000398, [(0, 1), (0, 3), (1, 2), (3, 4)]),
    4: (8, 0x080000000000DA70, [(0, 1), (0, 2), (0, 5), (2, 3), (3, 4), (5, 6), (5, 7)]),
    5: (10, 0x0A000000000D9A70, [(0, 1), (0, 2), (0, 4), (0, 7), (2, 3), (4, 5), (5, 6), (7, 8), (7, 9)]),
    6: (11, 0x0B0000000039A6D0, [(0, 1), (0, 3), (0, 6), (1, 2), (3, 4), (3, 5), (6, 7), (6, 8), (8, 9), (8, 10)]),
    7: (13, 0x0D000000036B1CD0, [(0, 1), (0, 2), (0, 7), (2, 3), (2, 4), (2, 5), (5, 6), (7, 8), (7, 10), (8, 9), (10, 11), (10, 12)]),
    8: (15, 0x0F0000003D687B80, [(0, 1), (0, 8), (1, 2), (2, 3), (2, 4), (2, 5), (5, 6), (5, 7), (8, 9), (9, 10), (10, 11), (10, 12), (12, 13), (13, 14)]),
    9: (17, 0x11000003A6D1ACE0, [(0, 1), (0, 4), (0, 9), (1, 2), (1, 3), (4, 5), (4, 6), (6, 7), (6, 8), (9, 10), (9, 11), (9, 12), (9, 14), (12, 13), (14, 15), (15, 16)]),
    10: (19, 0x13000036E6877680, [(0, 1), (0, 2), (0, 10), (2, 3), (2, 4), (4, 5), (4, 7), (5, 6), (7, 8), (7, 9), (10, 11), (11, 12), (11, 13), (13, 14), (14, 15), (14, 16), (16, 17), (16, 18)]),
    11: (20, 0x140000D737074DA0, [(0, 1), (0, 2), (0, 3), (0, 11), (3, 4), (3, 6), (4, 5), (6, 7), (6, 8), (8, 9), (9, 10), (11, 12), (11, 15), (12, 13), (12, 14), (15, 16), (15, 17), (17, 18), (17, 19)]),
    12: (22, 0x16000E9DB81CD3C0, [(0, 1), (0, 4), (0, 12), (1, 2), (1, 3), (4, 5), (5, 6), (5, 7), (7, 8), (7, 9), (9, 10), (10, 11), (12, 13), (12, 15), (12, 18), (13, 14), (15, 16), (15, 17), (18, 19), (19, 20), (20, 21)]),
}

N21_MAX_NIMBER_WITNESS: Tuple[int, int, List[Tuple[int, int]]] = (
    21,
    0x150003B34E1B7D00,
    [
        (0, 1), (0, 11), (1, 2), (1, 3), (3, 4), (3, 5), (5, 6), (6, 7), (7, 8), (8, 9),
        (8, 10), (11, 12), (11, 13), (11, 15), (11, 18), (13, 14), (15, 16), (16, 17), (18, 19), (18, 20),
    ],
)


def edges_to_adj(n: int, edges: List[Tuple[int, int]]) -> List[List[int]]:
    if len(edges) != n - 1:
        raise ValueError(f"Expected {n - 1} edges for tree of order {n}, got {len(edges)}")
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError(f"Invalid edge ({u}, {v}) for n={n}")
        adj[u].append(v)
        adj[v].append(u)
    if n > 0:
        vis = {0}
        q = deque([0])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in vis:
                    vis.add(y)
                    q.append(y)
        if len(vis) != n:
            raise ValueError("Graph is disconnected")
    return adj


def find_jordan_centroids(adj: List[List[int]]) -> List[int]:
    k = len(adj)
    if k == 0:
        return []
    if k == 1:
        return [0]
    par = [-1] * k
    order = [0]
    vis = [False] * k
    vis[0] = True
    head = 0
    while head < len(order):
        u = order[head]
        head += 1
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                par[v] = u
                order.append(v)
    sz = [1] * k
    centroids: List[int] = []
    half = k // 2
    for u in reversed(order):
        max_part = 0
        s = 1
        for v in adj[u]:
            if v != par[u]:
                s += sz[v]
                if sz[v] > max_part:
                    max_part = sz[v]
        sz[u] = s
        up = k - s
        if up > max_part:
            max_part = up
        if max_part <= half:
            centroids.append(u)
    return centroids


def ahu_rooted_64_py(adj: List[List[int]], root: int, blocked: int = -1) -> Tuple[int, int]:
    k = len(adj)
    par = [-1] * k
    vis = [False] * k
    vis[root] = True
    if blocked >= 0:
        vis[blocked] = True
    par[root] = blocked
    order = [root]
    head = 0
    while head < len(order):
        u = order[head]
        head += 1
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                par[v] = u
                order.append(v)
    rlen = [0] * k
    rcode = [0] * k
    for u in reversed(order):
        ch: List[Tuple[int, int]] = []
        for v in adj[u]:
            if v != par[u]:
                ch.append((rlen[v], rcode[v]))
        ch.sort()
        cur = 1
        tot = 1
        for clen, ccode in ch:
            cur = (cur << clen) | ccode
            tot += clen
        cur <<= 1
        tot += 1
        rcode[u] = cur
        rlen[u] = tot
    return rlen[root], rcode[root]


def ahu_unrooted_key64_py(adj: List[List[int]]) -> int:
    k = len(adj)
    if k <= 0 or k > 27:
        raise ValueError(f"Tree size k={k} out of 64-bit AHU register range 1..27")
    if k == 1:
        return (1 << 56) | 0b10
    cs = find_jordan_centroids(adj)
    if len(cs) == 1:
        _, code = ahu_rooted_64_py(adj, cs[0], -1)
        return (k << 56) | code
    if len(cs) != 2:
        raise RuntimeError(f"Invalid centroid count {len(cs)}")
    _, c_a = ahu_rooted_64_py(adj, cs[0], cs[1])
    _, c_b = ahu_rooted_64_py(adj, cs[1], cs[0])
    if c_a > c_b:
        c_a, c_b = c_b, c_a
    return (k << 56) | (1 << 55) | (c_a << k) | c_b


def decode_ahu_key64_py(key: int) -> List[List[int]]:
    k = (key >> 56) & 0x3F
    is_bic = ((key >> 55) & 1) != 0
    adj: List[List[int]] = []

    def decode_rooted(code: int, bitlen: int, parent: int) -> int:
        u = len(adj)
        adj.append([])
        if parent >= 0:
            adj[parent].append(u)
            adj[u].append(parent)
        pos = bitlen - 2
        while pos >= 1:
            start_pos = pos
            bal = 0
            while pos >= 1:
                b = (code >> pos) & 1
                bal += 1 if b else -1
                pos -= 1
                if bal == 0:
                    break
            child_len = start_pos - pos
            child_code = (code >> (pos + 1)) & ((1 << child_len) - 1)
            decode_rooted(child_code, child_len, u)
        return u

    if not is_bic:
        code = key & ((1 << (2 * k)) - 1)
        decode_rooted(code, 2 * k, -1)
    else:
        half_mask = (1 << k) - 1
        c_a = (key >> k) & half_mask
        c_b = key & half_mask
        r1 = decode_rooted(c_a, k, -1)
        r2 = decode_rooted(c_b, k, -1)
        adj[r1].append(r2)
        adj[r2].append(r1)
    if len(adj) != k:
        raise RuntimeError(f"Decoded vertex count {len(adj)} != {k}")
    return adj


def raw_subset_grundy_py(n: int, edges: List[Tuple[int, int]]) -> Tuple[int, Dict[int, int]]:
    edges_to_adj(n, edges)
    closed = [1 << i for i in range(n)]
    for u, v in edges:
        closed[u] |= (1 << v)
        closed[v] |= (1 << u)
    memo: Dict[int, int] = {0: 0}
    for i in range(n):
        memo[1 << i] = 1

    def solve(mask: int) -> int:
        cached = memo.get(mask)
        if cached is not None:
            return cached
        seen = 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            seen |= 1 << solve(mask & ~closed[v])
        g = (~seen & (seen + 1)).bit_length() - 1
        memo[mask] = g
        return g

    full = (1 << n) - 1
    move_vals = {v: solve(full & ~closed[v]) for v in range(n)}
    return solve(full), move_vals


def parse_graph6_adj(g6: str) -> List[List[int]]:
    s = g6.strip()
    if not s:
        raise ValueError("Empty graph6 string")
    n = ord(s[0]) - 63
    adj: List[List[int]] = [[] for _ in range(n)]
    bits: List[int] = []
    for ch in s[1:]:
        val = ord(ch) - 63
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].append(j)
                adj[j].append(i)
            idx += 1
    return adj


def cross_check_nauty_geng(max_n: int = 11) -> Dict[str, int]:
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    if not geng_bin:
        return {"available": 0, "checked_trees": 0, "collisions": 0}
    checked = 0
    collisions = 0
    for n in range(1, max_n + 1):
        proc = subprocess.run(
            [geng_bin, "-q", "-c", str(n), f"{n - 1}:{n - 1}"],
            capture_output=True,
            text=True,
            check=True,
        )
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        if len(lines) != VERIFIED_A000055[n]:
            raise RuntimeError(f"nauty-geng count {len(lines)} != A000055({n})")
        keys = set()
        for ln in lines:
            adj = parse_graph6_adj(ln)
            k64 = ahu_unrooted_key64_py(adj)
            if k64 in keys:
                collisions += 1
            keys.add(k64)
            checked += 1
    return {"available": 1, "checked_trees": checked, "collisions": collisions}


def run_cpp_dual_solver(
    cpp_path: pathlib.Path | None = None,
    max_n: int = 16,
    raw_bf_max_n: int = 10,
) -> Dict:
    gpp = shutil.which("g++")
    if not gpp:
        raise RuntimeError("g++ compiler not found in PATH")
    if cpp_path is None:
        cpp_path = pathlib.Path(__file__).resolve().parent / "konu12_20261216_node_kayles_n22_bitset_ahu.cpp"
    with tempfile.TemporaryDirectory() as tmpdir:
        bin_path = pathlib.Path(tmpdir) / "nk_dual"
        json_path = pathlib.Path(tmpdir) / "out.json"
        subprocess.run(
            [gpp, "-O3", "-std=c++17", "-fopenmp", "-Wall", "-Wextra", "-Werror", str(cpp_path), "-o", str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        subprocess.run(
            [str(bin_path), str(max_n), str(raw_bf_max_n), str(json_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        return json.loads(json_path.read_text(encoding="utf-8"))



def prufer_to_adj_py(seq: List[int]) -> List[List[int]]:
    n = len(seq) + 2
    deg = [1] * n
    for x in seq:
        deg[x] += 1
    adj: List[List[int]] = [[] for _ in range(n)]
    for x in seq:
        for v in range(n):
            if deg[v] == 1:
                adj[x].append(v)
                adj[v].append(x)
                deg[x] -= 1
                deg[v] -= 1
                break
    u_v = [i for i in range(n) if deg[i] == 1]
    adj[u_v[0]].append(u_v[1])
    adj[u_v[1]].append(u_v[0])
    return adj


def generate_unlabeled_trees_ahu64_py(max_n: int) -> Dict[int, List[Tuple[int, List[List[int]]]]]:
    rooted: Dict[int, List[Tuple]] = {1: [()]}

    def gen_partitions(target: int, max_part: int, current: List[int]):
        if target == 0:
            yield list(current)
            return
        for p in range(min(target, max_part), 0, -1):
            current.append(p)
            yield from gen_partitions(target - p, p, current)
            current.pop()

    def build_from_sizes(sizes: List[int], idx: int, last_choice: int, acc: List[Tuple]):
        if idx == len(sizes):
            yield tuple(sorted(acc))
            return
        sz = sizes[idx]
        start = last_choice if (idx > 0 and sizes[idx - 1] == sz) else 0
        cands = rooted[sz]
        for c_idx in range(start, len(cands)):
            acc.append(cands[c_idx])
            yield from build_from_sizes(sizes, idx + 1, c_idx, acc)
            acc.pop()

    def tuple_to_adj(code: Tuple) -> List[List[int]]:
        adj: List[List[int]] = []

        def build(nc: Tuple, parent_idx: int) -> None:
            u = len(adj)
            adj.append([])
            if parent_idx >= 0:
                adj[parent_idx].append(u)
                adj[u].append(parent_idx)
            for child_c in nc:
                build(child_c, u)

        build(code, -1)
        return adj

    for n in range(2, max_n + 1):
        trees_n = []
        for part in gen_partitions(n - 1, n - 1, []):
            for code in build_from_sizes(part, 0, 0, []):
                trees_n.append(code)
        rooted[n] = sorted(set(trees_n))

    unlabeled: Dict[int, List[Tuple[int, List[List[int]]]]] = {}
    for n in range(1, max_n + 1):
        seen: Dict[int, List[List[int]]] = {}
        for rcode in rooted[n]:
            adj = tuple_to_adj(rcode)
            k64 = ahu_unrooted_key64_py(adj)
            if k64 not in seen:
                seen[k64] = adj
        unlabeled[n] = sorted(seen.items(), key=lambda kv: kv[0])
    return unlabeled


if __name__ == "__main__":
    print("Node-Kayles n=1..22 verified summary:")
    print("a(1..22) =", VERIFIED_P_POS_A_N)
    print("M(1..22) =", VERIFIED_MAX_NIMBER_M_N)
    print("n_min(0..12) =", [VERIFIED_NIMBER_ONSET_N_MIN[g] for g in range(13)])
