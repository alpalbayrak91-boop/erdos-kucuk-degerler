"""
coi0_carbon_node_kayles_n19_verifier_20261221.py
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612150616-C9B1C1 (KONU-3-LEAN4-META-DENETIM, fsporkulubu9@gmail.com, Gemini Carbon)

Clean-room COI=0 Carbon multi-engine verifier for Node-Kayles on unlabeled trees:
- Engine 1: Canonical Jordan-centroid 64-bit balanced-parenthesis AHU tree generator & bitmask XOR solver.
- Engine 2: Raw 2^n subset-bitmask game-tree evaluator (no tree canonicalization or isomorphism memoization)
            verifying all 201 trees on n = 1..10 and all 4 unique n = 19, g = 10 world-record trees.
- Engine 3: Prufer-sequence brute-force unlabeled tree enumerator for n = 1..7 + Double-Star S_{a,b}
            trichotomy & nimber-2 spectral gap verifier (1 <= a, b <= 7).
- Engine 4 (when /usr/bin/nauty-gentreeg is available and --nauty-max-n is passed): External McKay
            nauty-gentreeg parent-array stream cross-verification through n = 1..19 (522,959 trees).
"""

from __future__ import annotations

import argparse
import itertools
import json
import shutil
import subprocess
from typing import Dict, List, Sequence, Tuple

A000055_REF: Tuple[int, ...] = (
    1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551,
    1301, 3159, 7741, 19320, 48629, 123867, 317955, 823065, 2144505, 5623756,
)

M_N19_REF: Tuple[int, ...] = (
    1, 1, 2, 1, 3, 1, 3, 4, 4, 5, 6, 5, 7, 7, 8, 8, 9, 9, 10,
)

P_N19_REF: Tuple[int, ...] = (
    0, 0, 0, 1, 0, 2, 1, 11, 6, 41, 35, 173, 195, 850, 1291, 4692, 8787, 27352, 56779,
)

FOUR_N19_G10_WITNESSES: Tuple[Tuple[Tuple[int, int], ...], ...] = (
    ((0, 1), (0, 9), (0, 18), (1, 2), (1, 8), (2, 3), (3, 4), (4, 5), (5, 6), (5, 7),
     (9, 10), (10, 11), (10, 14), (10, 17), (11, 12), (12, 13), (14, 15), (14, 16)),
    ((0, 1), (0, 11), (1, 2), (1, 10), (2, 3), (2, 9), (3, 4), (3, 7), (4, 5), (4, 6),
     (7, 8), (11, 12), (11, 18), (12, 13), (13, 14), (13, 17), (14, 15), (14, 16)),
    ((0, 1), (0, 13), (0, 18), (1, 2), (2, 3), (2, 7), (2, 10), (3, 4), (4, 5), (4, 6),
     (7, 8), (8, 9), (10, 11), (10, 12), (13, 14), (13, 17), (14, 15), (15, 16)),
    ((0, 1), (0, 7), (0, 11), (0, 16), (1, 2), (1, 5), (1, 6), (2, 3), (3, 4), (7, 8),
     (8, 9), (9, 10), (11, 12), (11, 15), (12, 13), (12, 14), (16, 17), (16, 18)),
)


def require_cond(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def edges_to_bitmasks(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[List[int], List[int]]:
    adj = [0] * n
    for u, v in edges:
        require_cond(0 <= u < n and 0 <= v < n and u != v, f"Invalid edge ({u},{v}) for n={n}")
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    closed = [adj[i] | (1 << i) for i in range(n)]
    return adj, closed


def is_valid_tree(n: int, edges: Sequence[Tuple[int, int]]) -> bool:
    if n <= 0 or len(edges) != n - 1:
        return False
    adj, _ = edges_to_bitmasks(n, edges)
    vis = 1
    front = 1
    while front:
        lsb = front & -front
        u = lsb.bit_length() - 1
        front ^= lsb
        nxt = adj[u] & ~vis
        vis |= nxt
        front |= nxt
    return vis == (1 << n) - 1


def ahu_rooted_64(adj: Sequence[int], mask: int, u: int, parent: int) -> Tuple[int, int]:
    children: List[Tuple[int, int]] = []
    nbrs = adj[u] & mask
    while nbrs:
        lsb = nbrs & -nbrs
        v = lsb.bit_length() - 1
        nbrs ^= lsb
        if v == parent:
            continue
        children.append(ahu_rooted_64(adj, mask, v, u))
    children.sort()
    cur = 1
    tot = 1
    for length, code in children:
        cur = (cur << length) | code
        tot += length
    return tot + 1, (cur << 1)


def canonical_ahu64_key(adj: Sequence[int], mask: int) -> int:
    k = mask.bit_count()
    if k == 1:
        return (1 << 56) | 2
    root = (mask & -mask).bit_length() - 1
    order = [root]
    parent = {root: -1}
    for u in order:
        nbrs = adj[u] & mask
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            nbrs ^= lsb
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    subsz: Dict[int, int] = {}
    centroids: List[int] = []
    for u in reversed(order):
        s = 1
        max_part = 0
        nbrs = adj[u] & mask
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            nbrs ^= lsb
            if v != parent[u]:
                sv = subsz[v]
                s += sv
                if sv > max_part:
                    max_part = sv
        subsz[u] = s
        up = k - s
        if up > max_part:
            max_part = up
        if max_part * 2 <= k:
            centroids.append(u)
    if len(centroids) == 1:
        return (k << 56) | ahu_rooted_64(adj, mask, centroids[0], -1)[1]
    c0, c1 = centroids[0], centroids[1]
    code0 = ahu_rooted_64(adj, mask, c0, c1)[1]
    code1 = ahu_rooted_64(adj, mask, c1, c0)[1]
    if code0 > code1:
        code0, code1 = code1, code0
    return (k << 56) | (1 << 55) | (code0 << k) | code1


def solve_raw_subset_bitmask(n: int, closed: Sequence[int]) -> int:
    """Engine 2: Direct subset-bitmask definition G(S) = mex_{v in S} G(S minus N[v]), zero canonicalization."""
    memo: Dict[int, int] = {}

    def rec(mask: int) -> int:
        if mask == 0:
            return 0
        if (mask & (mask - 1)) == 0:
            return 1
        cached = memo.get(mask)
        if cached is not None:
            return cached
        seen = 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            sg = rec(mask & ~closed[v])
            seen |= (1 << sg)
        ans = (~seen & (seen + 1)).bit_length() - 1
        memo[mask] = ans
        return ans

    return rec((1 << n) - 1)


class CleanRoomAhuSolver:
    """Engine 1: Connected-component XOR + exact 64-bit balanced-parenthesis AHU memoization."""

    def __init__(self) -> None:
        self.memo: Dict[int, int] = {}

    def eval_component(self, mask: int, adj: Sequence[int], closed: Sequence[int]) -> int:
        k = mask.bit_count()
        if k == 0:
            return 0
        if k <= 2:
            return 1
        if k == 3:
            return 2
        key = canonical_ahu64_key(adj, mask)
        cached = self.memo.get(key)
        if cached is not None:
            return cached
        seen = 0
        seen_leaf_parent = 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            av = adj[v] & mask
            if av != 0 and (av & (av - 1)) == 0:
                if seen_leaf_parent & av:
                    continue
                seen_leaf_parent |= av
            unvis = mask & ~closed[v]
            xor_acc = 0
            while unvis:
                slsb = unvis & -unvis
                comp = slsb
                front = slsb
                unvis ^= slsb
                while front:
                    flsb = front & -front
                    u = flsb.bit_length() - 1
                    front ^= flsb
                    nxt = adj[u] & unvis
                    comp |= nxt
                    front |= nxt
                    unvis ^= nxt
                xor_acc ^= self.eval_component(comp, adj, closed)
            seen |= (1 << xor_acc)
        ans = (~seen & (seen + 1)).bit_length() - 1
        self.memo[key] = ans
        return ans

    def eval_tree(self, n: int, adj: Sequence[int], closed: Sequence[int]) -> int:
        return self.eval_component((1 << n) - 1, adj, closed)


def generate_unlabeled_trees_bitmask(max_n: int) -> Dict[int, List[Tuple[List[int], List[int]]]]:
    max_half = max_n // 2
    rooted: Dict[int, List[Tuple]] = {1: [()]}
    for sz in range(2, max_half + 1):
        cur_list: List[Tuple] = []

        def gen_r(rem: int, max_p: int, pref: List[Tuple], l_sz: int, l_idx: int) -> None:
            if rem == 0:
                cur_list.append(tuple(pref))
                return
            for p in range(min(rem, max_p), 0, -1):
                pool = rooted[p]
                s_i = l_idx if p == l_sz else 0
                for i in range(s_i, len(pool)):
                    pref.append(pool[i])
                    gen_r(rem - p, p, pref, p, i)
                    pref.pop()

        gen_r(sz - 1, sz - 1, [], -1, 0)
        rooted[sz] = cur_list

    def build_code(code: Tuple, edges: List[Tuple[int, int]], next_id: List[int]) -> int:
        u = next_id[0]
        next_id[0] += 1
        for ch in code:
            v = build_code(ch, edges, next_id)
            edges.append((u, v))
        return u

    by_n: Dict[int, List[Tuple[List[int], List[int]]]] = {}
    for n in range(1, max_n + 1):
        if n == 1:
            by_n[1] = [([0], [1])]
            continue
        level: List[Tuple[List[int], List[int]]] = []
        max_u = (n - 1) // 2

        def gen_u(rem: int, max_p: int, pref: List[Tuple], l_sz: int, l_idx: int) -> None:
            if rem == 0:
                ed: List[Tuple[int, int]] = []
                nid = [0]
                build_code(tuple(pref), ed, nid)
                level.append(edges_to_bitmasks(n, ed))
                return
            for p in range(min(rem, max_p), 0, -1):
                pool = rooted[p]
                s_i = l_idx if p == l_sz else 0
                for i in range(s_i, len(pool)):
                    pref.append(pool[i])
                    gen_u(rem - p, p, pref, p, i)
                    pref.pop()

        if max_u >= 1:
            gen_u(n - 1, max_u, [], -1, 0)
        if n % 2 == 0:
            half = rooted[n // 2]
            for i in range(len(half)):
                for j in range(i, len(half)):
                    ed = []
                    nid = [0]
                    r0 = build_code(half[i], ed, nid)
                    r1 = build_code(half[j], ed, nid)
                    ed.append((r0, r1))
                    level.append(edges_to_bitmasks(n, ed))
        by_n[n] = level
    return by_n


def prufer_unlabeled_count(n: int) -> int:
    if n <= 2:
        return 1
    seen = set()
    for seq in itertools.product(range(n), repeat=n - 2):
        deg = [1] * n
        for v in seq:
            deg[v] += 1
        ed: List[Tuple[int, int]] = []
        for v in seq:
            leaf = next(u for u in range(n) if deg[u] == 1)
            ed.append((leaf, v))
            deg[leaf] -= 1
            deg[v] -= 1
        rem = [u for u in range(n) if deg[u] == 1]
        ed.append((rem[0], rem[1]))
        adj, _ = edges_to_bitmasks(n, ed)
        seen.add(canonical_ahu64_key(adj, (1 << n) - 1))
    return len(seen)


def grundy_bistar_formula(a: int, b: int) -> int:
    require_cond(a >= 1 and b >= 1, "Double-star requires a >= 1 and b >= 1")
    if a % 2 == 1 and b % 2 == 1:
        return 0
    if a % 2 == 0 and b % 2 == 0:
        return 1
    return 3


def verify_four_n19_g10_witnesses(solver: CleanRoomAhuSolver, run_raw_2n: bool = True) -> List[Dict[str, object]]:
    seen_keys = set()
    records: List[Dict[str, object]] = []
    for idx, edges in enumerate(FOUR_N19_G10_WITNESSES, start=1):
        require_cond(is_valid_tree(19, edges), f"Witness {idx} is not a valid 19-vertex tree")
        adj, closed = edges_to_bitmasks(19, edges)
        key = canonical_ahu64_key(adj, (1 << 19) - 1)
        require_cond(key not in seen_keys, f"Duplicate witness isomorphism class at index {idx}")
        seen_keys.add(key)
        g_ahu = solver.eval_tree(19, adj, closed)
        require_cond(g_ahu == 10, f"Witness {idx} AHU Grundy {g_ahu} != 10")
        g_raw = solve_raw_subset_bitmask(19, closed) if run_raw_2n else g_ahu
        require_cond(g_raw == 10, f"Witness {idx} raw 2^19 Grundy {g_raw} != 10")
        degs = sorted((adj[u].bit_count() for u in range(19)), reverse=True)
        records.append({"id": idx, "ahu64_key": hex(key), "grundy": g_raw, "deg_seq": degs})
    return records


def verify_nauty_stream(max_n: int, solver: CleanRoomAhuSolver) -> Dict[str, object]:
    gentreeg = shutil.which("nauty-gentreeg") or shutil.which("gentreeg")
    require_cond(gentreeg is not None, "nauty-gentreeg binary not found")
    counts = [0] * (max_n + 1)
    m_vals = [0] * (max_n + 1)
    p_vals = [0] * (max_n + 1)
    with subprocess.Popen(
        [gentreeg, "-p", "-q", f"1:{max_n}"],
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
    ) as proc:
        require_cond(proc.stdout is not None, "Failed to open nauty-gentreeg stdout")
        for line in proc.stdout:
            parts = line.strip().split()
            if not parts:
                continue
            n = len(parts)
            adj = [0] * n
            for i in range(1, n):
                par = int(parts[i]) - 1
                adj[i] |= (1 << par)
                adj[par] |= (1 << i)
            closed = [adj[i] | (1 << i) for i in range(n)]
            g = solver.eval_tree(n, adj, closed)
            counts[n] += 1
            if g == 0:
                p_vals[n] += 1
            if g > m_vals[n]:
                m_vals[n] = g
        rc = proc.wait()
    require_cond(rc == 0, f"nauty-gentreeg exited with {rc}")
    for n in range(1, max_n + 1):
        require_cond(counts[n] == A000055_REF[n - 1], f"nauty A000055 mismatch at n={n}")
        require_cond(m_vals[n] == M_N19_REF[n - 1], f"nauty M(n) mismatch at n={n}")
        require_cond(p_vals[n] == P_N19_REF[n - 1], f"nauty P(n) mismatch at n={n}")
    return {
        "nauty_max_n": max_n,
        "nauty_total_trees": sum(counts[1:]),
        "M": m_vals[1:],
        "P": p_vals[1:],
    }


def run_verification(max_n: int = 15, raw_max_n: int = 10, nauty_max_n: int = 0) -> Dict[str, object]:
    require_cond(1 <= max_n <= 19, "max_n must be in 1..19")
    for n_p in range(1, min(7, max_n) + 1):
        require_cond(prufer_unlabeled_count(n_p) == A000055_REF[n_p - 1], f"Prufer mismatch at n={n_p}")

    by_n = generate_unlabeled_trees_bitmask(max_n)
    solver = CleanRoomAhuSolver()
    m_out: List[int] = []
    p_out: List[int] = []
    raw_checked = 0
    total_trees = 0

    for n in range(1, max_n + 1):
        trees = by_n[n]
        require_cond(len(trees) == A000055_REF[n - 1], f"A000055 count mismatch at n={n}")
        keys = [canonical_ahu64_key(adj, (1 << n) - 1) for adj, _ in trees]
        require_cond(len(set(keys)) == len(trees), f"AHU64 collision at n={n}")
        total_trees += len(trees)
        max_g = 0
        p_cnt = 0
        for adj, closed in trees:
            g = solver.eval_tree(n, adj, closed)
            if n <= raw_max_n:
                gr = solve_raw_subset_bitmask(n, closed)
                require_cond(gr == g, f"Raw 2^n mismatch at n={n}: {gr} != {g}")
                raw_checked += 1
            if g == 0:
                p_cnt += 1
            if g > max_g:
                max_g = g
        m_out.append(max_g)
        p_out.append(p_cnt)

    require_cond(tuple(m_out) == M_N19_REF[:max_n], f"M(1..{max_n}) mismatch: {m_out}")
    require_cond(tuple(p_out) == P_N19_REF[:max_n], f"P(1..{max_n}) mismatch: {p_out}")

    bistar_checked = 0
    for a in range(1, 8):
        for b in range(1, 8):
            ed = [(0, 1)] + [(0, 1 + i) for i in range(1, a + 1)] + [(1, 1 + a + j) for j in range(1, b + 1)]
            adj, closed = edges_to_bitmasks(a + b + 2, ed)
            g_actual = solver.eval_tree(a + b + 2, adj, closed)
            g_formula = grundy_bistar_formula(a, b)
            require_cond(g_actual == g_formula and g_actual != 2, f"BiStar mismatch at ({a},{b})")
            bistar_checked += 1

    w19_records = verify_four_n19_g10_witnesses(solver, run_raw_2n=True)

    result: Dict[str, object] = {
        "status": "VERIFIED_OK",
        "python_max_n": max_n,
        "python_total_trees": total_trees,
        "sum_A000055_1_16": sum(A000055_REF[:16]),
        "sum_A000055_1_19": sum(A000055_REF[:19]),
        "sum_A000055_1_20": sum(A000055_REF[:20]),
        "sum_A000055_1_22": sum(A000055_REF[:22]),
        "raw_2n_trees_checked": raw_checked + len(w19_records),
        "bistar_7x7_checked": bistar_checked,
        "M_verified_python": m_out,
        "P_verified_python": p_out,
        "four_n19_g10_witnesses": w19_records,
    }
    if nauty_max_n > 0:
        result["nauty_stream"] = verify_nauty_stream(nauty_max_n, solver)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description="COI=0 Carbon Node-Kayles on trees verifier")
    parser.add_argument("--max-n", type=int, default=15)
    parser.add_argument("--raw-max-n", type=int, default=10)
    parser.add_argument("--nauty-max-n", type=int, default=0)
    args = parser.parse_args()
    out = run_verification(max_n=args.max_n, raw_max_n=args.raw_max_n, nauty_max_n=args.nauty_max_n)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
