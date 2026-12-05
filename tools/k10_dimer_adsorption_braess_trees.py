"""Monomer-Dimer Adsorption Braess Paradox on Unlabeled Trees (n = 3..15).

Package: SAAT-hortazork-202612051205 | KONU-10-DISIPLINLERARASI-BILIM
Author: Alp Albayrak (ORCID: 0009-0008-9737-4477)

Exact integer / rational census of the Dimer Adsorption Braess Paradox:
  mu(T + e) < mu(T),  where  mu(G) = (sum_k k * m_k(G)) / (sum_k m_k(G))
is the equilibrium mean dimer count (at fugacity z = 1) in the Heilmann-Lieb
(1972) monomer-dimer lattice gas / Hosoya (1971) matching index.
"""

from __future__ import annotations
import hashlib
import json
import time
from typing import Dict, List, Tuple

A000055: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47,
    10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
}


def dimer_braess_pure_ast_gate(zt: int, st: int, zr: int, sr: int) -> int:
    """Pure-AST zero-global operator (__code__.co_names == ()).

    Returns:
      -1 if adding chord e strictly decreases mean dimer coverage (Braess paradox),
       0 if exact tie mu(T+e) == mu(T),
      +1 if adding chord e strictly increases mean dimer coverage.
    """
    lhs = zt * (zr + sr)
    rhs = st * zr
    if lhs < rhs:
        return -1
    if lhs == rhs:
        return 0
    return 1


def gen_rooted_trees(max_n: int) -> Dict[int, List[tuple]]:
    rooted: Dict[int, List[tuple]] = {1: [()]}
    for n in range(2, max_n + 1):
        res: List[tuple] = []

        def backtrack(rem: int, max_s: int, max_idx: int, cur: List[tuple]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            upper_s = rem if rem < max_s else max_s
            for s in range(upper_s, 0, -1):
                lst = rooted[s]
                hi = max_idx if s == max_s else len(lst) - 1
                for i in range(hi, -1, -1):
                    cur.append(lst[i])
                    backtrack(rem - s, s, i, cur)
                    cur.pop()

        backtrack(n - 1, n - 1, len(rooted[n - 1]) - 1, [])
        rooted[n] = res
    return rooted


def rooted_to_adj(rt: tuple) -> List[List[int]]:
    adj: List[List[int]] = []

    def build(node: tuple) -> int:
        u = len(adj)
        adj.append([])
        for ch in node:
            v = build(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u

    build(rt)
    return adj


def gen_free_trees_n(n: int, rooted: Dict[int, List[tuple]]) -> List[List[List[int]]]:
    if n == 1:
        return [[[]]]
    if n == 2:
        return [[[1], [0]]]
    trees: List[List[List[int]]] = []
    half = (n - 1) // 2

    def bt_cent(rem: int, max_s: int, max_idx: int, cur: List[tuple]) -> None:
        if rem == 0:
            trees.append(rooted_to_adj(tuple(cur)))
            return
        upper_s = rem if rem < max_s else max_s
        for s in range(upper_s, 0, -1):
            lst = rooted[s]
            hi = max_idx if s == max_s else len(lst) - 1
            for i in range(hi, -1, -1):
                cur.append(lst[i])
                bt_cent(rem - s, s, i, cur)
                cur.pop()

    bt_cent(n - 1, half, len(rooted[half]) - 1, [])
    if n % 2 == 0:
        h = n // 2
        lst = rooted[h]
        for i in range(len(lst)):
            for j in range(i, len(lst)):
                a1 = rooted_to_adj(lst[i])
                a2 = rooted_to_adj(lst[j])
                off = len(a1)
                adj = [list(x) for x in a1] + [[v + off for v in x] for x in a2]
                adj[0].append(off)
                adj[off].append(0)
                trees.append(adj)
    if n in A000055 and len(trees) != A000055[n]:
        raise AssertionError(f"A000055 mismatch at n={n}: {len(trees)} != {A000055[n]}")
    return trees


def matching_zs_forest_dp(adj: List[List[int]], forbidden_mask: int = 0) -> Tuple[int, int]:
    """Engine A: Exact O(n) tree/forest DP for (Z, S) = (sum m_k, sum k*m_k)."""
    n = len(adj)
    visited = forbidden_mask
    z_tot, s_tot = 1, 0
    for root in range(n):
        if (visited >> root) & 1:
            continue
        order = [root]
        parent = [-1] * n
        visited |= 1 << root
        idx = 0
        while idx < len(order):
            u = order[idx]
            idx += 1
            for v in adj[u]:
                if not ((visited >> v) & 1):
                    visited |= 1 << v
                    parent[v] = u
                    order.append(v)
        z0 = [0] * n
        s0 = [0] * n
        z1 = [0] * n
        s1 = [0] * n
        for u in reversed(order):
            ch = [v for v in adj[u] if parent[v] == u]
            k = len(ch)
            if k == 0:
                z0[u], s0[u], z1[u], s1[u] = 1, 0, 0, 0
                continue
            zu0, su0 = 1, 0
            cz = [z0[v] + z1[v] for v in ch]
            cs = [s0[v] + s1[v] for v in ch]
            for i in range(k):
                su0 = su0 * cz[i] + zu0 * cs[i]
                zu0 = zu0 * cz[i]
            z0[u], s0[u] = zu0, su0
            zu1, su1 = 0, 0
            for i in range(k):
                v = ch[i]
                oz = zu0 // cz[i]
                os = (su0 - oz * cs[i]) // cz[i]
                vz, vs = z0[v], s0[v]
                pz = oz * vz
                ps = os * vz + oz * vs + pz
                zu1 += pz
                su1 += ps
            z1[u], s1[u] = zu1, su1
        zc = z0[root] + z1[root]
        sc = s0[root] + s1[root]
        s_tot = s_tot * zc + z_tot * sc
        z_tot = z_tot * zc
    return z_tot, s_tot


def matching_zs_bruteforce(n: int, edges: List[Tuple[int, int]]) -> Tuple[int, int]:
    """Engine B: Independent brute-force backtracking over all matchings."""
    z_cnt, s_cnt = 0, 0
    m = len(edges)

    def bt(idx: int, used: int, sz: int) -> None:
        nonlocal z_cnt, s_cnt
        if idx == m:
            z_cnt += 1
            s_cnt += sz
            return
        bt(idx + 1, used, sz)
        u, v = edges[idx]
        if not ((used >> u) & 1) and not ((used >> v) & 1):
            bt(idx + 1, used | (1 << u) | (1 << v), sz + 1)

    bt(0, 0, 0)
    return z_cnt, s_cnt


def classify_immune_tree(adj: List[List[int]]) -> str:
    n = len(adj)
    degs = sorted((len(x) for x in adj), reverse=True)
    if degs[0] == n - 1:
        return "STAR"
    non_leaves = [u for u in range(n) if len(adj[u]) > 1]
    if len(non_leaves) == 2:
        a = len(adj[non_leaves[0]]) - 1
        b = len(adj[non_leaves[1]]) - 1
        if a < b:
            a, b = b, a
        return f"DS({a},{b})"
    if n % 2 == 0 and len(non_leaves) == n // 2:
        if all(sum(1 for v in adj[u] if len(adj[v]) == 1) == 1 for u in non_leaves):
            return "CORONA"
    return f"OTHER({degs})"


def run_census(max_n: int = 14) -> dict:
    t0 = time.time()
    rooted = gen_rooted_trees(max_n // 2 + 1)
    rows = []
    for n in range(3, max_n + 1):
        trees = gen_free_trees_n(n, rooted)
        b_cnt = 0
        c_cnt = 0
        ties = 0
        immune_classes: List[str] = []
        for adj in trees:
            zt, st = matching_zs_forest_dp(adj, 0)
            if st <= zt:
                immune_classes.append(classify_immune_tree(adj))
                continue
            adj_set = [set(x) for x in adj]
            has_braess = False
            for u in range(n):
                for v in range(u + 1, n):
                    if v in adj_set[u]:
                        continue
                    zr, sr = matching_zs_forest_dp(adj, (1 << u) | (1 << v))
                    verdict = dimer_braess_pure_ast_gate(zt, st, zr, sr)
                    if verdict == -1:
                        has_braess = True
                        c_cnt += 1
                    elif verdict == 0:
                        ties += 1
            if has_braess:
                b_cnt += 1
            else:
                immune_classes.append(classify_immune_tree(adj))
        rows.append({
            "n": n,
            "A000055": len(trees),
            "B_dimer": b_cnt,
            "I_dimer": len(trees) - b_cnt,
            "C_chords": c_cnt,
            "ties": ties,
            "non_canonical_immune": [c for c in immune_classes if c.startswith("OTHER")],
        })
    return {
        "max_n": max_n,
        "elapsed_s": round(time.time() - t0, 3),
        "B_dimer": [r["B_dimer"] for r in rows],
        "I_dimer": [r["I_dimer"] for r in rows],
        "C_chords": [r["C_chords"] for r in rows],
        "rows": rows,
    }


if __name__ == "__main__":
    res = run_census(14)
    print(json.dumps(res, indent=2))
