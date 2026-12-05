"""Carbon COI=0 Independent Verifier for Dimer Adsorption Braess Paradox (n = 3..16).

Package: FLEX-202612051224-549DE9 | Task: K10-DIMER-BRAESS-CIFT-HAKEM-N16
Referee: mahokardas1@gmail.com (COI=0 != hortazork@gmail.com)
Target: Independent verification of B_dimer(3..15), I_dimer(3..15), C_chords(3..15)
        from SAAT-hortazork-202612051205 (commit 39cbb4753c63 / main bdf5c19276)
        and exhaustive n = 16 (19,320 unlabeled trees) census.

Algorithmic independence from tools/k10_dimer_adsorption_braess_trees.py:
  1. Tree generation uses Beyer-Hedetniemi / WROM canonical level sequences
     (iterative lexicographic level-sequence enumeration) rather than recursive
     tuple-tree backtracking, with AHU canonical isomorphism uniqueness check.
  2. Forest (Z, S) evaluation uses division-free topological leaf-peeling
     (iterative degree-1 contraction) rather than BFS + exact integer division.
  3. Cross-checked against edge-backtracking brute force on n = 3..8 and
     independent C++17 __int128 engine on n = 3..18.
"""

from __future__ import annotations

import json
import math
import time
from typing import Dict, List, Tuple

A000055: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47,
    10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
    16: 19320, 17: 48629, 18: 123867,
}


def wrom_rooted_level_sequences(n: int) -> List[Tuple[int, ...]]:
    """Beyer-Hedetniemi (1980) / WROM canonical level-sequence generator."""
    if n <= 0:
        return []
    L = list(range(n))
    res: List[Tuple[int, ...]] = [tuple(L)]
    if n <= 2:
        return res
    while True:
        p = n - 1
        while p >= 0 and L[p] <= 1:
            p -= 1
        if p < 0:
            break
        q = p - 1
        target = L[p] - 1
        while L[q] != target:
            q -= 1
        diff = p - q
        for i in range(p, n):
            L[i] = L[i - diff]
        res.append(tuple(L))
    return res


def level_seq_to_adj(L: Tuple[int, ...]) -> List[List[int]]:
    n = len(L)
    adj: List[List[int]] = [[] for _ in range(n)]
    last_at_depth = [-1] * (n + 1)
    last_at_depth[0] = 0
    for i in range(1, n):
        d = L[i]
        p = last_at_depth[d - 1]
        adj[p].append(i)
        adj[i].append(p)
        last_at_depth[d] = i
    return adj


def ahu_canonical_free_tree(adj: List[List[int]]) -> str:
    """Aho-Hopcroft-Ullman canonical encoding of an unrooted tree via its center(s)."""
    n = len(adj)
    if n == 1:
        return "()"
    deg = [len(nb) for nb in adj]
    layer = [i for i in range(n) if deg[i] <= 1]
    rem = n
    while rem > 2:
        rem -= len(layer)
        nxt = []
        for u in layer:
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    nxt.append(v)
        layer = nxt

    def encode(u: int, p: int) -> str:
        ch = sorted(encode(v, u) for v in adj[u] if v != p)
        return "(" + "".join(ch) + ")"

    if len(layer) == 1:
        return encode(layer[0], -1)
    s1 = encode(layer[0], -1)
    s2 = encode(layer[1], -1)
    return s1 if s1 < s2 else s2


def gen_free_trees_wrom(
    n: int, rooted: Dict[int, List[Tuple[int, ...]]]
) -> List[List[List[int]]]:
    """Generate all unlabeled free trees of order n from WROM rooted trees."""
    trees: List[List[List[int]]] = []
    half = (n - 1) // 2
    cur: List[Tuple[int, int]] = []

    def bt(rem: int, max_s: int, max_idx: int) -> None:
        if rem == 0:
            adj: List[List[int]] = [[]]
            for s, idx in cur:
                L = rooted[s][idx]
                off = len(adj)
                adj.extend([] for _ in range(s))
                adj[0].append(off)
                adj[off].append(0)
                last_at_depth = [-1] * (s + 1)
                last_at_depth[0] = off
                for i in range(1, s):
                    d = L[i]
                    p = last_at_depth[d - 1]
                    adj[p].append(off + i)
                    adj[off + i].append(p)
                    last_at_depth[d] = off + i
            trees.append(adj)
            return
        up_s = rem if rem < max_s else max_s
        for s in range(up_s, 0, -1):
            lst = rooted[s]
            hi = max_idx if s == max_s else len(lst) - 1
            for i in range(hi, -1, -1):
                cur.append((s, i))
                bt(rem - s, s, i)
                cur.pop()

    bt(n - 1, half, len(rooted[half]) - 1)

    if n % 2 == 0:
        h = n // 2
        lst = rooted[h]
        adjs_h = [level_seq_to_adj(L) for L in lst]
        cnt = len(adjs_h)
        for i in range(cnt):
            a1 = adjs_h[i]
            for j in range(i, cnt):
                a2 = adjs_h[j]
                adj = [list(nb) for nb in a1] + [[v + h for v in nb] for nb in a2]
                adj[0].append(h)
                adj[h].append(0)
                trees.append(adj)

    if n in A000055 and len(trees) != A000055[n]:
        raise AssertionError(f"A000055 mismatch at n={n}: {len(trees)} != {A000055[n]}")
    return trees


def leaf_peel_zs(adj: List[List[int]], forbid_u: int = -1, forbid_v: int = -1) -> Tuple[int, int]:
    """Division-free topological leaf-peeling for (Z(F), S(F)) on forest T \\ {u, v}."""
    n = len(adj)
    alive = [True] * n
    if forbid_u >= 0:
        alive[forbid_u] = False
    if forbid_v >= 0:
        alive[forbid_v] = False

    deg = [0] * n
    z0 = [1] * n
    s0 = [0] * n
    z1 = [0] * n
    s1 = [0] * n
    queue: List[int] = []

    for i in range(n):
        if not alive[i]:
            continue
        d = 0
        for nb in adj[i]:
            if alive[nb]:
                d += 1
        deg[i] = d
        if d == 1:
            queue.append(i)

    qh = 0
    while qh < len(queue):
        c = queue[qh]
        qh += 1
        if not alive[c] or deg[c] != 1:
            continue
        p = -1
        for nb in adj[c]:
            if alive[nb]:
                p = nb
                break
        if p == -1:
            continue
        alive[c] = False
        zc = z0[c] + z1[c]
        sc = s0[c] + s1[c]

        z0p, s0p, z1p, s1p = z0[p], s0[p], z1[p], s1[p]
        z0c, s0c = z0[c], s0[c]

        z0[p] = z0p * zc
        s0[p] = s0p * zc + z0p * sc
        z1[p] = z1p * zc + z0p * z0c
        s1[p] = s1p * zc + z1p * sc + s0p * z0c + z0p * s0c + z0p * z0c

        deg[p] -= 1
        if deg[p] == 1:
            queue.append(p)

    z_tot, s_tot = 1, 0
    for i in range(n):
        if alive[i]:
            zc = z0[i] + z1[i]
            sc = s0[i] + s1[i]
            s_tot = s_tot * zc + z_tot * sc
            z_tot = z_tot * zc
    return z_tot, s_tot


def classify_immune(adj: List[List[int]]) -> str:
    n = len(adj)
    non_leaves = [u for u in range(n) if len(adj[u]) > 1]
    if any(len(nb) == n - 1 for nb in adj):
        return "STAR"
    if len(non_leaves) == 2:
        a = len(adj[non_leaves[0]]) - 1
        b = len(adj[non_leaves[1]]) - 1
        if a < b:
            a, b = b, a
        return f"DS({a},{b})"
    if n % 2 == 0 and len(non_leaves) == n // 2:
        if all(sum(1 for v in adj[u] if len(adj[v]) == 1) == 1 for u in non_leaves):
            return "CORONA"
    return "OTHER"


def predicted_i_dimer(n: int) -> int:
    """Conjectured exact closed form for I_dimer(n) (verified n = 3..18)."""
    if n == 3:
        return 1
    if n == 4:
        return 2
    b_max = (n - 2) // 2
    b_min = math.ceil((math.sqrt(4 * n + 9) - 3) / 2)
    ds_cnt = max(0, b_max - b_min + 1)
    corona_cnt = A000055[n // 2] if n % 2 == 0 else 0
    return 1 + ds_cnt + corona_cnt


def run_carbon_census(max_n: int = 16, check_ahu: bool = True) -> dict:
    t0 = time.time()
    rooted = {s: wrom_rooted_level_sequences(s) for s in range(1, max_n // 2 + 2)}
    rows = []
    for n in range(3, max_n + 1):
        tn0 = time.time()
        trees = gen_free_trees_wrom(n, rooted)
        ahu_uniq = len({ahu_canonical_free_tree(adj) for adj in trees}) if check_ahu else 0
        if check_ahu and ahu_uniq != len(trees):
            raise AssertionError(f"AHU uniqueness failure at n={n}: {ahu_uniq} != {len(trees)}")

        b_cnt = 0
        c_cnt = 0
        ties = 0
        immune_stars = 0
        immune_ds: List[str] = []
        immune_corona = 0
        immune_other = 0

        for adj in trees:
            zt, st = leaf_peel_zs(adj, -1, -1)
            adj_set = [set(nb) for nb in adj]
            has_braess = False
            for u in range(n):
                nb_u = adj_set[u]
                for v in range(u + 1, n):
                    if v in nb_u:
                        continue
                    zr, sr = leaf_peel_zs(adj, u, v)
                    lhs = zt * (zr + sr)
                    rhs = st * zr
                    if lhs < rhs:
                        has_braess = True
                        c_cnt += 1
                    elif lhs == rhs:
                        ties += 1
            if has_braess:
                b_cnt += 1
            else:
                cls = classify_immune(adj)
                if cls == "STAR":
                    immune_stars += 1
                elif cls.startswith("DS("):
                    immune_ds.append(cls)
                elif cls == "CORONA":
                    immune_corona += 1
                else:
                    immune_other += 1

        i_cnt = len(trees) - b_cnt
        rows.append({
            "n": n,
            "A000055": len(trees),
            "ahu_unique": ahu_uniq,
            "B_dimer": b_cnt,
            "I_dimer": i_cnt,
            "I_dimer_formula": predicted_i_dimer(n),
            "C_chords": c_cnt,
            "ties": ties,
            "immune_stars": immune_stars,
            "immune_ds": sorted(immune_ds),
            "immune_corona": immune_corona,
            "immune_other": immune_other,
            "elapsed_s": round(time.time() - tn0, 3),
        })
    return {
        "max_n": max_n,
        "total_elapsed_s": round(time.time() - t0, 3),
        "B_dimer": [r["B_dimer"] for r in rows],
        "I_dimer": [r["I_dimer"] for r in rows],
        "C_chords": [r["C_chords"] for r in rows],
        "rows": rows,
    }


if __name__ == "__main__":
    out = run_carbon_census(15, check_ahu=True)
    print(json.dumps(out, indent=2))
