"""Exact Zero-Forcing Edge-Addition Paradox & Throttling Census on Unlabeled Trees.

KONU-10-DISIPLINLERARASI-BILIM | IS-KESIF-01 | SAAT-hortazork-202612030135
Two independent methods for Z(T) on trees:
  1. Exact bitmask zero-forcing search over subsets
  2. Independent tree DP for the path cover number P(T) (Z(T) = P(T) on trees)
"""
import hashlib
import itertools
import json
import time
from pathlib import Path


def gen_rooted_trees(max_n: int):
    rooted = {1: [()]}
    for n in range(2, max_n + 1):
        res = set()

        def partitions(rem, max_p):
            if rem == 0:
                yield ()
                return
            for p in range(min(rem, max_p), 0, -1):
                for rest in partitions(rem - p, p):
                    yield (p,) + rest

        for part in partitions(n - 1, n - 1):
            groups = [(k, sum(1 for _ in g)) for k, g in itertools.groupby(part)]
            choices = [itertools.combinations_with_replacement(rooted[k], cnt) for k, cnt in groups]
            for prod in itertools.product(*choices):
                children = []
                for tup in prod:
                    children.extend(tup)
                children.sort()
                res.add(tuple(children))
        rooted[n] = sorted(res)
    return rooted


def rooted_to_adj(t):
    adj = []

    def build(node):
        idx = len(adj)
        adj.append([])
        for ch in node:
            cidx = build(ch)
            adj[idx].append(cidx)
            adj[cidx].append(idx)
        return idx

    build(t)
    return adj


def canonical_tree_code(adj):
    n = len(adj)
    if n == 1:
        return ()
    deg = [len(adj[i]) for i in range(n)]
    rem = set(range(n))
    leaves = [i for i in range(n) if deg[i] <= 1]
    while len(rem) > 2:
        new_leaves = []
        for u in leaves:
            rem.remove(u)
            for v in adj[u]:
                if v in rem:
                    deg[v] -= 1
                    if deg[v] == 1:
                        new_leaves.append(v)
        leaves = new_leaves

    def ahu(u, p):
        return tuple(sorted(ahu(v, u) for v in adj[u] if v != p))

    return min(ahu(c, -1) for c in rem)


def gen_unlabeled_trees(max_n: int):
    rooted = gen_rooted_trees(max_n)
    trees = {}
    for n in range(1, max_n + 1):
        seen = {}
        for rt in rooted[n]:
            adj = rooted_to_adj(rt)
            code = canonical_tree_code(adj)
            if code not in seen:
                seen[code] = adj
        trees[n] = [seen[k] for k in sorted(seen.keys())]
    return trees


def tree_path_cover(adj) -> int:
    n = len(adj)
    if n <= 1:
        return n

    def dfs(u, p):
        children = [v for v in adj[u] if v != p]
        if not children:
            return (1, 1)
        base_closed = 0
        deltas = []
        for v in children:
            c, o = dfs(v, u)
            base_closed += c
            deltas.append(o - c)
        deltas.sort()
        best_open = min(base_closed + 1, base_closed + deltas[0])
        best_closed = best_open
        if len(deltas) >= 2:
            best_closed = min(best_closed, base_closed + deltas[0] + deltas[1] - 1)
        return (best_closed, best_open)

    return min(dfs(0, -1))


def zf_prop_time(full: int, nbr, init_mask: int) -> int:
    blue = init_mask
    steps = 0
    while blue != full:
        white = full ^ blue
        to_add = 0
        b = blue
        while b:
            lsb = b & -b
            wn = nbr[lsb.bit_length() - 1] & white
            if wn and not (wn & (wn - 1)):
                to_add |= wn
            b ^= lsb
        if not to_add:
            return -1
        blue |= to_add
        steps += 1
    return steps


def exact_zf_and_throttling(adj):
    n = len(adj)
    full = (1 << n) - 1
    nbr = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= (1 << v)
        nbr[u] = m
    z = None
    min_pt_at_z = 10**9
    best_th = n
    for k in range(1, n + 1):
        if z is not None and k >= best_th:
            break
        for comb in itertools.combinations(range(n), k):
            mask = 0
            for v in comb:
                mask |= (1 << v)
            pt = zf_prop_time(full, nbr, mask)
            if pt >= 0:
                if z is None:
                    z = k
                if k == z and pt < min_pt_at_z:
                    min_pt_at_z = pt
                if k + pt < best_th:
                    best_th = k + pt
    return z, z + min_pt_at_z, best_th


def has_zf_of_size(full: int, nbr, n: int, k: int) -> bool:
    if k <= 0:
        return False
    for comb in itertools.combinations(range(n), k):
        mask = 0
        for v in comb:
            mask |= (1 << v)
        if zf_prop_time(full, nbr, mask) >= 0:
            return True
    return False


def run_census():
    t0 = time.time()
    trees = gen_unlabeled_trees(11)
    a000055_expected = {3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235}
    rows = []
    parity_total = 0
    for n in range(3, 12):
        tlist = trees[n]
        assert len(tlist) == a000055_expected[n]
        gap_cnt = 0
        max_gap = 0
        braess_trees = None
        reductive_trees = None
        both_trees = None
        if n <= 10:
            braess_trees = 0
            reductive_trees = 0
            both_trees = 0
        full = (1 << n) - 1
        for adj in tlist:
            z, th_min, th = exact_zf_and_throttling(adj)
            p = tree_path_cover(adj)
            assert z == p, f"Parity mismatch at n={n}: Z={z} vs P={p}"
            parity_total += 1
            if th < th_min:
                gap_cnt += 1
                max_gap = max(max_gap, th_min - th)
            if n <= 10:
                nbr = [0] * n
                for u in range(n):
                    for v in adj[u]:
                        nbr[u] |= (1 << v)
                has_b = False
                has_r = False
                for u in range(n):
                    for v in range(u + 1, n):
                        if (nbr[u] >> v) & 1:
                            continue
                        nbr[u] |= (1 << v)
                        nbr[v] |= (1 << u)
                        if has_zf_of_size(full, nbr, n, z - 1):
                            has_r = True
                        elif not has_zf_of_size(full, nbr, n, z):
                            has_b = True
                        nbr[u] ^= (1 << v)
                        nbr[v] ^= (1 << u)
                if has_b:
                    braess_trees += 1
                if has_r:
                    reductive_trees += 1
                if has_b and has_r:
                    both_trees += 1
        rows.append({
            "n": n,
            "A000055": len(tlist),
            "gap_trees": gap_cnt,
            "max_gap": max_gap,
            "braess_trees": braess_trees,
            "reductive_trees": reductive_trees,
            "both_trees": both_trees,
        })
    assert parity_total == 434
    assert [r["gap_trees"] for r in rows] == [0, 1, 1, 2, 3, 8, 14, 39, 85]
    assert [r["braess_trees"] for r in rows[:8]] == [1, 1, 1, 3, 6, 14, 30, 72]
    assert [r["reductive_trees"] for r in rows[:8]] == [0, 0, 1, 2, 6, 15, 37, 90]
    assert [r["both_trees"] for r in rows[:8]] == [0, 0, 0, 0, 2, 6, 20, 56]
    return {"parity_ok": parity_total, "elapsed_s": round(time.time() - t0, 3), "rows": rows}


if __name__ == "__main__":
    res = run_census()
    print(json.dumps(res, indent=2))
