#!/usr/bin/env python3
"""
Eylem #69025 (STRAT-5622CE0B76): Exact exhaustive brute-force upper-bound scan
for 2-neighbor bootstrap percolation M(T, 2) on all unlabeled trees (n = 3..15)
and exact parity verification against the O(n) rooted Tree-DP.
Zero external dependencies (Python 3 stdlib only).
"""
import argparse
import json
import time
from collections import defaultdict
from pathlib import Path

A000055 = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
}


def rooted_trees(n, memo=None):
    if memo is None:
        memo = {}
    if n in memo:
        return memo[n]
    if n == 1:
        memo[1] = [()]
        return memo[1]
    res = []

    def gen(rem, max_size, current):
        if rem == 0:
            res.append(tuple(current))
            return
        for s in range(min(rem, max_size), 0, -1):
            sub = rooted_trees(s, memo)

            def pick(idx, rem_left, cur_list):
                for i in range(idx, len(sub)):
                    cur_list.append(sub[i])
                    gen(rem_left - s, s - 1, cur_list)
                    if rem_left - s >= s:
                        pick(i, rem_left - s, cur_list)
                    cur_list.pop()

            pick(0, rem, current)

    gen(n - 1, n - 1, [])
    memo[n] = res
    return res


def tree_to_adj(rt):
    adj = []

    def build(node, parent):
        u = len(adj)
        adj.append([])
        if parent != -1:
            adj[u].append(parent)
            adj[parent].append(u)
        for ch in node:
            build(ch, u)

    build(rt, -1)
    return adj


def all_unlabeled_trees(n):
    memo = {}
    res = []
    max_sub = (n - 1) // 2

    def gen_single_centroid(rem, max_s, cur):
        if rem == 0:
            res.append(tree_to_adj(tuple(cur)))
            return
        for s in range(min(rem, max_s), 0, -1):
            sub = rooted_trees(s, memo)

            def pick(idx, rl, cl):
                for i in range(idx, len(sub)):
                    cl.append(sub[i])
                    gen_single_centroid(rl - s, s - 1, cl)
                    if rl - s >= s:
                        pick(i, rl - s, cl)
                    cl.pop()

            pick(0, rem, cur)

    gen_single_centroid(n - 1, max_sub, [])
    if n % 2 == 0:
        half = rooted_trees(n // 2, memo)
        for i in range(len(half)):
            for j in range(i, len(half)):
                a1 = tree_to_adj(half[i])
                a2 = tree_to_adj(half[j])
                off = len(a1)
                adj = [list(x) for x in a1] + [[y + off for y in x] for x in a2]
                adj[0].append(off)
                adj[off].append(0)
                res.append(adj)
    return res


def max_bootstrap_time_exact(adj):
    """Exhaustive 2^{|V_int|} subset scan (leaves must be in A_0 to percolate)."""
    n = len(adj)
    leaves = [u for u in range(n) if len(adj[u]) <= 1]
    internals = [u for u in range(n) if len(adj[u]) >= 2]
    leaf_mask = 0
    for u in leaves:
        leaf_mask |= (1 << u)
    nbr_mask = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= (1 << v)
        nbr_mask[u] = m
    full_mask = (1 << n) - 1
    k = len(internals)
    best_t = 0
    total_subsets = 1 << k
    percolating_subsets = 0
    for sub in range(total_subsets):
        A0 = leaf_mask
        for i in range(k):
            if (sub >> i) & 1:
                A0 |= (1 << internals[i])
        inf = A0
        t = 0
        while inf != full_mask:
            nxt = inf
            u_bits = full_mask ^ inf
            while u_bits:
                lsb = u_bits & -u_bits
                u = lsb.bit_length() - 1
                u_bits ^= lsb
                if (nbr_mask[u] & inf).bit_count() >= 2:
                    nxt |= lsb
            if nxt == inf:
                break
            inf = nxt
            t += 1
        if inf == full_mask:
            percolating_subsets += 1
            if t > best_t:
                best_t = t
    return best_t, total_subsets, percolating_subsets


def max_bootstrap_time_dp(adj):
    """Exact O(n) rooted Tree-DP for M(T, 2)."""
    n = len(adj)
    memo = {}

    def dp(u, p):
        key = (u, p)
        if key in memo:
            return memo[key]
        children = [v for v in adj[u] if v != p]
        if not children:
            memo[key] = (False, 0)
            return (False, 0)
        res = [(c, dp(c, u)) for c in children]
        non_waiting = [(c, mf) for (c, (cw, mf)) in res if not cw]
        can_wait = (len(non_waiting) <= 1)
        if len(children) == 1:
            max_finite = 0
        elif len(non_waiting) >= 2:
            non_waiting.sort(key=lambda x: x[1])
            max_finite = 1 + non_waiting[1][1]
        elif len(non_waiting) == 1:
            waiting_mfs = [mf for (_, (cw, mf)) in res if cw]
            max_finite = 1 + max(non_waiting[0][1], max(waiting_mfs))
        else:
            waiting_mfs = [mf for (_, (cw, mf)) in res if cw]
            max_finite = 1 + max(waiting_mfs)
        memo[key] = (can_wait, max_finite)
        return (can_wait, max_finite)

    best_t = 0
    for r in range(n):
        if len(adj[r]) < 2:
            continue
        _, mf = dp(r, -1)
        if mf > best_t:
            best_t = mf
    return best_t


def scan_range(n_min=3, n_max=15):
    t0 = time.time()
    rows = []
    for n in range(n_min, n_max + 1):
        tn0 = time.time()
        trees = all_unlabeled_trees(n)
        if n in A000055:
            assert len(trees) == A000055[n], f"A000055 mismatch at n={n}"
        mismatches = 0
        total_subs = 0
        total_perc = 0
        dist = defaultdict(int)
        max_t = 0
        bound = (n - 1) // 2
        for adj in trees:
            t_ex, subs, perc = max_bootstrap_time_exact(adj)
            t_dp = max_bootstrap_time_dp(adj)
            total_subs += subs
            total_perc += perc
            if t_ex != t_dp:
                mismatches += 1
            assert t_ex <= bound, f"Upper bound violated at n={n}"
            dist[t_ex] += 1
            if t_ex > max_t:
                max_t = t_ex
        rows.append({
            "n": n,
            "num_trees_A000055": len(trees),
            "theoretical_upper_bound": bound,
            "bruteforce_max_M": max_t,
            "extremal_tree_count_E": dist[bound],
            "total_internal_subsets_scanned": total_subs,
            "percolating_subsets_count": total_perc,
            "dp_vs_bruteforce_mismatches": mismatches,
            "distribution": {str(k): v for k, v in sorted(dist.items())},
            "elapsed_sec": round(time.time() - tn0, 3),
        })
    return {
        "eylem_id": 69025,
        "paket_kodu": "STRAT-5622CE0B76",
        "method": "exact_exhaustive_2_pow_internal_subsets_vs_O_n_tree_dp",
        "n_range": [n_min, n_max],
        "total_trees_verified": sum(r["num_trees_A000055"] for r in rows),
        "total_trees_n_ge_13": sum(r["num_trees_A000055"] for r in rows if r["n"] >= 13),
        "total_trees_n_10_13": sum(r["num_trees_A000055"] for r in rows if 10 <= r["n"] <= 13),
        "total_subsets_scanned": sum(r["total_internal_subsets_scanned"] for r in rows),
        "total_mismatches": sum(r["dp_vs_bruteforce_mismatches"] for r in rows),
        "total_elapsed_sec": round(time.time() - t0, 3),
        "rows": rows,
    }


def main():
    parser = argparse.ArgumentParser(description="Eylem #69025 exhaustive bootstrap percolation tree scan")
    parser.add_argument("--n-min", type=int, default=3)
    parser.add_argument("--n-max", type=int, default=15)
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args()
    result = scan_range(args.n_min, args.n_max)
    payload = json.dumps(result, indent=2)
    if args.out:
        Path(args.out).write_text(payload + "\n", encoding="utf-8")
    else:
        print(payload)


if __name__ == "__main__":
    main()
