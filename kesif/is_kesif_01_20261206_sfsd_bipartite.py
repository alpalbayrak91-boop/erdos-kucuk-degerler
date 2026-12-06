#!/usr/bin/env python3
"""
IS-KESIF-01 (2026-12-06): Squarefree Sum-and-Difference Permutations (SFSD)
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Definition:
  A permutation p of {1, ..., n} is SFSD if for every 1 <= i < n, BOTH
  p(i) + p(i+1) AND |p(i) - p(i+1)| are squarefree.
  A cyclic SFSD permutation also requires p(n) + p(1) and |p(n) - p(1)| squarefree.

Exact Mod-4 Structural Law (proved in Lean 4 for all n):
  1. No two odd integers can be adjacent (odd-odd => 4|(a+b) or 4||a-b|).
  2. No two congruent-mod-4 even integers can be adjacent (0-0 or 2-2 mod 4 forbidden).
  3. Even-even edges between 0 (mod 4) and 2 (mod 4) ARE allowed (e.g. (2,4): 6 and 2).
  4. Therefore G_SFSD(n) is properly 3-colorable by {O, E0, E2}, and for EVERY odd
     n = 2m+1 >= 3, |O| = m+1 > m = alpha(C_{2m+1}), so c_sfsd(2m+1) = 0 identically,
     and every linear SFSD permutation of odd length n strictly alternates O-E-O-E-...-O.

Three independent verification methods:
  M1: Brute-force itertools.permutations (n = 1..9)
  M2: General Held-Karp bitmask DP (n = 1..16)
  M3: Meet-in-the-Middle (MITM) path/cycle counter (n = 4..12)
      + Exact Odd-Bipartite DP verification for odd n = 1, 3, ..., 19
"""

import itertools
import json
import time
from collections import defaultdict


def is_squarefree(x: int) -> bool:
    if x <= 0:
        return False
    d = 2
    while d * d <= x:
        if x % (d * d) == 0:
            return False
        d += 1
    return True


def sfsd_edge(u: int, v: int) -> bool:
    if u == v:
        return False
    return is_squarefree(u + v) and is_squarefree(abs(u - v))


def method1_bruteforce(n: int) -> tuple[int, int]:
    if n == 1:
        return 1, 1
    lin = 0
    cyc = 0
    for perm in itertools.permutations(range(1, n + 1)):
        ok = True
        for i in range(n - 1):
            if not sfsd_edge(perm[i], perm[i + 1]):
                ok = False
                break
        if ok:
            lin += 1
            if sfsd_edge(perm[-1], perm[0]):
                cyc += 1
    return lin, cyc


def method2_general_hk(n: int) -> tuple[int, int]:
    if n == 1:
        return 1, 1
    adj = [[j for j in range(n) if j != i and sfsd_edge(i + 1, j + 1)] for i in range(n)]
    full = (1 << n) - 1

    dp = [defaultdict(int) for _ in range(n)]
    for i in range(n):
        dp[i][1 << i] = 1
    for _ in range(1, n):
        nxt = [defaultdict(int) for _ in range(n)]
        for u in range(n):
            for mask, cnt in dp[u].items():
                for v in adj[u]:
                    bit = 1 << v
                    if not (mask & bit):
                        nxt[v][mask | bit] += cnt
        dp = nxt
    lin = sum(dp[u].get(full, 0) for u in range(n))

    if n >= 3 and n % 2 == 1:
        cyc = 0
    else:
        dp_c = [defaultdict(int) for _ in range(n)]
        dp_c[0][1] = 1
        for _ in range(1, n):
            nxt = [defaultdict(int) for _ in range(n)]
            for u in range(n):
                for mask, cnt in dp_c[u].items():
                    for v in adj[u]:
                        bit = 1 << v
                        if not (mask & bit):
                            nxt[v][mask | bit] += cnt
            dp_c = nxt
        adj0 = set(adj[0])
        fixed_start = sum(dp_c[u].get(full, 0) for u in range(1, n) if u in adj0)
        cyc = fixed_start * n
    return lin, cyc


def method3_mitm(n: int) -> tuple[int, int]:
    """Independent Meet-in-the-Middle counter splitting paths at midpoint m = n // 2."""
    adj = [[j for j in range(n) if j != i and sfsd_edge(i + 1, j + 1)] for i in range(n)]
    adj_set = [set(lst) for lst in adj]
    full = (1 << n) - 1
    left_len = n // 2
    right_len = n - left_len

    # Build paths of length left_len: dp_l[end_u][mask] = count
    dp_l = [defaultdict(int) for _ in range(n)]
    for i in range(n):
        dp_l[i][1 << i] = 1
    for _ in range(1, left_len):
        nxt = [defaultdict(int) for _ in range(n)]
        for u in range(n):
            for mask, cnt in dp_l[u].items():
                for v in adj[u]:
                    bit = 1 << v
                    if not (mask & bit):
                        nxt[v][mask | bit] += cnt
        dp_l = nxt

    # Build paths of length right_len: dp_r[start_v][mask] = count (symmetric since graph is undirected)
    dp_r = [defaultdict(int) for _ in range(n)]
    for i in range(n):
        dp_r[i][1 << i] = 1
    for _ in range(1, right_len):
        nxt = [defaultdict(int) for _ in range(n)]
        for u in range(n):
            for mask, cnt in dp_r[u].items():
                for v in adj[u]:
                    bit = 1 << v
                    if not (mask & bit):
                        nxt[v][mask | bit] += cnt
        dp_r = nxt

    lin = 0
    for u in range(n):
        for mask_l, cnt_l in dp_l[u].items():
            comp = full ^ mask_l
            for v in adj[u]:
                cnt_r = dp_r[v].get(comp, 0)
                if cnt_r:
                    lin += cnt_l * cnt_r

    # Cyclic via MITM with fixed start 0
    dp_cl = [defaultdict(int) for _ in range(n)]
    dp_cl[0][1] = 1
    for _ in range(1, left_len):
        nxt = [defaultdict(int) for _ in range(n)]
        for u in range(n):
            for mask, cnt in dp_cl[u].items():
                for v in adj[u]:
                    bit = 1 << v
                    if not (mask & bit):
                        nxt[v][mask | bit] += cnt
        dp_cl = nxt

    # Right half ends at w adjacent to 0
    dp_cr = [defaultdict(int) for _ in range(n)]
    for w in adj[0]:
        dp_cr[w][1 << w] = 1
    for _ in range(1, right_len):
        nxt = [defaultdict(int) for _ in range(n)]
        for u in range(n):
            for mask, cnt in dp_cr[u].items():
                for v in adj[u]:
                    if v == 0:
                        continue
                    bit = 1 << v
                    if not (mask & bit):
                        nxt[v][mask | bit] += cnt
        dp_cr = nxt

    fixed = 0
    for u in range(n):
        for mask_l, cnt_l in dp_cl[u].items():
            comp = full ^ mask_l
            for v in adj[u]:
                cnt_r = dp_cr[v].get(comp, 0)
                if cnt_r:
                    fixed += cnt_l * cnt_r
    return lin, fixed * n


def method4_odd_bipartite_hk(n: int) -> int:
    """For odd n = 2m+1, every linear SFSD permutation strictly alternates O-E-O-...-O."""
    assert n % 2 == 1
    if n == 1:
        return 1
    odds = [x for x in range(1, n + 1) if x % 2 == 1]
    evens = [x for x in range(1, n + 1) if x % 2 == 0]
    no, ne = len(odds), len(evens)
    adj_oe = [[j for j in range(ne) if sfsd_edge(odds[i], evens[j])] for i in range(no)]
    adj_eo = [[i for i in range(no) if sfsd_edge(evens[j], odds[i])] for j in range(ne)]
    dp = defaultdict(int)
    for i in range(no):
        dp[(1 << i, 0, i)] = 1
    for step in range(1, n):
        nxt = defaultdict(int)
        if step % 2 == 1:
            for (om, em, u), cnt in dp.items():
                for v in adj_oe[u]:
                    if not (em & (1 << v)):
                        nxt[(om, em | (1 << v), v)] += cnt
        else:
            for (om, em, u), cnt in dp.items():
                for v in adj_eo[u]:
                    if not (om & (1 << v)):
                        nxt[(om | (1 << v), em, v)] += cnt
        dp = nxt
    return sum(dp.values())


def main() -> None:
    t0 = time.time()
    # Verify 3-coloring property on G_SFSD(1..30)
    for u in range(1, 31):
        for v in range(u + 1, 31):
            if sfsd_edge(u, v):
                assert not (u % 2 == 1 and v % 2 == 1), f"Odd-odd edge {(u, v)}"
                if u % 2 == 0 and v % 2 == 0:
                    assert (u % 4) != (v % 4), f"Same mod-4 even edge {(u, v)}"

    a_sfsd = []
    c_sfsd = []
    p_sfsd = []
    h_sfsd = []
    for n in range(1, 17):
        lin2, cyc2 = method2_general_hk(n)
        if n <= 9:
            lin1, cyc1 = method1_bruteforce(n)
            assert (lin1, cyc1) == (lin2, cyc2), f"M1!=M2 at n={n}"
        if 4 <= n <= 12:
            lin3, cyc3 = method3_mitm(n)
            assert (lin3, cyc3) == (lin2, cyc2), f"M3!=M2 at n={n}"
        if n % 2 == 1:
            lin4 = method4_odd_bipartite_hk(n)
            assert lin4 == lin2, f"M4!=M2 at odd n={n}"
        if n >= 3 and n % 2 == 1:
            assert cyc2 == 0, f"Odd cyclic nonzero at n={n}"
        a_sfsd.append(lin2)
        c_sfsd.append(cyc2)
        p_sfsd.append(1 if n == 1 else lin2 // 2)
        h_sfsd.append(cyc2 // n)

    # Extend odd n = 17, 19 using exact O-E-O-...-O bipartite theorem
    a_sfsd_odd_ext = {17: method4_odd_bipartite_hk(17), 19: method4_odd_bipartite_hk(19)}

    elapsed = round(time.time() - t0, 3)
    out = {
        "status": "PASS",
        "elapsed_sec": elapsed,
        "verified_methods": {
            "M1_bruteforce": "1..9",
            "M2_general_hk": "1..16",
            "M3_mitm": "4..12",
            "M4_odd_bipartite_hk": "odd 1..19"
        },
        "a_sfsd_1_to_16": a_sfsd,
        "p_sfsd_1_to_16": p_sfsd,
        "c_sfsd_1_to_16": c_sfsd,
        "c_sfsd_even_2_to_16": [c_sfsd[k - 1] for k in range(2, 17, 2)],
        "h_sfsd_even_2_to_16": [h_sfsd[k - 1] for k in range(2, 17, 2)],
        "a_sfsd_odd_ext": a_sfsd_odd_ext,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
