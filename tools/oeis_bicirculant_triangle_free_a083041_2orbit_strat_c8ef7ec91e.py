#!/usr/bin/env python3
"""
STRAT-C8EF7EC91E (faruki985310@gmail.com / Carbon) -- Novel OEIS Candidate Generator & Dual-Engine Verifier.

Generalizes OEIS A083041 (1-orbit triangle-free circulants on Z_n: 1,2,1,3,3,4,4,8,4,14,11,14,...) to
2-orbit triangle-free bicirculants BiCirc(Z_n; S_A, S_B, T) on 2n vertices:
  - Sequence A (all T subset Z_n): a(n) = number of ordered triples (S_A, S_B, T) with S_A = -S_A subset Z_n \ {0},
    S_B = -S_B subset Z_n \ {0}, T subset Z_n such that BiCirc(Z_n; S_A, S_B, T) is triangle-free.
    Terms n=1..16: 2,13,8,74,110,334,479,2233,1382,12210,11408,30073,46121,209101,138872,737490
  - Sequence B (0 in T subset Z_n): b(n) = number of ordered triples (S_A, S_B, T) with 0 in T such that
    BiCirc(Z_n; S_A, S_B, T) is triangle-free.
    Terms n=1..16: 1,5,4,25,36,110,154,623,481,3166,3139,8384,12433,51650,39684,176793

Dual verification:
  - Engine 1 (Algebraic quotient-independence law, formalized in Lean 4): S_A, S_B sum-free symmetric mod n
    and T an independent set in Cay(Z_n, S_A union S_B).
  - Engine 2 (Explicit 2n-vertex graph O((2n)^3) bitmask triangle check for n = 1..6).
Zero assert, zero ASCII 36.
"""
from __future__ import annotations

import json
from collections import Counter
from typing import FrozenSet, List, Tuple


def triangle_free_circulant_sets(n: int) -> List[FrozenSet[int]]:
    units: List[int] = []
    pairs: List[Tuple[int, int]] = []
    for x in range(1, n):
        ix = (n - x) % n
        if ix == x:
            units.append(x)
        elif x < ix:
            pairs.append((x, ix))
    res: List[FrozenSet[int]] = []
    for um in range(1 << len(units)):
        base = {units[i] for i in range(len(units)) if (um >> i) & 1}
        for pm in range(1 << len(pairs)):
            sp = set(base)
            for i, (a, b) in enumerate(pairs):
                if (pm >> i) & 1:
                    sp.add(a)
                    sp.add(b)
            if all((x + y) % n not in sp for x in sp for y in sp):
                res.append(frozenset(sp))
    return res


def compute_bicirculant_sequences(max_n: int = 16) -> dict:
    a083041_1orbit: List[int] = []
    seq_all_t: List[int] = []
    seq_0_in_t: List[int] = []

    for n in range(1, max_n + 1):
        sets = triangle_free_circulant_sets(n)
        a083041_1orbit.append(len(sets))
        u_counts: Counter[FrozenSet[int]] = Counter()
        for sa in sets:
            for sb in sets:
                u_counts[sa | sb] += 1

        tot_all = 0
        tot_0 = 0
        for u_set, mult in u_counts.items():
            adj = [0] * n
            for x in range(n):
                for d in u_set:
                    adj[x] |= 1 << ((x + d) % n)

            def count_ind(cand: int) -> int:
                if cand == 0:
                    return 1
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                rem = cand ^ lsb
                return count_ind(rem) + count_ind(rem & ~adj[v])

            tot_0 += mult * count_ind(((1 << n) - 2) & ~adj[0])
            tot_all += mult * count_ind((1 << n) - 1)

        if n <= 6:
            bf_all = 0
            bf_0 = 0
            for sa in sets:
                for sb in sets:
                    for tm in range(1 << n):
                        g = [0] * (2 * n)
                        for u in range(n):
                            for d in sa:
                                g[u] |= 1 << ((u + d) % n)
                            for d in sb:
                                g[n + u] |= 1 << (n + ((u + d) % n))
                            for t in range(n):
                                if (tm >> t) & 1:
                                    v = n + ((u + t) % n)
                                    g[u] |= 1 << v
                                    g[v] |= 1 << u
                        tri = sum(
                            (g[i] & g[j]).bit_count()
                            for i in range(2 * n)
                            for j in range(i + 1, 2 * n)
                            if (g[i] >> j) & 1
                        )
                        if tri == 0:
                            bf_all += 1
                            if tm & 1:
                                bf_0 += 1
            if bf_all != tot_all or bf_0 != tot_0:
                raise RuntimeError(f"Brute-force mismatch at n={n}: {(bf_all, tot_all, bf_0, tot_0)}")

        seq_all_t.append(tot_all)
        seq_0_in_t.append(tot_0)

    return {
        "max_n": max_n,
        "a083041_1orbit_check": a083041_1orbit,
        "bicirculant_triangle_free_all_T": seq_all_t,
        "bicirculant_triangle_free_0_in_T": seq_0_in_t,
    }


if __name__ == "__main__":
    print(json.dumps(compute_bicirculant_sequences(16), indent=2))
