#!/usr/bin/env python3
"""KONU-10 Independent Exact Enumerator for:
- IS-AFARUKI-C9B524 (S1): Labeled induced C4-free (equiv. 2K2-free) graphs, n=1..7
- IS-AFARUKI-BF432F (S2): Labeled 2-colorings of 3-subsets avoiding monochromatic K4^(3), m=1..6
Zero chr(36) policy enforced.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path


def count_s1_induced_c4_free(n: int) -> int:
    if n <= 1:
        return 1

    def dfs(k: int, adj: list[int]) -> int:
        if k == n:
            return 1
        total = 0
        full = (1 << k) - 1
        non_edges: list[tuple[int, int]] = []
        for u in range(k):
            au = adj[u]
            for w in range(u + 1, k):
                if not ((au >> w) & 1):
                    cn = au & adj[w]
                    if cn:
                        non_edges.append(((1 << u) | (1 << w), cn))
        for mask in range(1 << k):
            non_mask = full ^ mask
            ok = True
            for pair_bit, cn in non_edges:
                if (mask & pair_bit) == pair_bit and (cn & non_mask):
                    ok = False
                    break
            if ok:
                if k + 1 == n:
                    total += 1
                else:
                    for u in range(k):
                        if (mask >> u) & 1:
                            adj[u] |= (1 << k)
                    adj.append(mask)
                    total += dfs(k + 1, adj)
                    adj.pop()
                    for u in range(k):
                        if (mask >> u) & 1:
                            adj[u] ^= (1 << k)
        return total

    return dfs(1, [0])


def count_s2_r443_good_colorings(m: int) -> int:
    if m < 3:
        return 1
    if m == 3:
        return 2

    def dfs(k: int, triples_color: dict[tuple[int, int, int], int]) -> int:
        if k == m:
            return 1
        pairs = [(u, v) for u in range(k) for v in range(u + 1, k)]
        pair_idx = {p: i for i, p in enumerate(pairs)}
        forb1: list[int] = []
        forb0: list[int] = []
        for (a, b, c), col in triples_color.items():
            tmask = (1 << pair_idx[(a, b)]) | (1 << pair_idx[(a, c)]) | (1 << pair_idx[(b, c)])
            if col == 1:
                forb1.append(tmask)
            else:
                forb0.append(tmask)
        num_pairs = len(pairs)
        total = 0
        for gmask in range(1 << num_pairs):
            ok = True
            for fm in forb1:
                if (gmask & fm) == fm:
                    ok = False
                    break
            if not ok:
                continue
            inv = ((1 << num_pairs) - 1) ^ gmask
            for fm in forb0:
                if (inv & fm) == fm:
                    ok = False
                    break
            if ok:
                if k + 1 == m:
                    total += 1
                else:
                    added = []
                    for (u, v), idx in pair_idx.items():
                        key = (u, v, k)
                        triples_color[key] = (gmask >> idx) & 1
                        added.append(key)
                    total += dfs(k + 1, triples_color)
                    for key in added:
                        del triples_color[key]
        return total

    return dfs(3, {(0, 1, 2): 0}) + dfs(3, {(0, 1, 2): 1})


def main() -> None:
    t0 = time.time()
    s1_vals = [count_s1_induced_c4_free(n) for n in range(1, 8)]
    s2_vals = [count_s2_r443_good_colorings(m) for m in range(1, 7)]
    assert s1_vals == [1, 2, 8, 61, 834, 19258, 711359]
    assert s2_vals == [1, 1, 2, 14, 512, 118784]
    a0 = [1] + s1_vals
    d_vals = [sum(((-1) ** (n - k)) * math.comb(n, k) * a0[k] for k in range(n + 1)) for n in range(8)]
    assert d_vals == [1, 0, 1, 4, 38, 593, 15034, 592176]
    src = Path(__file__).read_text(encoding="utf-8")
    print(json.dumps({
        "status": "PASS",
        "elapsed_sec": round(time.time() - t0, 3),
        "s1_n1_to_n7": s1_vals,
        "s1_d0_to_d7": d_vals,
        "s2_m1_to_m6": s2_vals,
        "chr36_count": src.count(chr(36)),
    }, indent=2))


if __name__ == "__main__":
    main()
