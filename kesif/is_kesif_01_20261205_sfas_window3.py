#!/usr/bin/env python3
"""Exact enumeration and cross-verification for IS-KESIF-01 (2026-12-05):
1) Window-3 Pairwise-Coprime Permutations a_win3(1..12) and Lazarus Anomaly at n=7
2) Squarefree-Adjacent-Sum Permutations (SFAS) a_sfas(1..16) and c_sfas(1..16)
   via Brute-Force (n<=8), Held-Karp Bitmask DP (n<=16), and Meet-in-the-Middle (n<=13).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import itertools
import json
import math
import pathlib
import time


def is_squarefree(x: int) -> bool:
    if x <= 0:
        return False
    d = 2
    while d * d <= x:
        if x % (d * d) == 0:
            return False
        d += 1
    return True


def compute_win3(n_max: int = 12) -> tuple[list[int], list[int], list[int]]:
    a_seq, c_seq = [], []
    witness_7: list[int] = []
    for n in range(1, n_max + 1):
        if n == 1:
            a_seq.append(1)
            c_seq.append(1)
            continue
        if n == 2:
            a_seq.append(2)
            c_seq.append(2)
            continue
        cop = [[math.gcd(i, j) == 1 for j in range(n + 1)] for i in range(n + 1)]
        a_cnt = 0
        c_cnt = 0

        def dfs(pos: int, used: int, prev2: int, prev1: int, first2: tuple[int, int], path: list[int]) -> None:
            nonlocal a_cnt, c_cnt, witness_7
            if pos == n:
                a_cnt += 1
                if n == 7 and not witness_7:
                    witness_7 = list(path)
                f0, f1 = first2
                if cop[prev2][f0] and cop[prev1][f0] and cop[prev1][f1]:
                    c_cnt += 1
                return
            for nxt in range(1, n + 1):
                if not (used & (1 << nxt)):
                    if cop[prev1][nxt] and cop[prev2][nxt]:
                        if n == 7:
                            path.append(nxt)
                            dfs(pos + 1, used | (1 << nxt), prev1, nxt, first2, path)
                            path.pop()
                        else:
                            dfs(pos + 1, used | (1 << nxt), prev1, nxt, first2, path)

        for x in range(1, n + 1):
            for y in range(1, n + 1):
                if x != y and cop[x][y]:
                    dfs(2, (1 << x) | (1 << y), x, y, (x, y), [x, y] if n == 7 else [])
        a_seq.append(a_cnt)
        c_seq.append(c_cnt)
    return a_seq, c_seq, witness_7


def sfas_bruteforce(n: int) -> tuple[int, int]:
    if n == 1:
        return 1, 1
    sf = [[is_squarefree(i + j) for j in range(n + 1)] for i in range(n + 1)]
    a_cnt = 0
    c_cnt = 0
    for p in itertools.permutations(range(1, n + 1)):
        ok = True
        for i in range(n - 1):
            if not sf[p[i]][p[i + 1]]:
                ok = False
                break
        if ok:
            a_cnt += 1
            if sf[p[-1]][p[0]]:
                c_cnt += 1
    return a_cnt, c_cnt


def sfas_held_karp_all_upto(n_max: int) -> tuple[list[int], list[int]]:
    """Single-pass incremental Held-Karp DP computing a_sfas(1..n_max) and c_sfas(1..n_max)."""
    adj = [0] * n_max
    for i in range(n_max):
        m = 0
        for j in range(n_max):
            if i != j and is_squarefree((i + 1) + (j + 1)):
                m |= 1 << j
        adj[i] = m

    dp = [[0] * n_max for _ in range(1 << n_max)]
    dp0 = [[0] * n_max for _ in range(1 << n_max)]
    for i in range(n_max):
        dp[1 << i][i] = 1
    dp0[1][0] = 1

    for mask in range(1, 1 << n_max):
        row = dp[mask]
        for u in range(n_max):
            cnt = row[u]
            if cnt:
                rem = adj[u] & (~mask)
                while rem:
                    lb = rem & -rem
                    v = lb.bit_length() - 1
                    dp[mask | lb][v] += cnt
                    rem ^= lb
        if mask & 1:
            row0 = dp0[mask]
            for u in range(n_max):
                cnt0 = row0[u]
                if cnt0:
                    rem0 = adj[u] & (~mask)
                    while rem0:
                        lb = rem0 & -rem0
                        v = lb.bit_length() - 1
                        dp0[mask | lb][v] += cnt0
                        rem0 ^= lb

    a_res = [1]
    c_res = [1]
    for n in range(2, n_max + 1):
        full = (1 << n) - 1
        a_res.append(sum(dp[full][:n]))
        cyc0 = sum(dp0[full][u] for u in range(1, n) if (adj[u] & 1))
        c_res.append(n * cyc0)
    return a_res, c_res


def sfas_mitm(n: int) -> tuple[int, int]:
    if n <= 4:
        return sfas_bruteforce(n)
    adj_list = [[j for j in range(n) if i != j and is_squarefree((i + 1) + (j + 1))] for i in range(n)]
    full = (1 << n) - 1
    L1 = n // 2
    L2 = n - L1 + 1

    def gen_paths(target_len: int):
        cur: dict[tuple[int, int, int], int] = {(1 << u, u, u): 1 for u in range(n)}
        for _ in range(target_len - 1):
            nxt: dict[tuple[int, int, int], int] = defaultdict(int)
            for (mask, first, last), cnt in cur.items():
                for w in adj_list[last]:
                    if not (mask & (1 << w)):
                        nxt[(mask | (1 << w), first, w)] += cnt
            cur = nxt
        return cur

    p1 = gen_paths(L1)
    left_total: dict[tuple[int, int], int] = defaultdict(int)
    left_by_start: dict[tuple[int, int], list[int]] = {}
    for (mask, first, mid), cnt in p1.items():
        key = (mask, mid)
        left_total[key] += cnt
        arr = left_by_start.get(key)
        if arr is None:
            arr = [0] * n
            left_by_start[key] = arr
        arr[first] += cnt

    p2 = gen_paths(L2) if L2 != L1 else p1
    a_cnt = 0
    c_cnt = 0
    for (mask2, mid, end), cnt2 in p2.items():
        comp_mask = (full ^ mask2) | (1 << mid)
        key = (comp_mask, mid)
        tot1 = left_total.get(key, 0)
        if tot1:
            a_cnt += tot1 * cnt2
            starts = left_by_start[key]
            for s in adj_list[end]:
                if starts[s]:
                    c_cnt += starts[s] * cnt2
    return a_cnt, c_cnt


if __name__ == "__main__":
    t0 = time.time()
    a_win3, c_win3, wit7 = compute_win3(12)
    assert a_win3 == [1, 2, 6, 4, 36, 0, 48, 0, 0, 0, 0, 0]
    assert c_win3 == [1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0]

    a_sfas, c_sfas = sfas_held_karp_all_upto(16)
    for n in range(1, 9):
        assert sfas_bruteforce(n) == (a_sfas[n - 1], c_sfas[n - 1]), f"BF mismatch at n={n}"
    for n in range(5, 13):
        assert sfas_mitm(n) == (a_sfas[n - 1], c_sfas[n - 1]), f"MitM mismatch at n={n}"

    p_sfas = [a_sfas[i] // 2 for i in range(1, len(a_sfas))]
    h_sfas = [c_sfas[i] // (i + 1) for i in range(len(c_sfas))]
    six_pi2 = 6.0 / (math.pi ** 2)
    ratios = [round(c_sfas[i] / a_sfas[i], 6) for i in range(11, len(a_sfas))]

    src_bytes = pathlib.Path(__file__).read_bytes()
    assert b"\x24" not in src_bytes
    summary = {
        "elapsed_sec": round(time.time() - t0, 3),
        "a_win3_1_12": a_win3,
        "c_win3_1_12": c_win3,
        "lazarus_n7_witness": wit7,
        "a_sfas_1_16": a_sfas,
        "p_sfas_2_16": p_sfas,
        "c_sfas_1_16": c_sfas,
        "h_sfas_1_16": h_sfas,
        "closure_ratios_n12_16": ratios,
        "six_over_pi2": round(six_pi2, 6),
        "script_sha256": hashlib.sha256(src_bytes).hexdigest(),
    }
    print(json.dumps(summary, indent=2))
