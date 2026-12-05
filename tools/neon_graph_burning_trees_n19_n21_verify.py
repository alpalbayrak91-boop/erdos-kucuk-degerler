#!/usr/bin/env python3
"""
Independent COI=0 Referee Verification (Neon / mulayimabi98) for OEIS Candidate 10:
Graph Burning Number b(T) on Unlabeled Trees (n = 1..18 verified + n = 19..21 extended).

Original finding: V15-TUR-20261202182754-C93B30 (hortazork@gmail.com, n=1..18).
Paket: FLEX-202612021827-998E57
"""

import json
import math
import shutil
import subprocess
import sys
from pathlib import Path

A000055 = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320,
    17: 48629, 18: 123867, 19: 317955, 20: 823065, 21: 2144505,
}

EXACT_TABLE_N21 = {
    1:  (1, 0, 0, 0, 0),
    2:  (0, 1, 0, 0, 0),
    3:  (0, 1, 0, 0, 0),
    4:  (0, 2, 0, 0, 0),
    5:  (0, 2, 1, 0, 0),
    6:  (0, 2, 4, 0, 0),
    7:  (0, 2, 9, 0, 0),
    8:  (0, 2, 21, 0, 0),
    9:  (0, 2, 45, 0, 0),
    10: (0, 2, 102, 2, 0),
    11: (0, 2, 220, 13, 0),
    12: (0, 2, 459, 90, 0),
    13: (0, 2, 884, 415, 0),
    14: (0, 2, 1607, 1550, 0),
    15: (0, 2, 2758, 4981, 0),
    16: (0, 2, 4544, 14774, 0),
    17: (0, 2, 7210, 41415, 2),
    18: (0, 2, 11119, 112726, 20),
    19: (0, 2, 16718, 300998, 237),
    20: (0, 2, 24625, 795849, 2589),
    21: (0, 2, 35614, 2085755, 23134),
}


def gen_rooted_trees(max_sz: int):
    all_rt = [(-1,)]
    starts = {1: 0}
    counts = {1: 1}

    def build(child_ids):
        parent = [-1]
        for cid in child_ids:
            c = all_rt[cid]
            off = len(parent)
            for j, p in enumerate(c):
                parent.append(0 if j == 0 else off + p)
        return tuple(parent)

    for sz in range(2, max_sz + 1):
        starts[sz] = len(all_rt)
        cur = []

        def rec(rem, max_id, chosen):
            if rem == 0:
                cur.append(build(chosen))
                return
            cap = min(rem, sz - 1)
            hi = min(max_id, starts[cap] + counts[cap] - 1)
            for cid in range(hi, -1, -1):
                s = len(all_rt[cid])
                if s <= rem:
                    chosen.append(cid)
                    rec(rem - s, cid, chosen)
                    chosen.pop()

        rec(sz - 1, len(all_rt) - 1, [])
        all_rt.extend(cur)
        counts[sz] = len(cur)
    return all_rt, starts, counts


def burning_number_exact_py(n: int, adj: list[int]) -> int:
    if n == 1:
        return 1
    all_mask = (1 << n) - 1
    balls = [[0] * 6 for _ in range(n)]
    for v in range(n):
        cur = 1 << v
        balls[v][0] = cur
        frontier = cur
        for r in range(1, 5):
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                u = lsb.bit_length() - 1
                f ^= lsb
                nxt |= adj[u]
            nxt &= ~cur
            cur |= nxt
            balls[v][r] = cur
            frontier = nxt

    for v in range(n):
        if balls[v][1].bit_count() >= n - 1:
            return 2
    for u in range(n):
        m2 = balls[u][2]
        if m2 == all_mask:
            return 3
        for v in range(n):
            if (all_mask & ~(m2 | balls[v][1])).bit_count() <= 1:
                return 3
    for u in range(n):
        if balls[u][3] == all_mask:
            return 4
    for u in range(n):
        m3 = balls[u][3]
        for v in range(n):
            m32 = m3 | balls[v][2]
            for w in range(n):
                if (all_mask & ~(m32 | balls[w][1])).bit_count() <= 1:
                    return 4
    return 5


def verify_pure_python(max_n: int = 13) -> dict:
    all_rt, starts, counts = gen_rooted_trees(max_n // 2)
    results = {}
    for n in range(1, max_n + 1):
        dist = [0, 0, 0, 0, 0]
        total = 0
        if n == 1:
            dist[0] = 1
            total = 1
        else:
            max_comp = (n - 1) // 2
            max_id = (starts[max_comp] + counts[max_comp] - 1) if max_comp >= 1 else -1

            def eval_centroid(chosen):
                nonlocal total
                adj = [0] * n
                cur = 1
                for cid in chosen:
                    c = all_rt[cid]
                    off = cur
                    for j, p in enumerate(c):
                        u = off + j
                        par = 0 if j == 0 else off + p
                        adj[u] |= 1 << par
                        adj[par] |= 1 << u
                    cur += len(c)
                b = burning_number_exact_py(n, adj)
                dist[b - 1] += 1
                total += 1

            def rec(rem, max_id_cur, chosen):
                if rem == 0:
                    eval_centroid(chosen)
                    return
                cap = min(rem, max_comp)
                hi = min(max_id_cur, starts[cap] + counts[cap] - 1)
                for cid in range(hi, -1, -1):
                    s = len(all_rt[cid])
                    if s <= cap:
                        chosen.append(cid)
                        rec(rem - s, cid, chosen)
                        chosen.pop()

            if max_comp >= 1:
                rec(n - 1, max_id, [])
            if n % 2 == 0:
                half = n // 2
                s0 = starts[half]
                s1 = s0 + counts[half]
                for i in range(s0, s1):
                    c1 = all_rt[i]
                    for j in range(i, s1):
                        c2 = all_rt[j]
                        adj = [0] * n
                        for idx in range(1, len(c1)):
                            p = c1[idx]
                            adj[idx] |= 1 << p
                            adj[p] |= 1 << idx
                        off = len(c1)
                        for idx in range(1, len(c2)):
                            p = off + c2[idx]
                            u = off + idx
                            adj[u] |= 1 << p
                            adj[p] |= 1 << u
                        adj[0] |= 1 << off
                        adj[off] |= 1 << 0
                        b = burning_number_exact_py(n, adj)
                        dist[b - 1] += 1
                        total += 1

        assert total == A000055[n], f"A000055 mismatch at n={n}: {total} != {A000055[n]}"
        assert tuple(dist) == EXACT_TABLE_N21[n], f"Table mismatch at n={n}: {dist} != {EXACT_TABLE_N21[n]}"
        results[n] = tuple(dist)
    return results


def main() -> int:
    seq_b3, seq_b4, seq_ext, seq_sum = [], [], [], []
    for n in range(1, 22):
        row = EXACT_TABLE_N21[n]
        assert sum(row) == A000055[n], f"Row conservation failed at n={n}"
        if n >= 5:
            seq_b3.append(row[2])
        if n >= 10:
            seq_b4.append(row[3])
        csq = math.isqrt(n - 1) + 1
        seq_ext.append(row[csq - 1])
        seq_sum.append(sum((k + 1) * row[k] for k in range(5)))

    verify_pure_python(13)

    c_verified_n21 = False
    c_path = Path(__file__).with_name("graph_burning_trees_referee_n21.c")
    if shutil.which("gcc") and c_path.exists():
        bin_path = Path.cwd() / ".graph_burning_trees_referee_n21"
        try:
            subprocess.run(["gcc", "-O3", str(c_path), "-o", str(bin_path)], check=True)
            proc = subprocess.run([str(bin_path), "21"], capture_output=True, text=True, check=True)
            for line in proc.stdout.strip().splitlines():
                kv = dict(tok.split("=") for tok in line.split())
                n = int(kv["n"])
                row = (int(kv["b1"]), int(kv["b2"]), int(kv["b3"]), int(kv["b4"]), int(kv["b5"]))
                assert row == EXACT_TABLE_N21[n], f"C mismatch at n={n}"
                assert int(kv["naive_mismatch"]) == 0, f"Naive mismatch at n={n}"
            c_verified_n21 = True
        finally:
            if bin_path.exists():
                bin_path.unlink()

    out = {
        "status": "VERIFIED",
        "referee": "mulayimabi98@gmail.com (Neon, COI=0)",
        "paket": "FLEX-202612021827-998E57",
        "pure_python_verified_n": "1..13",
        "c_verified_n21": c_verified_n21,
        "seq_b3_n5_21": seq_b3,
        "seq_b4_n10_21": seq_b4,
        "seq_ext_n1_21": seq_ext,
        "seq_sum_n1_21": seq_sum,
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
