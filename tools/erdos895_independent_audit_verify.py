"""Independent zero-dependency verifier for Erdos Problem #895 (BLG-5299F6A3 / IS-BLG-5299F6A3).

Enumerates all triangle-free graphs on {1..n} with no independent distinct Schur triple
{a, b, a+b} (1 <= a < b, a+b <= n) for n = 1..18 via incremental bitmask backtracking,
and cross-checks all sequences against BLG-5299F6A3 and the Lean 4 witness masks.
"""

from __future__ import annotations

import json
import sys
import time

EXPECTED = {
    "c_895": [1, 2, 6, 27, 134, 712, 3278, 17392, 46753, 112186, 164891, 275028, 171377, 93071, 44423, 27809, 2307, 0],
    "e_895": [0, 0, 1, 1, 2, 4, 6, 7, 9, 11, 15, 19, 23, 27, 30, 34, 40],
    "E_895": [0, 1, 2, 4, 6, 9, 12, 16, 17, 21, 25, 29, 32, 37, 41, 44, 48],
    "min_cnt": [1, 1, 3, 1, 1, 16, 67, 9, 8, 4, 67, 532, 501, 209, 36, 21, 16],
    "max_cnt": [1, 1, 3, 3, 6, 4, 3, 1, 104, 17, 5, 3, 21, 4, 2, 4, 1],
    "bip_895": [1, 2, 6, 27, 122, 511, 1459, 4095, 0],
}

LEAN_MASK17_MAX = [
    21588, 78384, 68257, 7744, 35075, 50246, 74025, 28932, 1744,
    49422, 74025, 24604, 32907, 36034, 68257, 78384, 50246,
]


def is_bipartite(n: int, adj: tuple[int, ...]) -> bool:
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            c = color[u]
            nb = adj[u]
            while nb:
                lsb = nb & -nb
                v = lsb.bit_length() - 1
                nb ^= lsb
                if color[v] == -1:
                    color[v] = 1 - c
                    stack.append(v)
                elif color[v] == c:
                    return False
    return True


def run_audit() -> dict:
    t0 = time.time()
    graphs: list[tuple[int, ...]] = [()]
    c_895: list[int] = []
    e_895: list[int] = []
    E_895: list[int] = []
    min_cnt_list: list[int] = []
    max_cnt_list: list[int] = []
    bip_895: list[int] = []
    witness_17_max: tuple[int, ...] | None = None

    for n in range(1, 19):
        w = n - 1
        schur_pairs = [(a - 1, n - a - 1) for a in range(1, (n + 1) // 2)]
        next_graphs: list[tuple[int, ...]] = []
        min_e = 10**9
        max_e = -1
        min_cnt = 0
        max_cnt = 0
        bip_cnt = 0

        for g in graphs:
            req_pairs = [(u, v) for (u, v) in schur_pairs if not ((g[u] >> v) & 1)]

            def enum_free(rem: int, chosen: int, out: list[int]) -> None:
                if rem == 0:
                    out.append(chosen)
                    return
                lsb = rem & -rem
                u = lsb.bit_length() - 1
                rem2 = rem ^ lsb
                enum_free(rem2, chosen, out)
                enum_free(rem2 & ~g[u], chosen | lsb, out)

            def enum_cover(idx: int, chosen: int, forbidden: int, out: list[int]) -> None:
                if idx == len(req_pairs):
                    rem = ((1 << w) - 1) ^ (chosen | forbidden)
                    enum_free(rem, chosen, out)
                    return
                u, v = req_pairs[idx]
                u_bit = 1 << u
                v_bit = 1 << v
                if (chosen & u_bit) or (chosen & v_bit):
                    enum_cover(idx + 1, chosen, forbidden, out)
                    return
                if not (forbidden & u_bit):
                    enum_cover(idx + 1, chosen | u_bit, forbidden | g[u], out)
                if not (forbidden & v_bit):
                    enum_cover(idx + 1, chosen | v_bit, forbidden | u_bit | g[v], out)

            valid_s: list[int] = []
            enum_cover(0, 0, 0, valid_s)
            w_bit = 1 << w
            for s_mask in valid_s:
                new_g = tuple(g[i] | (w_bit if (s_mask >> i) & 1 else 0) for i in range(w)) + (s_mask,)
                next_graphs.append(new_g)
                e = sum(m.bit_count() for m in new_g) // 2
                if e < min_e:
                    min_e = e
                    min_cnt = 1
                elif e == min_e:
                    min_cnt += 1
                if e > max_e:
                    max_e = e
                    max_cnt = 1
                    if n == 17:
                        witness_17_max = new_g
                elif e == max_e:
                    max_cnt += 1
                if n <= 9 and is_bipartite(n, new_g):
                    bip_cnt += 1

        graphs = next_graphs
        c_895.append(len(graphs))
        if graphs:
            e_895.append(min_e)
            E_895.append(max_e)
            min_cnt_list.append(min_cnt)
            max_cnt_list.append(max_cnt)
            if n <= 9:
                bip_895.append(bip_cnt)
        elif n <= 9:
            bip_895.append(bip_cnt)

    actual = {
        "c_895": c_895,
        "e_895": e_895,
        "E_895": E_895,
        "min_cnt": min_cnt_list,
        "max_cnt": max_cnt_list,
        "bip_895": bip_895,
    }
    matches = {k: (actual[k] == EXPECTED[k]) for k in EXPECTED}
    lean_witness_match = (list(witness_17_max or ()) == LEAN_MASK17_MAX)
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "total_valid_graphs": sum(c_895),
        "matches": matches,
        "lean_witness_17_max_match": lean_witness_match,
        "all_pass": all(matches.values()) and lean_witness_match,
    }


if __name__ == "__main__":
    res = run_audit()
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["all_pass"] else 1)
