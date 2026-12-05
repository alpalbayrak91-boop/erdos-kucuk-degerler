#!/usr/bin/env python3
"""Exact census of single-chord Randic index contractions and exact neutral chords
on unlabeled trees (n = 3..16) and alkane carbon skeletons (Delta <= 4).

Zero external dependencies (Python 3 stdlib only).
Dual-method verification:
  - Method A: Direct full-graph R(T + uv) - R(T)
  - Method B: O(1) exact local neighborhood decomposition
  - 50-digit Decimal certification for every chord with |Delta R| < 1e-7.
"""

from __future__ import annotations
import hashlib
import json
import math
import sys
import time
from decimal import Decimal, getcontext

getcontext().prec = 50

# Known OEIS A000055(n) for n = 3..16 and A000602(n) (alkanes, Delta <= 4)
A000055 = {3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320}
A000602 = {3: 1, 4: 2, 5: 3, 6: 5, 7: 9, 8: 18, 9: 35, 10: 75, 11: 159, 12: 355, 13: 802, 14: 1858, 15: 4347, 16: 10359}


def gen_rooted_trees(n_max: int) -> dict[int, list[tuple]]:
    rooted: dict[int, list[tuple]] = {1: [()]}
    for n in range(2, n_max + 1):
        res: list[tuple] = []

        def backtrack(rem: int, max_part: int, min_idx: int, cur: list[tuple]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for p in range(min(rem, max_part), 0, -1):
                trees_p = rooted[p]
                start = min_idx if p == max_part else 0
                for i in range(start, len(trees_p)):
                    cur.append(trees_p[i])
                    backtrack(rem - p, p, i, cur)
                    cur.pop()

        backtrack(n - 1, n - 1, 0, [])
        rooted[n] = res
    return rooted


def rooted_to_adj(t: tuple) -> list[list[int]]:
    adj: list[list[int]] = []

    def build(node: tuple, parent: int) -> None:
        u = len(adj)
        adj.append([])
        if parent != -1:
            adj[u].append(parent)
            adj[parent].append(u)
        for ch in node:
            build(ch, u)

    build(t, -1)
    return adj


def iter_free_trees(n: int, rooted: dict[int, list[tuple]]):
    max_sub = (n - 1) // 2

    def backtrack(rem: int, max_part: int, min_idx: int, cur: list[tuple]):
        if rem == 0:
            yield rooted_to_adj(tuple(cur))
            return
        for p in range(min(rem, max_part), 0, -1):
            trees_p = rooted[p]
            start = min_idx if p == max_part else 0
            for i in range(start, len(trees_p)):
                cur.append(trees_p[i])
                yield from backtrack(rem - p, p, i, cur)
                cur.pop()

    yield from backtrack(n - 1, max_sub, 0, [])
    if n % 2 == 0:
        half = rooted[n // 2]
        for i in range(len(half)):
            a1 = rooted_to_adj(half[i])
            off = len(a1)
            for j in range(i, len(half)):
                a2 = rooted_to_adj(half[j])
                adj = [list(x) for x in a1] + [[v + off for v in nbrs] for nbrs in a2]
                adj[0].append(off)
                adj[off].append(0)
                yield adj


def randic_direct(adj: list[list[int]], inv_sqrt: list[float]) -> float:
    n = len(adj)
    deg = [len(adj[u]) for u in range(n)]
    total = 0.0
    for u in range(n):
        du = deg[u]
        for v in adj[u]:
            if u < v:
                total += inv_sqrt[du] * inv_sqrt[deg[v]]
    return total


def run_census(n_max: int = 16, parity_max: int = 9) -> dict:
    t0 = time.time()
    rooted = gen_rooted_trees(n_max)
    inv_sqrt = [0.0] + [1.0 / math.sqrt(d) for d in range(1, n_max + 5)]
    diff_sqrt = [0.0] + [inv_sqrt[d] - inv_sqrt[d + 1] for d in range(1, n_max + 4)]
    dec_inv = [Decimal(0)] + [Decimal(1) / Decimal(d).sqrt() for d in range(1, n_max + 5)]
    dec_diff = [Decimal(0)] + [dec_inv[d] - dec_inv[d + 1] for d in range(1, n_max + 4)]

    rows = []
    zero_signatures: dict[str, int] = {}
    parity_checked = 0
    min_nonzero = 1.0

    for n in range(3, n_max + 1):
        t_cnt = rf_cnt = r0_t = r0_e = rb_e = alk_t = alk_r0_t = alk_r0_e = alk_rb_e = 0
        for adj in iter_free_trees(n, rooted):
            t_cnt += 1
            deg = [len(adj[u]) for u in range(n)]
            is_alk = max(deg) <= 4
            if is_alk:
                alk_t += 1
            S = [sum(inv_sqrt[deg[w]] for w in adj[u]) for u in range(n)]
            base_R = randic_direct(adj, inv_sqrt) if n <= parity_max else 0.0
            has_neg = False
            has_zero = False
            for u in range(n):
                nbrs_u = set(adj[u])
                du = deg[u]
                lu = diff_sqrt[du] * S[u]
                for v in range(u + 1, n):
                    if v in nbrs_u:
                        continue
                    dv = deg[v]
                    delta = inv_sqrt[du + 1] * inv_sqrt[dv + 1] - lu - diff_sqrt[dv] * S[v]
                    if n <= parity_max:
                        adj[u].append(v)
                        adj[v].append(u)
                        delta_dir = randic_direct(adj, inv_sqrt) - base_R
                        adj[u].pop()
                        adj[v].pop()
                        if abs(delta - delta_dir) >= 1e-12:
                            raise AssertionError(f"Parity mismatch at n={n}: {delta} vs {delta_dir}")
                        parity_checked += 1
                    if abs(delta) < 1e-7:
                        Su_d = sum(dec_inv[deg[w]] for w in adj[u])
                        Sv_d = sum(dec_inv[deg[w]] for w in adj[v])
                        dd = dec_inv[du + 1] * dec_inv[dv + 1] - dec_diff[du] * Su_d - dec_diff[dv] * Sv_d
                        if abs(dd) < Decimal("1e-40"):
                            has_zero = True
                            r0_e += 1
                            if is_alk:
                                alk_r0_e += 1
                            sig = repr(tuple(sorted([
                                (du, tuple(sorted(deg[w] for w in adj[u]))),
                                (dv, tuple(sorted(deg[w] for w in adj[v]))),
                            ])))
                            if sig not in zero_signatures:
                                zero_signatures[sig] = n
                        elif dd < 0:
                            has_neg = True
                            rb_e += 1
                            if is_alk:
                                alk_rb_e += 1
                            min_nonzero = min(min_nonzero, abs(float(dd)))
                        else:
                            min_nonzero = min(min_nonzero, abs(float(dd)))
                    elif delta < 0:
                        has_neg = True
                        rb_e += 1
                        if is_alk:
                            alk_rb_e += 1
                        min_nonzero = min(min_nonzero, abs(delta))
                    else:
                        min_nonzero = min(min_nonzero, abs(delta))
            if not has_neg:
                rf_cnt += 1
            if has_zero:
                r0_t += 1
                if is_alk:
                    alk_r0_t += 1
        assert t_cnt == A000055[n], f"Tree count mismatch at n={n}: {t_cnt} != {A000055[n]}"
        assert alk_t == A000602[n], f"Alkane count mismatch at n={n}: {alk_t} != {A000602[n]}"
        rows.append({
            "n": n,
            "T": t_cnt,
            "RF": rf_cnt,
            "R0_trees": r0_t,
            "R0_edges": r0_e,
            "RB_edges": rb_e,
            "Alk_T": alk_t,
            "Alk_R0_trees": alk_r0_t,
            "Alk_R0_edges": alk_r0_e,
            "Alk_RB_edges": alk_rb_e,
        })

    return {
        "n_max": n_max,
        "elapsed_s": round(time.time() - t0, 3),
        "parity_checked_chords": parity_checked,
        "min_nonzero_abs_delta": min_nonzero,
        "zero_signatures_first_n": zero_signatures,
        "rows": rows,
    }


def main() -> int:
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    res = run_census(n_max=n_max)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
