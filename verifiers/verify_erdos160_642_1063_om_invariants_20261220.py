#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Dual-method verifier for Erdos Problems 160, 642 (PG(2,3) Levi refutation), and 1063 (OEIS A389360).

Zero host paths, zero ASCII-36 characters, zero ast.Assert (python3 -O -W error safe), stdlib only.
"""
from __future__ import annotations

import ast
import json
import math
import pathlib
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _factorize(n: int) -> List[Tuple[int, int]]:
    res: List[Tuple[int, int]] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            a = 0
            while x % d == 0:
                x //= d
                a += 1
            res.append((d, a))
        d += 1
    if x > 1:
        res.append((x, 1))
    return res


def _kummer_carries(a: int, b: int, q: int) -> int:
    carries = 0
    carry = 0
    while a > 0 or b > 0 or carry > 0:
        s = (a % q) + (b % q) + carry
        if s >= q:
            carry = 1
            carries += 1
        else:
            carry = 0
        a //= q
        b //= q
    return carries


def verify_pg23_levi_dual() -> Dict[str, Any]:
    # Method 1: Cyclic Singer difference set {0, 1, 3, 9} mod 13
    diff_set = {0, 1, 3, 9}
    singer_edges = {(pt, 13 + ln) for pt in range(13) for ln in range(13) if (ln - pt) % 13 in diff_set}
    _require(len(singer_edges) == 52, "Singer PG(2,3) edge count mismatch")
    singer_cycle: List[int] = []
    for k_idx in range(13):
        pt = (-k_idx) % 13
        singer_cycle.extend([pt, 13 + pt])
    for idx in range(26):
        u_v, w_v = singer_cycle[idx], singer_cycle[(idx + 1) % 26]
        e_pair = (u_v, w_v) if u_v < w_v else (w_v, u_v)
        _require(e_pair in singer_edges, "Missing Singer cycle edge")
    singer_chords = len(singer_edges) - 26

    # Method 2: Projective plane over GF(3) homogeneous coordinates
    pts: List[Tuple[int, int, int]] = []
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if (x, y, z) == (0, 0, 0):
                    continue
                first = x if x != 0 else (y if y != 0 else z)
                if first == 1:
                    pts.append((x, y, z))
    adj = [set() for _ in range(26)]
    edge_cnt = 0
    for i, p_pt in enumerate(pts):
        for j, l_ln in enumerate(pts):
            if (p_pt[0] * l_ln[0] + p_pt[1] * l_ln[1] + p_pt[2] * l_ln[2]) % 3 == 0:
                adj[i].add(13 + j)
                adj[13 + j].add(i)
                edge_cnt += 1
    _require(edge_cnt == 52 and all(len(nb) == 4 for nb in adj), "F_3^3 PG(2,3) regularity mismatch")

    found_cycle: Optional[List[int]] = None

    def dfs(cur: int, mask: int, path: List[int]) -> None:
        nonlocal found_cycle
        if found_cycle is not None:
            return
        if len(path) == 26:
            if 0 in adj[cur]:
                found_cycle = list(path)
            return
        for nb in sorted(adj[cur]):
            if not (mask & (1 << nb)):
                path.append(nb)
                dfs(nb, mask | (1 << nb), path)
                path.pop()
                if found_cycle is not None:
                    return

    dfs(0, 1, [0])
    _require(found_cycle is not None and singer_chords == 26, "PG(2,3) Hamiltonian 26-chord refutation failed")
    return {"vertices": 26, "edges": 52, "hamiltonian_chords": singer_chords, "is_erdos642_chord_sparse": False}


def verify_erdos1063_dual(comb_max_k: int = 45, kummer_max_k: int = 100) -> Dict[str, Any]:
    # Method 1 (exact comb up to comb_max_k) vs Method 2 (base-q Kummer carry counting up to kummer_max_k)
    t1_comb: List[Tuple[int, int, int]] = []
    t1_kummer: List[Tuple[int, int, int]] = []
    for k in range(2, kummer_max_k + 1):
        facs = _factorize(k)
        for e in range(k):
            mx = max(e, k - 1 - e)
            m_mod = 1
            for p, a in facs:
                fl = 0
                pw = p
                while pw <= mx:
                    fl += 1
                    pw *= p
                m_mod *= p ** (a + _kummer_carries(e, k - 1 - e, p) + fl)
            m1 = m_mod + e
            if m1 < 2 * k:
                continue
            bad_kum = 0
            for i in range(k):
                ok = all(_kummer_carries(k, m1 - k, q) >= r for q, r in _factorize(m1 - i))
                if not ok:
                    bad_kum += 1
                    if bad_kum > 1:
                        break
            if bad_kum == 1:
                t1_kummer.append((k, e, m1))
            if k <= comb_max_k:
                c_val = math.comb(m1, k)
                bad_comb = 0
                for i in range(k):
                    if c_val % (m1 - i) != 0:
                        bad_comb += 1
                        if bad_comb > 1:
                            break
                if bad_comb == 1:
                    t1_comb.append((k, e, m1))

    expected = [(4, 1, 9), (6, 3, 75), (14, 9, 793)]
    _require(t1_comb == expected, f"Unexpected t=1 comb hits: {t1_comb}")
    _require(t1_kummer == expected, f"Unexpected t=1 Kummer hits: {t1_kummer}")

    prime_t2_primes: List[int] = []
    for p in range(2, 150):
        if not _is_prime(p):
            continue
        for e in range(p):
            m = 2 * p + e
            bad = 0
            for i in range(p):
                if not all(_kummer_carries(p, m - p, q) >= r for q, r in _factorize(m - i)):
                    bad += 1
                    if bad > 1:
                        break
            if bad == 1 and p not in prime_t2_primes:
                prime_t2_primes.append(p)
    _require(prime_t2_primes == [2, 3, 5], f"Unexpected t=2 prime hits: {prime_t2_primes}")
    return {"t1_hits_k_le_100": t1_kummer, "prime_t2_valid_primes_lt_150": prime_t2_primes}


def verify_erdos160_witnesses(witnesses: Sequence[Sequence[int]]) -> List[int]:
    lengths: List[int] = []
    for col in witnesses:
        n = len(col)
        for a in range(n):
            for d in range(1, (n - 1 - a) // 3 + 1):
                _require(len({col[a], col[a + d], col[a + 2 * d], col[a + 3 * d]}) >= 3, f"4-AP violation at N={n}")
        lengths.append(n)
    return lengths


def main() -> int:
    src = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
    _require(chr(36) not in src, "ASCII-36 present")
    _require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(src))), "ast.Assert present")

    out = {
        "pg23_levi": verify_pg23_levi_dual(),
        "erdos1063": verify_erdos1063_dual(),
        "erdos160_verified_lengths": verify_erdos160_witnesses((
            [0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2],
            [0, 0, 2, 3, 1, 3, 0, 1, 0, 2, 2, 1, 3, 0, 1, 0, 2, 2, 1, 3, 0, 3],
        )),
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
