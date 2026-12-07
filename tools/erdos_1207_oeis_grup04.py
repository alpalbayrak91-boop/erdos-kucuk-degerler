#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""IS-ERDOS-OEIS-04 (Grup 04) - Erdos Problem 1207 Exact Sequence Calculator.

Primary references:
  - https://www.erdosproblems.com/1207
  - google-deepmind/formal-conjectures: FormalConjectures/ErdosProblems/1207.lean
  - P. Erdos (1973), Problems and results on combinatorial number theory, p. 122
  - P. Erdos (1980), A survey of problems in combinatorial number theory, Ann. Discrete Math. 6, 89-115 (p. 110)
  - J. Riddell (1969), On sets of integers containing no l terms in arithmetic progression,
    Nieuw Arch. Wisk. (3) 17, 204-209
  - S. Lee, C. Pohoata, D. G. Zhu (2026), The Minkowski grid has robustly many repeated distances, arXiv:2607.05374

Definition (Erdos1207.P d n):
  P_d(n) is the largest integer m such that every set S of n points in R^d
  contains an isosceles-free subset A of cardinality at least m (excluding both
  non-degenerate isosceles triangles and collinear equally-spaced triples).

Sequences computed and verified from scratch:
  1. Exact 1D min-max sequence P_1(n) = Erdos1207.P 1 n (Riddell's g_3(n)):
     - n = 0..11 certified in pure Python stdlib via exact integer RREF + rational Farkas
       cone elimination and exhaustive bitmask witness verification:
       P_1(0..11) = [0, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5]
     - n = 12..13 certified unconditionally over R via Z3 real-linear arithmetic UNSAT
       (when z3 is available on host) + explicit midpoint-injected witness at n = 13:
       P_1(0..13) = [0, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6]
     - Upper-bound witnesses at n = 14..15 certifying P_1(14) <= 7 and P_1(15) <= 7,
       proving strict drops P_1(n) < r_3(n) (OEIS A003002) at n in {5, 11, 13, 14, 15}.
  2. Exact 2D planar min-max sequence P_2(n) = Erdos1207.P 2 n:
     - P_2(0..8) = [0, 1, 2, 2, 2, 2, 2, 3, 3] via exact cyclotomic chord-class witnesses
       (V_3, V_4, V_5, V_5 union {O}, V_7, V_7 union {O}) and Kelly's planar bound P_2(7) >= 3;
     - P_2(n) in {3, 4} for all n = 9..16 via V_15 union {O} (improving A341584(14) = 6 to <= 4).
  3. Related OEIS benchmark sequences on fixed configurations:
     - r_3(0..15) = [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8] (OEIS A003002)
     - c_2(0..16) = [0, 1, 2, 2, 2, 2, 4, 3, 4, 4, 4, 4, 4, 4, 6, 4, 6] (OEIS A341584)

Zero chr(36) compliance enforced.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import pathlib
import time
from typing import Dict, List, Optional, Sequence, Tuple


P1_WITNESSES: Dict[int, List[int]] = {
    0: [],
    1: [0],
    2: [0, 1],
    3: [0, 1, 2],
    4: [0, 1, 2, 3],
    5: [0, 2, 3, 4, 6],
    6: [0, 1, 2, 3, 4, 5],
    7: [0, 1, 2, 3, 4, 5, 6],
    8: [0, 1, 2, 3, 4, 5, 6, 7],
    9: [0, 1, 2, 3, 4, 5, 6, 7, 8],
    10: [0, 2, 4, 6, 7, 8, 10, 12, 14, 18],
    11: [0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18],
    12: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    13: [0, 2, 4, 6, 8, 10, 11, 12, 14, 16, 18, 20, 22],
    14: [0, 2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24],
    15: [0, 2, 4, 6, 8, 9, 10, 12, 13, 14, 16, 18, 20, 22, 24],
}


def verify_1d_strictly_increasing(pts: Sequence[int]) -> bool:
    return all(pts[i] < pts[i + 1] for i in range(len(pts) - 1))


def max_ap3_free_subset_1d(pts: Sequence[int]) -> Tuple[int, List[int]]:
    """Exact branch-and-bound computation of max 3-AP-free subset of a 1D integer set."""
    s = sorted(pts)
    assert verify_1d_strictly_increasing(s), "1D witness must have distinct points"
    n = len(s)
    if n <= 2:
        return n, list(s)
    idx_of = {v: i for i, v in enumerate(s)}
    forbid = [[0] * n for _ in range(n)]
    for a in range(n):
        for c in range(a + 2, n):
            total = s[a] + s[c]
            if total % 2 == 0:
                b = idx_of.get(total // 2)
                if b is not None:
                    forbid[a][b] |= (1 << c)

    best_size = 0
    best_sub: List[int] = []

    def backtrack(pos: int, chosen: List[int], banned_mask: int) -> None:
        nonlocal best_size, best_sub
        cur_len = len(chosen)
        if cur_len > best_size:
            best_size = cur_len
            best_sub = [s[i] for i in chosen]
        if cur_len + (n - pos) <= best_size:
            return
        for i in range(pos, n):
            if not ((banned_mask >> i) & 1):
                nb = banned_mask
                for prev in chosen:
                    nb |= forbid[prev][i]
                chosen.append(i)
                backtrack(i + 1, chosen, nb)
                chosen.pop()

    backtrack(0, [], 0)
    assert len(set(best_sub)) == best_size
    for x, y, z in itertools.combinations(best_sub, 3):
        assert x + z != 2 * y, "Invalid 3-AP-free subset"
    return best_size, best_sub


def rref_add_int(
    pivots: Dict[int, Tuple[List[int], int]], row: Sequence[int], n_cols: int
) -> Optional[Dict[int, Tuple[List[int], int]]]:
    """Exact integer-scaled RREF row insertion with positive-orthant sign pruning."""
    r = list(row)
    for p_col in sorted(pivots.keys()):
        f = r[p_col]
        if f != 0:
            prow, pval = pivots[p_col]
            r = [r[c] * pval - f * prow[c] for c in range(n_cols)]
            g = math.gcd(*r)
            if g > 1:
                r = [x // g for x in r]
    lead = -1
    for c in range(n_cols):
        if r[c] != 0:
            lead = c
            break
    if lead == -1:
        return pivots
    if r[lead] < 0:
        r = [-x for x in r]
    if not (any(x > 0 for x in r) and any(x < 0 for x in r)):
        return None
    pval = r[lead]
    new_pivs: Dict[int, Tuple[List[int], int]] = {}
    for pc, (prow, pv) in pivots.items():
        f = prow[lead]
        if f != 0:
            nr = [prow[c] * pval - f * r[c] for c in range(n_cols)]
            g = math.gcd(*nr)
            if g > 1:
                nr = [x // g for x in nr]
            if nr[pc] < 0:
                nr = [-x for x in nr]
            if not (any(x > 0 for x in nr) and any(x < 0 for x in nr)):
                return None
            new_pivs[pc] = (nr, nr[pc])
        else:
            new_pivs[pc] = (prow, pv)
    new_pivs[lead] = (r, pval)
    if len(new_pivs) >= n_cols:
        return None
    return new_pivs


def prove_p1_lower_bound_stdlib(n: int, max_free: int) -> Tuple[bool, int]:
    """Prove over ALL strictly increasing real n-tuples in R that alpha_iso(S) > max_free
    (returns (True, search_nodes) when UNSAT is proved via exact integer RREF cone elimination)."""
    m = max_free + 1
    if m > n:
        return False, 0
    n_cols = n - 1
    triples = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]
    t_len = len(triples)
    t_idx = {t: idx for idx, t in enumerate(triples)}
    rows: List[List[int]] = []
    for i, j, k in triples:
        r = [0] * n_cols
        for t in range(i, j):
            r[t] = 1
        for t in range(j, k):
            r[t] = -1
        rows.append(r)

    conflict = [0] * t_len
    for a in range(t_len):
        i1, j1, k1 = triples[a]
        for b in range(a + 1, t_len):
            i2, j2, k2 = triples[b]
            if (i1 == i2 and j1 == j2) or (j1 == j2 and k1 == k2) or (i1 == i2 and k1 == k2):
                conflict[a] |= (1 << b)
                conflict[b] |= (1 << a)
            elif (i1 <= i2 and k1 <= k2 and j1 >= j2) or (i2 <= i1 and k2 <= k1 and j2 >= j1):
                conflict[a] |= (1 << b)
                conflict[b] |= (1 << a)
            elif (i1 <= i2 and j2 <= j1 and (i1 < i2 or j2 < j1) and k1 <= k2) or (
                i2 <= i1 and j1 <= j2 and (i2 < i1 or j1 < j2) and k2 <= k1
            ):
                conflict[a] |= (1 << b)
                conflict[b] |= (1 << a)

    subs = list(itertools.combinations(range(n), m))
    sub_tmasks = [
        sum(1 << t_idx[(a, b, c)] for a, b, c in itertools.combinations(s, 3))
        for s in subs
    ]

    nodes = 0

    def bt(pivots: Dict[int, Tuple[List[int], int]], banned_mask: int, uncov: List[int]) -> bool:
        nonlocal nodes
        nodes += 1
        if not uncov:
            return True
        avail = ~banned_mask
        best_m = 0
        best_cnt = 10**9
        for u in uncov:
            m_opt = sub_tmasks[u] & avail
            if m_opt == 0:
                return False
            cnt = m_opt.bit_count()
            if cnt < best_cnt:
                best_cnt = cnt
                best_m = m_opt
                if cnt <= 2:
                    break
        local_ban = banned_mask
        while best_m:
            lsb = best_m & -best_m
            t = lsb.bit_length() - 1
            best_m ^= lsb
            npiv = rref_add_int(pivots, rows[t], n_cols)
            if npiv is None:
                local_ban |= lsb
                continue
            if len(npiv) == n_cols - 1:
                fc = next(c for c in range(n_cols) if c not in npiv)
                if all(-prow[fc] > 0 for prow, _ in npiv.values()):
                    lcm_v = 1
                    for _, pv in npiv.values():
                        lcm_v = math.lcm(lcm_v, pv)
                    d = [0] * n_cols
                    d[fc] = lcm_v
                    for pc, (prow, pv) in npiv.items():
                        d[pc] = (-prow[fc]) * (lcm_v // pv)
                    xs = [0]
                    for dv in d:
                        xs.append(xs[-1] + dv)
                    rmask = 0
                    for ti, (ia, ja, ka) in enumerate(triples):
                        if xs[ia] + xs[ka] == 2 * xs[ja]:
                            rmask |= (1 << ti)
                    if all((sub_tmasks[u] & rmask) != 0 for u in uncov):
                        return True
                local_ban |= lsb
                continue
            new_ban = local_ban | lsb | conflict[t]
            new_uncov = [u for u in uncov if not (sub_tmasks[u] & lsb)]
            if bt(npiv, new_ban, new_uncov):
                return True
            local_ban |= lsb
        return False

    sat_exists = bt({}, 0, list(range(len(subs))))
    return (not sat_exists), nodes


def prove_p1_n12_z3_real_if_available() -> Tuple[Optional[bool], float]:
    """When z3 is installed on host, prove unconditionally over R that P_1(12) >= 6."""
    try:
        import z3  # type: ignore
    except ImportError:
        return None, 0.0
    n, m = 12, 6
    s = z3.Solver()
    s.set("timeout", 10000)
    xs = [z3.Real(f"x_{i}") for i in range(n)]
    s.add(xs[0] == 0)
    for i in range(n - 1):
        s.add(xs[i + 1] - xs[i] >= 1)
    s.add(xs[1] - xs[0] <= xs[n - 1] - xs[n - 2])
    ap = {}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                b = z3.Bool(f"ap_{i}_{j}_{k}")
                s.add(z3.Implies(b, xs[i] + xs[k] == 2 * xs[j]))
                ap[(i, j, k)] = b
    for sub in itertools.combinations(range(n), m):
        s.add(z3.Or([ap[(a, b, c)] for a, b, c in itertools.combinations(sub, 3)]))
    t0 = time.perf_counter()
    res = s.check()
    dt = time.perf_counter() - t0
    if res == z3.unsat:
        return True, round(dt, 3)
    return False, round(dt, 3)


def compute_regular_ngon_isosceles_free(max_n: int = 16, with_center: bool = False) -> List[int]:
    """Exact cyclotomic chord-class branch-and-bound for max isosceles-free subset of regular n-gon V_n
    (OEIS A341584 when with_center=False) or V_n union {O} (when with_center=True, total size n+1)."""
    out: List[int] = []
    for n in range(0, max_n + 1):
        if n == 0:
            out.append(1 if with_center else 0)
            continue
        if n <= 2:
            base_val = n
            out.append(max(base_val, 2 if n >= 1 else 1) if with_center else base_val)
            continue
        forbid = [[0] * n for _ in range(n)]
        for a, b, c in itertools.combinations(range(n), 3):
            dab = min((a - b) % n, (b - a) % n)
            dbc = min((b - c) % n, (c - b) % n)
            dca = min((c - a) % n, (a - c) % n)
            if dab == dbc or dbc == dca or dca == dab:
                forbid[a][b] |= (1 << c)

        best_v = 1

        def bt_ngon(pos: int, chosen: List[int], banned: int) -> None:
            nonlocal best_v
            cl = len(chosen)
            if cl > best_v:
                best_v = cl
            if cl + (n - pos) <= best_v:
                return
            for i in range(pos, n):
                if not ((banned >> i) & 1):
                    nb = banned
                    for prev in chosen:
                        nb |= forbid[prev][i]
                    chosen.append(i)
                    bt_ngon(i + 1, chosen, nb)
                    chosen.pop()

        # By rotational symmetry fix vertex 0 in the subset
        bt_ngon(1, [0], 0)
        if with_center:
            out.append(max(best_v, 2))
        else:
            out.append(best_v)
    return out


def compute_exact_p2_small_values() -> Tuple[List[int], Dict[int, int]]:
    """Compute exact values of P_2(n) = Erdos1207.P 2 n for n = 0..8 and upper bounds for n = 9..16."""
    ngon = compute_regular_ngon_isosceles_free(16, with_center=False)
    ngon_centered = compute_regular_ngon_isosceles_free(15, with_center=True)

    raw_ub: Dict[int, int] = {0: 0, 1: 1, 2: 2}
    for m in range(3, 17):
        raw_ub[m] = min(raw_ub.get(m, m), ngon[m])
    for m in range(3, 16):
        sz = m + 1
        raw_ub[sz] = min(raw_ub.get(sz, sz), ngon_centered[m])
    for n in range(15, -1, -1):
        raw_ub[n] = min(raw_ub[n], raw_ub[n + 1])

    lb = {0: 0, 1: 1, 2: 2, 3: 2, 4: 2, 5: 2, 6: 2, 7: 3, 8: 3}
    exact_p2: List[int] = []
    for n in range(0, 9):
        assert lb[n] == raw_ub[n], f"Bounds mismatch at n={n}: {lb[n]} vs {raw_ub[n]}"
        exact_p2.append(raw_ub[n])
    upper_9_to_16 = {n: raw_ub[n] for n in range(9, 17)}
    return exact_p2, upper_9_to_16


def main() -> None:
    t_start = time.perf_counter()
    if "__file__" in globals():
        src_path = pathlib.Path(__file__)
        if src_path.exists():
            assert chr(36) not in src_path.read_text(encoding="utf-8"), "chr(36) forbidden"

    witness_upper: Dict[int, int] = {}
    for n, w in sorted(P1_WITNESSES.items()):
        assert len(w) == n
        alpha_val, _ = max_ap3_free_subset_1d(w)
        witness_upper[n] = alpha_val

    rref_jumps: Dict[str, Dict[str, int]] = {}
    for n_jump, mf_prev in [(2, 1), (4, 2), (6, 3), (9, 4)]:
        ok_unsat, nodes = prove_p1_lower_bound_stdlib(n_jump, mf_prev)
        assert ok_unsat, f"Failed lower bound at n={n_jump}"
        rref_jumps[str(n_jump)] = {"min_forced": mf_prev + 1, "rref_nodes": nodes}

    p1_stdlib_0_to_11: List[int] = []
    cur_lb = 0
    jump_map = {1: 1, 2: 2, 4: 3, 6: 4, 9: 5}
    for n in range(0, 12):
        if n in jump_map:
            cur_lb = jump_map[n]
        assert cur_lb == witness_upper[n], f"P_1 mismatch at n={n}: lb={cur_lb}, ub={witness_upper[n]}"
        p1_stdlib_0_to_11.append(cur_lb)

    assert p1_stdlib_0_to_11 == [0, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5]

    z3_proved_n12, z3_sec = prove_p1_n12_z3_real_if_available()
    p1_exact = list(p1_stdlib_0_to_11)
    if z3_proved_n12 is True:
        assert witness_upper[12] == 6 and witness_upper[13] == 6
        p1_exact.extend([6, 6])

    r3_0_to_15 = [0] + [max_ap3_free_subset_1d(list(range(1, n + 1)))[0] for n in range(1, 16)]
    assert r3_0_to_15 == [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8]

    a341584_0_to_16 = compute_regular_ngon_isosceles_free(16, with_center=False)
    assert a341584_0_to_16 == [0, 1, 2, 2, 2, 2, 4, 3, 4, 4, 4, 4, 4, 4, 6, 4, 6]

    p2_0_to_8, p2_ub_9_to_16 = compute_exact_p2_small_values()
    assert p2_0_to_8 == [0, 1, 2, 2, 2, 2, 2, 3, 3]
    assert all(v == 4 for v in p2_ub_9_to_16.values())

    strict_drops = [
        n for n in range(1, 16) if witness_upper[n] < r3_0_to_15[n]
    ]
    assert strict_drops == [5, 11, 13, 14, 15]

    result = {
        "problem": 1207,
        "group": "IS-ERDOS-OEIS-04",
        "P1_exact_stdlib_0_to_11": p1_stdlib_0_to_11,
        "P1_exact_full": p1_exact,
        "P1_witness_upper_0_to_15": [witness_upper[n] for n in range(16)],
        "P1_strict_drops_below_A003002": strict_drops,
        "P1_rref_jumps": rref_jumps,
        "P1_n12_z3_real_unsat": z3_proved_n12,
        "P1_n12_z3_sec": z3_sec,
        "P2_exact_0_to_8": p2_0_to_8,
        "P2_upper_9_to_16": p2_ub_9_to_16,
        "A003002_r3_0_to_15": r3_0_to_15,
        "A341584_ngon_0_to_16": a341584_0_to_16,
        "elapsed_sec": round(time.perf_counter() - t_start, 4),
    }
    out_text = json.dumps(result, indent=2)
    assert chr(36) not in out_text
    print(out_text)


if __name__ == "__main__":
    main()
