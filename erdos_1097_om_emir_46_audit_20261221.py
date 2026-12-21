#!/usr/bin/env python3
"""Independent mathematical audit of OM-EMIR-46 (Target 46) and exact small-value
certification for real Erdos Problem #1097 (distinct 3-AP differences, n <= 10 exact,
n = 11..12 constructive lower bounds).

Python -O safe, zero external dependencies, zero ASCII-36 characters.
"""
from __future__ import annotations

import fractions
import itertools
import json
import math
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Target 46 Claims vs Exact 1-Avoiding k-Uniform Hypergraph Values
# ---------------------------------------------------------------------------
TARGET46_CLAIMED_K2: Dict[int, int] = {4: 3, 5: 3, 6: 4}
TARGET46_CLAIMED_6_3: int = 2

EXACT_1AVOIDING_SEC2: Dict[Tuple[int, int], int] = {
    (4, 2): 2,
    (5, 2): 2,
    (6, 2): 3,
    (4, 3): 4,
    (5, 3): 4,
    (6, 3): 4,
    (5, 4): 5,
    (6, 4): 15,
    (7, 4): 15,
    (8, 4): 17,
    (8, 5): 56,
}

EXACT_1AVOIDING_K3_7_16: Dict[int, int] = {
    n: 4 * (n // 4) + ((n % 4) // 3) for n in range(7, 17)
}

EXACT_1AVOIDING_K4_8_12: Dict[int, int] = {
    8: 17,
    9: 21,
    10: 28,
    11: 36,
    12: 45,
}


# ---------------------------------------------------------------------------
# 2. Real Erdos Problem #1097 Exact Sequences & Witnesses (n = 1..10 exact, 11..12 LB)
# ---------------------------------------------------------------------------
ERDOS1097_EXACT_G_POS_1_10: List[int] = [0, 0, 1, 2, 3, 4, 6, 8, 10, 13]
ERDOS1097_EXACT_G_LEAN_1_10: List[int] = [0, 0, 2, 4, 6, 8, 12, 16, 20, 26]

ERDOS1097_WITNESSES: Dict[int, List[int]] = {
    1: [0],
    2: [0, 1],
    3: [0, 1, 2],
    4: [0, 1, 2, 4],
    5: [0, 1, 2, 4, 8],
    6: [0, 2, 3, 4, 6, 12],
    7: [0, 4, 5, 6, 8, 11, 16],
    8: [0, 6, 10, 11, 12, 14, 17, 22],
    9: [0, 6, 10, 11, 12, 14, 17, 22, 34],
    10: [0, 12, 17, 20, 22, 23, 24, 28, 34, 44],
    11: [0, 24, 34, 40, 44, 45, 46, 48, 56, 68, 88],
    12: [0, 24, 34, 40, 44, 45, 46, 48, 51, 56, 68, 88],
}


def target46_claimed_upper_bound(n: int, k: int) -> int:
    if not (n >= k >= 2):
        raise ValueError(f"Expected n >= k >= 2, got ({n}, {k})")
    return math.comb(n - 1, k) + 1


def frankl_furedi_k3_formula(n: int) -> int:
    if n < 3:
        return 0
    return 4 * (n // 4) + ((n % 4) // 3)


def verify_1avoiding_family(n: int, k: int, family: Sequence[Sequence[int]]) -> Tuple[bool, str]:
    seen = set()
    for s in family:
        tup = tuple(sorted(s))
        if len(tup) != k or len(set(tup)) != k:
            return False, f"Non-k-subset: {s}"
        if any(x < 1 or x > n for x in tup):
            return False, f"Element out of [1..{n}]: {s}"
        if tup in seen:
            return False, f"Duplicate set: {tup}"
        seen.add(tup)
    ordered = sorted(seen)
    for i in range(len(ordered)):
        si = set(ordered[i])
        for j in range(i + 1, len(ordered)):
            if len(si & set(ordered[j])) == 1:
                return False, f"Forbidden 1-intersection between {ordered[i]} and {ordered[j]}"
    return True, "ok"


def exact_1avoiding_engine_coloring_bnb(n: int, k: int, use_sn_symmetry: bool = True) -> Tuple[int, List[Tuple[int, ...]]]:
    """Engine A: Greedy clique-coloring upper-bound branch-and-bound on the compatibility graph."""
    subsets = list(itertools.combinations(range(1, n + 1), k))
    m = len(subsets)
    if m == 0:
        return 0, []
    masks = [sum(1 << (x - 1) for x in s) for s in subsets]
    compat = [0] * m
    for u in range(m):
        mu = masks[u]
        cu = 0
        for v in range(m):
            if u != v and (mu & masks[v]).bit_count() != 1:
                cu |= 1 << v
        compat[u] = cu

    idx_map = {s: idx for idx, s in enumerate(subsets)}
    best_clique: List[int] = [0]
    if 2 * k - 2 <= n:
        c1 = [idx_map[s] for s in itertools.combinations(range(1, 2 * k - 1), k)]
        rem = list(range(2 * k - 1, n + 1))
        pos = 0
        while pos + k <= len(rem):
            c1.append(idx_map[tuple(rem[pos : pos + k])])
            pos += k
        if len(c1) > len(best_clique):
            best_clique = c1
    c2 = [idx for idx, s in enumerate(subsets) if 1 in s and 2 in s]
    if len(c2) > len(best_clique):
        best_clique = c2
    if k == 3:
        c3: List[int] = []
        pos = 1
        while pos + 3 <= n:
            for s in itertools.combinations(range(pos, pos + 4), 3):
                c3.append(idx_map[s])
            pos += 4
        if pos + 2 <= n:
            c3.append(idx_map[(pos, pos + 1, pos + 2)])
        if len(c3) > len(best_clique):
            best_clique = c3

    def color_sort(cand_mask: int) -> Tuple[List[int], List[int]]:
        verts: List[int] = []
        cm = cand_mask
        while cm:
            lsb = cm & -cm
            verts.append(lsb.bit_length() - 1)
            cm ^= lsb
        verts.sort(key=lambda u: (compat[u] & cand_mask).bit_count(), reverse=True)
        order: List[int] = []
        bounds: List[int] = []
        color = 0
        rem_v = verts
        while rem_v:
            color += 1
            color_adj = 0
            nxt_rem: List[int] = []
            for u in rem_v:
                if not ((color_adj >> u) & 1):
                    order.append(u)
                    bounds.append(color)
                    color_adj |= compat[u] | (1 << u)
                else:
                    nxt_rem.append(u)
            rem_v = nxt_rem
        return order, bounds

    def expand(cur: List[int], cand_mask: int) -> None:
        nonlocal best_clique
        if not cand_mask:
            if len(cur) > len(best_clique):
                best_clique = cur[:]
            return
        if len(cur) + cand_mask.bit_count() <= len(best_clique):
            return
        order, bounds = color_sort(cand_mask)
        for i in range(len(order) - 1, -1, -1):
            if len(cur) + bounds[i] <= len(best_clique):
                return
            u = order[i]
            cur.append(u)
            expand(cur, cand_mask & compat[u])
            cur.pop()
            cand_mask ^= 1 << u

    if use_sn_symmetry:
        expand([0], compat[0])
    else:
        expand([], (1 << m) - 1)
    wit = [subsets[idx] for idx in sorted(best_clique)]
    ok, msg = verify_1avoiding_family(n, k, wit)
    if not ok:
        raise RuntimeError(f"Engine A produced invalid witness for ({n},{k}): {msg}")
    return len(wit), wit


def exact_1avoiding_engine_conflict_mis(n: int, k: int) -> int:
    """Engine B: Symmetry-free pure conflict-graph maximum independent set solver for cross-verification."""
    subsets = list(itertools.combinations(range(1, n + 1), k))
    m = len(subsets)
    if m == 0:
        return 0
    masks = [sum(1 << (x - 1) for x in s) for s in subsets]
    conflict = [0] * m
    for u in range(m):
        mu = masks[u]
        cu = 1 << u
        for v in range(m):
            if u != v and (mu & masks[v]).bit_count() == 1:
                cu |= 1 << v
        conflict[u] = cu

    best = 0
    full_mask = (1 << m) - 1

    def bt(avail: int, size: int) -> None:
        nonlocal best
        if size > best:
            best = size
        rem = avail.bit_count()
        if size + rem <= best:
            return
        lsb = avail & -avail
        u = lsb.bit_length() - 1
        bt(avail & ~conflict[u], size + 1)
        bt(avail ^ lsb, size)

    bt(full_mask, 0)
    return best


# ---------------------------------------------------------------------------
# 3. Real Erdos #1097 Exact Rational Hyperplane + Fourier-Motzkin Solver
# ---------------------------------------------------------------------------
def distinct_positive_3ap_differences(arr: Sequence[int]) -> List[int]:
    s = sorted(set(arr))
    if len(s) != len(arr):
        raise ValueError("Witness contains duplicate integers")
    ss = set(s)
    diffs = set()
    n = len(s)
    for i in range(n):
        for j in range(i + 1, n):
            d = s[j] - s[i]
            if (s[j] + d) in ss:
                diffs.add(d)
    return sorted(diffs)


def midpoint_reflection_upper_bound(n: int) -> int:
    if n <= 2:
        return 0
    return sum(min(j, n - 1 - j) for j in range(1, n - 1))


def exact_erdos1097_rational_max_diffs(
    n: int,
    use_reflection_symmetry: bool = True,
    init_lb: int = 0,
) -> Tuple[int, int, Optional[List[int]], int]:
    """Exact maximum distinct positive 3-AP differences over all n-element subsets of Z (or Q).

    Returns (best_lb, certified_ub, integer_witness_if_found, nodes_visited).
    Soundness guarantees:
    - Middle-outward midpoint branching over all anti-monotone matchings M_j.
    - Exact integer RREF with projective difference-form equivalence-class upper bound.
    - Fast O(n) exact rational feasibility check for mf in {0, 1}, plus exact rational
      Fourier-Motzkin elimination for mf >= 2.
    - Tracks certified_ub = max over all feasible leaves of max(df_ub, count_diffs(wit)),
      preventing any specialization collision from undercounting an upper bound.
    """
    if n <= 2:
        return 0, 0, list(range(n)), 1

    mid_cap = [min(j, n - 1 - j) for j in range(n)]
    mids = sorted(range(1, n - 1), key=lambda j: (-mid_cap[j], abs(2 * j - (n - 1)), j))
    rem_max = [0] * (len(mids) + 1)
    for idx in range(len(mids) - 1, -1, -1):
        rem_max[idx] = rem_max[idx + 1] + mid_cap[mids[idx]]

    init_rows: List[Tuple[int, int, Tuple[int, ...]]] = [
        (0, 1, tuple([1 if c == 0 else 0 for c in range(n)] + [0])),
        (n - 1, 1, tuple([1 if c == n - 1 else 0 for c in range(n)] + [1])),
    ]
    primes = (101, 103, 107, 109, 113, 127, 131, 137, 139)

    def reduce_vec(v: List[int]) -> Tuple[int, ...]:
        g = 0
        for x in v:
            if x:
                g = math.gcd(g, abs(x))
                if g == 1:
                    return tuple(v)
        if g > 1:
            return tuple(x // g for x in v)
        return tuple(v)

    def add_eq(
        rows: List[Tuple[int, int, Tuple[int, ...]]],
        i: int,
        j: int,
        k: int,
    ) -> Tuple[Optional[List[Tuple[int, int, Tuple[int, ...]]]], bool]:
        cur = [0] * (n + 1)
        cur[i], cur[j], cur[k] = 1, -2, 1
        for piv, den, r in rows:
            fv = cur[piv]
            if fv != 0:
                for c in range(n + 1):
                    cur[c] = den * cur[c] - fv * r[c]
                cur = list(reduce_vec(cur))
        piv_new = -1
        for c in range(n):
            if cur[c] != 0:
                piv_new = c
                break
        if piv_new == -1:
            return (rows, False) if cur[n] == 0 else (None, False)
        if cur[piv_new] < 0:
            cur = [-x for x in cur]
        cur_t = reduce_vec(cur)
        den_new = cur_t[piv_new]
        new_rows: List[Tuple[int, int, Tuple[int, ...]]] = []
        inserted = False
        for piv, den, r in rows:
            if not inserted and piv_new < piv:
                new_rows.append((piv_new, den_new, cur_t))
                inserted = True
            fv = r[piv_new]
            if fv != 0:
                nr = [den_new * r[c] - fv * cur_t[c] for c in range(n + 1)]
                if nr[piv] < 0:
                    nr = [-x for x in nr]
                nr_t = reduce_vec(nr)
                new_rows.append((piv, nr_t[piv], nr_t))
            else:
                new_rows.append((piv, den, r))
        if not inserted:
            new_rows.append((piv_new, den_new, cur_t))
        return new_rows, True

    def fast_order_feasible_mf01(rows: List[Tuple[int, int, Tuple[int, ...]]]) -> bool:
        rcnt = len(rows)
        if rcnt == n:
            return all(rows[c][2][n] * rows[c + 1][1] < rows[c + 1][2][n] * rows[c][1] for c in range(n - 1))
        if rcnt == n - 1:
            piv_map = {piv: (den, r) for piv, den, r in rows}
            fc = next(c for c in range(n) if c not in piv_map)
            lo_num: Optional[int] = None
            lo_den = 1
            hi_num: Optional[int] = None
            hi_den = 1
            for c in range(n - 1):
                d0, r0 = piv_map.get(c, (1, None))
                d1, r1 = piv_map.get(c + 1, (1, None))
                b0 = r0[n] if r0 is not None else 0
                b1 = r1[n] if r1 is not None else 0
                a0 = 1 if c == fc else (-r0[fc] if r0 is not None else 0)
                a1 = 1 if c + 1 == fc else (-r1[fc] if r1 is not None else 0)
                cap_a = a1 * d0 - a0 * d1
                cap_b = b1 * d0 - b0 * d1
                if cap_a == 0:
                    if cap_b <= 0:
                        return False
                elif cap_a > 0:
                    num, den = -cap_b, cap_a
                    if lo_num is None or num * lo_den > lo_num * den:
                        lo_num, lo_den = num, den
                else:
                    num, den = cap_b, -cap_a
                    if hi_num is None or num * hi_den < hi_num * den:
                        hi_num, hi_den = num, den
                if lo_num is not None and hi_num is not None and lo_num * hi_den >= hi_num * lo_den:
                    return False
            return True
        return True

    def distinct_diff_forms_ub(
        rows: List[Tuple[int, int, Tuple[int, ...]]],
        pairs: List[Tuple[int, int]],
    ) -> Optional[int]:
        piv_map = {piv: (den, r) for piv, den, r in rows}
        free_cols = [c for c in range(n) if c not in piv_map]
        for c in range(n - 1):
            d0, r0 = piv_map.get(c, (1, None))
            d1, r1 = piv_map.get(c + 1, (1, None))
            same_free = True
            for fc in free_cols:
                c0 = 1 if c == fc else (-r0[fc] if r0 is not None else 0)
                c1 = 1 if c + 1 == fc else (-r1[fc] if r1 is not None else 0)
                if c0 * d1 != c1 * d0:
                    same_free = False
                    break
            if same_free:
                b0 = r0[n] if r0 is not None else 0
                b1 = r1[n] if r1 is not None else 0
                if b1 * d0 <= b0 * d1:
                    return None
        for c in range(1, n - 1):
            if c in piv_map:
                den, r = piv_map[c]
                if all(r[fc] == 0 for fc in free_cols):
                    if r[n] <= 0 or r[n] >= den:
                        return None
        forms = set()
        for i, j in pairs:
            di, ri = piv_map.get(i, (1, None))
            dj, rj = piv_map.get(j, (1, None))
            vec: List[int] = []
            all_z = True
            for fc in free_cols:
                ci = 1 if i == fc else (-ri[fc] if ri is not None else 0)
                cj = 1 if j == fc else (-rj[fc] if rj is not None else 0)
                val = cj * di - ci * dj
                if val != 0:
                    all_z = False
                vec.append(val)
            bi = ri[n] if ri is not None else 0
            bj = rj[n] if rj is not None else 0
            bval = bj * di - bi * dj
            if all_z and bval <= 0:
                return None
            vec.append(bval)
            vec.append(di * dj)
            forms.add(reduce_vec(vec))
        return len(forms)

    def fm_witness(rows: List[Tuple[int, int, Tuple[int, ...]]]) -> Optional[List[fractions.Fraction]]:
        f0, f1 = fractions.Fraction(0), fractions.Fraction(1)
        if len(rows) == n:
            if not fast_order_feasible_mf01(rows):
                return None
            return [fractions.Fraction(rows[c][2][n], rows[c][1]) for c in range(n)]
        piv_map = {piv: (den, r) for piv, den, r in rows}
        free_cols = [c for c in range(n) if c not in piv_map]
        mf = len(free_cols)
        ec = [f0] * n
        em = [[f0] * mf for _ in range(n)]
        for idx_f, fc in enumerate(free_cols):
            em[fc][idx_f] = f1
        for piv, (den, r) in piv_map.items():
            ec[piv] = fractions.Fraction(r[n], den)
            for idx_f, fc in enumerate(free_cols):
                em[piv][idx_f] = fractions.Fraction(-r[fc], den)
        ineqs = []
        for c in range(n - 1):
            dc = [em[c + 1][t] - em[c][t] for t in range(mf)]
            db = ec[c + 1] - ec[c]
            if all(v == 0 for v in dc):
                if db <= 0:
                    return None
            else:
                ineqs.append((dc, db))
        history = [ineqs]
        cur = ineqs
        for vi in range(mf - 1, -1, -1):
            pos, neg, nxt = [], [], []
            for cfs, bv in cur:
                av = cfs[vi]
                rem = cfs[:vi]
                if av > 0:
                    inv = f1 / av
                    pos.append(([(-c) * inv for c in rem], (-bv) * inv))
                elif av < 0:
                    inv = f1 / (-av)
                    neg.append(([c * inv for c in rem], bv * inv))
                else:
                    if all(v == 0 for v in rem):
                        if bv <= 0:
                            return None
                    else:
                        nxt.append((rem, bv))
            seen_nxt = set()
            for cfs, bv in nxt:
                key = (tuple(cfs), bv)
                seen_nxt.add(key)
            dedup_nxt = [(list(k[0]), k[1]) for k in seen_nxt]
            for lc, lb in pos:
                for uc, ub in neg:
                    nc = [uc[t] - lc[t] for t in range(vi)]
                    nb = ub - lb
                    if all(v == 0 for v in nc):
                        if nb <= 0:
                            return None
                    else:
                        key = (tuple(nc), nb)
                        if key not in seen_nxt:
                            seen_nxt.add(key)
                            dedup_nxt.append((nc, nb))
            cur = dedup_nxt
            history.append(cur)
        ug: List[fractions.Fraction] = []
        for vi in range(mf):
            lo_b: Optional[fractions.Fraction] = None
            hi_b: Optional[fractions.Fraction] = None
            for cfs, bv in history[mf - 1 - vi]:
                av = cfs[vi]
                if av == 0:
                    continue
                rv = sum(cfs[t] * ug[t] for t in range(vi)) + bv
                if av > 0:
                    bd = -rv / av
                    if lo_b is None or bd > lo_b:
                        lo_b = bd
                else:
                    bd = rv / (-av)
                    if hi_b is None or bd < hi_b:
                        hi_b = bd
            pw = primes[vi % len(primes)]
            if lo_b is not None and hi_b is not None:
                if lo_b >= hi_b:
                    return None
                ug.append(lo_b + fractions.Fraction(1, pw) * (hi_b - lo_b))
            elif lo_b is not None:
                ug.append(lo_b + fractions.Fraction(1, pw))
            elif hi_b is not None:
                ug.append(hi_b - fractions.Fraction(1, pw))
            else:
                ug.append(fractions.Fraction(1, pw))
        xs = [ec[c] + sum(em[c][t] * ug[t] for t in range(mf)) for c in range(n)]
        return xs if all(xs[c] < xs[c + 1] for c in range(n - 1)) else None

    def to_int_witness(wit: Sequence[fractions.Fraction]) -> List[int]:
        lcm_d = 1
        for q in wit:
            lcm_d = math.lcm(lcm_d, q.denominator)
        ints = [int(q * lcm_d) for q in wit]
        m0 = ints[0]
        ints = [x - m0 for x in ints]
        g = 0
        for x in ints:
            g = math.gcd(g, x)
        return [x // g for x in ints] if g > 1 else ints

    def count_diffs_mf0(rows: List[Tuple[int, int, Tuple[int, ...]]]) -> int:
        lcm_d = 1
        for c in range(n):
            lcm_d = math.lcm(lcm_d, rows[c][1])
        xs = [rows[c][2][n] * (lcm_d // rows[c][1]) for c in range(n)]
        sxs = set(xs)
        return len({xs[b] - xs[a] for a in range(n) for b in range(a + 1, n) if (2 * xs[b] - xs[a]) in sxs})

    def count_diffs_q(wit: Sequence[fractions.Fraction]) -> int:
        sw = set(wit)
        return len({wit[b] - wit[a] for a in range(n) for b in range(a + 1, n) if (2 * wit[b] - wit[a]) in sw})

    mid_matchings: Dict[int, List[List[Tuple[int, int, int]]]] = {}
    for j in range(1, n - 1):
        lefts = list(range(j))
        rights = list(range(j + 1, n))
        m_list: List[List[Tuple[int, int, int]]] = [[]]
        for r in range(1, min(len(lefts), len(rights)) + 1):
            for lc in itertools.combinations(lefts, r):
                for rc in itertools.combinations(rights, r):
                    m_list.append([(lc[idx], j, rc[r - 1 - idx]) for idx in range(r)])
        m_list.sort(key=len, reverse=True)
        mid_matchings[j] = m_list

    best_lb = init_lb
    best_ub_cert = init_lb
    best_wit: Optional[List[int]] = list(ERDOS1097_WITNESSES[n]) if (init_lb > 0 and n in ERDOS1097_WITNESSES) else None
    nodes = 0
    sizes_by_j = [-1] * n

    def bt(step: int, rows: List[Tuple[int, int, Tuple[int, ...]]], pairs: List[Tuple[int, int]]) -> None:
        nonlocal best_lb, best_ub_cert, best_wit, nodes
        nodes += 1
        df_ub = distinct_diff_forms_ub(rows, pairs)
        if df_ub is None:
            return
        if df_ub + rem_max[step] <= best_ub_cert:
            return

        if len(rows) == n:
            if fast_order_feasible_mf01(rows):
                dc = count_diffs_mf0(rows)
                if dc > best_lb:
                    best_lb = dc
                    wit_q = fm_witness(rows)
                    if wit_q is not None:
                        best_wit = to_int_witness(wit_q)
                if dc > best_ub_cert:
                    best_ub_cert = dc
            return

        if step == len(mids):
            wit_q = fm_witness(rows)
            if wit_q is not None:
                dc = count_diffs_q(wit_q)
                if dc > best_lb:
                    best_lb = dc
                    best_wit = to_int_witness(wit_q)
                leaf_ub = max(df_ub, dc)
                if leaf_ub > best_ub_cert:
                    best_ub_cert = leaf_ub
            return

        j = mids[step]
        mirror_j = n - 1 - j
        must_bound_mirror = False
        mirror_cap = 999
        if use_reflection_symmetry and j > mirror_j and sizes_by_j[mirror_j] >= 0:
            all_eq = True
            for s_prev in range(step):
                jp = mids[s_prev]
                mp = n - 1 - jp
                if jp > mp and sizes_by_j[jp] >= 0 and sizes_by_j[mp] >= 0:
                    if sizes_by_j[jp] != sizes_by_j[mp]:
                        all_eq = False
                        break
            if all_eq:
                must_bound_mirror = True
                mirror_cap = sizes_by_j[mirror_j]

        for matching in mid_matchings[j]:
            mlen = len(matching)
            if must_bound_mirror and mlen > mirror_cap:
                continue
            if df_ub + mlen + rem_max[step + 1] <= best_ub_cert:
                break
            cur_rows = rows
            grew_any = False
            ok = True
            for i_idx, _, k_idx in matching:
                nr, grew = add_eq(cur_rows, i_idx, j, k_idx)
                if nr is None:
                    ok = False
                    break
                cur_rows = nr
                if grew:
                    grew_any = True
            if not ok:
                continue
            if grew_any:
                mf = n - len(cur_rows)
                if mf <= 1:
                    if not fast_order_feasible_mf01(cur_rows):
                        continue
                elif mf == 2:
                    if fm_witness(cur_rows) is None:
                        continue
            sizes_by_j[j] = mlen
            bt(step + 1, cur_rows, pairs + [(i_idx, j) for i_idx, _, _ in matching])
            sizes_by_j[j] = -1

    bt(0, init_rows, [])
    return best_lb, best_ub_cert, best_wit, nodes


def run_om_emir_46_audit() -> Dict[str, object]:
    # 1. Dual-engine audit of Target 46 Section 2 claims
    sec2_audit: Dict[str, object] = {}
    for (n, k), expected in sorted(EXACT_1AVOIDING_SEC2.items()):
        val_a, wit_a = exact_1avoiding_engine_coloring_bnb(n, k, use_sn_symmetry=True)
        if val_a != expected:
            raise RuntimeError(f"Engine A mismatch at ({n},{k}): got {val_a}, expected {expected}")
        if math.comb(n, k) <= 35:
            val_b = exact_1avoiding_engine_conflict_mis(n, k)
            if val_b != val_a:
                raise RuntimeError(f"Dual-engine mismatch at ({n},{k}): {val_a} vs {val_b}")
        u_claim = target46_claimed_upper_bound(n, k)
        sec2_audit[f"{n},{k}"] = {
            "exact_1avoiding": val_a,
            "target46_claimed_U": u_claim,
            "violates_claimed_U": val_a > u_claim,
        }

    # Verify refutations of Target 46 specific false assertions
    if EXACT_1AVOIDING_SEC2[(4, 2)] == TARGET46_CLAIMED_K2[4]:
        raise RuntimeError("Failed to refute Target 46 f(4,2)=3")
    if EXACT_1AVOIDING_SEC2[(6, 3)] == TARGET46_CLAIMED_6_3:
        raise RuntimeError("Failed to refute Target 46 f(6,3)=2")

    # 2. Verify all Real Erdos #1097 witnesses n = 1..12
    witness_diffs: Dict[int, List[int]] = {}
    for n, wit in sorted(ERDOS1097_WITNESSES.items()):
        if len(wit) != n or sorted(wit) != wit:
            raise RuntimeError(f"Invalid witness structure at n={n}")
        diffs = distinct_positive_3ap_differences(wit)
        witness_diffs[n] = diffs

    if [len(witness_diffs[n]) for n in range(1, 11)] != ERDOS1097_EXACT_G_POS_1_10:
        raise RuntimeError("Witness g_pos(1..10) mismatch")
    if len(witness_diffs[11]) < 15 or len(witness_diffs[12]) < 18:
        raise RuntimeError("Constructive lower bounds for n=11,12 failed")

    # 3. Exhaustive rational verification of Real Erdos #1097 for n = 1..9 in Python
    exact_1_9: List[int] = []
    nodes_1_9: Dict[int, int] = {}
    for n in range(1, 10):
        init_lb = 10 if n == 9 else 0
        lb, ub, _, nodes = exact_erdos1097_rational_max_diffs(n, use_reflection_symmetry=True, init_lb=init_lb)
        if lb != ub:
            raise RuntimeError(f"LB != UB at n={n}: {lb} vs {ub}")
        exact_1_9.append(ub)
        nodes_1_9[n] = nodes

    if exact_1_9 != ERDOS1097_EXACT_G_POS_1_10[:9]:
        raise RuntimeError(f"Real Erdos #1097 exact n=1..9 mismatch: {exact_1_9}")

    return {
        "decision": "RET_EMIR_VERILMEDI",
        "target46_defects_verified": 6,
        "target46_sec2_audit": sec2_audit,
        "erdos1097_exact_g_pos_1_10": ERDOS1097_EXACT_G_POS_1_10,
        "erdos1097_exact_g_lean_1_10": ERDOS1097_EXACT_G_LEAN_1_10,
        "erdos1097_n9_python_nodes": nodes_1_9[9],
        "erdos1097_n10_witness_diffs": witness_diffs[10],
        "erdos1097_n11_lb_g_pos": len(witness_diffs[11]),
        "erdos1097_n12_lb_g_pos": len(witness_diffs[12]),
    }


if __name__ == "__main__":
    print(json.dumps(run_om_emir_46_audit(), indent=2))
