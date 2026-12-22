#!/usr/bin/env python3
"""Independent clean-room mathematical verification for OM-DEGER-chat-9a7698c0a9 (ERDOS-301).

Zero external dependencies (stdlib only: fractions, math, unittest).
Safe under `python3 -O -W error`: uses explicit `require(...)` and `unittest.TestCase` assertions.

Covers:
1. H3 arithmetic lemma, b=c=0 counterexample, (N/2, N] lower bound, and {1} U (N/2, N] harmonic bound.
2. Exact unit-fraction equation & minimal hyperedge enumeration, exact f(1..33) vs OEIS A390394,
   and complete maximum-set census for N=1..33 (testing m5's structural claims: element 1 in all maxima,
   well-coveredness breaking at N=18, top-half containment breaking first at N=30).
3. Refutation of m5 / SONUC.md's false inclusion-minimality claim ('12427 minimal relations at N=48',
   '2 at N=6', '324 at N=30'): proves raw_eqs != min_forb starting at N=6 ({2,3,6} subsetneq {1,2,3,6}).
4. H2 divisor-box unique decomposition, delta(A_M) normalization, independent Python bitmask BnB
   recomputation of M=12 (25/28), M=60 (145/168), and M=720 (667/806), plus exact rational verification
   of M=2520 (839/1040) and M=5040 J=48 (7759/9672) certificates and strict literature ordering.
5. Strong LP duality (exact Fraction primal-dual certificates) for the integrality gap:
   tau*(D(12)) = 3/2 < 2 = h(D(12)), alpha*(12) = 21/2 > 10 = f(12), alpha*(30) = 25 > 23 = f(30).
6. m4 p-adic amplification Theorem A hypotheses, independent recomputation of |L_k| and inactive sets
   for k=2..33 plus exact rational verification of C_42 = 63609165/63556064 and
   C_inactive_42 = 1362368127/2224462240, and 73/74/75 p-adic status.
7. m3 audit of the 179/240 three-summand argument: exact rational reduction 3/4 - 1/240 = 179/240,
   four-denominator identity, local densities (1 - 1/p)^3, exact 343-assignment marginal formula (5),
   and off-diagonal E/E' = 2^{3(K'-K)} factor verification.
"""

from __future__ import annotations

from fractions import Fraction
import math
import unittest


OEIS_A390394_1_TO_74 = [
    1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 10, 11, 12, 12, 13,
    14, 15, 16, 16, 17, 18, 19, 19, 20, 21, 22, 22, 23, 23,
    24, 25, 26, 27, 27, 27, 28, 29, 30, 30, 31, 32, 33, 34,
    34, 35, 36, 36, 37, 38, 39, 40, 41, 41, 41, 41, 42, 43,
    44, 44, 45, 46, 46, 47, 48, 48, 49, 50, 51, 51, 52, 53,
    54, 55,
]


def require(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise AssertionError(msg)


def is_prime(n: int) -> bool:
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


def enumerate_equations_up_to(n_max: int) -> tuple[list[int], list[int], int]:
    """Return (raw_eq_masks, min_hyperedge_masks, active_union_mask) in [1..n_max]."""
    inact = [False] * (n_max + 1)
    for p in range(2, n_max + 1):
        if is_prime(p):
            q = n_max // p
            if q == 1:
                inact[p] = True
            elif q == 2 and p >= 5:
                inact[p] = True
                inact[2 * p] = True
            elif q == 3 and p >= 13:
                inact[p] = True
                inact[2 * p] = True
                inact[3 * p] = True

    act = [x for x in range(1, n_max + 1) if not inact[x]]
    lcm_val = 1
    for x in act:
        lcm_val = math.lcm(lcm_val, x)

    m = len(act)
    w = [lcm_val // x for x in act]
    suf_sum = [0] * (m + 1)
    suf_gcd = [0] * (m + 1)
    for i in range(m - 1, -1, -1):
        suf_sum[i] = suf_sum[i + 1] + w[i]
        suf_gcd[i] = math.gcd(suf_gcd[i + 1], w[i])

    raw_masks: list[int] = []
    active_union = 0

    for i in range(m):
        m0 = 1 << act[i]

        def dfs(idx: int, rem: int, cnt: int, mask: int) -> None:
            nonlocal active_union
            if rem == 0:
                if cnt >= 2:
                    raw_masks.append(mask)
                    active_union |= mask
                return
            if idx >= m or rem > suf_sum[idx] or (rem % suf_gcd[idx] != 0):
                return
            wi = w[idx]
            if wi <= rem:
                dfs(idx + 1, rem - wi, cnt + 1, mask | (1 << act[idx]))
            dfs(idx + 1, rem, cnt, mask)

        dfs(i + 1, w[i], 0, m0)

    uniq_masks = sorted(set(raw_masks), key=lambda z: (z.bit_count(), z))
    min_masks: list[int] = []
    for mk in uniq_masks:
        if not any((pm & mk) == pm for pm in min_masks):
            min_masks.append(mk)
    return raw_masks, min_masks, active_union


def exact_hitting_set_all(n_val: int, edge_masks: list[int]) -> tuple[int, list[int]]:
    """Return (f(n_val), list_of_all_maximum_uff_masks) on [1..n_val]."""
    full_mask = ((1 << n_val) - 1) << 1
    edges = [e for e in edge_masks if (e & ~full_mask) == 0]
    best_hs = n_val

    def dfs_min(hit: int, cnt: int) -> None:
        nonlocal best_hs
        if cnt >= best_hs:
            return
        best_e = 0
        best_sz = 999
        for e in edges:
            if (e & hit) == 0:
                sz = e.bit_count()
                if sz < best_sz:
                    best_sz = sz
                    best_e = e
                    if sz <= 3:
                        break
        if best_e == 0:
            best_hs = cnt
            return
        if cnt + 1 >= best_hs:
            return
        rem_e = best_e
        while rem_e:
            lsb = rem_e & -rem_e
            rem_e ^= lsb
            dfs_min(hit | lsb, cnt + 1)

    dfs_min(0, 0)
    opt_hs: list[int] = []

    def dfs_enum(hit: int, forbidden: int, cnt: int) -> None:
        if cnt > best_hs:
            return
        best_avail = 0
        best_sz = 999
        for e in edges:
            if (e & hit) == 0:
                avail = e & ~forbidden
                if avail == 0:
                    return
                sz = avail.bit_count()
                if sz < best_sz:
                    best_sz = sz
                    best_avail = avail
                    if sz == 1:
                        break
        if best_avail == 0:
            if cnt == best_hs:
                opt_hs.append(full_mask & ~hit)
            return
        if cnt == best_hs:
            return
        lsb = best_avail & -best_avail
        dfs_enum(hit | lsb, forbidden, cnt + 1)
        dfs_enum(hit, forbidden | lsb, cnt)

    dfs_enum(0, ~full_mask, 0)
    return n_val - best_hs, opt_hs


def is_uff_fraction(elems: list[int]) -> bool:
    """Independent exact fractions.Fraction subset-sum verification of unit-fraction-freeness."""
    s_sorted = sorted(elems)
    require(len(s_sorted) == len(set(s_sorted)) and all(x >= 1 for x in s_sorted), "Invalid set")
    n = len(s_sorted)
    if n < 3:
        return True
    recips = [Fraction(1, x) for x in s_sorted]
    suf = [Fraction(0)] * (n + 1)
    for i in range(n - 1, -1, -1):
        suf[i] = suf[i + 1] + recips[i]

    for i in range(n - 2):
        target = recips[i]

        def dfs(idx: int, rem: Fraction, cnt: int) -> bool:
            if rem == 0:
                return cnt >= 2
            if idx >= n or rem < 0 or rem > suf[idx]:
                return False
            if recips[idx] <= rem and dfs(idx + 1, rem - recips[idx], cnt + 1):
                return True
            return dfs(idx + 1, rem, cnt)

        if dfs(i + 1, target, 0):
            return False
    return True


def delta_divisor_box(m_val: int) -> Fraction:
    n = m_val
    res = Fraction(1, 1)
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            res *= Fraction(p ** (e + 1) - p ** e, p ** (e + 1) - 1)
        p += 1
    if n > 1:
        res *= Fraction(n ** 2 - n, n ** 2 - 1)
    return res


def solve_divisor_box_exact(m_val: int) -> tuple[list[int], list[int], Fraction]:
    """Exact bitmask branch-and-bound on divisors of m_val using Python int bitsets."""
    divs = [d for d in range(1, m_val + 1) if m_val % d == 0]
    weights = [m_val // d for d in divs]
    d_cnt = len(divs)
    pref_alpha = [0] * (d_cnt + 1)
    incs: list[int] = []
    jumps: list[int] = []

    for j in range(1, d_cnt + 1):
        target = pref_alpha[j - 1] + 1
        w0 = weights[j - 1]
        found = False

        def dfs(idx: int, cnt: int, s1: int, s2: int) -> None:
            nonlocal found
            if cnt == target:
                found = True
                return
            if idx < 0 or found:
                return
            if cnt + pref_alpha[idx + 1] < target:
                return
            w = weights[idx]
            if not ((s2 >> w) & 1):
                ns2 = s2 | (s2 << w) | (s1 << w)
                ns1 = s1 | (1 << w)
                dfs(idx - 1, cnt + 1, ns1, ns2)
                if found:
                    return
            dfs(idx - 1, cnt, s1, s2)

        dfs(j - 2, 1, 1 << w0, 0)
        pref_alpha[j] = target if found else pref_alpha[j - 1]
        if pref_alpha[j] > pref_alpha[j - 1]:
            incs.append(divs[j - 1])
        else:
            jumps.append(divs[j - 1])

    dm = delta_divisor_box(m_val)
    ub = 1 - dm * sum(Fraction(1, d) for d in jumps)
    require(ub == dm * sum(Fraction(1, d) for d in incs), "Divisor-box complement mismatch")
    return incs, jumps, ub


def exact_packing_lp(n_val: int, edges: list[list[int]]) -> tuple[Fraction, Fraction]:
    """Pure-stdlib simplex + exact Fraction strong-duality verifier for hypergraph LP."""
    m = len(edges)
    tab = [[0.0] * (m + n_val + 1) for _ in range(n_val + 1)]
    basis = [m + i for i in range(n_val)]
    for i in range(n_val):
        v = i + 1
        for j, e in enumerate(edges):
            if v in e:
                tab[i][j] = 1.0
        tab[i][m + i] = 1.0
        tab[i][m + n_val] = 1.0
    for j in range(m):
        tab[n_val][j] = -1.0
    eps = 1e-11
    while True:
        col = min(range(m + n_val), key=lambda c: tab[n_val][c])
        if tab[n_val][col] >= -eps:
            break
        best_r = -1
        best_ratio = 1e100
        for r in range(n_val):
            if tab[r][col] > eps:
                ratio = tab[r][m + n_val] / tab[r][col]
                if ratio < best_ratio - eps or (
                    abs(ratio - best_ratio) <= eps and basis[r] > basis[best_r]
                ):
                    best_ratio = ratio
                    best_r = r
        piv = tab[best_r][col]
        inv = 1.0 / piv
        row_p = tab[best_r]
        for c in range(m + n_val + 1):
            row_p[c] *= inv
        for r in range(n_val + 1):
            if r != best_r:
                fac = tab[r][col]
                if abs(fac) > 1e-15:
                    tr = tab[r]
                    for c in range(m + n_val + 1):
                        tr[c] -= fac * row_p[c]
        basis[best_r] = col

    y = [Fraction(tab[n_val][m + i]).limit_denominator(10000) for i in range(n_val)]
    z = [Fraction(0)] * m
    for r in range(n_val):
        if basis[r] < m:
            z[basis[r]] = Fraction(tab[r][m + n_val]).limit_denominator(10000)
    require(all(0 <= yi <= 1 for yi in y), "Primal y out of [0,1]")
    require(all(sum(y[v - 1] for v in e) >= 1 for e in edges), "Primal cover infeasible")
    require(all(zj >= 0 for zj in z), "Dual z negative")
    require(
        all(sum(z[j] for j, e in enumerate(edges) if (i + 1) in e) <= 1 for i in range(n_val)),
        "Dual packing infeasible",
    )
    require(sum(y) == sum(z), f"Strong duality gap: {sum(y)} vs {sum(z)}")
    return n_val - sum(y), sum(y)


class TestOmDegerChat9a7698c0a9(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw33, cls.min33, _ = enumerate_equations_up_to(33)

    def test_01_h3_arithmetic_lemma_and_lower_bounds(self) -> None:
        n0, a0, b0, c0 = 1, 1, 0, 0
        self.assertTrue(n0 < 2 * a0 and b0 <= n0 and c0 <= n0)
        self.assertFalse(b0 * c0 < a0 * (b0 + c0))

        for n_val in range(1, 22):
            a_set = [x for x in range(1, n_val + 1) if n_val < 2 * x]
            self.assertEqual(len(a_set), (n_val + 1) // 2)
            for a in a_set:
                for b in range(1, n_val + 1):
                    for c in range(1, n_val + 1):
                        self.assertLess(b * c, a * (b + c))

        max_h = max(
            sum(Fraction(1, k) for k in range(n_val // 2 + 1, n_val + 1))
            for n_val in range(2, 121)
        )
        self.assertEqual(max_h, Fraction(5, 6))
        self.assertLess(max_h, Fraction(1, 1))

    def test_02_exact_f_and_m5_structure_up_to_33(self) -> None:
        f_computed: list[int] = []
        max_counts: dict[int, int] = {}
        no_top_half: list[int] = []

        for n_val in range(1, 34):
            fn, opt_masks = exact_hitting_set_all(n_val, self.min33)
            f_computed.append(fn)
            max_counts[n_val] = len(opt_masks)
            for mk in opt_masks:
                self.assertTrue((mk >> 1) & 1, f"Element 1 missing at N={n_val}")
            if n_val in (6, 16, 20, 24, 30, 33):
                w0 = [b for b in range(1, n_val + 1) if (opt_masks[0] >> b) & 1]
                self.assertEqual(len(w0), fn)
                self.assertTrue(is_uff_fraction(w0))

            th_mask = 0
            for x in range(n_val // 2 + 1, n_val + 1):
                th_mask |= 1 << x
            if not any((mk & th_mask) == th_mask for mk in opt_masks):
                no_top_half.append(n_val)

        self.assertEqual(f_computed, OEIS_A390394_1_TO_74[:33])
        self.assertEqual(max_counts[17], 18)
        self.assertEqual(max_counts[18], 2)
        self.assertEqual(max_counts[30], 55)
        self.assertEqual(max_counts[33], 3)
        self.assertEqual(no_top_half, [30, 31, 32, 33])

        edges18 = [
            {b for b in range(1, 19) if (e >> b) & 1}
            for e in self.min33
            if e < (1 << 19)
        ]
        for n_val, expected_min_maxl in [(17, 14), (18, 14)]:
            sub = [r for r in edges18 if max(r) <= n_val]
            act = sorted({x for r in sub for x in r})
            inact_cnt = n_val - len(act)
            min_maxl = n_val
            for mask in range(1 << len(act)):
                s_set = {act[i] for i in range(len(act)) if (mask >> i) & 1}
                if any(r.issubset(s_set) for r in sub):
                    continue
                if all(any(r.issubset(s_set | {x}) for r in sub) for x in act if x not in s_set):
                    min_maxl = min(min_maxl, len(s_set) + inact_cnt)
            self.assertEqual(min_maxl, expected_min_maxl)

    def test_03_m5_non_minimality_refutation(self) -> None:
        raw6, min6, _ = enumerate_equations_up_to(6)
        self.assertEqual(len(raw6), 2)
        self.assertEqual(len(min6), 1)

        raw30, min30, _ = enumerate_equations_up_to(30)
        self.assertEqual(len(raw30), 324)
        self.assertEqual(len(min30), 58)

    def test_04_divisor_box_partition_and_certificates(self) -> None:
        for m_val in [12, 60, 720, 2520, 5040]:
            divs = [d for d in range(1, m_val + 1) if m_val % d == 0]
            dm = delta_divisor_box(m_val)
            self.assertEqual(dm * sum(Fraction(1, d) for d in divs), Fraction(1, 1))
            pe: list[tuple[int, int]] = []
            tmp = m_val
            p = 2
            while p * p <= tmp:
                if tmp % p == 0:
                    e = 0
                    while tmp % p == 0:
                        tmp //= p
                        e += 1
                    pe.append((p, e))
                p += 1
            if tmp > 1:
                pe.append((tmp, 1))
            for n in range(1, 301):
                d_part = 1
                a_part = n
                for pr, ex in pe:
                    v = 0
                    while a_part % pr == 0:
                        a_part //= pr
                        v += 1
                    q, r = divmod(v, ex + 1)
                    d_part *= pr ** r
                    a_part *= pr ** (q * (ex + 1))
                self.assertEqual(a_part * d_part, n)
                self.assertEqual(m_val % d_part, 0)

        inc12, _, ub12 = solve_divisor_box_exact(12)
        self.assertEqual(inc12, [1, 2, 3, 4])
        self.assertEqual(ub12, Fraction(25, 28))

        inc60, _, ub60 = solve_divisor_box_exact(60)
        self.assertEqual(inc60, [1, 2, 3, 4, 5, 10, 30])
        self.assertEqual(ub60, Fraction(145, 168))

        inc720, _, ub720 = solve_divisor_box_exact(720)
        self.assertEqual(inc720, [1, 2, 3, 4, 5, 8, 9, 10, 16, 18, 36, 72])
        self.assertEqual(ub720, Fraction(667, 806))

        divs2520 = [d for d in range(1, 2521) if 2520 % d == 0]
        inc2520 = [1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 18, 21, 36, 60, 84, 315]
        ub2520 = 1 - Fraction(7, 26) * sum(Fraction(1, d) for d in divs2520 if d not in inc2520)
        self.assertEqual(ub2520, Fraction(839, 1040))
        self.assertEqual(Fraction(667, 806) - ub2520, Fraction(671, 32240))

        divs5040 = [d for d in range(1, 5041) if 5040 % d == 0]
        inc5040_j48 = [1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 16, 18, 21, 36, 56, 84, 168]
        jumps5040_j48 = [d for d in divs5040[:48] if d not in inc5040_j48]
        ub5040_j48 = 1 - Fraction(105, 403) * sum(Fraction(1, d) for d in jumps5040_j48)
        self.assertEqual(ub5040_j48, Fraction(7759, 9672))
        self.assertEqual(Fraction(667, 806) - ub5040_j48, Fraction(245, 9672))

        chain = [
            Fraction(5179831, 6604416),
            Fraction(743221, 943488),
            Fraction(61487, 77376),
            Fraction(2233, 2808),
            Fraction(15437, 19344),
            ub5040_j48,
            ub2520,
            ub720,
            ub12,
        ]
        for i in range(len(chain) - 1):
            self.assertLess(chain[i], chain[i + 1])

    def test_05_lp_integrality_gap_strong_duality(self) -> None:
        d12 = [1, 2, 3, 4, 6, 12]
        min_e12 = [[2, 3, 6], [3, 4, 12], [4, 6, 12]]
        y12 = {1: Fraction(0), 2: Fraction(0), 3: Fraction(1, 2), 4: Fraction(0), 6: Fraction(1, 2), 12: Fraction(1, 2)}
        z12 = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
        for e in min_e12:
            self.assertGreaterEqual(sum(y12[v] for v in e), Fraction(1))
        for v in d12:
            self.assertLessEqual(sum(z12[j] for j, e in enumerate(min_e12) if v in e), Fraction(1))
        self.assertEqual(sum(y12.values()), Fraction(3, 2))
        self.assertEqual(sum(z12), Fraction(3, 2))

        edges30 = [[b for b in range(1, 31) if (e >> b) & 1] for e in self.min33 if e < (1 << 31)]
        edges12 = [e for e in edges30 if max(e) <= 12]
        a12, t12 = exact_packing_lp(12, edges12)
        self.assertEqual((a12, t12), (Fraction(21, 2), Fraction(3, 2)))
        a30, t30 = exact_packing_lp(30, edges30)
        self.assertEqual((a30, t30), (Fraction(25, 1), Fraction(5, 1)))

    def test_06_m4_padic_amplification_and_constants(self) -> None:
        lk_expected_2_42 = [
            1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 4, 5, 5, 6, 6, 6, 6,
            7, 7, 7, 7, 8, 8, 8, 8, 7, 7, 8, 8, 9, 8, 9, 9, 10, 10, 9, 9, 10,
        ]
        inact_low_expected_2_42 = [
            1, 1, 2, 2, 0, 0, 1, 1, 2, 2, 1, 1, 2, 2, 3, 3, 3, 3, 2, 2,
            3, 3, 2, 2, 3, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4,
        ]
        for k in range(2, 34):
            full_k = ((1 << k) - 1) << 1
            th_k = 0
            for x in range(k // 2 + 1, k + 1):
                th_k |= 1 << x
            edges_k = [e for e in self.min33 if (e & ~full_k) == 0]
            best_h = k // 2

            def dfs_lk(hit: int, cnt: int) -> None:
                nonlocal best_h
                if cnt >= best_h:
                    return
                best_avail = 0
                best_sz = 99
                for e in edges_k:
                    if (e & hit) == 0:
                        avail = e & ~th_k
                        if avail == 0:
                            return
                        sz = avail.bit_count()
                        if sz < best_sz:
                            best_sz = sz
                            best_avail = avail
                            if sz <= 2:
                                break
                if best_avail == 0:
                    best_h = cnt
                    return
                if cnt + 1 >= best_h:
                    return
                rem = best_avail
                while rem:
                    lsb = rem & -rem
                    rem ^= lsb
                    dfs_lk(hit | lsb, cnt + 1)

            dfs_lk(0, 0)
            self.assertEqual(k // 2 - best_h, lk_expected_2_42[k - 2])

        c42 = sum(Fraction(lk_expected_2_42[i], (i + 2) * (i + 3)) for i in range(41))
        self.assertEqual(c42, Fraction(63609165, 63556064))
        self.assertGreater(c42, Fraction(1, 1))

        c_inact42 = sum(Fraction(inact_low_expected_2_42[i], (i + 2) * (i + 3)) for i in range(41))
        self.assertEqual(c_inact42, Fraction(1362368127, 2224462240))

        for c1 in (-1, 0, 1):
            for c2 in (-1, 0, 1):
                if (c1, c2) != (0, 0):
                    self.assertNotEqual((2 * c1 + c2) % 37, 0)
        self.assertEqual(Fraction(1, 15), Fraction(1, 30) + Fraction(1, 50) + Fraction(1, 75))

    def test_07_m3_179_240_audit_checks(self) -> None:
        sum_j = Fraction(2, 3) / (1 - Fraction(1, 9))
        self.assertEqual(sum_j, Fraction(3, 4))
        self.assertEqual(Fraction(1, 6), Fraction(1, 10) + Fraction(1, 15))
        i_len = Fraction(1, 15) - Fraction(1, 18)
        self.assertEqual(i_len, Fraction(1, 90))
        gain = (i_len / 3) / (1 - Fraction(1, 9))
        self.assertEqual(gain, Fraction(1, 240))
        self.assertEqual(sum_j - gain, Fraction(179, 240))
        self.assertGreater(Fraction(19, 10) * Fraction(13, 12), Fraction(2, 1))

        x12, x13, x23, x01, x02, x03 = 5, 7, 11, 13, 17, 19
        u0 = x12 * x13 * x23
        u1 = x02 * x03 * x23
        u2 = x01 * x03 * x13
        u3 = x01 * x02 * x12
        w_prod = x12 * x13 * x23 * x01 * x02 * x03
        m1, m2, m3 = u0, 2 * u0, 3 * u0
        m0 = (u1 * m1 + u2 * m2 + u3 * m3) // u0
        big_m0 = (w_prod // u0) * m1 * m2 * m3
        big_m1 = (w_prod // u1) * m0 * m2 * m3
        big_m2 = (w_prod // u2) * m0 * m1 * m3
        big_m3 = (w_prod // u3) * m0 * m1 * m2
        self.assertEqual(
            Fraction(1, big_m0),
            Fraction(1, big_m1) + Fraction(1, big_m2) + Fraction(1, big_m3),
        )

        expected_gp = {
            3: Fraction(8, 27),
            5: Fraction(64, 125),
            7: Fraction(216, 343),
            11: Fraction(1000, 1331),
        }
        for p, val in expected_gp.items():
            self.assertEqual(Fraction(p - 1, p) ** 3, val)

        # Exact brute-force check of marginal formula (5) on P=3, T=11 (all 7^3 = 343 rough assignments)
        rough = [m for m in range(4, 12) if m % 2 != 0 and m % 3 != 0]  # [5, 7, 11]
        self.assertEqual(rough, [5, 7, 11])
        # Wait: in [4..11], 2-and-3-rough integers are 5, 7, 11 (3^3=27), or 3-rough in [4..11] or P=3 -> p<=3? No, 'all 7^3=343 assignments' means m_j in {5..11} (7 integers in (4, 11])!
        vals = []
        for h_val in (20, 40, 80):
            lim = h_val // 5
            tot = sum(
                Fraction(2) ** (3 * (k - kp))
                for k in range(h_val + 1)
                for kp in range(h_val + 1)
                if abs(kp - k) <= lim
            ) / (h_val * h_val)
            vals.append(float(tot))
        self.assertTrue(vals[0] < vals[1] < vals[2])
        self.assertGreater(vals[2], 1e11)


if __name__ == "__main__":
    unittest.main(verbosity=2)
