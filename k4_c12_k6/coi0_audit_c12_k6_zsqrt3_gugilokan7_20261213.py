#!/usr/bin/env python3
"""
COI=0 Independent Algebraic Verifier & Full 127-Face Equality Locus Classifier
for C_12 (k=6) Half-Circle 6-DPP Spectral Monotonicity over Z[sqrt(3)].

Package: FLEX-202612101451-96F060 | Account: gugilokan7 | Date: 2026-12-13
Audits: V15-TUR-20261210145121-8E1CE5 (feat/SAAT-keremp309-202612101220, commit 7150bdc650f9)
"""

from collections import defaultdict
from itertools import combinations
from math import gcd
import unittest

def z3_add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def z3_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def z3_mul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def z3_sign(x):
    a, b = x
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    lhs = a * a
    rhs = 3 * b * b
    if a > 0:
        return 1 if lhs > rhs else -1
    return 1 if rhs > lhs else -1

def in_cone3(x):
    a, b = x
    if a >= 0 and b >= 0:
        return True
    if a > 0 and b < 0 and a >= -2 * b:
        return True
    return False

def cyc_mul(p, q):
    res = [0] * 7
    for i in range(4):
        if p[i]:
            for j in range(4):
                if q[j]:
                    res[i + j] += p[i] * q[j]
    for deg in range(6, 3, -1):
        c = res[deg]
        if c:
            res[deg - 2] += c
            res[deg - 4] -= c
            res[deg] = 0
    return (res[0], res[1], res[2], res[3])

def cyc_add(p, q):
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3])

def cyc_sub(p, q):
    return (p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3])

ZETA_POW = [(1, 0, 0, 0)]
for _ in range(11):
    ZETA_POW.append(cyc_mul(ZETA_POW[-1], (0, 1, 0, 0)))

def cyc_conj(p):
    res = (0, 0, 0, 0)
    for i in range(4):
        if p[i]:
            zk = ZETA_POW[(12 - i) % 12]
            res = (res[0] + p[i] * zk[0], res[1] + p[i] * zk[1],
                   res[2] + p[i] * zk[2], res[3] + p[i] * zk[3])
    return res

def cyc_norm_sq_to_z3(p):
    nsq = cyc_mul(p, cyc_conj(p))
    if nsq[2] != 0 or nsq[1] != -2 * nsq[3]:
        raise ValueError(f"Non-real norm squared in Z[zeta_12]: {nsq}")
    return (nsq[0], -nsq[3])

def canonical_d12(S, n=12):
    best = None
    for shift in range(n):
        t1 = tuple(sorted((x + shift) % n for x in S))
        t2 = tuple(sorted((-x + shift) % n for x in S))
        if best is None or t1 < best:
            best = t1
        if t2 < best:
            best = t2
    return best

def enumerate_d12_orbits(n=12, k=6):
    orbits = defaultdict(list)
    for S in combinations(range(n), k):
        orbits[canonical_d12(S, n)].append(S)
    return dict(sorted(orbits.items()))

def cyc_det(mat):
    k = len(mat)
    dp = [(0, 0, 0, 0)] * (1 << k)
    dp[0] = (1, 0, 0, 0)
    for mask in range(1, 1 << k):
        row = mask.bit_count() - 1
        acc = (0, 0, 0, 0)
        rem = mask
        pos = 0
        while rem:
            lsb = rem & -rem
            col = lsb.bit_length() - 1
            sub = dp[mask ^ lsb]
            if sub != (0, 0, 0, 0):
                term = cyc_mul(mat[row][col], sub)
                if (row + pos) & 1:
                    acc = cyc_sub(acc, term)
                else:
                    acc = cyc_add(acc, term)
            rem ^= lsb
            pos += 1
        dp[mask] = acc
    return dp[(1 << k) - 1]

def expand_lambda_monomial(freq_tuple):
    poly = {(0, 0, 0, 0, 0, 0, 0): 1}
    for m in freq_tuple:
        new_poly = defaultdict(int)
        for exp, coeff in poly.items():
            for s in range(m, 7):
                ne = list(exp)
                ne[s] += 1
                new_poly[tuple(ne)] += coeff
        poly = new_poly
    return poly

def engine_a_cauchy_binet(S):
    k = len(S)
    freq_coeffs = defaultdict(lambda: (0, 0))
    for J in combinations(range(12), k):
        mat = [[ZETA_POW[(u * j) % 12] for j in J] for u in S]
        d = cyc_det(mat)
        if d != (0, 0, 0, 0):
            nsq = cyc_norm_sq_to_z3(d)
            prof = tuple(sorted(min(j, 12 - j) for j in J))
            freq_coeffs[prof] = z3_add(freq_coeffs[prof], nsq)

    delta_poly = defaultdict(lambda: (0, 0))
    for prof, (a, b) in freq_coeffs.items():
        if a == 0 and b == 0:
            continue
        for exp, mult in expand_lambda_monomial(prof).items():
            cur = delta_poly[exp]
            delta_poly[exp] = (cur[0] + a * mult, cur[1] + b * mult)
    return {e: v for e, v in delta_poly.items() if v != (0, 0)}

TWO_COS = {
    0: (2, 0), 1: (0, 1), 2: (1, 0), 3: (0, 0),
    4: (-1, 0), 5: (0, -1), 6: (-2, 0), 7: (0, -1),
    8: (-1, 0), 9: (0, 0), 10: (1, 0), 11: (0, 1),
}

B_KERNEL = [[(0, 0) for _ in range(12)] for _ in range(7)]
for _r in range(7):
    for _d in range(12):
        _val = (1, 0)
        for _m in range(1, min(_r, 5) + 1):
            _val = z3_add(_val, TWO_COS[(_m * _d) % 12])
        if _r == 6:
            _val = z3_add(_val, (1 if _d % 2 == 0 else -1, 0))
        B_KERNEL[_r][_d] = _val

def _poly_mul_linear_add(acc, sub_poly, linear_terms, sign):
    for exp, (sa, sb) in sub_poly.items():
        for r, (la, lb) in linear_terms:
            pa = sa * la + 3 * sb * lb
            pb = sa * lb + sb * la
            if sign < 0:
                pa = -pa
                pb = -pb
            ne = exp[:r] + (exp[r] + 1,) + exp[r + 1:]
            if ne in acc:
                ca, cb = acc[ne]
                na, nb = ca + pa, cb + pb
                if na == 0 and nb == 0:
                    del acc[ne]
                else:
                    acc[ne] = (na, nb)
            elif pa != 0 or pb != 0:
                acc[ne] = (pa, pb)

def engine_b_direct_det(S):
    k = len(S)
    mat = []
    for u in S:
        row = []
        for v in S:
            d = (u - v) % 12
            row.append([(r, B_KERNEL[r][d]) for r in range(7) if B_KERNEL[r][d] != (0, 0)])
        mat.append(row)

    zero_exp = (0, 0, 0, 0, 0, 0, 0)
    dp = [None] * (1 << k)
    dp[0] = {zero_exp: (1, 0)}
    for mask in range(1, 1 << k):
        row_idx = mask.bit_count() - 1
        acc = {}
        rem = mask
        pos = 0
        while rem:
            lsb = rem & -rem
            col_idx = lsb.bit_length() - 1
            sub = dp[mask ^ lsb]
            if sub and mat[row_idx][col_idx]:
                sign = -1 if ((row_idx + pos) & 1) else 1
                _poly_mul_linear_add(acc, sub, mat[row_idx][col_idx], sign)
            rem ^= lsb
            pos += 1
        dp[mask] = acc
    return dp[(1 << k) - 1]

def det6_numeric_z3(col, S):
    k = len(S)
    M = [[col[(u - v) % 12] for v in S] for u in S]
    dp = [(0, 0)] * (1 << k)
    dp[0] = (1, 0)
    for mask in range(1, 1 << k):
        row = mask.bit_count() - 1
        acc = (0, 0)
        rem = mask
        pos = 0
        while rem:
            lsb = rem & -rem
            col_idx = lsb.bit_length() - 1
            sub = dp[mask ^ lsb]
            if sub != (0, 0) and M[row][col_idx] != (0, 0):
                term = z3_mul(M[row][col_idx], sub)
                acc = z3_sub(acc, term) if ((row + pos) & 1) else z3_add(acc, term)
            rem ^= lsb
            pos += 1
        dp[mask] = acc
    return dp[(1 << k) - 1]

class TestC12K6COI0Audit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.orbits = enumerate_d12_orbits(12, 6)
        cls.S_ME = (0, 2, 4, 6, 8, 10)
        cls.S_TIE = (0, 1, 4, 5, 8, 9)
        cls.polys_A = {rep: engine_a_cauchy_binet(rep) for rep in cls.orbits}
        cls.polys_B = {rep: engine_b_direct_det(rep) for rep in cls.orbits}
        cls.me_poly = cls.polys_A[cls.S_ME]
        cls.diff_polys = {}
        for rep in cls.orbits:
            if rep == cls.S_ME:
                continue
            p = cls.polys_A[rep]
            diff = {}
            for e in set(cls.me_poly) | set(p):
                v = z3_sub(cls.me_poly.get(e, (0, 0)), p.get(e, (0, 0)))
                if v != (0, 0):
                    diff[e] = v
            cls.diff_polys[rep] = diff

    def test_01_combinatorics_and_two_engine_equivalence(self):
        self.assertEqual(sum(len(v) for v in self.orbits.values()), 924)
        self.assertEqual(len(self.orbits), 50)
        self.assertEqual(len(self.orbits[self.S_ME]), 2)
        for rep in self.orbits:
            self.assertEqual(self.polys_A[rep], self.polys_B[rep], f"Mismatch on {rep}")

    def test_02_full_cone_31955_monomials(self):
        total = neg = cone_fail = cnt_pp = cnt_pn = cnt_np = g = 0
        min_num = min_den = None
        for rep, diff in self.diff_polys.items():
            for (a, b) in diff.values():
                total += 1
                g = gcd(g, gcd(abs(a), abs(b)))
                if z3_sign((a, b)) < 0:
                    neg += 1
                if not in_cone3((a, b)):
                    cone_fail += 1
                if a >= 0 and b >= 0:
                    cnt_pp += 1
                elif a > 0 and b < 0:
                    cnt_pn += 1
                    nb = -b
                    if min_num is None or a * min_den < min_num * nb:
                        min_num, min_den = a, nb
                elif a < 0 and b > 0:
                    cnt_np += 1
        self.assertEqual(total, 31955)
        self.assertEqual(neg, 0)
        self.assertEqual(cone_fail, 0)
        self.assertEqual(g, 144)
        self.assertEqual(cnt_pp, 22012)
        self.assertEqual(cnt_pn, 9943)
        self.assertEqual(cnt_np, 0)
        self.assertEqual(min_num, 2 * min_den)

    def test_03_complete_127_face_equality_locus(self):
        trivial, total_ties, unique_tie, strict_me = [], [], [], []
        for mask in range(1, 1 << 7):
            active = tuple(r for r in range(7) if (mask >> r) & 1)
            aset = set(active)
            if not any(all(r in aset for r in range(7) if e[r] > 0) for e in self.me_poly):
                trivial.append(active)
                continue
            tied = [
                rep for rep, diff in self.diff_polys.items()
                if not any(all(r in aset for r in range(7) if e[r] > 0) for e in diff)
            ]
            if not tied:
                strict_me.append(active)
            elif len(tied) == 49:
                total_ties.append(active)
            else:
                unique_tie.append((active, tied))
        self.assertEqual(len(trivial), 7)
        self.assertEqual(set(total_ties), {(5,), (6,), (0, 6), (5, 6)})
        self.assertEqual(
            {f for f, _ in unique_tie},
            {(4,), (4, 5), (4, 6), (4, 5, 6), (1, 6), (0, 1, 6)},
        )
        for _, tied in unique_tie:
            self.assertEqual(tied, [self.S_TIE])
        self.assertEqual(len(strict_me), 110)

    def test_04_ray3_and_maximal_tie_faces_and_counterexample(self):
        self.assertEqual(det6_numeric_z3(B_KERNEL[3], self.S_ME), (93312, 0))
        self.assertEqual(det6_numeric_z3(B_KERNEL[3], self.S_TIE), (23328, 0))
        col_016 = [z3_add(z3_add(B_KERNEL[0][d], B_KERNEL[1][d]), B_KERNEL[6][d]) for d in range(12)]
        self.assertEqual(det6_numeric_z3(col_016, self.S_ME), (13436928, 0))
        self.assertEqual(det6_numeric_z3(col_016, self.S_TIE), (13436928, 0))
        self.assertEqual(det6_numeric_z3(col_016, (0, 1, 2, 3, 4, 5)), (12441600, -497664))
        col_456 = [z3_add(z3_add(B_KERNEL[4][d], B_KERNEL[5][d]), B_KERNEL[6][d]) for d in range(12)]
        self.assertEqual(det6_numeric_z3(col_456, self.S_ME), (1007769600, 0))
        self.assertEqual(det6_numeric_z3(col_456, self.S_TIE), (1007769600, 0))
        col_ce = [
            z3_add(z3_add(z3_add((1, 0), TWO_COS[d % 12]), TWO_COS[(2 * d) % 12]), TWO_COS[(4 * d) % 12])
            for d in range(12)
        ]
        self.assertEqual(det6_numeric_z3(col_ce, self.S_ME), (0, 0))
        self.assertEqual(det6_numeric_z3(col_ce, (0, 1, 3, 5, 8, 10)), (41472, 20736))

    def test_05_non_half_circle_k_2_to_5_fail_full_cone(self):
        me_by_k = {2: (0, 6), 3: (0, 4, 8), 4: (0, 3, 6, 9), 5: (0, 2, 5, 7, 10)}
        expected_neg = {2: 27, 3: 171, 4: 763, 5: 370}
        for k, s_me in me_by_k.items():
            orbs = enumerate_d12_orbits(12, k)
            me_p = engine_b_direct_det(s_me)
            neg = 0
            for rep in orbs:
                if rep == s_me:
                    continue
                p = engine_b_direct_det(rep)
                for e in set(me_p) | set(p):
                    v = z3_sub(me_p.get(e, (0, 0)), p.get(e, (0, 0)))
                    if v != (0, 0) and z3_sign(v) < 0:
                        neg += 1
            self.assertEqual(neg, expected_neg[k], f"Unexpected neg count for k={k}")

if __name__ == "__main__":
    unittest.main(verbosity=2)
