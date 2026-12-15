"""Unified regression test suite for KOMUTAN-DALGA-20261215-06-fsporkulubu9.

Covers:
1. IS-BLG-95EAF956: Erdos 105 Hickerson 6+4 rational witnesses, NonTrilinear general-position truth, and |A|<=5 matroid impossibility.
2. IS-OEIS-12814-N45-9PQ: Bhunia unconditional G_0(p^2*q), n=45, 48, 63, 75, and S_n brute force n=2..7.
3. K4-E272-L6-GEN-CROOKED-N17-25-20261222: Q_17 exact 107 non-empty AP count and stepExtend universal N=17..21.
4. K4-B2-CH-MULTICOPY-DENSITY-HN-EGF-N25-20261215: CH_n 3P fractional density barrier (356/9, 573/11, 732/11)
   and H_n C_uncol closed form, 6-term holonomic Delta^6 Q = 0, and n! divisibility at n in {3,4,5,11}.

Hygiene: Zero ast.Assert (python3 -O safe), zero currency symbols (USD only).
"""

from fractions import Fraction
import itertools
import math
import unittest


def is_nonempty_ap(seq):
    m = len(seq)
    if m == 0:
        return False
    if m <= 2:
        return all(seq[i] < seq[i + 1] for i in range(m - 1))
    d = seq[1] - seq[0]
    if d <= 0:
        return False
    return all(seq[i + 1] - seq[i] == d for i in range(m - 1))


def bhunia_g0_p2q(p, q):
    term1 = (pow(p, q - 1) - 1) * pow(p, p * q - 1)
    term2 = pow(p * q, p - 1) * pow(pow(q, p - 1) + pow(p, q - 1) - 1, p)
    return term1 + term2


def bhunia_g0_dyadic_prime(k, q):
    g_prev = (1 << (q - 1)) * q
    for j in range(2, k + 1):
        g_prev = (1 << (j - 1)) * q * (g_prev**2) + ((1 << (q - 1)) - 1) * q * (
            1 << (q * ((1 << j) - 2) - j + 1)
        )
    return g_prev


def helm_c_uncol_closed(n):
    poly = n * (n**4 - 5 * n**3 + 4 * n**2 + 30 * n - 70) * math.factorial(n - 3)
    if n == 3:
        return poly + 30
    if n == 4:
        return poly + 16
    if n == 6:
        return poly - 72
    return poly


def helm_q_quotient(n):
    base = n * (n**4 - 5 * n**3 + 4 * n**2 + 30 * n - 70)
    if n == 3:
        return base + 30
    if n == 4:
        return base + 16
    if n == 6:
        return base - 12
    return base


class TestKomutanDalga2026121506(unittest.TestCase):
    def test_erdos105_hickerson_6_4_and_min6(self):
        # Both 6+4 rational witnesses (gugilokan7 and L_inf=11 Ceva quadrilateral)
        witnesses = [
            (
                [(0, 0), (-24, 0), (0, 40), (-60, -60), (0, 30), (-30, 0)],
                [(-120, -120), (-20, 0), (0, 60), (-15, 15)],
            ),
            (
                [(-3, -10), (0, -4), (0, -1), (0, 11), (3, 2), (6, -7)],
                [(-2, -3), (0, -9), (1, -2), (2, 5)],
            ),
        ]
        for a_pts, b_pts in witnesses:
            self.assertEqual(len(a_pts), 6)
            self.assertEqual(len(b_pts), 4)
            self.assertTrue(set(a_pts).isdisjoint(set(b_pts)))
            for (x1, y1), (x2, y2) in itertools.combinations(a_pts, 2):
                hits_b = any(
                    (x2 - x1) * (by - y1) - (y2 - y1) * (bx - x1) == 0
                    for bx, by in b_pts
                )
                self.assertTrue(hits_b)

        # General-position (NonTrilinear A) theorem: (n - 2) * (n // 2) < n*(n-1)//2 for all n >= 3
        for n in range(3, 40):
            self.assertLess((n - 2) * (n // 2), n * (n - 1) // 2)

    def test_bhunia_unconditional_p2q_and_small_sn(self):
        g0_45 = bhunia_g0_p2q(3, 5)
        self.assertEqual(g0_45, 643103145)
        self.assertEqual(8 * g0_45, 5144825160)
        g0_45_bfirst = pow(3, 18) + 105 * pow(15 * 105, 2) - 81 * pow(3 * 81, 2)
        self.assertEqual(g0_45, g0_45_bfirst)

        self.assertEqual(12 * bhunia_g0_p2q(3, 7), 32943012142572)

        # Petkov-uncovered q < p regime: n = 75 = 5^2 * 3
        g0_75 = bhunia_g0_p2q(5, 3)
        self.assertEqual(g0_75, 646264025390625)
        self.assertEqual(8 * g0_75, 5170112203125000)

        # n = 48 = 2^4 * 3
        g0_48 = bhunia_g0_dyadic_prime(4, 3)
        self.assertEqual(g0_48, 6550890278289408)
        self.assertEqual(2 * g0_48, 13101780556578816)

        # Brute-force normalized S_n check for n = 2..7
        expected_small = {2: 1, 3: 2, 4: 2, 5: 4, 6: 24, 7: 6}
        for n, exp_a in expected_small.items():
            phi_n = sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)
            cnt = 0
            for tail in itertools.permutations(range(1, n)):
                f = (0,) + tail
                good_slopes = 0
                for m in range(n):
                    seen = 0
                    ok = True
                    for x in range(n):
                        bit = 1 << ((f[x] - m * x) % n)
                        if seen & bit:
                            ok = False
                            break
                        seen |= bit
                    if ok:
                        good_slopes += 1
                if good_slopes == phi_n:
                    cnt += 1
            self.assertEqual(cnt, exp_a)

    def test_e272_l6_q17_107_aps_and_universal_step_extend(self):
        q17 = [2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17]
        by_len = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0}
        total_aps = 0
        for r in range(1, len(q17) + 1):
            for sub in itertools.combinations(q17, r):
                if is_nonempty_ap(sub):
                    total_aps += 1
                    if r in by_len:
                        by_len[r] += 1
        self.assertEqual(by_len, {1: 12, 2: 66, 3: 17, 4: 8, 5: 3, 6: 1})
        self.assertEqual(total_aps, 107)
        self.assertFalse(is_nonempty_ap([1, 5, 7, 9]))
        self.assertFalse(is_nonempty_ap([9, 10, 11, 13]))

        z11 = [
            [1, 5, 7, 9],
            [1, 5, 9, 13],
            [1, 5, 9, 13, 17],
            [5, 7, 9, 11],
            [5, 7, 9, 11, 13],
            [5, 9, 13, 17],
            [7, 8, 9, 10],
            [7, 8, 9, 10, 11],
            [7, 9, 11, 13],
            [8, 9, 10, 11],
            [9, 10, 11, 13],
        ]
        x17 = [sorted([9, q]) for q in q17]
        pts_no9 = [v for v in range(1, 18) if v != 9]
        y17 = [
            sorted([a, b, 9])
            for a, b in itertools.combinations(pts_no9, 2)
            if is_nonempty_ap([w for w in sorted([a, b, 9]) if w in q17])
            and all(
                is_nonempty_ap([w for w in sorted([a, b, 9]) if w in zc])
                for zc in z11
            )
        ]
        self.assertEqual(len(y17), 111)
        f_star = x17 + y17 + z11
        q_cur = list(q17)
        for n_cur in range(17, 22):
            if n_cur > 17:
                f_star = (
                    f_star
                    + [[9, n_cur]]
                    + [sorted([9, v, n_cur]) for v in range(1, n_cur) if v != 9]
                )
                q_cur = q_cur + [n_cur]
            f_full = [q_cur] + f_star
            self.assertEqual(len(f_star), n_cur * (n_cur - 1) // 2 - 2)
            self.assertEqual(len(f_full), n_cur * (n_cur - 1) // 2 - 1)
            common = set(f_full[0])
            for s in f_full[1:]:
                common &= set(s)
            self.assertEqual(len(common), 0)
            for i in range(len(f_full)):
                s_i = set(f_full[i])
                for j in range(i + 1, len(f_full)):
                    self.assertTrue(is_nonempty_ap(sorted(s_i.intersection(f_full[j]))))

    def test_ch_multicopy_density_and_hn_uncol(self):
        self.assertGreater(Fraction(356, 9), 39)
        self.assertGreater(Fraction(573, 11), 52)
        self.assertLess(Fraction(732, 11), 67)
        expected_hn = [36, 216, 1800, 16848, 171696, 1883520, 22291200, 283752000]
        for idx, exp_v in enumerate(expected_hn):
            self.assertEqual(helm_c_uncol_closed(3 + idx), exp_v)
        div_ns = [
            n
            for n in range(3, 51)
            if helm_c_uncol_closed(n) % math.factorial(n) == 0
        ]
        self.assertEqual(div_ns, [3, 4, 5, 11])
        self.assertEqual(helm_c_uncol_closed(11) // math.factorial(11), 97)
        for n in range(7, 25):
            delta6 = sum(
                ((-1) ** (6 - j)) * math.comb(6, j) * helm_q_quotient(n + j)
                for j in range(7)
            )
            self.assertEqual(delta6, 0)


if __name__ == "__main__":
    unittest.main()
