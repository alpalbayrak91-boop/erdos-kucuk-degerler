#!/usr/bin/env python3
"""
OEIS-50631-1F9722-1 (BLG-92A807BE) — Exact Rational Generating Function,
Minimal Order-21 Recurrence, Mod-12 Quasi-Polynomial, and b-file Verifier.

Author: Alp Albayrak (Istanbul, Turkiye) / AlpLab Bulut v15 (Carbon, veira8897)
Date: 2026-12-21
"""

import argparse
import hashlib
import math
import unittest
from fractions import Fraction


def choose3(n: int) -> int:
    return math.comb(n, 3)


def d43_bao_ji(n: int) -> int:
    """Exact maximum packing number D(n, 4, 3) = A001843(n) (Bao & Ji, 2015)."""
    if n < 4:
        return 0
    inner = ((n - 1) * ((n - 2) // 2)) // 3
    if n % 6 == 0:
        inner -= 1
    return (n * inner) // 4


def a_formula(n: int) -> int:
    """a(n) = c_3(K_n^3) = C(n, 3) - 3 * D(n, 4, 3)."""
    return choose3(n) - 3 * d43_bao_ji(n)


def a_quasipoly(n: int) -> int:
    """Exact mod-12 cubic quasi-polynomial for all n >= 4 (shifted m = (n - 4) // 12)."""
    if n < 4:
        return 1 if n == 3 else 0
    m, rem = divmod(n - 4, 12)
    shifted = {
        0: (72, 54, 13, 1),
        1: (72, 90, 40, 7),
        2: (72, 90, 49, 11),
        3: (72, 126, 73, 14),
        4: (72, 126, 73, 14),
        5: (72, 162, 121, 30),
        6: (72, 162, 121, 30),
        7: (72, 198, 184, 60),
        8: (72, 198, 193, 67),
        9: (72, 234, 253, 91),
        10: (72, 234, 253, 91),
        11: (72, 270, 337, 140),
    }
    a3, a2, a1, a0 = shifted[rem]
    return ((a3 * m + a2) * m + a1) * m + a0


# Reduced rational generating function G(x) = sum_{n>=0} a(n) x^n = P_RED(x) / Q_RED(x)
# Q_RED(x) = (1 - x)(1 - x^2)(1 - x^6)(1 - x^12)
P_RED = [0, 0, 0, 1, 0, 5, 4, -3, -4, 12, 0, 9, 3, -3, -3, 11, 0, 1, 2, 3, -2]
Q_RED = [1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1, -1, 1]


def poly_trim(p):
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_gcd(a, b):
    """Exact polynomial GCD over Q[x] via Euclidean algorithm."""
    a = poly_trim([Fraction(c) for c in a])
    b = poly_trim([Fraction(c) for c in b])
    while not (len(b) == 1 and b[0] == 0):
        rem = list(a)
        db = len(b) - 1
        lb = b[-1]
        while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
            shift = len(rem) - 1 - db
            factor = rem[-1] / lb
            for i in range(db + 1):
                rem[shift + i] -= factor * b[i]
            rem = poly_trim(rem)
        a, b = b, rem
    lead = a[-1]
    return [c / lead for c in a]


def gf_series(p, q, n_max: int):
    """Power series expansion [x^0 .. x^n_max] of p(x) / q(x) with q[0] == 1."""
    out = [0] * (n_max + 1)
    for n in range(n_max + 1):
        val = p[n] if n < len(p) else 0
        for j in range(1, min(n, len(q) - 1) + 1):
            if q[j] != 0:
                val -= q[j] * out[n - j]
        out[n] = val
    return out


def generate_bfile_text(n_max: int = 1000) -> str:
    return "\n".join(f"{n} {a_formula(n)}" for n in range(1, n_max + 1)) + "\n"


class TestOEIS50631(unittest.TestCase):
    def test_first_36_terms(self):
        first36 = [a_formula(n) for n in range(1, 37)]
        expected = [
            0, 0, 1, 1, 7, 11, 14, 14, 30, 30, 60, 67,
            91, 91, 140, 140, 209, 222, 285, 285, 385, 385, 514, 530,
            650, 650, 819, 819, 1023, 1045, 1240, 1240, 1496, 1496, 1796, 1821,
        ]
        self.assertEqual(first36, expected)

    def test_gf_irreducibility_and_series_n1000(self):
        g = poly_gcd(P_RED, Q_RED)
        self.assertEqual(g, [Fraction(1)])
        series = gf_series(P_RED, Q_RED, 1000)
        for n in range(0, 1001):
            self.assertEqual(series[n], a_formula(n), f"GF mismatch at n={n}")

    def test_quasipoly_and_recurrence_n1000(self):
        vals = [a_formula(n) for n in range(0, 1001)]
        for n in range(0, 1001):
            self.assertEqual(vals[n], a_quasipoly(n), f"QP mismatch at n={n}")
        for n in range(0, 980):
            lhs = (vals[n + 21] + vals[n + 18] + vals[n + 14] + vals[n + 13] +
                   vals[n + 8] + vals[n + 7] + vals[n + 3] + vals[n])
            rhs = (vals[n + 20] + vals[n + 19] + vals[n + 15] + vals[n + 12] +
                   vals[n + 9] + vals[n + 6] + vals[n + 2] + vals[n + 1])
            self.assertEqual(lhs, rhs, f"Recurrence mismatch at n={n}")

    def test_mod6_identities(self):
        for k in range(0, 165):
            self.assertEqual(a_formula(6 * k + 1), a_formula(6 * k + 2))
            self.assertEqual(a_formula(6 * k + 3), a_formula(6 * k + 4))
            self.assertEqual(4 * a_formula(6 * k + 2), choose3(6 * k + 2))
            self.assertEqual(4 * a_formula(6 * k + 4), choose3(6 * k + 4))

    def test_packing_bound_and_partition_n1000(self):
        for n in range(0, 1001):
            self.assertLessEqual(4 * d43_bao_ji(n), choose3(n))
            self.assertEqual(a_formula(n) + 3 * d43_bao_ji(n), choose3(n))


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify OEIS-50631-1F9722-1 and emit b-file.")
    parser.add_argument("--write-bfile", type=str, default="", help="Optional output path for OEIS b-file.")
    parser.add_argument("--n-max", type=int, default=1000, help="Upper index n for b-file generation.")
    args = parser.parse_args()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOEIS50631)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful():
        return 1

    bfile_text = generate_bfile_text(args.n_max)
    bfile_sha = hashlib.sha256(bfile_text.encode("utf-8")).hexdigest()
    if args.write_bfile:
        with open(args.write_bfile, "w", encoding="utf-8") as fh:
            fh.write(bfile_text)
    print(f"VERIFIED_N=1..{args.n_max} A100={a_formula(100)} A1000={a_formula(1000)} BFILE_SHA256={bfile_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
