"""Unit tests for Peter Bala's general OEIS A211417 supercongruence, p-adic valuation boost,
and the 4 FormalConjectures OEIS files (A211417, A211420, A237271, A189286).

Strict hygiene: zero ASCII 36 characters in source and verified Lean module.
"""
from __future__ import annotations

import math
import pathlib
import re
import unittest
from fractions import Fraction


def a211417(n: int) -> int:
    num = math.factorial(30 * n) * math.factorial(n)
    den = math.factorial(15 * n) * math.factorial(10 * n) * math.factorial(6 * n)
    q, r = divmod(num, den)
    if r != 0:
        raise AssertionError(f"a211417({n}) is not integral")
    return q


def non_mult_prod(p: int, n_blocks: int) -> int:
    prod = 1
    for x in range(1, n_blocks * p):
        if x % p != 0:
            prod *= x
    return prod


def padic_val(x: int, p: int) -> int:
    if x == 0:
        raise ValueError("padic_val(0) is infinite")
    x = abs(x)
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def a211420(n: int) -> int:
    num = math.factorial(8 * n) * math.factorial(n)
    den = math.factorial(4 * n) * math.factorial(3 * n) * math.factorial(2 * n)
    q, r = divmod(num, den)
    if r != 0:
        raise AssertionError(f"a211420({n}) is not integral")
    return q


def a237271(n: int) -> int:
    divs = [d for d in range(1, n + 1) if n % d == 0]
    jumps = sum(1 for x, y in zip(divs, divs[1:]) if y > 2 * x)
    return 1 + jumps


def a189286(n: int) -> Fraction:
    def t_term(k: int) -> int:
        return math.comb(6 * k, 3 * k) * math.comb(3 * k, k)

    num = sum(t_term(k) * t_term(n - k) for k in range(n + 1))
    den = (2 * n - 1) * math.comb(3 * n, n)
    return Fraction(num, den)


class TestOeisA211417BalaAndFc4Files(unittest.TestCase):
    def test_01_a211417_initial_values_and_six_divisibility_theorems(self) -> None:
        self.assertEqual(a211417(0), 1)
        self.assertEqual(a211417(1), 77636318760)
        self.assertEqual(a211417(2), 53837289804317953893960)
        self.assertEqual(a211417(3), 43880754270176401422739454033276880)
        self.assertEqual(a211417(4), 38113558705192522309151157825210540422513019720)

        for n in range(0, 35):
            val = a211417(n)
            self.assertEqual(val % abs(30 * n - 1), 0)
            self.assertEqual((7 * val) % (2 * n + 1), 0)
            self.assertEqual(val % (3 * n + 1), 0)
            self.assertEqual(val % (5 * n + 1), 0)
            self.assertEqual((42 * val) % ((2 * n + 1) * (3 * n + 1) * (5 * n + 1)), 0)

    def test_02_coprime_factorial_step_identity_and_block_power_law(self) -> None:
        for p in (5, 7, 11):
            for k in (1, 2):
                mod = p ** (3 * k)
                b0 = non_mult_prod(p, p ** (k - 1))
                self.assertEqual(math.gcd(b0, p), 1)
                for c in (0, 1, 6, 10, 15, 30):
                    lhs = non_mult_prod(p, c * (p ** (k - 1))) % mod
                    rhs = pow(b0, c, mod)
                    self.assertEqual(lhs, rhs)
            for m in range(0, 12):
                lhs = (
                    non_mult_prod(p, 15 * m)
                    * non_mult_prod(p, 10 * m)
                    * non_mult_prod(p, 6 * m)
                    * a211417(m * p)
                )
                rhs = non_mult_prod(p, 30 * m) * non_mult_prod(p, m) * a211417(m)
                self.assertEqual(lhs, rhs)

    def test_03_bala_general_supercongruence_including_nonunit_binomial_obstructions(self) -> None:
        obstruction_witnesses = [
            (5, 9),
            (5, 21),
            (7, 4),
            (7, 18),
            (11, 2),
            (11, 21),
            (13, 5),
        ]
        for p, n in obstruction_witnesses:
            self.assertGreaterEqual(padic_val(math.comb(6 * n, n), p), 1)
            diff = a211417(n * p) - a211417(n)
            self.assertEqual(diff % (p ** 3), 0)

        for p in (5, 7, 11):
            for n in range(0, 14):
                diff1 = a211417(n * p) - a211417(n)
                self.assertEqual(diff1 % (p ** 3), 0)
            for n in (0, 1, 2, 4):
                diff2 = a211417(n * (p ** 2)) - a211417(n * p)
                self.assertEqual(diff2 % (p ** 6), 0)

    def test_04_bala_padic_boost_supercongruence(self) -> None:
        cases = [
            (1, 1, 5, 1),
            (2, 1, 5, 1),
            (1, 1, 7, 1),
            (2, 1, 11, 1),
        ]
        for m, e, p, k in cases:
            n = m * (p ** e)
            diff = a211417(n * (p ** k)) - a211417(n * (p ** (k - 1)))
            modulus = p ** (3 * (k + e))
            self.assertEqual(diff % modulus, 0)

    def test_05_other_three_fc_oeis_sequences_exact_parity(self) -> None:
        # A211420
        self.assertEqual([a211420(i) for i in range(5)], [1, 140, 60060, 29745716, 15628090140])
        for n in range(25):
            val = a211420(n)
            self.assertEqual((35 * val) % (n + 1), 0)
            self.assertEqual((3 * val) % (2 * n + 1), 0)
            self.assertEqual((5 * val) % (3 * n + 1), 0)
            self.assertEqual(val % abs(8 * n - 1), 0)

        # A237271
        self.assertEqual([a237271(i) for i in range(1, 6)], [1, 1, 2, 1, 2])
        for n in range(1, 25):
            self.assertEqual(a237271(n * n) % 2, 1)
            self.assertEqual(a237271(n * (2 * n - 1)) % 2, 1)
        for p in (3, 5, 7, 11):
            for k in (1, 2, 3):
                self.assertEqual(a237271(p ** k), k + 1)
        for carm in (561, 1105, 1729, 2465, 2821):
            self.assertGreaterEqual(a237271(carm), 3)

        # A189286
        self.assertEqual(
            [a189286(i) for i in range(5)],
            [Fraction(-1), Fraction(40), Fraction(696), Fraction(23408), Fraction(969496)],
        )
        for n in range(1, 21):
            q = a189286(n)
            self.assertEqual(q.denominator, 1)
            v = q.numerator
            self.assertEqual(v % 8, 0)
            is_pow2 = (n & (n - 1)) == 0
            self.assertEqual(((v // 8) % 2 == 1), is_pow2)

    def test_06_lean_module_and_test_zero_ascii36_and_zero_sorry_decide(self) -> None:
        self_text = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertEqual(self_text.count(chr(36)), 0)

        candidates = [
            pathlib.Path(__file__).resolve().parent.parent / "formal" / "OeisA211417GeneralBalaSupercongruence.lean",
            pathlib.Path(__file__).resolve().parent / "OeisA211417GeneralBalaSupercongruence.lean",
        ]
        lean_path = next((p for p in candidates if p.is_file()), None)
        self.assertIsNotNone(lean_path, "OeisA211417GeneralBalaSupercongruence.lean not found")
        assert lean_path is not None
        lean_text = lean_path.read_text(encoding="utf-8")
        self.assertEqual(lean_text.count(chr(36)), 0)

        stripped = re.sub(r"/-[\s\S]*?-/", "", lean_text)
        stripped = re.sub(r"--.*", "", stripped)
        self.assertEqual(len(re.findall(r"\bsorry\b", stripped)), 0)
        self.assertEqual(len(re.findall(r"\bdecide\b", stripped)), 0)
        self.assertEqual(len(re.findall(r"\bnative_decide\b", stripped)), 0)

        for thm in (
            "a_den_dvd_num",
            "kazandzidis_supercongruence",
            "nonMultProd_mul_pow_congr",
            "a_mul_prime_nonMultProd_rel",
            "bala_general_supercongruence",
            "bala_padic_boost_supercongruence",
            "supercongruence",
        ):
            self.assertRegex(stripped, rf"\btheorem\s+{thm}\b")


if __name__ == "__main__":
    unittest.main()
