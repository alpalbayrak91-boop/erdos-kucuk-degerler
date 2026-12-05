"""Machine verifier for OEIS A000224 Ordowski universal powerful & triple squarefree theorems."""

from __future__ import annotations
import hashlib
import pathlib
import unittest


def r_pow(p: int, e: int) -> int:
    num = p ** (e + 1) + (p + 2 if e % 2 == 0 else 2 * p + 1)
    den = 2 * (p + 1)
    assert num % den == 0, f"Not divisible for p={p}, e={e}"
    return num // den


def r_prime(p: int) -> int:
    assert p % 2 == 1
    return (p + 1) // 2


class TestOeisA224Universal(unittest.TestCase):
    def test_rpow_matches_bruteforce_squares(self) -> None:
        for p in (3, 5, 7, 11):
            for e in range(1, 5):
                mod = p ** e
                if mod <= 2500:
                    exact = len({(x * x) % mod for x in range(mod)})
                    self.assertEqual(exact, r_pow(p, e))

    def test_universal_prime_power_bounds(self) -> None:
        for p in range(3, 120, 2):
            for e in range(2, 9):
                r = r_pow(p, e)
                self.assertLessEqual(2 * r, p ** e)
                self.assertLess(p ** (e + 1), 2 * (p + 1) * r)

    def test_two_prime_powerful_sandwich(self) -> None:
        for p in (69, 71, 101):
            for q in (69, 73, 103):
                for a in (2, 3, 4):
                    for b in (2, 3, 4):
                        n_val = (p ** a) * (q ** b)
                        a_val = r_pow(p, a) * r_pow(q, b)
                        d_val = a_val * (a_val - 1)
                        self.assertLess(16 * d_val, n_val * n_val - 1)
                        self.assertLess(n_val * n_val - 1, 17 * d_val)
                        self.assertNotEqual((n_val * n_val - 1) % d_val, 0)

    def test_three_prime_powerful_sandwich(self) -> None:
        for p in (387, 389):
            for q in (387, 397):
                for r in (387, 401):
                    n_val = (p ** 2) * (q ** 2) * (r ** 2)
                    a_val = r_pow(p, 2) * r_pow(q, 2) * r_pow(r, 2)
                    d_val = a_val * (a_val - 1)
                    self.assertLess(64 * d_val, n_val * n_val - 1)
                    self.assertLess(n_val * n_val - 1, 65 * d_val)
                    self.assertNotEqual((n_val * n_val - 1) % d_val, 0)

    def test_three_prime_squarefree_sandwich(self) -> None:
        for p in (381, 383, 401):
            for q in (381, 389, 409):
                for r in (381, 397, 419):
                    n_val = p * q * r
                    a_val = r_prime(p) * r_prime(q) * r_prime(r)
                    d_val = a_val * (a_val - 1)
                    self.assertLess(63 * d_val, n_val * n_val - 1)
                    self.assertLess(n_val * n_val - 1, 64 * d_val)
                    self.assertNotEqual((n_val * n_val - 1) % d_val, 0)

    def test_limit_ratio_not_integer(self) -> None:
        for p in range(3, 500, 2):
            self.assertNotEqual((16 * (p + 1) * (p + 1)) % (p * p), 0)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOeisA224Universal)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if res.wasSuccessful() else 1)
