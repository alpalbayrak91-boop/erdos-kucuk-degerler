import math
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "formal" / "OeisA224OrdowskiP2Q.lean"


def a_bruteforce(n: int) -> int:
    return len({(k * k) % n for k in range(n)})


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


class TestOeisA224OrdowskiP2Q(unittest.TestCase):
    def test_files_exist_and_zero_dollar_sign(self):
        for path in (LEAN_FILE,):
            self.assertTrue(path.exists(), f"Missing {path}")
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden ASCII 36 found in {path}")

    def test_crt_formula_matches_bruteforce_squares_mod_p2q(self):
        odd_primes = [p for p in range(3, 30, 2) if is_prime(p)]
        checked = 0
        for p in odd_primes[:5]:
            r = (p * p - p + 2) // 2
            for q in odd_primes:
                if p == q:
                    continue
                n = p * p * q
                if n > 3000:
                    continue
                s = (q + 1) // 2
                A = r * s
                self.assertEqual(a_bruteforce(n), A)
                self.assertNotEqual((n * n - 1) % (A * (A - 1)), 0)
                checked += 1
        self.assertGreaterEqual(checked, 15)

    def test_no_solution_in_extended_grid_for_all_distinct_odd_p_q(self):
        for p in range(3, 120, 2):
            r = (p * p - p + 2) // 2
            for q in range(3, 200, 2):
                if p == 3 and q == 3:
                    continue
                s = (q + 1) // 2
                A = r * s
                n = p * p * q
                self.assertNotEqual((n * n - 1) % (A * (A - 1)), 0, (p, q))

    def test_unique_degenerate_noncoprime_solution_at_3_3(self):
        # p = q = 3: A_formula = 4 * 2 = 8, N = 27, 27^2 - 1 = 728 = 13 * 56,
        # whereas actual a(27) = 11 != 8 (since gcd(3, 3) != 1).
        self.assertEqual((27 * 27 - 1) % (8 * 7), 0)
        self.assertEqual(a_bruteforce(27), 11)
        self.assertNotEqual((27 * 27 - 1) % (11 * 10), 0)


if __name__ == "__main__":
    unittest.main()
