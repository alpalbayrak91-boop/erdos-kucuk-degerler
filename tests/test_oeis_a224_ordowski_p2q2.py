import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "formal" / "OeisA224OrdowskiP2Q2.lean"
GEN_FILE = ROOT / "tools" / "gen_oeis_a224_p2q2_lean.py"


def a_bruteforce(n: int) -> int:
    return len({(k * k) % n for k in range(n)})


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


class TestOeisA224OrdowskiP2Q2(unittest.TestCase):
    def test_files_exist_and_zero_dollar_sign(self):
        for path in (LEAN_FILE, GEN_FILE):
            self.assertTrue(path.exists(), f"Missing {path}")
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden ASCII 36 found in {path}")

    def test_crt_formula_matches_bruteforce_squares_mod_p2q2(self):
        pairs = [(3, 5), (3, 7), (3, 11), (5, 7)]
        for p, q in pairs:
            r_p = (p * p - p + 2) // 2
            r_q = (q * q - q + 2) // 2
            A = r_p * r_q
            n = p * p * q * q
            self.assertEqual(a_bruteforce(n), A)
            self.assertNotEqual((n * n - 1) % (A * (A - 1)), 0)

    def test_no_solution_in_extended_grid_for_all_odd_p_q(self):
        for p in range(3, 100, 2):
            rp = (p * p - p + 2) // 2
            for q in range(p, 150, 2):
                rq = (q * q - q + 2) // 2
                A = rp * rq
                n = p * p * q * q
                self.assertNotEqual((n * n - 1) % (A * (A - 1)), 0, (p, q))


if __name__ == "__main__":
    unittest.main()
