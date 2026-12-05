import hashlib
import math
import pathlib
import unittest


def num_divisors(x: int) -> int:
    c = 0
    r = math.isqrt(x)
    for i in range(1, r + 1):
        if x % i == 0:
            c += 2 if i * i != x else 1
    return c


def max_divisors_sq(n: int) -> int:
    return max(num_divisors(d) for d in range(1, n * n + 1))


def sumset(a_set: set[int]) -> set[int]:
    return {x + y for x in a_set for y in a_set}


class TestGreen61ErdosNewman(unittest.TestCase):
    def test_sq_diff_divisor_lemma(self) -> None:
        n = 50
        counts: dict[int, int] = {}
        for x in range(1, n + 1):
            for y in range(x + 1, n + 1):
                d = y * y - x * x
                counts[d] = counts.get(d, 0) + 1
        for d, cnt in counts.items():
            self.assertLessEqual(2 * cnt, num_divisors(d))

    def test_upper_constructions_and_bounds(self) -> None:
        for n in range(1, 41):
            squares = {k * k for k in range(1, n + 1)}
            a_triv = {0} | squares
            self.assertTrue(squares.issubset(sumset(a_triv)))
            self.assertLessEqual(len(a_triv), n + 1)
            self.assertGreaterEqual(len(a_triv), 2)
            self.assertLessEqual(2 * n, len(a_triv) * (len(a_triv) + 1))
            dn = max_divisors_sq(n)
            k = len(a_triv)
            self.assertLessEqual(2 * n * n, k * k * (k - 1) * dn + 2 * k * n)
            self.assertTrue(n <= 2 * k or n * n <= (k ** 3) * dn)

            if n >= 4:
                a_imp = {0, 1, 4, 8} | {j * j for j in range(5, n + 1)}
                self.assertTrue(squares.issubset(sumset(a_imp)))
                self.assertLessEqual(len(a_imp), n)
                ki = len(a_imp)
                self.assertLessEqual(2 * n * n, ki * ki * (ki - 1) * dn + 2 * ki * n)
                self.assertTrue(n <= 2 * ki or n * n <= (ki ** 3) * dn)

    def test_lean_file_hygiene(self) -> None:
        lean_path = pathlib.Path("formal/Green61ErdosNewmanLower.lean")
        if not lean_path.exists():
            self.skipTest("Lean file not in current working directory")
        text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn(chr(36), text)
        self.assertIn("theorem green_61_erdos_newman_divisor_bound", text)
        self.assertIn("theorem green_61_erdos_newman_dichotomy", text)
        self.assertIn("theorem two_mul_card_sq_diff_le_divisors", text)


if __name__ == "__main__":
    unittest.main()
