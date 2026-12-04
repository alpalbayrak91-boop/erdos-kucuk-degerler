"""Independent numerical & structural verification tests for Erdos #1189 Simpson bound."""

import math
import random
import unittest
from pathlib import Path


def uncovered_count(cs, L):
    return sum(1 for z in range(L) if all((z - a) % m != 0 for a, m in cs))


class TestErdos1189Simpson(unittest.TestCase):
    def test_tight_powers_of_two(self):
        for r in range(1, 9):
            cs = [(2 ** (i - 1), 2 ** i) for i in range(1, r + 1)]
            L = 2 ** r
            cnt = uncovered_count(cs, L)
            self.assertEqual(cnt, 1)
            self.assertEqual(L, (2 ** r) * cnt)

    def test_erdos_1980_divisors_of_12(self):
        cov12 = [(0, 2), (0, 3), (1, 4), (1, 6), (11, 12)]
        self.assertTrue(all(any((z - a) % m == 0 for a, m in cov12) for z in range(12)))
        for idx, (_, n) in enumerate(cov12):
            sub = cov12[:idx] + cov12[idx + 1:]
            cnt = uncovered_count(sub, 12)
            self.assertGreater(cnt, 0)
            self.assertLessEqual(12, (2 ** len(sub)) * cnt)
            self.assertLessEqual(n, 2 ** (len(cov12) - 1))

    def test_random_congruence_systems(self):
        rng = random.Random(20261204)
        nonempty = 0
        for _ in range(500):
            k = rng.randint(1, 6)
            cs = [(rng.randint(-20, 20), rng.randint(2, 12)) for _ in range(k)]
            L = 1
            for _, m in cs:
                L = math.lcm(L, m)
            cnt = uncovered_count(cs, L)
            if cnt > 0:
                nonempty += 1
                self.assertLessEqual(L, (2 ** k) * cnt)
        self.assertGreater(nonempty, 400)

    def test_lean_file_hygiene(self):
        lean_path = Path(__file__).resolve().parent.parent / "formal" / "Erdos1189Simpson.lean"
        if lean_path.exists():
            text = lean_path.read_text(encoding="utf-8")
            self.assertIn("theorem erdos_1189.variants.simpson", text)
            self.assertNotIn("sorry", text)
            self.assertNotIn("native_decide", text)
            self.assertNotIn("axiom ", text)


if __name__ == "__main__":
    unittest.main()
