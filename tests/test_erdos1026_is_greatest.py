"""Exact-arithmetic and PBT verification for Erdos Problem 1026.

Verifies:
1. Block-extremal upper-bound construction for k = 1..8 (injectivity, positivity,
   LIS = k, LDS = k, and convergence of max_mono / (sum(x) / k) -> 1).
2. Weighted Erdos-Szekeres square-packing inequality (sum x_i^2 <= A * B) and
   n * max(A, B)^2 >= (sum x_i)^2 across 500 random injective positive sequences
   plus adversarial edge cases.
"""

from fractions import Fraction
import random
import unittest


def block_extremal(k: int, M: Fraction) -> list[Fraction]:
    return [M + Fraction((i // k) * k + (k - 1 - (i % k))) for i in range(k * k)]


def dp_monotone_sums(x: list[Fraction]) -> tuple[list[Fraction], list[Fraction], list[int], list[int]]:
    n = len(x)
    a = [Fraction(0)] * n
    b = [Fraction(0)] * n
    lis = [1] * n
    lds = [1] * n
    for i in range(n):
        best_a = x[i]
        best_b = x[i]
        best_lis = 1
        best_lds = 1
        for j in range(i):
            if x[j] < x[i]:
                if a[j] + x[i] > best_a:
                    best_a = a[j] + x[i]
                if lis[j] + 1 > best_lis:
                    best_lis = lis[j] + 1
            elif x[j] > x[i]:
                if b[j] + x[i] > best_b:
                    best_b = b[j] + x[i]
                if lds[j] + 1 > best_lds:
                    best_lds = lds[j] + 1
        a[i] = best_a
        b[i] = best_b
        lis[i] = best_lis
        lds[i] = best_lds
    return a, b, lis, lds


class TestErdos1026IsGreatest(unittest.TestCase):
    def test_block_extremal_upper_bound(self) -> None:
        for k in range(1, 9):
            M = Fraction(k ** 4)
            x = block_extremal(k, M)
            self.assertEqual(len(x), k * k)
            self.assertEqual(len(set(x)), k * k)
            self.assertTrue(all(v > 0 for v in x))
            a, b, lis, lds = dp_monotone_sums(x)
            self.assertEqual(max(lis), k)
            self.assertEqual(max(lds), k)
            max_mono = max(max(a), max(b))
            total = sum(x)
            # Exact closed-form upper bound: max_mono <= k * (M + k^2)
            self.assertLessEqual(max_mono, k * (M + Fraction(k * k)))
            # Ratio approaches 1 as M grows
            ratio = max_mono / (total / k)
            self.assertGreaterEqual(ratio, Fraction(1))
            if k >= 2:
                expected_gap = Fraction(k * (k - 1), 2 * int(M) + k * k - 1)
                self.assertEqual(ratio - 1, expected_gap)

    def test_weighted_erdos_szekeres_square_packing_pbt(self) -> None:
        rng = random.Random(20261205)
        for trial in range(500):
            n = rng.randint(1, 20)
            denom = rng.choice([1, 7, 13, 100])
            vals = rng.sample(range(1, 5000), n)
            x = [Fraction(v, denom) for v in vals]
            self._assert_packing_invariants(x)

    def test_adversarial_sequences(self) -> None:
        cases = [
            [Fraction(2 ** i) for i in range(15)],
            [Fraction(2 ** (14 - i)) for i in range(15)],
            [Fraction(1, 10 ** i) for i in range(10)],
            [Fraction(i + 1) for i in range(20)],
            [Fraction(20 - i) for i in range(20)],
            block_extremal(4, Fraction(10 ** 6)),
            [Fraction(1) + Fraction((i // 4) * 4 + (3 - i % 4), 10 ** 12) for i in range(16)],
        ]
        for x in cases:
            self._assert_packing_invariants(x)

    def _assert_packing_invariants(self, x: list[Fraction]) -> None:
        n = len(x)
        a, b, _, _ = dp_monotone_sums(x)
        A = max(a)
        B = max(b)
        for i in range(n):
            self.assertGreaterEqual(a[i] - x[i], 0)
            self.assertGreaterEqual(b[i] - x[i], 0)
            for j in range(i + 1, n):
                disj = (
                    a[i] <= a[j] - x[j]
                    or a[j] <= a[i] - x[i]
                    or b[i] <= b[j] - x[j]
                    or b[j] <= b[i] - x[i]
                )
                self.assertTrue(disj)
        sum_sq = sum(v * v for v in x)
        self.assertLessEqual(sum_sq, A * B)
        M = max(A, B)
        total = sum(x)
        self.assertGreaterEqual(n * M * M, total * total)


if __name__ == "__main__":
    unittest.main()
