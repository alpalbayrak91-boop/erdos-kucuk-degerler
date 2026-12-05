"""Exact DP verifier for simultaneous squarefree sum & difference permutations (n=1..15)."""

from __future__ import annotations
from collections import defaultdict
import unittest


def is_squarefree(m: int) -> bool:
    if m <= 0:
        return False
    d = 2
    while d * d <= m:
        if m % (d * d) == 0:
            return False
        d += 1
    return True


def count_sqfree_sum_diff_perms(n: int) -> int:
    if n == 1:
        return 1
    adj = [0] * n
    for i in range(n):
        a = i + 1
        for j in range(n):
            if i != j:
                b = j + 1
                if is_squarefree(a + b) and is_squarefree(abs(a - b)):
                    adj[i] |= 1 << j
    dp: dict[tuple[int, int], int] = {(1 << i, i): 1 for i in range(n)}
    for _ in range(1, n):
        ndp: dict[tuple[int, int], int] = defaultdict(int)
        for (mask, last), cnt in dp.items():
            rem = adj[last] & (~mask)
            while rem:
                lsb = rem & -rem
                nxt = lsb.bit_length() - 1
                ndp[(mask | lsb, nxt)] += cnt
                rem ^= lsb
        dp = ndp
    return sum(dp.values())


EXPECTED_N1_TO_15 = [
    1, 2, 2, 12, 4, 34, 24, 352, 456, 7776, 8128, 211104, 169088, 2604000, 1844462
]


class TestSqFreeSumDiffPerm(unittest.TestCase):
    def test_no_odd_odd_edges(self) -> None:
        for a in range(1, 200, 2):
            for b in range(1, 200, 2):
                if a != b:
                    self.assertFalse(is_squarefree(a + b) and is_squarefree(abs(a - b)))

    def test_exact_counts_n1_to_13(self) -> None:
        got = [count_sqfree_sum_diff_perms(n) for n in range(1, 14)]
        self.assertEqual(got, EXPECTED_N1_TO_15[:13])

    def test_exact_counts_n14_n15(self) -> None:
        self.assertEqual(count_sqfree_sum_diff_perms(14), EXPECTED_N1_TO_15[13])
        self.assertEqual(count_sqfree_sum_diff_perms(15), EXPECTED_N1_TO_15[14])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestSqFreeSumDiffPerm)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if res.wasSuccessful() else 1)
