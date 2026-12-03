import math
import unittest


def divisors(n: int) -> list[int]:
    divs: list[int] = []
    for i in range(1, math.isqrt(n) + 1):
        if n % i == 0:
            divs.append(i)
            if i * i != n:
                divs.append(n // i)
    return sorted(divs)


def G(n: int) -> float:
    d = divisors(n)
    return sum(d[i] / d[i + 1] for i in range(len(d) - 1))


class TestErdos673TaoBoundAudit(unittest.TestCase):
    def test_tao_bound_exhaustive_up_to_2000(self) -> None:
        pairs = 0
        for n in range(1, 2001):
            d = divisors(n)
            tau_n = len(d)
            gn = G(n)
            self.assertLessEqual(gn, tau_n - 1 + 1e-12)
            self.assertLessEqual(gn, tau_n + 1e-12)
            for m in d:
                if m <= 1:
                    continue
                pairs += 1
                tau_nm = len(divisors(n // m))
                self.assertGreaterEqual(gn + 1e-12, tau_nm / m)
        self.assertEqual(pairs, 13518)

    def test_prime_power_lower_bound_tightness(self) -> None:
        for p in (2, 3, 5, 7, 11):
            for k in (1, 2, 3, 4):
                n = p ** k
                expected = len(divisors(n // p)) / p
                self.assertAlmostEqual(G(n), expected, places=12)

    def test_m_eq_1_counterexamples_require_hm(self) -> None:
        # Confirms why hm : 1 < m is strictly necessary (upstream PR #6492)
        self.assertLess(G(1), len(divisors(1)) / 1)
        self.assertLess(G(2), len(divisors(2)) / 1)
        self.assertLess(G(6), len(divisors(6)) / 1)


if __name__ == "__main__":
    unittest.main()
