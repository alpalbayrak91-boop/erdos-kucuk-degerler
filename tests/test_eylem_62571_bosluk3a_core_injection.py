import unittest
from itertools import combinations
from math import gcd


def is_nonempty_ap(s):
    arr = sorted(s)
    if len(arr) == 0:
        return False
    if len(arr) <= 2:
        return True
    d = arr[1] - arr[0]
    return all(arr[i + 1] - arr[i] == d for i in range(len(arr) - 1))


def is_good_pair(x, u, v):
    return is_nonempty_ap([x, u, v])


class TestEylem62571Bosluk3aCoreInjection(unittest.TestCase):
    def test_bosluk2_m2_eps0_counterexample(self):
        A = {-3, -2, -1, 0, 1, 2, 3}
        rem = A - {0, -2, 2}
        self.assertEqual(sorted(rem), [-3, -1, 1, 3])
        self.assertTrue(is_nonempty_ap(rem))

    def test_bosluk3a_naive_hgap3_counterexamples_n5_to_n16(self):
        for N in range(5, 17):
            x, y = 1, 3
            P, S = 1, 1
            F_y = [
                frozenset(range(2 + p, N - s + 1))
                for p in range(P + 1)
                for s in range(S + 1)
            ]
            F_xy = [frozenset({1, y}), frozenset(range(1, N + 1))]
            F_x = [frozenset({1, 4})]
            F = F_xy + F_x + F_y
            self.assertEqual(len(set(F)), len(F))
            self.assertEqual(len(frozenset.intersection(*F)), 0)
            for A, B in combinations(F, 2):
                self.assertTrue(is_nonempty_ap(A & B))
            U = set(range(1, N + 1)) - {x, y}
            m_y = len(U - set(frozenset.intersection(*F_y)))
            self.assertEqual(m_y, 2)
            Q_Fy = {
                (u, v)
                for B in F_y
                for u, v in combinations(sorted(U - set(B)), 2)
            }
            K_x = {
                (u, v)
                for u, v in combinations(range(2, N + 1), 2)
                if not is_good_pair(1, u, v)
            }
            Q_minus_K = Q_Fy - K_x
            self.assertEqual(len(F_y), 4)
            self.assertEqual(len(Q_minus_K), 0)
            self.assertGreater(len(F_y), 1 + m_y + len(Q_minus_K))

    def test_bosluk3a_m4_small_my_counterexample_n12(self):
        N, x, y, P, S = 12, 1, 6, 2, 2
        self.assertLessEqual(2 * (P + S) + 4, N)
        F_y = [
            frozenset(range(2 + p, N - s + 1))
            for p in range(P + 1)
            for s in range(S + 1)
        ]
        F_xy = [frozenset({1, y}), frozenset(range(1, N + 1))]
        F_x = [frozenset({1, 4, 7})]
        F = F_xy + F_x + F_y
        self.assertEqual(len(frozenset.intersection(*F)), 0)
        for A, B in combinations(F, 2):
            self.assertTrue(is_nonempty_ap(A & B))
        U = set(range(1, N + 1)) - {x, y}
        m_y = len(U - set(frozenset.intersection(*F_y)))
        self.assertEqual(m_y, 4)
        Q_Fy = {
            (u, v)
            for B in F_y
            for u, v in combinations(sorted(U - set(B)), 2)
        }
        K_x = {
            (u, v)
            for u, v in combinations(range(2, N + 1), 2)
            if not is_good_pair(1, u, v)
        }
        Q_minus_K = Q_Fy - K_x
        self.assertEqual(sorted(Q_minus_K), [(2, 3)])
        self.assertEqual(len(F_y), 9)
        self.assertEqual(1 + m_y + len(Q_minus_K), 6)
        self.assertGreater(len(F_y), 1 + m_y + len(Q_minus_K))

    def test_bosluk3a_core_protected_ap_injection_exact_n4_to_n35(self):
        checked = 0
        for N in range(4, 36):
            max_my = (N - 4) // 2
            for P in range(0, max_my + 1):
                for S in range(0, max_my - P + 1):
                    core_lo = 2 + P
                    core_hi = N - S
                    for d in range(1, (N - 1) // 3 + 1):
                        for R in range(3, (N - 1) // d + 1):
                            hits = [
                                r for r in range(3, R + 1) if 1 + r * d >= core_lo
                            ]
                            if not hits:
                                continue
                            checked += 1
                            if 2 + P <= 1 + d:
                                imgs = [(1, r) for r in hits]
                            else:
                                suf = [r for r in hits if 1 + r * d > core_hi]
                                sd = len(suf)
                                imgs = [
                                    (1, r) if 1 + r * d <= core_hi else (r - sd, r - sd + 1)
                                    for r in hits
                                ]
                            self.assertEqual(len(set(imgs)), len(imgs))
                            for i, j in imgs:
                                self.assertGreaterEqual(i, 1)
                                self.assertLess(i, j)
                                self.assertLessEqual(j, R)
                                self.assertEqual(gcd(i, j), 1)
                                self.assertNotEqual((i, j), (1, 2))
                                vi = 1 + i * d
                                vj = 1 + j * d
                                self.assertTrue(
                                    (core_lo <= vi <= core_hi)
                                    or (core_lo <= vj <= core_hi),
                                )
        self.assertGreater(checked, 10000)


if __name__ == "__main__":
    unittest.main(verbosity=2)
