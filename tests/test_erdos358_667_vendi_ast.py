import ast
import itertools
import math
import unittest


def odd_divisors(n):
    return [d for d in range(1, n + 1, 2) if n % d == 0]


def interval_reps(n):
    reps = []
    for u in range(1, n + 1):
        s = 0
        for v in range(u, n + 1):
            s += v
            if s == n:
                reps.append((u, v))
                break
            if s > n:
                break
    return reps


def uv_to_d(u, v):
    a, b = v - u + 1, u + v
    return a if (a & 1) else b


def d_to_uv(n, d):
    q = n // d
    a, b = (d, 2 * q) if d < 2 * q else (2 * q, d)
    return (b - a + 1) // 2, (a + b - 1) // 2


class TestErdos358And667(unittest.TestCase):
    def test_erdos358_sylvester_bijection_1_to_300(self):
        for n in range(1, 301):
            reps = interval_reps(n)
            odds = odd_divisors(n)
            self.assertEqual(len(reps), len(odds))
            self.assertEqual(sorted(uv_to_d(u, v) for u, v in reps), odds)
            self.assertEqual(sorted(d_to_uv(n, d) for d in odds), sorted(reps))

    def test_erdos667_endpoint_complement_degree_and_clique(self):
        for p in (3, 4):
            q_end = math.comb(p - 1, 2) + 1
            for n in range(p, 6):
                edges = list(itertools.combinations(range(n), 2))
                for mask in range(1 << len(edges)):
                    adj = [0] * n
                    for idx, (u, v) in enumerate(edges):
                        if (mask >> idx) & 1:
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
                    ok = True
                    for sub in itertools.combinations(range(n), p):
                        e_cnt = sum(
                            1
                            for i in range(p)
                            for j in range(i + 1, p)
                            if (adj[sub[i]] >> sub[j]) & 1
                        )
                        if e_cnt < q_end:
                            ok = False
                            break
                    if ok:
                        for v in range(n):
                            comp_deg = (n - 1) - bin(adj[v]).count("1")
                            self.assertLessEqual(comp_deg, p - 2)
                        need = (n + p - 2) // (p - 1)
                        found = any(
                            all((adj[sub[i]] >> sub[j]) & 1 for i in range(need) for j in range(i + 1, need))
                            for sub in itertools.combinations(range(n), need)
                        )
                        self.assertTrue(found)


if __name__ == "__main__":
    unittest.main()
