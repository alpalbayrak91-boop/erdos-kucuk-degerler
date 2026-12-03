import hashlib
import math
import pathlib
import unittest


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for i in range(2, math.isqrt(n) + 1):
        if n % i == 0:
            return False
    return True


def primitive_root(p: int) -> int:
    phi = p - 1
    factors = set()
    tmp = phi
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            factors.add(d)
            tmp //= d
        d += 1
    if tmp > 1:
        factors.add(tmp)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise ValueError(f'No primitive root for {p}')


def ruzsa_sidon_zmod(p: int):
    g = primitive_root(p)
    M = p * (p - 1)
    R = set()
    for k in range(p - 1):
        gk = pow(g, k, p)
        x = (p * k - (p - 1) * gk) % M
        assert x % p == gk and x % (p - 1) == k
        R.add(x)
    return R, M


def is_sidon_nat(A):
    arr = sorted(A)
    sums = set()
    for i, a in enumerate(arr):
        for b in arr[i:]:
            s = a + b
            if s in sums:
                return False
            sums.add(s)
    return True


def construct_sidon_lower_bound(N: int):
    assert N >= 1
    if N <= 3:
        return {1}
    if N <= 15:
        return {1, 2}
    m = math.isqrt(N)
    p = next(q for q in range(m + 1, 2 * m + 1) if is_prime(q))
    R, M = ruzsa_sidon_zmod(p)
    if M <= N:
        return {x + 1 for x in R}
    best = set()
    for t in range(M):
        cand = {n for n in range(1, N + 1) if (n - t) % M in R}
        if len(cand) > len(best):
            best = cand
    return best


class TestErdos44SidonLowerBound(unittest.TestCase):
    def test_ruzsa_zmod_sidon_primes(self):
        for p in [3, 5, 7, 11, 13, 17, 19, 23]:
            R, M = ruzsa_sidon_zmod(p)
            self.assertEqual(len(R), p - 1)
            seen = set()
            arr = sorted(R)
            for i, a in enumerate(arr):
                for b in arr[i:]:
                    s = (a + b) % M
                    self.assertNotIn(s, seen)
                    seen.add(s)

    def test_lower_bound_1_to_300(self):
        for N in range(1, 301):
            A = construct_sidon_lower_bound(N)
            self.assertTrue(all(1 <= x <= N for x in A))
            self.assertTrue(is_sidon_nat(A))
            self.assertGreaterEqual(len(A), math.sqrt(N) / 2.0 - 1e-12)

    def test_lean_file_hygiene(self):
        p = pathlib.Path('formal/Erdos44SidonSetLowerBound.lean')
        if p.exists():
            txt = p.read_text(encoding='utf-8')
            self.assertNotIn('sorry', txt.split('#print axioms')[0])
            self.assertNotIn('axiom ', txt)
            self.assertIn('theorem sidon_set_lower_bound', txt)


if __name__ == '__main__':
    unittest.main()
