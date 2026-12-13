"""Compute f(pi(n)+1, n) up to n=22 with the quantifier order of Erdos #983 (Z3-free fixed-r check)."""

from itertools import combinations
from math import isqrt
import sys


def f983(n: int) -> int:
    if n < 2:
        return 0
    primes = [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]
    k = len(primes) + 1

    # A set of primes covers 1 and those integers whose prime divisors it contains.
    factors = [{p for p in primes if a % p == 0} for a in range(1, n + 1)]
    bits = [1 << i for i in range(n)]
    for r in range(len(primes) + 1):
        covers = []
        for choice in combinations(primes, r):
            selected = set(choice)
            mask = sum(bit for bit, required in zip(bits, factors) if required <= selected)
            if mask.bit_count() > r:
                covers.append(mask)
        covers.sort(key=int.bit_count, reverse=True)
        for subset in combinations(bits, k):
            a_mask = sum(subset)
            if not any((a_mask & cover).bit_count() > r for cover in covers):
                break
        else:
            return r
    raise RuntimeError("Taking all primes <= n always covers all k elements")


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    print([f983(n) for n in range(2, limit + 1)])
