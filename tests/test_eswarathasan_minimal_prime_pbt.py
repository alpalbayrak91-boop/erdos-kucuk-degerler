"""Independent PBT and boundary/counterexample verification for:
1. FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean
   - harmonicNumDivisibleSet_two_empty
   - eswarathasan_levine_three_elements_subset
2. FormalConjectures/Wikipedia/MinimalPrime.lean
   - minimal_primes_finite_in_every_base
"""

from fractions import Fraction
import math
import pytest


def v_p(n: int, p: int) -> int:
    assert n != 0 and p >= 2
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def harmonic_prefix(limit: int) -> list[Fraction]:
    out = [Fraction(0, 1)]
    acc = Fraction(0, 1)
    for k in range(1, limit + 1):
        acc += Fraction(1, k)
        out.append(acc)
    return out


def nat_digits(b: int, n: int) -> list[int]:
    """Canonical little-endian base-b digits matching Mathlib Nat.digits."""
    if b <= 1 or n == 0:
        return []
    out = []
    while n > 0:
        out.append(n % b)
        n //= b
    return out


def of_digits(b: int, digits: list[int]) -> int:
    val = 0
    for d in reversed(digits):
        val = val * b + d
    return val


def is_sublist(a: list[int], b: list[int]) -> bool:
    it = iter(b)
    return all(x in it for x in a)


def minimal_primes_up_to(b: int, limit: int) -> list[int]:
    if b < 2:
        return []
    found: list[tuple[int, list[int]]] = []
    for n in range(2, limit + 1):
        if not is_prime(n):
            continue
        d = nat_digits(b, n)
        if any(is_sublist(prev_d, d) for _, prev_d in found):
            continue
        found.append((n, d))
    return [p for p, _ in found]


def test_harmonic_num_divisible_set_two_empty_and_2adic():
    hs = harmonic_prefix(200)
    for n in range(1, 201):
        h = hs[n]
        assert h.numerator % 2 == 1
        assert v_p(h.numerator, 2) == 0
        assert v_p(h.denominator, 2) == int(math.log2(n))


def test_eswarathasan_levine_three_elements_subset_and_wolstenholme():
    primes = [p for p in range(5, 32) if is_prime(p)]
    assert primes == [5, 7, 11, 13, 17, 19, 23, 29, 31]
    hs = harmonic_prefix(31 * 31)
    for p in primes:
        h1 = hs[p - 1]
        h2 = hs[p * p - p]
        h3 = hs[p * p - 1]
        assert h1.numerator % (p * p) == 0
        assert h1.denominator % p != 0
        assert h2.numerator % p == 0
        assert h2.denominator % p != 0
        assert h3.numerator % p == 0
        assert h3.denominator % p != 0


def test_eswarathasan_levine_p3_boundary_sharpness():
    hs = harmonic_prefix(30)
    assert hs[2] == Fraction(3, 2) and hs[2].numerator % 3 == 0
    assert hs[6] == Fraction(49, 20) and hs[6].numerator % 3 != 0
    assert hs[8] == Fraction(761, 280) and hs[8].numerator % 3 != 0
    j3 = [n for n in range(1, 31) if hs[n].numerator % 3 == 0]
    assert j3 == [2, 7, 22]


def test_nat_digits_roundtrip_and_sublist_order():
    for b in [2, 3, 5, 10, 17]:
        for n in [0, 1, 2, 7, 13, 23, 37, 101, 561]:
            d = nat_digits(b, n)
            assert of_digits(b, d) == n
            assert all(0 <= x < b for x in d)
            assert is_sublist(d, d)


def test_minimal_primes_boundary_bases_0_1():
    assert minimal_primes_up_to(0, 500) == []
    assert minimal_primes_up_to(1, 500) == []


@pytest.mark.parametrize(
    'base,expected',
    [
        (2, [2, 3]),
        (3, [2, 3, 13]),
        (4, [2, 3, 5]),
        (5, [2, 3, 5, 31, 101, 109, 1249, 3121]),
        (6, [2, 3, 5, 7, 1009, 1033, 5209]),
    ],
)
def test_minimal_primes_bases_2_to_6_and_antichain(base: int, expected: list[int]):
    mp = minimal_primes_up_to(base, 20000)
    assert mp == expected
    digs = [nat_digits(base, p) for p in mp]
    for i in range(len(digs)):
        for j in range(len(digs)):
            if i != j:
                assert not is_sublist(digs[i], digs[j])


def test_minimal_primes_base_10_examples():
    assert is_sublist(nat_digits(10, 3), nat_digits(10, 23))
    assert is_sublist(nat_digits(10, 7), nat_digits(10, 37))
    assert 2 in minimal_primes_up_to(10, 100)
    assert 23 not in minimal_primes_up_to(10, 100)
    assert 37 not in minimal_primes_up_to(10, 100)
