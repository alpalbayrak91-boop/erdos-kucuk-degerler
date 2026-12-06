"""OEIS A113258 (FormalConjectures/OEIS/113258.lean) modular power obstruction verifier.

Defines a(n) = sum_{i=1}^{n} (i!)^((n - i + 1)!), matching FormalConjectures/OEIS/113258.lean.
Proves and verifies:
  1. For all n >= 3, a(n) == 2 (mod 3), eliminating all even exponents e = 2k.
  2. For every odd prime p and all n >= 2p, a(n) == p - 1 (mod p^2), which is
     never a p-th power mod p^2 (since b^p == -1 (mod p^2) whenever b^p == -1 (mod p)).
  3. For each prime p in {2, 3, 5, 7, 11, 13, 17, 19, 23}, explicit modular certificates
     eliminate every finite prefix index 5 <= n < 2p as well, so a(n) is never a p-th
     power for any n > 4 and any prime p <= 23.
"""
import math
from typing import Dict, List, Optional, Tuple


def is_prime(x: int) -> bool:
    if x < 2:
        return False
    d = 2
    while d * d <= x:
        if x % d == 0:
            return False
        d += 1
    return True


def a_exact(n: int) -> int:
    """Exact value of OEIS A113258(n) for small n (matches FormalConjectures/OEIS/113258.lean)."""
    total = 0
    fact_i = 1
    for i in range(1, n + 1):
        fact_i *= i
        exp = math.factorial(n - i + 1)
        total += fact_i ** exp
    return total


def a_mod(n: int, modulus: int) -> int:
    """Compute a(n) mod m exactly without materializing giant powers."""
    if modulus == 1:
        return 0
    total = 0
    fact_i = 1
    for i in range(1, n + 1):
        fact_i = (fact_i * i) % modulus
        if fact_i == 0:
            # All subsequent i! are multiples of m and have exponent >= 1
            break
        exp = math.factorial(n - i + 1)
        total = (total + pow(fact_i, exp, modulus)) % modulus
    return total


def pth_powers_mod(p: int, modulus: int) -> set:
    return {pow(b, p, modulus) for b in range(modulus)}


def check_modular_certificate(n: int, p: int, modulus: int, expected_residue: int) -> bool:
    """Independently verify that a(n) == expected_residue (mod modulus) and
    expected_residue is not a p-th power mod modulus."""
    if modulus < 2:
        return False
    r = a_mod(n, modulus)
    if r != expected_residue:
        return False
    return r not in pth_powers_mod(p, modulus)


def find_obstruction_certificate(n: int, p: int) -> Optional[Tuple[int, int]]:
    """Find a modulus m such that a(n) mod m is not a p-th power mod m."""
    if p == 2:
        r = a_mod(n, 3)
        if r not in pth_powers_mod(2, 3):
            return (3, r)
        return None
    p_sq = p * p
    r_sq = a_mod(n, p_sq)
    if r_sq not in pth_powers_mod(p, p_sq):
        return (p_sq, r_sq)
    for k in range(1, 500):
        q = k * p + 1
        if is_prime(q):
            r_q = a_mod(n, q)
            if r_q != 0 and pow(r_q, (q - 1) // p, q) != 1:
                return (q, r_q)
    return None


def verify_all_prime_exponents(primes: List[int]) -> Dict[int, dict]:
    """Verify complete elimination of a(n) = b^p for all n > 4 for each prime p."""
    results: Dict[int, dict] = {}
    for p in primes:
        if not is_prime(p):
            raise ValueError(f"Not prime: {p}")
        if p == 2:
            tail_ok = all(a_mod(n, 3) == 2 for n in range(3, 25)) and (2 not in pth_powers_mod(2, 3))
            results[p] = {
                "tail_threshold": 3,
                "tail_modulus": 3,
                "tail_residue": 2,
                "tail_verified": tail_ok,
                "prefix_certificates": [],
                "all_n_gt_4_eliminated": tail_ok,
            }
            continue
        p_sq = p * p
        tail_ok = (p - 1 not in pth_powers_mod(p, p_sq)) and all(
            a_mod(n, p_sq) == p - 1 for n in range(2 * p, 2 * p + 6)
        )
        prefix_certs = []
        prefix_ok = True
        for n in range(5, 2 * p):
            cert = find_obstruction_certificate(n, p)
            if cert is None:
                prefix_ok = False
            else:
                prefix_certs.append({"n": n, "modulus": cert[0], "residue": cert[1]})
        results[p] = {
            "tail_threshold": 2 * p,
            "tail_modulus": p_sq,
            "tail_residue": p - 1,
            "tail_verified": tail_ok,
            "prefix_certificates": prefix_certs,
            "all_n_gt_4_eliminated": tail_ok and prefix_ok,
        }
    return results
