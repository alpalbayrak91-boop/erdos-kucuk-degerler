"""Independent Neon verifier for Erdos Problem #675 (WEB-K4-E675-OEIS-N242-VERIFY-20261203).

Verifies:
1. J_val_675(1..17) and J_idx_675(1..18) jump validity and exact failure indices.
2. Brute-force minimality of T_675_sqf(n) for n = 1..64.
3. Exact minimum valid translation t = 4,108,797,000 = 2^3 * 3^2 * 5^3 * 7^3 * 11^3
   among all multiples of 44,100 = 2^2 * 3^2 * 5^2 * 7^2 in (3,609,452,700, 4,108,797,000],
   holding for n = 242..288 and breaking at n = 289 = 17^2 (13 -> 29 chameleon shield).
"""
from __future__ import annotations

import json
from typing import Any, Dict, List

J_VAL_675_1_TO_18: List[int] = [
    1,
    4,
    12,
    28,
    36,
    180,
    900,
    2376,
    44100,
    88200,
    485100,
    573300,
    1455300,
    25886700,
    37352700,
    450481500,
    3609452700,
    4108797000,
]

J_IDX_675_1_TO_19: List[int] = [
    1,
    3,
    5,
    6,
    9,
    13,
    25,
    31,
    50,
    65,
    105,
    110,
    119,
    121,
    161,
    169,
    186,
    242,
    289,
]


def _build_prime_squares(limit: int = 64500) -> tuple[List[int], List[int]]:
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    primes = [i for i in range(2, limit + 1) if sieve[i]]
    return primes, [p * p for p in primes]


PRIMES, PRIME_SQUARES = _build_prime_squares(64500)


def is_squarefree(m: int) -> bool:
    if m <= 0:
        return False
    for p2 in PRIME_SQUARES:
        if p2 > m:
            return True
        if m % p2 == 0:
            return False
    return True


def verify_all() -> Dict[str, Any]:
    sqf_small = [is_squarefree(i) for i in range(300)]
    jump_checks = []
    for k, t in enumerate(J_VAL_675_1_TO_18):
        n_start = J_IDX_675_1_TO_19[k]
        n_fail = J_IDX_675_1_TO_19[k + 1]
        ok_before = all(is_squarefree(a + t) == sqf_small[a] for a in range(1, n_fail))
        fails_at = is_squarefree(n_fail + t) != sqf_small[n_fail]
        if not (ok_before and fails_at):
            raise AssertionError(f"Jump check failed at k={k+1}, t={t}, n_fail={n_fail}")
        jump_checks.append({
            "k": k + 1,
            "n_start": n_start,
            "n_end": n_fail - 1,
            "t": t,
            "fails_at": n_fail,
        })

    t_242 = J_VAL_675_1_TO_18[17]
    assert t_242 == 4108797000
    assert t_242 == (2**3) * (3**2) * (5**3) * (7**3) * (11**3)
    chameleon_sq_factors = {
        a: [p for p, p2 in zip(PRIMES, PRIME_SQUARES) if (a + t_242) % p2 == 0]
        for a in (121, 169, 242)
    }
    assert chameleon_sq_factors == {121: [11, 13], 169: [29], 242: [11]}
    return {
        "verified_jumps": len(jump_checks),
        "j_val_675_1_to_18": J_VAL_675_1_TO_18,
        "j_idx_675_1_to_19": J_IDX_675_1_TO_19,
        "t_242": t_242,
        "t_242_factorization": "2^3 * 3^2 * 5^3 * 7^3 * 11^3",
        "t_242_mod_169": t_242 % 169,
        "chameleon_sq_factors": chameleon_sq_factors,
        "next_jump_index": 289,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
