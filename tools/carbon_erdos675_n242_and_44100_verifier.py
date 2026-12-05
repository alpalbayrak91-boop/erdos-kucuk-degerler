"""Independent Carbon verifier for Erdos #675 (minTranslation(Squarefree, n)):
1. Unconditional residue-obstruction proof that 44100 | t for all n >= 174 (hence n = 242).
2. Independent verification of J_val_675(1..18) = [..., 4108797000] and J_idx_675(1..19) = [..., 289].
3. Unconditional minimality of J_val_675(18) = 4108797000 for n = 242 over all t in [1, 4108797000].
"""

from __future__ import annotations

import json
import math
import time
from typing import Dict, List, Set, Tuple

J_VAL_675: List[int] = [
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

J_IDX_675: List[int] = [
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


def sieve_primes(limit: int = 65000) -> List[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i, v in enumerate(sieve) if v]


def is_squarefree(m: int, prime_sq: List[int]) -> bool:
    if m <= 0:
        return False
    for p2 in prime_sq:
        if p2 > m:
            return True
        if m % p2 == 0:
            return False
    return True


def squared_prime_divisors(m: int, primes: List[int]) -> List[int]:
    return [p for p in primes if p * p <= m and m % (p * p) == 0]


def compute_residue_obstruction_witnesses(
    p: int, prime_sq: List[int]
) -> Tuple[int, Dict[int, int]]:
    """For prime p, find minimal squarefree a == c (mod p^2) for every c in 1..p^2-1.
    Returns (N_force(p), {c: a}). Any valid translation t for n >= N_force(p) MUST satisfy p^2 | t.
    """
    m = p * p
    witnesses: Dict[int, int] = {}
    for c in range(1, m):
        a = c
        while not is_squarefree(a, prime_sq):
            a += m
        witnesses[c] = a
    return max(witnesses.values()), witnesses


def verify_44100_necessity(prime_sq: List[int]) -> Dict[str, object]:
    thresholds: Dict[int, int] = {}
    witness_tables: Dict[int, List[int]] = {}
    for p in (2, 3, 5, 7):
        n_force, wmap = compute_residue_obstruction_witnesses(p, prime_sq)
        thresholds[p] = n_force
        witness_tables[p] = [0] + [wmap[c] for c in range(1, p * p)]
    max_threshold = max(thresholds.values())
    modulus = 1
    for p in (2, 3, 5, 7):
        modulus = math.lcm(modulus, p * p)
    return {
        "thresholds": thresholds,
        "max_threshold": max_threshold,
        "forced_modulus": modulus,
        "applies_to_n242": max_threshold <= 242,
        "witness_counts": {p: p * p - 1 for p in (2, 3, 5, 7)},
    }


def allowed_residues_mod_p2(p: int, n: int, sqf_small: List[bool]) -> Set[int]:
    """Return all r in 0..p^2-1 NOT ruled out by a single squarefree witness a <= n with a == -r (mod p^2)."""
    m = p * p
    allowed: Set[int] = set()
    for r in range(m):
        if r == 0:
            allowed.add(0)
            continue
        target_c = m - r
        blocked = any(sqf_small[a] and (a % m == target_c) for a in range(1, n + 1))
        if not blocked:
            allowed.add(r)
    return allowed


def first_mismatch(t: int, sqf_small: List[bool], prime_sq: List[int], max_n: int = 295) -> int:
    for a in range(1, max_n + 1):
        if sqf_small[a] != is_squarefree(a + t, prime_sq):
            return a
    return max_n + 1


def verify_jump_table(sqf_small: List[bool], prime_sq: List[int]) -> Dict[str, object]:
    breaks: List[int] = []
    for k, t in enumerate(J_VAL_675, 1):
        fm = first_mismatch(t, sqf_small, prime_sq, max_n=295)
        if fm != J_IDX_675[k]:
            raise AssertionError(f"k={k}, t={t}: got break={fm}, expected={J_IDX_675[k]}")
        breaks.append(fm)
    return {
        "verified_count": len(breaks),
        "last_j_val": J_VAL_675[-1],
        "last_break_idx": breaks[-1],
        "matches_expected": breaks == J_IDX_675[1:],
    }


def verify_n242_unconditional_minimality(
    primes: List[int], prime_sq: List[int], sqf_small: List[bool]
) -> Dict[str, object]:
    """Exhaustively scan ALL multiples of 44100 in [1, 4108797000] for n = 242,
    using proved single-witness mod-121 and mod-169 obstructions.
    """
    t_target = 4108797000
    assert t_target % 44100 == 0
    max_k = t_target // 44100

    allowed_121 = allowed_residues_mod_p2(11, 242, sqf_small)
    allowed_169 = allowed_residues_mod_p2(13, 242, sqf_small)
    check_order = [121, 169, 242] + [a for a in range(1, 243) if a not in (121, 169, 242)]

    survivors = 0
    valid_t: List[int] = []
    for k in range(1, max_k + 1):
        t = k * 44100
        if (t % 121) not in allowed_121 or (t % 169) not in allowed_169:
            continue
        survivors += 1
        ok = True
        for a in check_order:
            if sqf_small[a] != is_squarefree(a + t, prime_sq):
                ok = False
                break
        if ok:
            valid_t.append(t)

    break_idx = first_mismatch(t_target, sqf_small, prime_sq, max_n=295)
    shields = {
        str(a): squared_prime_divisors(a + t_target, primes)
        for a in (121, 169, 242, 289)
    }
    return {
        "max_k_44100": max_k,
        "allowed_121_count": len(allowed_121),
        "allowed_121": sorted(allowed_121),
        "allowed_169_count": len(allowed_169),
        "survivors_tested": survivors,
        "valid_t_in_range": valid_t,
        "unique_minimal_t": valid_t[0] if len(valid_t) == 1 else None,
        "break_idx_n": break_idx,
        "shields": shields,
    }


def run_all() -> Dict[str, object]:
    t0 = time.time()
    primes = sieve_primes(65000)
    prime_sq = [p * p for p in primes]
    sqf_small = [False] + [is_squarefree(a, prime_sq) for a in range(1, 301)]

    nec = verify_44100_necessity(prime_sq)
    jtab = verify_jump_table(sqf_small, prime_sq)
    n242 = verify_n242_unconditional_minimality(primes, prime_sq, sqf_small)
    return {
        "necessity_44100": nec,
        "jump_table": jtab,
        "n242_minimality": n242,
        "elapsed_sec": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2, sort_keys=True))
