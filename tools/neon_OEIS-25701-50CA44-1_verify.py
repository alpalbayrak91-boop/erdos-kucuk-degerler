#!/usr/bin/env python3
"""
Independent blind-referee verification for OEIS candidate OEIS-25701-50CA44-1 (NEON).
Definition (offset 1):
  a(n) = smallest m >= 1 such that {p_n, p_{n+1}, ..., p_{n+m}} covers all
  residue classes modulo some prime q <= m + 1.

Mathematical note:
  Since every element p_k is prime, p_k == 0 (mod q) iff p_k == q.
  Thus any witness prime q must belong to the window {p_n, ..., p_{n+m}}.
  Moreover, covering all q residue classes with m + 1 elements automatically
  implies q <= m + 1. Finiteness for every n >= 1 follows from Dirichlet's
  theorem on primes in arithmetic progressions (taking q = p_n).
"""

import hashlib
import json
import sys


def sieve_primes(limit: int) -> list[int]:
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0:2] = b"\x00\x00"
    r = int(limit ** 0.5)
    for p in range(2, r + 1):
        if flags[p]:
            step = p
            start = p * p
            flags[start : limit + 1 : step] = b"\x00" * (((limit - start) // step) + 1)
    return [i for i, v in enumerate(flags) if v]


def compute_fast(primes: list[int], n: int) -> tuple[int, int]:
    """Incremental residue tracker for 1-indexed n. Returns (m, witness_q)."""
    base = n - 1
    active: dict[int, set[int]] = {primes[base]: {0}}
    m = 0
    while True:
        m += 1
        pm = primes[base + m]
        for q, seen in active.items():
            seen.add(pm % q)
            if len(seen) == q and q <= m + 1:
                return m, q
        # pm itself enters the window as a new candidate modulus
        new_seen = {primes[i] % pm for i in range(base, base + m + 1)}
        if len(new_seen) == pm and pm <= m + 1:
            return m, pm
        active[pm] = new_seen


def compute_bruteforce(primes: list[int], n: int) -> int:
    """Direct definition check for cross-validation (1-indexed n)."""
    base = n - 1
    m = 1
    while True:
        window = primes[base : base + m + 1]
        for q in primes:
            if q > m + 1:
                break
            if len({x % q for x in window}) == q:
                return m
        m += 1


def main() -> int:
    primes = sieve_primes(250_000)
    claimed = [
        1, 2, 5, 6, 15, 21, 20, 35, 42, 56,
        74, 73, 78, 77, 105, 104, 110, 152, 151, 195,
        194, 193, 216, 215, 214, 272, 271, 300, 299, 298,
    ]
    fast_terms: list[int] = []
    witnesses: list[dict[str, int]] = []
    for n in range(1, 36):
        m, q = compute_fast(primes, n)
        fast_terms.append(m)
        if n <= 30:
            witnesses.append({"n": n, "p_n": primes[n - 1], "a_n": m, "q": q})

    brute_terms = [compute_bruteforce(primes, n) for n in range(1, 21)]
    assert fast_terms[:20] == brute_terms, "Fast vs brute-force mismatch!"
    assert fast_terms[:30] == claimed, "Computed terms do not match claimed terms!"

    out = {
        "aday_id": "OEIS-25701-50CA44-1",
        "ofset": 1,
        "exact_match_30": fast_terms[:30] == claimed,
        "bruteforce_cross_check_20": fast_terms[:20] == brute_terms,
        "terimler_30": fast_terms[:30],
        "ek_terimler_31_35": fast_terms[30:35],
        "non_pn_witnesses": [w for w in witnesses if w["q"] != w["p_n"]],
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
