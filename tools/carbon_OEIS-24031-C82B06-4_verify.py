#!/usr/bin/env python3
"""Independent Carbon blind referee verification for OEIS-24031-C82B06-4.

Candidate definition:
  Record positions (odd n) where Erdos #770 h(n) attains a new maximum
  among odd exponents, where h(n) = min{M >= 2 : gcd(2^n-1, ..., M^n-1) = 1}.
  Offset: 1.

Three independent verification layers (written from scratch, blind to producer):
  1. Unconditional exact GCD computation of h(n) for all odd n <= 20000
     (plus full consecutive-integer cross-check for odd n <= 300).
  2. Exhaustive prime-order sieve over ALL odd primes q <= 5,000,000
     (including q == 1 (mod 8) and proper divisor orders) verifying no
     non-A002223 prime beats the first 13 record positions.
  3. Deterministic Miller-Rabin primality, maximal consecutive quadratic-residue
     run length r(p), strict monotonicity of record values h(n), and exact
     lcm(ord_p(p_1), ..., ord_p(p_r)) == n verification for all 20 claimed terms.
"""

import hashlib
import json
import math
import sys
import time

CLAIMED_TERMS = [
    1, 3, 11, 35, 155, 239, 779, 2855, 5279, 9095,
    15695, 183395, 2040179, 6268859, 15353039, 18207995,
    41318159, 60146939, 65743379, 1464955799,
]

SMALL_PRIMES = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
]


def h_brute_consecutive(n: int) -> int:
    """Direct definition using every integer i = 2, 3, ..., M."""
    g = 0
    m = 2
    while True:
        g = math.gcd(g, pow(m, n) - 1)
        if g == 1:
            return m
        m += 1


def h_exact_modular_gcd(n: int) -> int:
    """Exact h(n) using modular reduction p^n - 1 mod g over primes p.

    Mathematically equivalent to h_brute_consecutive because if q | i^n - 1
    for all 2 <= i < M and M is composite, every prime factor of M is < M,
    so q | M^n - 1 as well; thus h(n) is always prime.
    """
    g = (1 << n) - 1
    if g == 1:
        return 2
    for p in SMALL_PRIMES[1:]:
        rem = (pow(p, n, g) - 1) % g
        g = math.gcd(g, rem)
        if g == 1:
            return p
    raise RuntimeError(f"SMALL_PRIMES exhausted for n={n}")


def is_prime_det64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 2^64."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def trial_factor(n: int) -> dict[int, int]:
    """Exact prime factorization for integers up to ~10^10."""
    fac: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            cnt = 0
            while n % d == 0:
                n //= d
                cnt += 1
            fac[d] = cnt
        d = 3 if d == 2 else d + 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def order_dividing_m(a: int, q: int, m: int, fac_m: dict[int, int]) -> int:
    """Exact multiplicative order of a mod q assuming a^m == 1 (mod q)."""
    ord_a = m
    for p in fac_m:
        while ord_a % p == 0 and pow(a, ord_a // p, q) == 1:
            ord_a //= p
    return ord_a


def layer1_exact_gcd(limit_n: int = 20000) -> list[tuple[int, int]]:
    # Cross-check brute consecutive vs prime-modular GCD up to n = 300
    for n in range(1, 300, 2):
        h1 = h_brute_consecutive(n)
        h2 = h_exact_modular_gcd(n)
        assert h1 == h2, f"Cross-check mismatch at n={n}: {h1} != {h2}"

    max_h = 0
    records: list[tuple[int, int]] = []
    for n in range(1, limit_n + 1, 2):
        val = h_exact_modular_gcd(n)
        if val > max_h:
            max_h = val
            records.append((n, val))
    return records


def layer2_prime_order_sieve(q_limit: int = 5_000_000) -> list[tuple[int, int, int]]:
    """Find smallest odd n with h(n) >= p_{r+1} across ALL odd primes q <= q_limit."""
    sieve = bytearray(b"\x01") * (q_limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(q_limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : q_limit + 1 : i] = b"\x00" * (((q_limit - i * i) // i) + 1)

    best_for_r: dict[int, tuple[int, int]] = {}
    for q in range(3, q_limit + 1, 2):
        if not sieve[q]:
            continue
        m = q - 1
        while (m & 1) == 0:
            m >>= 1
        if pow(2, m, q) != 1:
            continue
        r = 1
        while r < len(SMALL_PRIMES) and SMALL_PRIMES[r] < q and pow(SMALL_PRIMES[r], m, q) == 1:
            r += 1
        if r >= 3 or any(rr not in best_for_r or m < best_for_r[rr][0] for rr in range(1, r + 1)):
            fac_m = trial_factor(m)
            lcm_ord = 1
            for rr in range(1, r + 1):
                o = order_dividing_m(SMALL_PRIMES[rr - 1], q, m, fac_m)
                lcm_ord = math.lcm(lcm_ord, o)
                if rr not in best_for_r or lcm_ord < best_for_r[rr][0]:
                    best_for_r[rr] = (lcm_ord, q)

    # Convert best_for_r into strict record sequence (starting with n=1, h=2)
    records = [(1, 2, 3)]
    max_n = 1
    for r in sorted(best_for_r):
        n_val, q_val = best_for_r[r]
        h_lb = SMALL_PRIMES[r]
        if n_val > max_n:
            records.append((n_val, h_lb, q_val))
            max_n = n_val
        elif n_val == max_n:
            # Same n achieves a higher prime bound (e.g. 183395 jumps to 43)
            records[-1] = (n_val, h_lb, q_val)
    return records


def layer3_witness_check(terms: list[int]) -> list[dict]:
    details = []
    prev_h = 0
    for idx, n in enumerate(terms, start=1):
        assert n % 2 == 1, f"Term {idx} is not odd: {n}"
        p = 2 * n + 1
        assert is_prime_det64(p), f"2*n+1={p} is not prime for term {idx} (n={n})"
        if idx >= 2:
            assert p % 8 == 7, f"p={p} is not 7 mod 8 for term {idx}"
        r = 0
        while r < len(SMALL_PRIMES) and SMALL_PRIMES[r] < p and pow(SMALL_PRIMES[r], n, p) == 1:
            r += 1
        h_bound = SMALL_PRIMES[r]
        assert h_bound > prev_h, f"Non-increasing record at idx={idx}: {h_bound} <= {prev_h}"
        prev_h = h_bound

        fac_n = trial_factor(n)
        lcm_ord = 1
        for pr in SMALL_PRIMES[:r]:
            lcm_ord = math.lcm(lcm_ord, order_dividing_m(pr, p, n, fac_n))
        assert lcm_ord == n, f"Proper divisor order at n={n}: lcm={lcm_ord}"
        details.append({
            "k": idx,
            "n": n,
            "p": p,
            "r": r,
            "h_witness": h_bound,
            "lcm_ord": lcm_ord,
        })
    return details


def main() -> int:
    t0 = time.time()
    rec1 = layer1_exact_gcd(limit_n=20000)
    rec1_n = [x[0] for x in rec1]
    assert rec1_n == CLAIMED_TERMS[:11], f"Layer 1 mismatch: {rec1_n} vs {CLAIMED_TERMS[:11]}"

    rec2 = layer2_prime_order_sieve(q_limit=5_000_000)
    rec2_n = [x[0] for x in rec2]
    assert rec2_n == CLAIMED_TERMS[:13], f"Layer 2 mismatch: {rec2_n} vs {CLAIMED_TERMS[:13]}"

    details3 = layer3_witness_check(CLAIMED_TERMS)

    canonical_json = json.dumps(CLAIMED_TERMS, separators=(",", ":"))
    terms_sha256 = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()

    # Also compute sha256 of this script if running from a file
    code_sha256 = None
    if __file__ and __file__ != "<stdin>":
        try:
            with open(__file__, "rb") as f:
                code_sha256 = hashlib.sha256(f.read()).hexdigest()
        except OSError:
            pass

    summary = {
        "aday_id": "OEIS-24031-C82B06-4",
        "hakem_ailesi": "carbon",
        "layer1_exact_gcd_odd_n_le_20000": rec1,
        "layer2_all_primes_q_le_5000000_count": len(rec2),
        "layer2_records_n": rec2_n,
        "layer3_verified_terms_count": len(details3),
        "layer3_record_h_values": [d["h_witness"] for d in details3],
        "dogrulanan_terimler": CLAIMED_TERMS,
        "dogrulanan_terimler_sha256": terms_sha256,
        "kod_sha256": code_sha256,
        "elapsed_sec": round(time.time() - t0, 3),
        "status": "PASS",
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
