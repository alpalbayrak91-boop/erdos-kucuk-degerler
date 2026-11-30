#!/usr/bin/env python3
"""Independent numerical & structural verifier for Erdos727.erdos_727.variants.k_1 (v4.37)."""
import hashlib
import math
import pathlib
import re

LEAN_PATH = pathlib.Path(__file__).resolve().parent.parent / "formal" / "Erdos727VariantsK1_v437.lean"

def is_prime(m: int) -> bool:
    if m < 2:
        return False
    for d in range(2, math.isqrt(m) + 1):
        if m % d == 0:
            return False
    return True

def vp_central_binom(p: int, n: int) -> int:
    # Kummer's theorem: number of carries when adding n + n in base p
    carries = 0
    carry = 0
    x = n
    while x > 0 or carry > 0:
        d = 2 * (x % p) + carry
        if d >= p:
            carries += 1
            carry = 1
        else:
            carry = 0
        x //= p
    return carries

def main() -> None:
    primes = [p for p in range(3, 300) if is_prime(p)]
    pq_ok = 0
    pq_fail = 0
    four_pq_ok = 0
    four_pq_fail = 0

    for p in primes:
        for q in primes:
            if 3 * p < 2 * q and q < 2 * p:
                n = p * q - 1
                if vp_central_binom(p, n) >= 2 and vp_central_binom(q, n) >= 2:
                    pq_ok += 1
                else:
                    pq_fail += 1
            if p >= 11 and 11 * p < 8 * q and 2 * q < 3 * p:
                pq = p * q
                if ((pq - 1) & (pq - 2)) == 0:
                    continue
                n = 4 * pq - 1
                if vp_central_binom(2, n) >= 4 and vp_central_binom(p, n) >= 2 and vp_central_binom(q, n) >= 2:
                    four_pq_ok += 1
                else:
                    four_pq_fail += 1

    # Direct exact binomial & factorial checks on witness points
    witnesses = [3 * 5 - 1, 7 * 11 - 1, 7 * 13 - 1, 11 * 17 - 1, 4 * 13 * 19 - 1]
    for n in witnesses:
        c = math.comb(2 * n, n)
        assert c % ((n + 1) ** 2) == 0, f"comb fail at n={n}"
        if n <= 300:
            assert math.factorial(2 * n) % (math.factorial(n + 1) ** 2) == 0, f"fac fail at n={n}"

    assert pq_fail == 0 and pq_ok > 0
    assert four_pq_fail == 0 and four_pq_ok > 0

    src = LEAN_PATH.read_text(encoding="utf-8")
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    chr36 = src.count(chr(36))
    banned = re.findall(r"\b(sorry|admit|native_decide|axiom)\b|#eval|#print", src)
    assert chr36 == 0, f"chr36={chr36}"
    assert not banned, f"banned tokens: {banned}"

    print(f"pq_works_verified={pq_ok} fail={pq_fail}")
    print(f"four_pq_works_verified={four_pq_ok} fail={four_pq_fail}")
    print(f"witnesses_exact_pass={len(witnesses)} ({witnesses})")
    print(f"lean_bytes={len(src.encode('utf-8'))} sha256={sha} chr36={chr36} banned={len(banned)}")

if __name__ == "__main__":
    main()
