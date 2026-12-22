#!/usr/bin/env python3
"""Independent clean-room mathematical evaluation & verification module for
OM-DEGER-chat-1c759d8bb8 (Open Math UltraMath #85: Erdos Problem 11).

Zero third-party dependencies (Python 3.10+ stdlib only); safe under `python3 -O -W error`.
"""

from __future__ import annotations

import math


def primes_upto(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


PRIMES_320K = primes_upto(320000)  # > sqrt(10^11) = 316,227.76


def is_squarefree_upto_1e11(m: int) -> bool:
    if m <= 0:
        return False
    for p in PRIMES_320K:
        p2 = p * p
        if p2 > m:
            break
        if m % p2 == 0:
            return False
    return True


def exact_r0_r1(n: int) -> tuple[int, int]:
    if n < 3 or n % 2 == 0:
        raise ValueError(f"Expected odd n >= 3, got {n}")
    r1 = 0
    l = 1
    while (1 << l) < n:
        if is_squarefree_upto_1e11(n - (1 << l)):
            r1 += 1
        l += 1
    r0 = r1 + (1 if is_squarefree_upto_1e11(n - 1) else 0)
    return r0, r1


def mobius_odd_table(limit: int) -> tuple[list[int], list[int]]:
    mu = [1] * (limit + 1)
    is_p = bytearray(b"\x01") * (limit + 1)
    for p in range(3, limit + 1, 2):
        if is_p[p]:
            for m in range(p, limit + 1, 2 * p):
                is_p[m] = 0
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, limit + 1, 2 * p2):
                mu[m] = 0
    odd_ds = [d for d in range(1, limit + 1, 2) if mu[d] != 0]
    return odd_ds, mu


ODD_DS_317K, MU_317K = mobius_odd_table(316230)


def q_odd_squarefree(m: int) -> int:
    if m <= 0:
        return 0
    lim = math.isqrt(m)
    total = 0
    for d in ODD_DS_317K:
        if d > lim:
            break
        total += MU_317K[d] * ((m // (d * d) + 1) // 2)
    return total


def prefix_mass_sums(x: int) -> tuple[int, int, int]:
    n_max = x if x % 2 == 1 else x - 1
    if n_max < 3:
        return 0, 0, 0
    odd_cnt = (n_max - 1) // 2
    s1 = 0
    l = 1
    while (1 << l) < n_max:
        s1 += q_odd_squarefree(n_max - (1 << l))
        l += 1
    s0 = s1 + q_odd_squarefree((n_max - 1) // 2)
    return odd_cnt, s1, s0


def factor_int_small_or_brent(n: int) -> dict[int, int]:
    def is_prob_prime(k: int) -> bool:
        if k < 2:
            return False
        for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if k == sp:
                return True
            if k % sp == 0:
                return False
        d = k - 1
        s = 0
        while d % 2 == 0:
            d //= 2
            s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            x = pow(a, d, k)
            if x == 1 or x == k - 1:
                continue
            for _ in range(s - 1):
                x = (x * x) % k
                if x == k - 1:
                    break
            else:
                return False
        return True

    def brent(k: int) -> int:
        if k % 2 == 0:
            return 2
        for c in range(1, 64):
            y, r, q, g, ys, m = 2, 1, 1, 1, 2, 128
            while g == 1:
                x = y
                for _ in range(r):
                    y = (y * y + c) % k
                step = 0
                while step < r and g == 1:
                    ys = y
                    for _ in range(min(m, r - step)):
                        y = (y * y + c) % k
                        q = (q * abs(x - y)) % k
                    g = math.gcd(q, k)
                    step += m
                r *= 2
            if g == k:
                while True:
                    ys = (ys * ys + c) % k
                    g = math.gcd(abs(x - ys), k)
                    if g > 1:
                        break
            if 1 < g < k:
                return g
        raise RuntimeError(f"Pollard-Brent failed on {k}")

    out: dict[int, int] = {}

    def rec(m: int) -> None:
        if m == 1:
            return
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
            while m % p == 0:
                out[p] = out.get(p, 0) + 1
                m //= p
        if m == 1:
            return
        if is_prob_prime(m):
            out[m] = out.get(m, 0) + 1
            return
        g = brent(m)
        rec(g)
        rec(m // g)

    rec(n)
    return out


def multiplicative_order_mod(a: int, m: int) -> int:
    fac_m = factor_int_small_or_brent(m)
    phi = m
    for p in fac_m:
        phi = (phi // p) * (p - 1)
    fac_phi = factor_int_small_or_brent(phi)
    d = phi
    for p in fac_phi:
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d


def blocked_distribution(p2: int, e: int, length: int) -> dict[int, int]:
    if e >= length:
        return {0: p2 - length, 1: length}
    q, r = divmod(length, e)
    dist = {0: p2 - e}
    if q > 0:
        dist[q] = dist.get(q, 0) + (e - r)
    if r > 0:
        dist[q + 1] = dist.get(q + 1, 0) + r
    return {k: v for k, v in sorted(dist.items()) if v}


def uncond_unrep_density_interval(
    exponents: list[int], include_mod4_zero: bool, m_cutoff: int = 320000
) -> tuple[float, float]:
    length = len(exponents)
    if max(exponents) - min(exponents) >= 110:
        raise ValueError("Window width must be < 110 for {9,25,49}-only separation")
    b9 = [0] * 9
    b25 = [0] * 25
    b49 = [0] * 49
    zero_idx = -1
    for idx, a in enumerate(exponents):
        if a == 0:
            zero_idx = idx
        bit = 1 << idx
        b9[pow(2, a, 9)] |= bit
        b25[pow(2, a, 25)] |= bit
        b49[pow(2, a, 49)] |= bit

    v = [0.0] * (length + 1)
    if include_mod4_zero and zero_idx >= 0:
        w = 1.0 / (2.0 * 11025.0)
        for c4 in (1, 3):
            b4 = (1 << zero_idx) if c4 == 1 else 0
            for a9 in b9:
                for a25 in b25:
                    u = b4 | a9 | a25
                    for a49 in b49:
                        v[length - (u | a49).bit_count()] += w
    else:
        w = 1.0 / 11025.0
        for a9 in b9:
            for a25 in b25:
                u = a9 | a25
                for a49 in b49:
                    v[length - (u | a49).bit_count()] += w

    for p in PRIMES_320K:
        if p < 11:
            continue
        if p > m_cutoff:
            break
        inv_p2 = 1.0 / (p * p)
        for t in range(length + 1):
            stay = v[t] * (1.0 - t * inv_p2)
            drop = v[t + 1] * ((t + 1) * inv_p2) if (t + 1 <= length) else 0.0
            v[t] = stay + drop

    r_hi = 1.0 / (2.0 * (m_cutoff - 2.0))
    lo = v[0]
    hi = v[0]
    rpow = 1.0
    for t in range(1, length + 1):
        rpow *= r_hi
        hi += v[t] * rpow
    return lo, hi
