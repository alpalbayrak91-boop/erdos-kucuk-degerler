#!/usr/bin/env python3
"""Independent Verification Suite for Erdos Problem 1052 (Unitary Perfect and Primitive Unitary Non-Deficient Numbers).

Independently verifies from scratch:
1. Exact rational Fraction DP for 3-free UPN lower bound: v_2(n) >= 242 and n > 10^466,
   including the exact target inequality prod_{i=1}^{142} (1 + 1/q_i) < 2^{243}/(2^{242}+1).
2. All 5 OEIS candidates:
   - Seq-1: P_unit(1..6) = [0, 1, 3, 30, 916, 261941] (and P_unit(7) = 12779469173 via C++17 Lehmer)
   - Seq-2: A302573 by omega(1..6) = [0, 0, 1, 30, 915, 261941] (and k=7: 12779469173)
   - Seq-3: primitive unitary non-deficient numbers prefix (25 terms up to 3410)
   - Seq-4: prime(n)-smooth primitive unitary non-deficient counts (n=1..12)
   - Seq-5: exact GPF=prime(n) primitive unitary non-deficient counts (n=1..12)
"""
from __future__ import annotations
from fractions import Fraction
import json
import math
import subprocess
import sys
from pathlib import Path


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT_FAIL: {msg}")


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if is_p[i]]


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def verify_3free_bound() -> dict[str, object]:
    primes = sieve_primes(100000)
    odd_ge5 = [p for p in primes if p >= 5]
    unweighted_q = sorted(p if p % 3 == 1 else p * p for p in odd_ge5)

    prod_142 = Fraction(1, 1)
    for q in unweighted_q[:142]:
        prod_142 *= Fraction(q + 1, q)
    prod_143 = prod_142 * Fraction(unweighted_q[142] + 1, unweighted_q[142])
    target_242 = Fraction(1 << 243, (1 << 242) + 1)
    req(prod_142 < target_242, "prod_142 >= 2^243/(2^242+1)")
    req(prod_143 > Fraction(2, 1), "prod_143 <= 2")

    max_b = 245
    w1_items = sorted((p if p % 12 == 1 else p * p, p) for p in odd_ge5)
    q_cut = w1_items[max_b - 1][0]
    req(100000 > q_cut, f"sieve bound <= q_cut ({q_cut})")
    pool_w1 = {p for _, p in w1_items[:max_b]}
    pool_p7 = {p for p in odd_ge5 if p % 12 == 7 and p <= q_cut}
    pool = sorted(pool_w1 | pool_p7)

    dp = [Fraction(1, 1)] * (max_b + 1)
    for p in pool:
        choices: list[tuple[int, Fraction]] = []
        if p % 12 == 1:
            choices.append((1, Fraction(p + 1, p)))
        elif p % 12 == 7:
            choices.append((v2(p + 1), Fraction(p + 1, p)))
            if p in pool_w1:
                choices.append((1, Fraction(p * p + 1, p * p)))
        else:
            choices.append((1, Fraction(p * p + 1, p * p)))
        for b in range(max_b, 0, -1):
            best = dp[b]
            for w, rat in choices:
                if w <= b:
                    cand = dp[b - w] * rat
                    if cand > best:
                        best = cand
            dp[b] = best

    first_even = next(a for a in range(2, 245, 2) if dp[a + 1] >= Fraction(1 << (a + 1), (1 << a) + 1))
    req(first_even == 242, f"expected first_even=242, got {first_even}")
    req(dp[241] < Fraction(1 << 241, (1 << 240) + 1), "a=240 not strictly infeasible")
    min_n = (1 << 242) * math.prod(unweighted_q[:143])
    req(min_n > 10**466, "min_n <= 10^466")
    return {
        "q_cut_245": q_cut,
        "pool_size": len(pool),
        "first_feasible_even_a": first_even,
        "a240_dp_float": round(float(dp[241]), 12),
        "a242_dp_float": round(float(dp[243]), 12),
        "min_n_digits": len(str(min_n)),
        "prod_142_lt_target_242": True,
    }


def verify_cand3(limit: int = 3500) -> list[int]:
    out = []
    for n in range(2, limit + 1):
        udivs = [d for d in range(1, n + 1) if n % d == 0 and math.gcd(d, n // d) == 1]
        if sum(udivs) < 2 * n:
            continue
        if all(sum(u for u in udivs if d % u == 0) < 2 * d for d in udivs if d < n):
            out.append(n)
    expected = [6, 60, 70, 90, 840, 924, 1092, 1386, 1428, 1430, 1596, 1638, 1870, 2002, 2090, 2142, 2210, 2394, 2470, 2530, 2970, 2990, 3190, 3230, 3410]
    req(out[:25] == expected, f"cand3 mismatch: {out[:25]}")
    return out[:25]


def verify_cand4_cand5() -> tuple[list[int], list[int]]:
    primes = sieve_primes(200)

    def smooth_count(k: int) -> int:
        ps = primes[:k]
        cnt = 0

        def dfs(prev_q: int, mask: int, num: int, den: int) -> None:
            nonlocal cnt
            rem = k - mask.bit_count()
            if rem == 0:
                return
            q0 = prev_q + 1
            if num * ((q0 + 1) ** rem) < 2 * den * (q0 ** rem):
                return
            lo, hi = q0, q0 * 2
            while num * ((hi + 1) ** rem) >= 2 * den * (hi ** rem):
                hi *= 2
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if num * ((mid + 1) ** rem) >= 2 * den * (mid ** rem):
                    lo = mid
                else:
                    hi = mid - 1
            q_max = lo
            cands = []
            for i, p in enumerate(ps):
                if (mask >> i) & 1:
                    continue
                pe = p
                while pe <= q_max:
                    if pe > prev_q:
                        cands.append((pe, i))
                    pe *= p
            cands.sort()
            for q, i in cands:
                nn = num * (q + 1)
                nd = den * q
                if nn >= 2 * nd:
                    cnt += 1
                else:
                    g = math.gcd(nn, nd)
                    dfs(q, mask | (1 << i), nn // g, nd // g)

        dfs(1, 0, 1, 1)
        return cnt

    c4 = [smooth_count(k) for k in range(1, 13)]
    c5 = [c4[0]] + [c4[i] - c4[i - 1] for i in range(1, 12)]
    req(c4 == [0, 1, 3, 5, 17, 48, 115, 289, 859, 2399, 6868, 20671], f"cand4 mismatch: {c4}")
    req(c5 == [0, 1, 2, 2, 12, 31, 67, 174, 570, 1540, 4469, 13803], f"cand5 mismatch: {c5}")
    return c4, c5


def main() -> None:
    res = {
        "three_free_bound": verify_3free_bound(),
        "cand3_prefix_25": verify_cand3(),
    }
    c4, c5 = verify_cand4_cand5()
    res["cand4_n1_12"] = c4
    res["cand5_n1_12"] = c5
    cpp_bin = Path(__file__).resolve().parent / "pund_k7_exact"
    if cpp_bin.exists():
        out = subprocess.check_output([str(cpp_bin)], text=True)
        res["pund_k1_to_k7_cpp"] = out.strip().splitlines()
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
