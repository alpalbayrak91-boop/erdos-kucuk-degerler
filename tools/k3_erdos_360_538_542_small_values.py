#!/usr/bin/env python3
"""Erdos #360, #538, and #542 Small-Value Dual-Method Enumeration & OEIS Audit."""
from __future__ import annotations

import itertools
import math

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def has_subset_sum_dp(elems: tuple[int, ...], target: int) -> bool:
    dp = 1
    for x in elems:
        dp |= dp << x
    return bool((dp >> target) & 1)


def has_subset_sum_comb(elems: list[int], target: int) -> bool:
    for r in range(1, len(elems) + 1):
        for comb in itertools.combinations(elems, r):
            if sum(comb) == target:
                return True
    return False


def partitions_of_set(s: list[int]):
    if not s:
        yield []
        return
    first = s[0]
    for p in partitions_of_set(s[1:]):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1 :]


def erdos360_partitions_dp(n: int) -> int:
    if n <= 1:
        return 1
    elems = list(range(1, n))
    full = (1 << (n - 1)) - 1
    adm_masks = {
        sum(1 << (x - 1) for x in comb)
        for r in range(1, n)
        for comb in itertools.combinations(elems, r)
        if not has_subset_sum_dp(comb, n)
    }
    dp = [0] * (full + 1)
    dp[0] = 1
    for mask in range(1, full + 1):
        low = mask & -mask
        sub = mask
        total = 0
        while sub:
            if (sub & low) and (sub in adm_masks):
                total += dp[mask ^ sub]
            sub = (sub - 1) & mask
        dp[mask] = total
    return dp[full]


def erdos360_partitions_bruteforce(n: int) -> int:
    elems = list(range(1, n))
    return sum(
        1
        for part in partitions_of_set(elems)
        if all(not has_subset_sum_comb(block, n) for block in part)
    )


def erdos538_r1_direct(N: int) -> int:
    elems = list(range(1, N + 1))
    cnt = 0
    for r_sz in range(N + 1):
        for comb in itertools.combinations(elems, r_sz):
            seen = set()
            ok = True
            for a in comb:
                for p in PRIMES:
                    m = p * a
                    if m in seen:
                        ok = False
                        break
                    seen.add(m)
                if not ok:
                    break
            if ok:
                cnt += 1
    return cnt


def erdos538_r1_indep(N: int) -> int:
    adj = [0] * (N + 1)
    for a in range(1, N + 1):
        for b in range(a + 1, N + 1):
            g = math.gcd(a, b)
            if (a // g in PRIMES) and (b // g in PRIMES):
                adj[a] |= 1 << b
                adj[b] |= 1 << a

    def rec(i: int, allowed: int) -> int:
        if i > N:
            return 1
        res = rec(i + 1, allowed)
        if (allowed >> i) & 1:
            res += rec(i + 1, allowed & ~adj[i])
        return res

    return rec(1, (1 << (N + 1)) - 2)


def erdos542_lcmfree_direct(n: int) -> int:
    elems = list(range(1, n + 1))
    cnt = 0
    for r_sz in range(n + 1):
        for comb in itertools.combinations(elems, r_sz):
            ok = True
            for i in range(len(comb)):
                for j in range(i + 1, len(comb)):
                    a, b = comb[i], comb[j]
                    if (a * b) // math.gcd(a, b) <= n:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                cnt += 1
    return cnt


def erdos542_lcmfree_indep(n: int) -> int:
    adj = [0] * (n + 1)
    for a in range(1, n + 1):
        for b in range(a + 1, n + 1):
            if (a * b) // math.gcd(a, b) <= n:
                adj[a] |= 1 << b
                adj[b] |= 1 << a

    def rec(i: int, allowed: int) -> int:
        if i > n:
            return 1
        res = rec(i + 1, allowed)
        if (allowed >> i) & 1:
            res += rec(i + 1, allowed & ~adj[i])
        return res

    return rec(1, (1 << (n + 1)) - 2)


def run_self_test() -> dict[str, list[int]]:
    p360_a = [erdos360_partitions_dp(n) for n in range(1, 9)]
    p360_b = [erdos360_partitions_bruteforce(n) for n in range(1, 9)]
    assert p360_a == p360_b == [1, 1, 1, 3, 7, 25, 82, 369]

    f538_a = [erdos538_r1_direct(N) for N in range(1, 11)]
    f538_b = [erdos538_r1_indep(N) for N in range(1, 13)]
    assert f538_a == f538_b[:10] == [2, 4, 6, 12, 16, 24, 30, 60, 100, 140]
    assert f538_b == [2, 4, 6, 12, 16, 24, 30, 60, 100, 140, 168, 252]

    l542_a = [erdos542_lcmfree_direct(n) for n in range(1, 11)]
    l542_b = [erdos542_lcmfree_indep(n) for n in range(1, 13)]
    assert l542_a == l542_b[:10] == [2, 3, 5, 7, 13, 15, 29, 41, 69, 95]
    assert l542_b == [2, 3, 5, 7, 13, 15, 29, 41, 69, 95, 189, 201]
    return {"P_360": p360_a, "F_538_1": f538_b, "L_542": l542_b}


if __name__ == "__main__":
    print(run_self_test())
