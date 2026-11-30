#!/usr/bin/env python3
"""Dual-method small-value verifier for Erdos #126, #311, and #392 (FormalConjectures)."""
import bisect
import math
from fractions import Fraction


def factor_items(val: int) -> list[int]:
    items: list[int] = []
    tmp = val
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            items.append(d)
            tmp //= d
        d += 1 if d == 2 else 2
    if tmp > 1:
        items.append(tmp)
    items.sort(reverse=True)
    return items


def e311_method_a(n_max: int) -> tuple[Fraction, int, list[int]]:
    lcm_val = 1
    for k in range(1, n_max + 1):
        lcm_val = math.lcm(lcm_val, k)
    weights = [lcm_val // k for k in range(1, n_max + 1)]
    mid = n_max // 2
    left = {0: 0}
    for i, w in enumerate(weights[:mid]):
        bit = 1 << i
        updates = {}
        for s, m in left.items():
            ns = s + w
            if ns not in left and ns not in updates:
                updates[ns] = m | bit
        left.update(updates)
    right = {0: 0}
    for i, w in enumerate(weights[mid:]):
        bit = 1 << (mid + i)
        updates = {}
        for s, m in right.items():
            ns = s + w
            if ns not in right and ns not in updates:
                updates[ns] = m | bit
        right.update(updates)
    r_keys = sorted(right.keys())
    best = lcm_val
    best_mask = 0
    for s, lm in left.items():
        target = lcm_val - s
        idx = bisect.bisect_left(r_keys, target)
        for j in (idx - 1, idx, idx + 1):
            if 0 <= j < len(r_keys):
                rk = r_keys[j]
                diff = abs(s + rk - lcm_val)
                if 0 < diff < best:
                    best = diff
                    best_mask = lm | right[rk]
    witness = [k + 1 for k in range(n_max) if (best_mask >> k) & 1]
    return Fraction(best, lcm_val), best, witness


def e311_method_b_bruteforce(n_max: int) -> Fraction:
    best = Fraction(1, 1)
    for mask in range(1 << n_max):
        s = Fraction(0, 1)
        for k in range(n_max):
            if (mask >> k) & 1:
                s += Fraction(1, k + 1)
        d = abs(Fraction(1, 1) - s)
        if 0 < d < best:
            best = d
    return best


def e392_method_a(n: int, bound: int) -> tuple[int, list[int]]:
    val = math.factorial(n)
    items = factor_items(val)
    if not items:
        return 1, [1]
    lb = max(1, math.ceil(math.log(val) / math.log(bound) - 1e-12)) if bound > 1 else 1

    def solve(t: int) -> list[int] | None:
        bins = [1] * t

        def dfs(idx: int) -> bool:
            if idx == len(items):
                return True
            p = items[idx]
            seen: set[int] = set()
            for i in range(t):
                b = bins[i]
                if b in seen:
                    continue
                if b * p <= bound:
                    seen.add(b)
                    bins[i] = b * p
                    if dfs(idx + 1):
                        return True
                    bins[i] = b
            return False

        return sorted(bins) if dfs(0) else None

    t = lb
    while True:
        res = solve(t)
        if res is not None:
            return t, res
        t += 1


def e392_method_b_divisors(n: int, bound: int) -> int:
    val = math.factorial(n)
    memo: dict[tuple[int, int], int] = {}

    def min_len(x: int, max_d: int) -> int:
        if x == 1:
            return 0
        if x <= max_d:
            return 1
        key = (x, max_d)
        if key in memo:
            return memo[key]
        pf: dict[int, int] = {}
        tmp = x
        d = 2
        while d * d <= tmp:
            while tmp % d == 0:
                pf[d] = pf.get(d, 0) + 1
                tmp //= d
            d += 1 if d == 2 else 2
        if tmp > 1:
            pf[tmp] = pf.get(tmp, 0) + 1
        divs = [1]
        for p, e in pf.items():
            divs = [dv * (p ** k) for dv in divs for k in range(e + 1) if dv * (p ** k) <= max_d]
        divs.sort(reverse=True)
        best = 999
        for dv in divs:
            if dv < 2:
                continue
            rem = x // dv
            if rem == 1:
                best = 1
                break
            cand = 1 + min_len(rem, dv)
            if cand < best:
                best = cand
        memo[key] = best
        return best

    return max(1, min_len(val, bound))


def verify_e126_witness(aset: list[int]) -> list[int]:
    assert len(aset) == len(set(aset)), "Witness elements must be distinct"
    primes: set[int] = set()
    for i in range(len(aset)):
        for j in range(i + 1, len(aset)):
            for p in factor_items(aset[i] + aset[j]):
                primes.add(p)
    return sorted(primes)


def main() -> None:
    # Erdos #311
    dens = []
    for n_val in range(1, 19):
        fr, scaled, wit = e311_method_a(n_val)
        assert fr == abs(Fraction(1, 1) - sum(Fraction(1, k) for k in wit))
        assert fr.numerator == 1
        if n_val <= 12:
            assert fr == e311_method_b_bruteforce(n_val)
        dens.append(fr.denominator)
    assert dens == [1, 2, 6, 12, 30, 30, 105, 120, 252, 360, 2310, 2310, 2310, 2772, 2772, 6160, 30940, 30940]

    # Erdos #392
    a_seq, b_seq = [], []
    for n_val in range(1, 17):
        ta, wa = e392_method_a(n_val, n_val * n_val)
        tb, wb = e392_method_a(n_val, n_val)
        assert math.prod(wa) == math.factorial(n_val) and max(wa) <= n_val * n_val
        assert math.prod(wb) == math.factorial(n_val) and max(wb) <= n_val
        assert ta <= (tb + 1) // 2
        if n_val <= 10:
            assert ta == e392_method_b_divisors(n_val, n_val * n_val)
            assert tb == e392_method_b_divisors(n_val, n_val)
        a_seq.append(ta)
        b_seq.append(tb)
    assert a_seq == [1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6]
    assert b_seq == [1, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 10, 11, 11, 12]

    # Erdos #126 witnesses
    assert verify_e126_witness([0, 1]) == []
    assert verify_e126_witness([1, 2]) == [3]
    assert verify_e126_witness([1, 5, 7, 11]) == [2, 3]
    assert verify_e126_witness([0, 1, 2, 4, 8]) == [2, 3, 5]
    assert verify_e126_witness([0, 1, 3, 5, 9, 15, 27]) == [2, 3, 5, 7]
    assert verify_e126_witness([0, 1, 2, 4, 6, 8, 10, 14]) == [2, 3, 5, 7, 11]
    print("ALL_CHECKS_PASS: E311(1..18), E392(1..16), E126(n=2..8)")


if __name__ == "__main__":
    main()
