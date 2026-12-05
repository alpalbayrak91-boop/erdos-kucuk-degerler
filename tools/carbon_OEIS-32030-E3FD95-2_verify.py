#!/usr/bin/env python3
"""
Independent Carbon Blind Referee Verification for OEIS-32030-E3FD95-2.
Definition: Multiplicative irreducibles (generators) of the Erdos 292 Straus
monoid (A092671 \\ {1}, *), where A092671 consists of positive integers n
that appear as the largest denominator in an Egyptian fraction partition of 1:
    1 = 1/x_1 + 1/x_2 + ... + 1/x_k,   0 < x_1 < x_2 < ... < x_k = n.

Verification method (from first principles, zero unproved conjectures):
1. Non-membership: rigorous p-adic valuation obstruction criterion.
   For any prime power p^e || n with m = n / p^e, every representation of 1
   with max denominator n must have a subset U of {1..m} containing m such
   that v_p(sum_{y in U} 1/y) >= 1. If no such U exists, n is provably not in A092671.
2. Membership: explicit strictly increasing witness 0 < x_1 < ... < x_k = n
   verified in exact rational arithmetic (fractions.Fraction) to sum to 1.
3. Monoid irreducibles: n in A092671 \\ {1} with no factorization n = a * b
   where a, b in A092671 \\ {1}.
"""

from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys


def factor_prime_powers(n: int) -> list[tuple[int, int, int]]:
    out = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            e = 0
            pe = 1
            while rem % d == 0:
                rem //= d
                e += 1
                pe *= d
            out.append((d, e, pe))
        d += 1
    if rem > 1:
        out.append((rem, 1, rem))
    return out


def padic_obstruction(n: int) -> tuple[bool, tuple[int, int, int, int] | None]:
    """Return (False, witness_tuple) if n fails the exact p-adic necessary condition."""
    for p, e, pe in factor_prime_powers(n):
        m = n // pe
        if m == 1:
            return False, (p, e, pe, m)
        if m <= 24:
            L = 1
            for y in range(1, m + 1):
                L = L * y // gcd(L, y)
            vp = 0
            tmp = L
            while tmp % p == 0:
                tmp //= p
                vp += 1
            mod = p ** (vp + 1)
            target = (-(L // m)) % mod
            reachable = {0}
            for y in range(1, m):
                w = (L // y) % mod
                reachable |= {(r + w) % mod for r in reachable}
                if target in reachable:
                    break
            if target not in reachable:
                return False, (p, e, pe, m)
    return True, None


def find_padic_seed_subsets(n: int) -> list[list[int]]:
    """For the largest prime power p^e || n, find small subsets U of {1..m}
    containing m such that p divides the reduced numerator of sum_{y in U} 1/y.
    Returns candidate initial denominator sets {p^e * y : y in U}."""
    pp = factor_prime_powers(n)
    p, e, pe = max(pp, key=lambda t: t[2])
    m = n // pe
    if m > 20:
        return [[n]]
    seeds = []
    for r in range(1, min(m, 5)):
        for comb in combinations(range(1, m), r):
            s = Fraction(1, m) + sum(Fraction(1, y) for y in comb)
            if s.numerator % p == 0 and s < Fraction(pe, 1):
                denoms = sorted(pe * y for y in (*comb, m))
                seeds.append(denoms)
                if len(seeds) >= 8:
                    return seeds
    return seeds or [[n]]


def complete_egyptian(n: int, fixed: list[int], max_steps: int = 80000) -> list[int] | None:
    """Complete a fixed subset of denominators (containing n) to a strictly
    increasing Egyptian fraction partition of 1 with max denominator n."""
    fixed_set = set(fixed)
    target = Fraction(1, 1) - sum(Fraction(1, x) for x in fixed)
    if target < 0:
        return None
    if target == 0:
        return sorted(fixed)

    avail = [x for x in range(2, n) if x not in fixed_set]
    rem = [Fraction(0)] * (len(avail) + 1)
    for i in range(len(avail) - 1, -1, -1):
        rem[i] = rem[i + 1] + Fraction(1, avail[i])

    steps = [0]
    found = None

    def dfs(idx: int, tgt: Fraction, chosen: list[int]) -> None:
        nonlocal found
        if found is not None:
            return
        steps[0] += 1
        if steps[0] > max_steps:
            return
        if tgt == 0:
            found = sorted(fixed + chosen)
            return
        if idx >= len(avail) or rem[idx] < tgt:
            return
        if tgt.numerator == 1 and tgt.denominator < n and tgt.denominator not in fixed_set:
            if (not chosen or tgt.denominator > chosen[-1]) and tgt.denominator >= avail[idx]:
                found = sorted(fixed + chosen + [tgt.denominator])
                return
        min_x = (tgt.denominator + tgt.numerator - 1) // tgt.numerator
        i = idx
        while i < len(avail) and avail[i] < min_x:
            i += 1
        while i < len(avail):
            if rem[i] < tgt:
                break
            x = avail[i]
            nt = tgt - Fraction(1, x)
            if nt == 0:
                found = sorted(fixed + chosen + [x])
                return
            if nt > 0:
                dfs(i + 1, nt, chosen + [x])
                if found is not None or steps[0] > max_steps:
                    return
            i += 1

    dfs(0, target, [])
    return found


def find_witness(n: int) -> list[int] | None:
    if n == 1:
        return [1]
    w = complete_egyptian(n, [n], max_steps=30000)
    if w is not None:
        return w
    for seed in find_padic_seed_subsets(n):
        w = complete_egyptian(n, seed, max_steps=60000)
        if w is not None:
            return w
    return None


def main() -> int:
    limit = 100
    a092671 = []
    witnesses: dict[int, list[int]] = {}
    obstructions: dict[int, tuple[int, int, int, int]] = {}

    for n in range(1, limit + 1):
        if n == 1:
            a092671.append(1)
            witnesses[1] = [1]
            continue
        ok, reason = padic_obstruction(n)
        if not ok:
            obstructions[n] = reason
            continue
        w = find_witness(n)
        if w is None:
            print(f"ERROR: undecided n={n}", file=sys.stderr)
            return 2
        assert w[-1] == n and w[0] >= 1 and len(w) == len(set(w))
        assert all(w[i] < w[i + 1] for i in range(len(w) - 1))
        assert sum(Fraction(1, x) for x in w) == Fraction(1, 1)
        a092671.append(n)
        witnesses[n] = w

    monoid = set(a092671) - {1}
    irreducibles = []
    reducibles = []
    for n in sorted(monoid):
        fac = None
        for a in sorted(monoid):
            if a * a > n:
                break
            if n % a == 0 and (n // a) in monoid:
                fac = (a, n // a)
                break
        if fac is None:
            irreducibles.append(n)
        else:
            reducibles.append((n, fac[0], fac[1]))

    claimed = [
        6, 12, 15, 18, 20, 24, 28, 30, 33, 35, 40, 42, 45,
        48, 52, 54, 55, 56, 60, 63, 65, 66, 70, 75, 76,
    ]
    verified_25 = irreducibles[:25]
    assert verified_25 == claimed, f"Mismatch: {verified_25} != {claimed}"

    src_path = Path(__file__) if "__file__" in globals() else None
    kod_sha256 = (
        hashlib.sha256(src_path.read_bytes()).hexdigest()
        if src_path is not None and src_path.exists()
        else None
    )
    terimler_json = json.dumps(verified_25, separators=(",", ":"))
    terimler_sha256 = hashlib.sha256(terimler_json.encode("utf-8")).hexdigest()

    report = {
        "aday_id": "OEIS-32030-E3FD95-2",
        "limit": limit,
        "a092671_count_upto_limit": len(a092671),
        "obstruction_count_upto_limit": len(obstructions),
        "irreducibles_upto_limit": irreducibles,
        "reducibles_upto_limit": reducibles,
        "verified_25": verified_25,
        "exact_match_25": verified_25 == claimed,
        "kod_sha256": kod_sha256,
        "terimler_sha256": terimler_sha256,
        "sample_witnesses": {str(k): witnesses[k] for k in [6, 12, 35, 76, 85]},
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
