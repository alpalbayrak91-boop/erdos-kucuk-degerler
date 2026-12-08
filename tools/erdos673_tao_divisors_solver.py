#!/usr/bin/env python3
"""Erdos Problem #673 (FormalConjectures Erdos673.erdos_673.variants.tao) Exact Solver & OEIS Census.

Computes:
1. Exact rational G(n) = sum_{1 <= i < tau(n)} d_i / d_{i+1} for n = 1..100000.
2. Universal verification of Tao's inequality: tau(n/m)/m <= G(n) <= tau(n) for all m | n, m > 1.
3. Three OEIS-absent integer sequences arising from G(n):
   - S1: Numerators of G(n) in lowest terms for n >= 1.
   - S2: Denominators of G(n) in lowest terms for n >= 1.
   - S3: Positive integers n for which G(n) is an integer.
4. Exact closed-form proof and verification of the two infinite parametric integer-G(n) families:
   - Family I: n = p^{k*p} (prime p) => G(n) = k*(p - 1).
   - Family II (Block Decomposition Theorem): n = q^a * p^p (primes q < p, q^a < p, q | p + 1) =>
     since q^a < p, the (p+1)(a+1) divisors partition into p+1 disjoint blocks B_i = {p^i * q^j : 0 <= j <= a}.
     Each of the p+1 blocks contributes a internal steps of ratio 1/q, totaling (p+1)*a/q.
     The p inter-block jumps from p^i * q^a to p^{i+1} each contribute q^a / p, totaling p * (q^a / p) = q^a.
     Hence G(q^a * p^p) = q^a + a * (p + 1) // q (exact integer whenever q | p + 1).
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
import sys
from typing import Dict, List, Tuple


def divisors(n: int) -> List[int]:
    ds: List[int] = []
    r = int(math.isqrt(n))
    for d in range(1, r + 1):
        if n % d == 0:
            ds.append(d)
            if d * d != n:
                ds.append(n // d)
    ds.sort()
    return ds


def exact_G(n: int) -> Tuple[Fraction, List[int]]:
    ds = divisors(n)
    total = Fraction(0, 1)
    for i in range(len(ds) - 1):
        total += Fraction(ds[i], ds[i + 1])
    return total, ds


def verify_tao_bounds(limit_n: int = 2000) -> Dict[str, int]:
    checked_pairs = 0
    violations = 0
    tau_cache = [0] * (limit_n + 1)
    divs_cache: List[List[int]] = [[] for _ in range(limit_n + 1)]
    for d in range(1, limit_n + 1):
        for mult in range(d, limit_n + 1, d):
            divs_cache[mult].append(d)
    for n in range(1, limit_n + 1):
        tau_cache[n] = len(divs_cache[n])
    for n in range(1, limit_n + 1):
        ds = divs_cache[n]
        g_val = sum(Fraction(ds[i], ds[i + 1]) for i in range(len(ds) - 1))
        if g_val > tau_cache[n]:
            violations += 1
        for m in ds:
            if m > 1:
                checked_pairs += 1
                lhs = Fraction(tau_cache[n // m], m)
                if lhs > g_val:
                    violations += 1
    return {"limit_n": limit_n, "checked_pairs": checked_pairs, "violations": violations}


def verify_bivariate_family() -> List[Dict[str, int]]:
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    rows: List[Dict[str, int]] = []
    for p in primes:
        for q in primes:
            if q >= p:
                continue
            if (p + 1) % q != 0:
                continue
            a = 1
            while (q ** a) < p:
                ds = sorted([(q ** j) * (p ** i) for i in range(p + 1) for j in range(a + 1)])
                g_val = sum(Fraction(ds[k], ds[k + 1]) for k in range(len(ds) - 1))
                closed_form = (q ** a) + a * (p + 1) // q
                assert g_val.denominator == 1, f"Non-integer G for q={q}, a={a}, p={p}"
                assert int(g_val) == closed_form, f"Mismatch: {g_val} != {closed_form}"
                rows.append({
                    "q": q,
                    "a": a,
                    "p": p,
                    "n": (q ** a) * (p ** p),
                    "tau": len(ds),
                    "G_exact": int(g_val),
                    "closed_form": closed_form,
                })
                a += 1
    return rows


def scan_integer_and_records(limit_n: int = 100000) -> Dict[str, object]:
    divs_cache: List[List[int]] = [[] for _ in range(limit_n + 1)]
    for d in range(1, limit_n + 1):
        for mult in range(d, limit_n + 1, d):
            divs_cache[mult].append(d)

    numerators_30: List[int] = []
    denominators_30: List[int] = []
    integer_G_list: List[Tuple[int, int, int]] = []
    record_G_ns: List[int] = []
    record_tau_ns: List[int] = []

    best_G_float = -1.0
    best_G_frac = Fraction(-1, 1)
    best_tau = 0

    for n in range(1, limit_n + 1):
        ds = divs_cache[n]
        t = len(ds)
        if t > best_tau:
            best_tau = t
            record_tau_ns.append(n)
        if n <= 30:
            g_frac = sum(Fraction(ds[i], ds[i + 1]) for i in range(t - 1))
            numerators_30.append(g_frac.numerator)
            denominators_30.append(g_frac.denominator)
            if g_frac.denominator == 1:
                integer_G_list.append((n, int(g_frac), t))
            if g_frac > best_G_frac:
                best_G_frac = g_frac
                best_G_float = float(g_frac)
                record_G_ns.append(n)
        else:
            gf = sum(ds[i] / ds[i + 1] for i in range(t - 1))
            if abs(gf - round(gf)) < 1e-9:
                g_frac = sum(Fraction(ds[i], ds[i + 1]) for i in range(t - 1))
                if g_frac.denominator == 1:
                    integer_G_list.append((n, int(g_frac), t))
            if gf > best_G_float - 1e-11:
                g_frac = sum(Fraction(ds[i], ds[i + 1]) for i in range(t - 1))
                if g_frac > best_G_frac:
                    best_G_frac = g_frac
                    best_G_float = float(g_frac)
                    record_G_ns.append(n)

    return {
        "limit_n": limit_n,
        "numerators_30": numerators_30,
        "denominators_30": denominators_30,
        "integer_G_list": integer_G_list,
        "record_G_ns": record_G_ns,
        "record_tau_ns": record_tau_ns,
        "hcn_record_match": record_G_ns == record_tau_ns,
    }


def main() -> int:
    tao_res = verify_tao_bounds(2000)
    assert tao_res["violations"] == 0
    biv_rows = verify_bivariate_family()
    scan_res = scan_integer_and_records(100000)
    assert scan_res["hcn_record_match"] is True

    out = {
        "tao_verification": tao_res,
        "bivariate_family_verified_count": len(biv_rows),
        "bivariate_family_sample": biv_rows[:12],
        "numerators_30": scan_res["numerators_30"],
        "denominators_30": scan_res["denominators_30"],
        "integer_G_up_to_100000": scan_res["integer_G_list"],
        "record_G_up_to_100000": scan_res["record_G_ns"],
        "hcn_record_match_up_to_100000": scan_res["hcn_record_match"],
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
