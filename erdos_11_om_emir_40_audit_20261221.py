#!/usr/bin/env python3
"""Independent exact mathematical audit and multi-engine verifier for Erdos Problem 11 (OM-EMIR-40).

License: MIT. Python -O safe, zero external solver dependency, zero ASCII-36 characters.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
import math
from typing import Dict, List, Sequence, Tuple


EXPECTED_M1_1_35: List[int] = [
    3, 5, 9, 19, 37, 69, 135, 267, 513, 1035,
    2067, 4101, 8193, 16443, 32775, 65547, 131085, 262185, 524355, 1048605,
    2097255, 4194315, 8388645, 16777305, 33554535, 67108905, 134217765, 268435485,
    536870925, 1073742045, 2147483715, 4294967445, 8589934755, 17179869405, 34359738405,
]

EXPECTED_C1_1_35: List[int] = [
    1, 1, 1, 3, 5, 5, 7, 11, 1, 11,
    19, 5, 1, 59, 7, 11, 13, 41, 67, 29,
    103, 11, 37, 89, 103, 41, 37, 29, 13, 221,
    67, 149, 163, 221, 37,
]

EXPECTED_M0_2_35: List[int] = [
    3, 7, 15, 23, 39, 75, 135, 267, 519, 1035,
    2067, 4119, 8211, 16443, 32775, 65547, 131115, 262275, 524355, 1048935,
    2097255, 4194315, 8388855, 16777395, 33554535, 67108935, 134217915, 268435515,
    536871195, 1073742075, 2147483715, 4294967775, 8589934755, 17179869615,
]

EXPECTED_C0_2_35: List[int] = [
    1, 3, 7, 7, 7, 11, 7, 11, 7, 11,
    19, 23, 19, 59, 7, 11, 43, 131, 67, 359,
    103, 11, 247, 179, 103, 71, 187, 59, 283, 251,
    67, 479, 163, 431,
]

OEIS_A377587_1_12: List[int] = [
    11, 29, 533, 849, 434977, 10329791,
    28819433, 129747557, 6915752957, 2569472629649,
    23373845739407, 60690478781437,
]

KERR_A377587_13_UPPER_WITNESS: int = 9579717479644589


def primes_up_to(limit: int) -> List[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            p2 = p * p
            sieve[p2 : limit + 1 : p] = bytearray((limit - p2) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def is_squarefree_trial(x: int) -> Tuple[bool, int]:
    """Exact integer trial-division squarefreeness test returning (is_sqf, smallest_p_with_p2_div_x)."""
    if x <= 0:
        raise ValueError(f"Expected positive integer, got {x}")
    if (x & 3) == 0:
        return False, 2
    val = x >> 1 if (x & 1) == 0 else x
    d = 3
    while d * d <= val:
        if val % d == 0:
            val //= d
            if val % d == 0:
                return False, d
        d += 2
    return True, 0


def build_squarefree_sieve(limit: int) -> bytearray:
    """Engine A: Exact bytearray sieve of squarefree indicators on [0..limit]."""
    sqf = bytearray(b"\x01") * (limit + 1)
    sqf[0] = 0
    for p in primes_up_to(math.isqrt(limit)):
        p2 = p * p
        sqf[p2 : limit + 1 : p2] = bytearray((limit - p2) // p2 + 1)
    return sqf


def analyze_sieve_interval(limit: int) -> Dict[str, object]:
    """Exhaustive census of r_0(n), r_1(n), and k_min(n) across all odd 3 <= n <= limit."""
    sqf = build_squarefree_sieve(limit)
    exc_0: List[int] = []
    exc_1: List[int] = []
    sum_r0 = 0
    sum_r1 = 0
    odd_cnt = 0
    min_n_r0: Dict[int, int] = {}
    max_n_r0: Dict[int, int] = {}
    min_n_r1: Dict[int, int] = {}
    max_n_r1: Dict[int, int] = {}
    r0_le5: List[Tuple[int, int]] = []
    r1_le5: List[Tuple[int, int]] = []
    first_kmin_gt: Dict[int, int] = {}

    for n in range(3, limit + 1, 2):
        odd_cnt += 1
        c1 = 0
        k_min = 0
        l = 1
        p2 = 2
        while p2 < n:
            if sqf[n - p2]:
                c1 += 1
                if k_min == 0:
                    k_min = l
            p2 <<= 1
            l += 1
        c0 = c1 + sqf[n - 1]
        sum_r0 += c0
        sum_r1 += c1
        if c0 == 0:
            exc_0.append(n)
        if c1 == 0:
            exc_1.append(n)
        if c0 not in min_n_r0:
            min_n_r0[c0] = n
        max_n_r0[c0] = n
        if c1 not in min_n_r1:
            min_n_r1[c1] = n
        max_n_r1[c1] = n
        if c0 <= 5:
            r0_le5.append((n, c0))
        if c1 <= 5:
            r1_le5.append((n, c1))
        if k_min > 1:
            for m in range(1, k_min):
                if m not in first_kmin_gt:
                    first_kmin_gt[m] = n

    return {
        "limit": limit,
        "odd_cnt": odd_cnt,
        "exc_0": exc_0,
        "exc_1": exc_1,
        "sum_r0": sum_r0,
        "sum_r1": sum_r1,
        "min_n_r0": min_n_r0,
        "max_n_r0": max_n_r0,
        "min_n_r1": min_n_r1,
        "max_n_r1": max_n_r1,
        "r0_le5_cnt": len(r0_le5),
        "r1_le5_cnt": len(r1_le5),
        "r0_le5_max_n": r0_le5[-1][0] if r0_le5 else 0,
        "r1_le5_max_n": r1_le5[-1][0] if r1_le5 else 0,
        "first_kmin_gt": first_kmin_gt,
    }


def compute_exact_m1_and_c1(k_max: int) -> Tuple[List[int], List[int]]:
    """Engine B1: Unconditional exact global minima M_1(k) = min {n > 1 odd : r_1(n) = k}."""
    m1_vals: List[int] = []
    c1_vals: List[int] = []
    for k in range(1, k_max + 1):
        base = 1 << k
        c = 1
        while c < base:
            n = base + c
            ok = True
            for l in range(k, 0, -1):
                sqf_ok, _ = is_squarefree_trial(n - (1 << l))
                if not sqf_ok:
                    ok = False
                    break
            if ok:
                m1_vals.append(n)
                c1_vals.append(c)
                break
            c += 2
        else:
            raise RuntimeError(f"No witness inside (2^{k}, 2^{k+1}) for k={k}")
    return m1_vals, c1_vals


def compute_exact_m0_and_c0(k_max: int) -> Tuple[List[int], List[int]]:
    """Engine B0: Unconditional exact global minima M_0(k) = min {n > 1 odd : r_0(n) = k} for k >= 2."""
    m0_vals: List[int] = []
    c0_vals: List[int] = []
    for k in range(2, k_max + 1):
        base = 1 << (k - 1)
        c = 1
        while c < base:
            n = base + c
            ok, _ = is_squarefree_trial(n - 1)
            if ok:
                for l in range(k - 1, 0, -1):
                    sqf_ok, _ = is_squarefree_trial(n - (1 << l))
                    if not sqf_ok:
                        ok = False
                        break
            if ok:
                m0_vals.append(n)
                c0_vals.append(c)
                break
            c += 2
        else:
            raise RuntimeError(f"No witness inside (2^{k-1}, 2^{k}) for k={k}")
    return m0_vals, c0_vals


def prime_factors_dict(n: int) -> Dict[int, int]:
    facs: Dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            facs[d] = facs.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        facs[x] = facs.get(x, 0) + 1
    return facs


def multiplicative_order_of_two(mod: int, phi: int) -> int:
    order = phi
    for q in prime_factors_dict(phi):
        while order % q == 0 and pow(2, order // q, mod) == 1:
            order //= q
    return order


def analyze_wieferich_and_crt(p_limit: int = 4000) -> Dict[str, object]:
    """Engine C: Exact ord_p(2), ord_{p^2}(2), Wieferich quotients, and single-period hit structure."""
    odd_primes = [p for p in primes_up_to(p_limit) if p >= 3]
    wieferich: List[Tuple[int, int, int]] = []
    p_le_1000_cnt = 0
    prod_1000 = Fraction(1, 1)

    for p in odd_primes:
        op = multiplicative_order_of_two(p, p - 1)
        op2 = multiplicative_order_of_two(p * p, p * (p - 1))
        if p <= 1000:
            p_le_1000_cnt += 1
            prod_1000 *= Fraction(p * p - 1, p * p)
            if op2 != p * op:
                raise RuntimeError(f"Unexpected Wieferich prime <= 1000: {p}")
        if op2 == op:
            wieferich.append((p, op, op2))

    return {
        "odd_primes_le_1000": p_le_1000_cnt,
        "wieferich_le_limit": wieferich,
        "prod_1_minus_inv_p2_le_1000": float(prod_1000),
    }


def verify_a377587_witness(m_val: int, k_run: int) -> Tuple[bool, List[int]]:
    """Verify m_val - 2^l is non-squarefree for 1 <= l <= k_run and squarefree at k_run + 1."""
    if m_val <= (1 << k_run) or (m_val & 1) == 0:
        return False, []
    cert_primes: List[int] = []
    for l in range(1, k_run + 1):
        sqf_ok, p_div = is_squarefree_trial(m_val - (1 << l))
        if sqf_ok or p_div == 0:
            return False, cert_primes
        cert_primes.append(p_div)
    next_ok, _ = is_squarefree_trial(m_val - (1 << (k_run + 1)))
    return next_ok, cert_primes


def local_crt_moment_differences_k25(alt_exponents: Sequence[int]) -> List[int]:
    """Exact 11025-residue (9*25*49) binomial moment differences M_t({1..25}) - M_t(alt_exponents)."""
    consec = tuple(range(1, 26))
    if len(alt_exponents) != 25 or len(set(alt_exponents)) != 25:
        raise ValueError("Expected 25 distinct positive exponents")
    moduli = (9, 25, 49)
    full_mod = 9 * 25 * 49

    def hist_for(exps: Sequence[int]) -> Counter[int]:
        counts = [0] * full_mod
        for a in exps:
            covered = set()
            for q2 in moduli:
                covered.update(range(pow(2, a, q2), full_mod, q2))
            for r in covered:
                counts[r] += 1
        return Counter(counts)

    ha = hist_for(consec)
    hb = hist_for(alt_exponents)
    return [
        sum((ha[b] - hb[b]) * (math.comb(b, t) if 0 <= t <= b else 0) for b in range(26))
        for t in range(10)
    ]


def run_full_audit() -> Dict[str, object]:
    sieve200k = analyze_sieve_interval(200000)
    if sieve200k["exc_0"] or sieve200k["exc_1"]:
        raise RuntimeError("Unexpected exception <= 200000")
    if (sieve200k["sum_r0"], sieve200k["sum_r1"]) != (1312217, 1271690):
        raise RuntimeError(f"Unexpected sum_r0/sum_r1 at 200k: {sieve200k['sum_r0']}, {sieve200k['sum_r1']}")
    if (sieve200k["r0_le5_cnt"], sieve200k["r0_le5_max_n"]) != (88, 1933):
        raise RuntimeError("r0 <= 5 census mismatch")
    if (sieve200k["r1_le5_cnt"], sieve200k["r1_le5_max_n"]) != (117, 2543):
        raise RuntimeError("r1 <= 5 census mismatch")

    m1_35, c1_35 = compute_exact_m1_and_c1(35)
    m0_35, c0_35 = compute_exact_m0_and_c0(35)
    if m1_35 != EXPECTED_M1_1_35 or c1_35 != EXPECTED_C1_1_35:
        raise RuntimeError("M1/c1 exact sequence mismatch")
    if m0_35 != EXPECTED_M0_2_35 or c0_35 != EXPECTED_C0_2_35:
        raise RuntimeError("M0/c0 exact sequence mismatch")

    min_r1_map = sieve200k["min_n_r1"]
    min_r0_map = sieve200k["min_n_r0"]
    if not isinstance(min_r1_map, dict) or not isinstance(min_r0_map, dict):
        raise RuntimeError("Expected dict maps")
    for k in range(1, 18):
        if min_r1_map[k] != m1_35[k - 1]:
            raise RuntimeError(f"Engine A vs Engine B1 mismatch at k={k}")
    for k in range(2, 19):
        if min_r0_map[k] != m0_35[k - 2]:
            raise RuntimeError(f"Engine A vs Engine B0 mismatch at k={k}")

    for idx_m, term in enumerate(OEIS_A377587_1_12, start=1):
        ok_w, _ = verify_a377587_witness(term, idx_m)
        if not ok_w:
            raise RuntimeError(f"OEIS A377587({idx_m}) = {term} failed verification")
    ok_13, cert_13 = verify_a377587_witness(KERR_A377587_13_UPPER_WITNESS, 13)
    if not ok_13 or len(cert_13) != 13:
        raise RuntimeError("Kerr A377587(13) upper witness failed verification")

    wief = analyze_wieferich_and_crt(4000)
    if wief["wieferich_le_limit"] != [(1093, 364, 364), (3511, 1755, 1755)]:
        raise RuntimeError(f"Wieferich table mismatch: {wief['wieferich_le_limit']}")

    diffs_swap27 = local_crt_moment_differences_k25(list(range(1, 25)) + [27])
    if diffs_swap27 != [0, 0, 0, 40, 182, 310, 250, 95, 13, 0]:
        raise RuntimeError(f"k=25 moment difference mismatch: {diffs_swap27}")

    return {
        "sieve_200k_odd_cnt": sieve200k["odd_cnt"],
        "sieve_200k_sum_r0": sieve200k["sum_r0"],
        "sieve_200k_sum_r1": sieve200k["sum_r1"],
        "r0_le5_cnt": sieve200k["r0_le5_cnt"],
        "r0_le5_max_n": sieve200k["r0_le5_max_n"],
        "r1_le5_cnt": sieve200k["r1_le5_cnt"],
        "r1_le5_max_n": sieve200k["r1_le5_max_n"],
        "m1_1_35": m1_35,
        "c1_1_35": c1_35,
        "m0_2_35": m0_35,
        "c0_2_35": c0_35,
        "kerr_a377587_13_cert_primes": cert_13,
        "wieferich_le_4000": wief["wieferich_le_limit"],
        "odd_primes_le_1000": wief["odd_primes_le_1000"],
        "k25_swap27_moment_diffs": diffs_swap27,
    }


if __name__ == "__main__":
    print(json.dumps(run_full_audit(), indent=2))
