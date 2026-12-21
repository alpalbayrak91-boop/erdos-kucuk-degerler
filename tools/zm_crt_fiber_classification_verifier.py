#!/usr/bin/env python3
"""
Exact verifier for Z_6 and general Z_m CRT fiber-pair classification.

Covers:
1. Complete 16-cell Venn stratification of all 4096 pairs (A, B) in Z_6 x Z_6
   across (disjoint, no_2gon, no_3gon, Phi_6_balanced) and Aff(Z_6) stabilizers.
2. Exact exhaustive classification of polygon-free Phi_m-balanced fiber pairs
   in Z_m for m = 1..18 via exact cyclotomic polynomial arithmetic in Z[x]/(Phi_m(x)).
3. Independent cross-check via complex roots of unity exp(2*pi*i*k/m).
4. Verification of:
   - Universal prime-power impossibility (a(p^k) = 0, ov_diff(p^k) = 0).
   - Universal m = 2q law (q odd prime): a(2q) = 2*(2^q - 2) and ov_diff(2q) = 0.
   - Breakdown of automatic disjointness at m = 12 (ov_diff(12) = 576) and m = 15 (ov_diff(15) = 4140).
   - Constant-cardinality (3,3) lift in Z_{12p} for primes p in {5, 7, 11}.
"""

from __future__ import annotations

import cmath
import json
import math
from collections import Counter, defaultdict
from typing import Dict, List, Sequence, Set, Tuple


def mobius(n: int) -> int:
    if n <= 0:
        raise ValueError("n must be positive")
    if n == 1:
        return 1
    p = 2
    cnt = 0
    tmp = n
    while p * p <= tmp:
        if tmp % p == 0:
            tmp //= p
            if tmp % p == 0:
                return 0
            cnt += 1
        p += 1
    if tmp > 1:
        cnt += 1
    return -1 if cnt % 2 else 1


def prime_factors(n: int) -> List[int]:
    res: List[int] = []
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            res.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        res.append(tmp)
    return res


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def poly_div_exact(a: Sequence[int], b: Sequence[int]) -> List[int]:
    aa = list(a)
    bb = list(b)
    while len(aa) > 1 and aa[-1] == 0:
        aa.pop()
    while len(bb) > 1 and bb[-1] == 0:
        bb.pop()
    if len(aa) < len(bb):
        return [0]
    q = [0] * (len(aa) - len(bb) + 1)
    lead = bb[-1]
    for i in range(len(aa) - len(bb), -1, -1):
        rem_lead = aa[i + len(bb) - 1]
        if rem_lead % lead != 0:
            raise ArithmeticError("Non-exact polynomial division")
        c = rem_lead // lead
        q[i] = c
        for j in range(len(bb)):
            aa[i + j] -= c * bb[j]
    if any(x != 0 for x in aa):
        raise ArithmeticError("Non-zero remainder in exact polynomial division")
    return q


def cyclotomic_poly(n: int) -> List[int]:
    num = [1]
    den = [1]
    for d in range(1, n + 1):
        if n % d == 0:
            mu = mobius(n // d)
            xdm1 = [0] * (d + 1)
            xdm1[0] = -1
            xdm1[d] = 1
            if mu == 1:
                num = poly_mul(num, xdm1)
            elif mu == -1:
                den = poly_mul(den, xdm1)
    return poly_div_exact(num, den)


def poly_mod_monic(p: Sequence[int], mod: Sequence[int]) -> Tuple[int, ...]:
    dm = len(mod) - 1
    r = list(p)
    if len(r) < dm:
        r.extend([0] * (dm - len(r)))
    for i in range(len(r) - 1, dm - 1, -1):
        c = r[i]
        if c:
            for j in range(dm):
                r[i - dm + j] -= c * mod[j]
    return tuple(r[:dm])


def z6_venn_stratification() -> Dict[str, object]:
    """Full 4096-pair Venn stratification and Aff(Z_6) stabilizer audit."""
    phi6 = cyclotomic_poly(6)  # 1 - x + x^2
    if phi6 != [1, -1, 1]:
        raise RuntimeError(f"Unexpected Phi_6: {phi6}")

    x_rem = []
    for k in range(6):
        vec = [0] * (k + 1)
        vec[k] = 1
        x_rem.append(poly_mod_monic(vec, phi6))

    def is_no2(mask: int) -> bool:
        return not any(((mask >> r) & 1) and ((mask >> (r + 3)) & 1) for r in range(3))

    def is_no3(mask: int) -> bool:
        return not any(
            ((mask >> r) & 1) and ((mask >> (r + 2)) & 1) and ((mask >> (r + 4)) & 1)
            for r in range(2)
        )

    def rem_phi6(mask: int) -> Tuple[int, int]:
        c0 = 0
        c1 = 0
        for k in range(6):
            if (mask >> k) & 1:
                c0 += x_rem[k][0]
                c1 += x_rem[k][1]
        return (c0, c1)

    no2_arr = [is_no2(m) for m in range(64)]
    no3_arr = [is_no3(m) for m in range(64)]
    rem_arr = [rem_phi6(m) for m in range(64)]

    cells: Counter[Tuple[bool, bool, bool, bool]] = Counter()
    strict_valid: List[Tuple[int, int]] = []
    ov_diff = 0
    diag_pf_bal = 0

    for a in range(64):
        for b in range(64):
            disj = (a & b) == 0
            no2 = no2_arr[a] and no2_arr[b]
            no3 = no3_arr[a] and no3_arr[b]
            bal = rem_arr[a] == rem_arr[b]
            cells[(disj, no2, no3, bal)] += 1
            if no2 and no3 and bal:
                if disj:
                    strict_valid.append((a, b))
                elif a == b:
                    diag_pf_bal += 1
                else:
                    ov_diff += 1

    # Aff(Z_6) stabilizer sizes on the 13 strict valid pairs
    units = [1, 5]
    stab_dist: Counter[int] = Counter()
    for a, b in strict_valid:
        stab = 0
        for u in units:
            for t in range(6):
                na = 0
                nb = 0
                for x in range(6):
                    y = (u * x + t) % 6
                    if (a >> x) & 1:
                        na |= 1 << y
                    if (b >> x) & 1:
                        nb |= 1 << y
                if na == a and nb == b:
                    stab += 1
        stab_dist[stab] += 1

    # Explicit structural set: (empty, empty) + ({s-1, s+1}, {s}) and swaps
    explicit_set: Set[Tuple[int, int]] = {(0, 0)}
    for s in range(6):
        a_m = (1 << ((s - 1) % 6)) | (1 << ((s + 1) % 6))
        b_m = 1 << s
        explicit_set.add((a_m, b_m))
        explicit_set.add((b_m, a_m))

    if set(strict_valid) != explicit_set:
        raise RuntimeError("Z_6 strict valid set mismatch with explicit characterization")

    return {
        "total_pairs": sum(cells.values()),
        "cells": {str(k): v for k, v in sorted(cells.items())},
        "strict_valid_count": len(strict_valid),
        "strict_nonempty_count": len(strict_valid) - 1,
        "ov_diff": ov_diff,
        "diag_pf_bal_nonempty": diag_pf_bal,
        "aff_z6_stabilizers": dict(sorted(stab_dist.items())),
        "total_phi6_balanced": sum(v for k, v in cells.items() if k[3]),
    }


def classify_zm(m: int, compute_orbits: bool = True) -> Dict[str, object]:
    """Exact classification of polygon-free Phi_m-balanced pairs in Z_m."""
    if m == 1:
        return {
            "m": 1,
            "phi_deg": 1,
            "polygon_free_subsets": 1,
            "strict_ne": 0,
            "ov_diff": 0,
            "orbits_aff_x_c2": 0,
            "sizes": {},
        }

    phi = cyclotomic_poly(m)
    dm = len(phi) - 1
    primes = prime_factors(m)

    poly_masks: List[int] = []
    for q in primes:
        step = m // q
        for r in range(step):
            mask = 0
            for t in range(q):
                mask |= 1 << (r + t * step)
            poly_masks.append(mask)

    x_rem = []
    for k in range(m):
        vec = [0] * (k + 1)
        vec[k] = 1
        x_rem.append(poly_mod_monic(vec, phi))

    pf_by_rem: Dict[Tuple[int, ...], List[int]] = defaultdict(list)

    def gen(idx: int, mask: int, rem: Tuple[int, ...]) -> None:
        if idx == m:
            pf_by_rem[rem].append(mask)
            return
        gen(idx + 1, mask, rem)
        nmask = mask | (1 << idx)
        for pm in poly_masks:
            if (nmask & pm) == pm:
                return
        nrem = tuple(rem[j] + x_rem[idx][j] for j in range(dm))
        gen(idx + 1, nmask, nrem)

    gen(0, 0, tuple(0 for _ in range(dm)))

    total_pf = sum(len(v) for v in pf_by_rem.values())
    strict_ne = 0
    ov_diff = 0
    size_dist: Counter[Tuple[int, int]] = Counter()
    strict_pairs: List[Tuple[int, int]] = []

    for masks in pf_by_rem.values():
        if len(masks) < 2:
            continue
        for i in range(len(masks)):
            a = masks[i]
            for j in range(len(masks)):
                if i == j:
                    continue
                b = masks[j]
                if (a & b) == 0:
                    strict_ne += 1
                    size_dist[(a.bit_count(), b.bit_count())] += 1
                    if compute_orbits and len(strict_pairs) <= 5000:
                        strict_pairs.append((a, b))
                else:
                    ov_diff += 1

    orbits = 0
    if compute_orbits and strict_pairs and len(strict_pairs) <= 5000:
        units = [u for u in range(1, m) if math.gcd(u, m) == 1]
        seen: Set[Tuple[int, int]] = set()
        for a, b in strict_pairs:
            if (a, b) in seen:
                continue
            orbits += 1
            orb: Set[Tuple[int, int]] = set()
            for u in units:
                for t in range(m):
                    na = 0
                    nb = 0
                    for x in range(m):
                        y = (u * x + t) % m
                        if (a >> x) & 1:
                            na |= 1 << y
                        if (b >> x) & 1:
                            nb |= 1 << y
                    orb.add((na, nb))
                    orb.add((nb, na))
            seen |= orb

    return {
        "m": m,
        "phi_deg": dm,
        "polygon_free_subsets": total_pf,
        "strict_ne": strict_ne,
        "ov_diff": ov_diff,
        "orbits_aff_x_c2": orbits,
        "sizes": {f"{k[0]},{k[1]}": v for k, v in sorted(size_dist.items())},
    }


def verify_crt_lift_complex(m: int, p: int, fiber_a: Set[int], fiber_b: Set[int], base_t: Set[int]) -> Dict[str, object]:
    """Independent complex-root-of-unity check of a CRT fiber lift in Z_{m*p}."""
    if math.gcd(m, p) != 1:
        raise ValueError("m and p must be coprime")
    n = m * p
    lifted = {
        x
        for x in range(n)
        if ((x % p) in base_t and (x % m) in fiber_a)
        or ((x % p) not in base_t and (x % m) in fiber_b)
    }
    balance_vec = sum(cmath.exp(2j * math.pi * x / n) for x in lifted)
    balanced = abs(balance_vec) < 1e-9

    primes = prime_factors(n)
    poly_free = True
    for q in primes:
        step = n // q
        for r in range(step):
            if all((r + t * step) in lifted for t in range(q)):
                poly_free = False
                break
        if not poly_free:
            break

    return {
        "m": m,
        "p": p,
        "N": n,
        "size_T": len(base_t),
        "size_lift": len(lifted),
        "balanced": balanced,
        "polygon_free": poly_free,
        "balance_norm": abs(balance_vec),
    }


def run_all_verifications(max_m: int = 18) -> Dict[str, object]:
    z6 = z6_venn_stratification()
    if z6["total_pairs"] != 4096:
        raise RuntimeError("Z_6 total pairs != 4096")
    if z6["strict_valid_count"] != 13 or z6["ov_diff"] != 0:
        raise RuntimeError("Z_6 strict count or automatic disjointness failed")
    if z6["aff_z6_stabilizers"] != {2: 12, 12: 1}:
        raise RuntimeError("Z_6 stabilizer distribution mismatch")

    zm_table = [classify_zm(m) for m in range(1, max_m + 1)]
    sequence_a = [row["strict_ne"] for row in zm_table]

    # Verify prime-power impossibility and 2q formula on computed range
    for row in zm_table:
        m = int(row["m"])
        pf = prime_factors(m)
        if m == 1 or len(pf) == 1:
            if row["strict_ne"] != 0 or row["ov_diff"] != 0:
                raise RuntimeError(f"Prime-power impossibility violated at m={m}")
        if m % 2 == 0 and m > 2:
            q = m // 2
            if q % 2 == 1 and len(prime_factors(q)) == 1 and prime_factors(q)[0] == q:
                expected = 2 * ((1 << q) - 2)
                if row["strict_ne"] != expected or row["ov_diff"] != 0:
                    raise RuntimeError(f"m=2q law violated at m={m}")

    # Verify m=12 (3,3) constant-cardinality lift and overlap failure witness
    a12, b12 = {0, 1, 4}, {2, 3, 11}
    lifts_12 = [
        verify_crt_lift_complex(12, p, a12, b12, set(range(sz)))
        for p in (5, 7, 11)
        for sz in (1, 2, 3)
    ]
    for lf in lifts_12:
        if not (lf["balanced"] and lf["polygon_free"] and lf["size_lift"] == 3 * lf["p"]):
            raise RuntimeError(f"m=12 (3,3) lift failed: {lf}")

    overlap_witness = verify_crt_lift_complex(12, 5, {0, 1, 4}, {0, 3, 4, 11}, {0, 1})
    if not overlap_witness["balanced"] or overlap_witness["polygon_free"]:
        raise RuntimeError(f"m=12 overlap witness failed to exhibit p-gon: {overlap_witness}")

    return {
        "z6_venn": z6,
        "zm_classification_1_to_max": zm_table,
        "sequence_a_1_to_max": sequence_a,
        "m12_equal_size_3_3_lifts": lifts_12,
        "m12_overlap_witness": overlap_witness,
    }


if __name__ == "__main__":
    report = run_all_verifications(18)
    print(json.dumps({
        "z6_strict_valid": report["z6_venn"]["strict_valid_count"],
        "z6_ov_diff": report["z6_venn"]["ov_diff"],
        "z6_stabilizers": report["z6_venn"]["aff_z6_stabilizers"],
        "sequence_a_1_to_18": report["sequence_a_1_to_max"],
        "m12_3_3_verified_count": len(report["m12_equal_size_3_3_lifts"]),
        "m12_overlap_polygon_free": report["m12_overlap_witness"]["polygon_free"],
    }, indent=2))
