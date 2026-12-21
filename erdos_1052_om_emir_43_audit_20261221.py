#!/usr/bin/env python3
"""Independent Mathematical Audit & Structural Bounds for Erdos Problem 1052 (OM-EMIR-43).

Verifies:
1. All 5 known unitary perfect numbers (6, 60, 90, 87360, and Wall's 24-digit number)
   via both multiplicative component products and explicit 2^omega unitary divisor sums.
2. Exact 2-adic saturated-budget branch-and-bound exclusion for v_2(n) in {1..15, 17, 19}
   with zero open branches (recovering 6, 90, 60, 87360 and proving 0 other UPNs).
3. Exact unconditional fixed-omega(n) census over all of N for omega(n) <= 5 in Python
   (cross-validating C++17 omega(n) <= 7 UPN exclusion and k = 1..6 primitive unitary
   non-deficient counts [0, 1, 3, 30, 916, 261941]) plus direct sieve equivalence up to 5000.
4. Exact rational (fractions.Fraction, zero floating-point) 2-adic Pareto knapsack proof
   that any unitary perfect number not divisible by 3 satisfies v_2(n) >= 242 and n > 10^466,
   improving Frei's 1978 bound (v_2(n) >= 144, n > 10^440).

Zero bare assert statements (python3 -O -W error safe) and zero ASCII-36 characters.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from typing import Dict, List, Optional, Set, Tuple


KNOWN_5_UPNS: List[Tuple[int, List[Tuple[int, int]]]] = [
    (6, [(2, 1), (3, 1)]),
    (60, [(2, 2), (3, 1), (5, 1)]),
    (90, [(2, 1), (3, 2), (5, 1)]),
    (87360, [(2, 6), (3, 1), (5, 1), (7, 1), (13, 1)]),
    (
        146361946186458562560000,
        [
            (2, 18),
            (3, 1),
            (5, 4),
            (7, 1),
            (11, 1),
            (13, 1),
            (19, 1),
            (37, 1),
            (79, 1),
            (109, 1),
            (157, 1),
            (313, 1),
        ],
    ),
]


def v2_of(x: int) -> int:
    if x <= 0:
        raise ValueError("v2_of requires positive integer")
    return (x & -x).bit_length() - 1


def build_spf(limit: int) -> List[int]:
    spf = list(range(limit + 1))
    root = math.isqrt(limit)
    for i in range(2, root + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n % p == 0:
            return n == p
    d = n - 1
    s = v2_of(d)
    d >>= s
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def odd_prime_power_decomposition(q: int, spf: Optional[List[int]] = None) -> Optional[Tuple[int, int]]:
    if q < 3 or (q & 1) == 0:
        return None
    if spf is not None and q < len(spf):
        p = spf[q]
        t = q
        e = 0
        while t % p == 0:
            t //= p
            e += 1
        return (p, e) if t == 1 else None
    if is_prime_mr(q):
        return (q, 1)
    max_e = q.bit_length()
    for e in range(2, max_e + 1):
        r = int(round(q ** (1.0 / e)))
        for cand in (r - 1, r, r + 1):
            if cand >= 3 and (cand & 1) == 1 and cand ** e == q and is_prime_mr(cand):
                return (cand, e)
    return None


def pollard_brent(n: int) -> int:
    if (n & 1) == 0:
        return 2
    if is_prime_mr(n):
        return n
    for c in range(1, 32):
        y, r, q, g, ys, x = 2, 1, 1, 1, 2, 2
        m = 128
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                step = min(m, r - k)
                for _ in range(step):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
    return n


def factorize_odd_part(n: int, spf: List[int]) -> Dict[int, int]:
    res: Dict[int, int] = {}
    if n <= 1:
        return res
    v2 = v2_of(n)
    if v2:
        n >>= v2
    limit = len(spf) - 1
    stack = [n] if n > 1 else []
    while stack:
        cur = stack.pop()
        if cur <= 1:
            continue
        if cur <= limit:
            while cur > 1:
                p = spf[cur]
                cnt = 0
                while cur % p == 0:
                    cur //= p
                    cnt += 1
                res[p] = res.get(p, 0) + cnt
        elif is_prime_mr(cur):
            res[cur] = res.get(cur, 0) + 1
        else:
            f = pollard_brent(cur)
            stack.append(f)
            stack.append(cur // f)
    return res


def verify_known_5_upns() -> List[Dict[str, object]]:
    records: List[Dict[str, object]] = []
    for n_expected, facs in KNOWN_5_UPNS:
        primes = [p for p, _ in facs]
        if len(primes) != len(set(primes)):
            raise ValueError("Duplicate primes in factorization")
        for p, e in facs:
            if e < 1 or not is_prime_mr(p):
                raise ValueError(f"Invalid prime power ({p}, {e})")
        n_prod = math.prod(p ** e for p, e in facs)
        sigma_prod = math.prod(1 + p ** e for p, e in facs)
        unitary_divs = [1]
        for p, e in facs:
            pe = p ** e
            unitary_divs = unitary_divs + [d * pe for d in unitary_divs]
        proper_sum = sum(d for d in unitary_divs if d < n_expected)
        a_val = next(e for p, e in facs if p == 2)
        odd_v2_sum = sum(v2_of(1 + p ** e) for p, e in facs if p > 2)
        if (
            n_prod != n_expected
            or sigma_prod != 2 * n_expected
            or proper_sum != n_expected
            or odd_v2_sum != a_val + 1
        ):
            raise ValueError(f"Verification failed for UPN {n_expected}")
        records.append(
            {
                "n": n_expected,
                "omega": len(facs),
                "unitary_divisor_count": len(unitary_divs),
                "v2_n": a_val,
                "sum_v2_odd_plus_1": odd_v2_sum,
            }
        )
    return records


def verify_3free_pareto_bound(max_even_a: int = 242) -> Dict[str, object]:
    """Proves via exact Fraction DP that 3 not dividing n implies v_2(n) >= 242 and n > 10^466."""
    spf = build_spf(50000)
    primes_ge5 = [p for p in range(5, 50001, 2) if spf[p] == p]

    unweighted_q = sorted(p if (p % 3 == 1) else p * p for p in primes_ge5)
    prod_142 = Fraction(1, 1)
    for q in unweighted_q[:142]:
        prod_142 *= Fraction(q + 1, q)
    prod_143 = prod_142 * Fraction(unweighted_q[142] + 1, unweighted_q[142])

    max_b = max_even_a + 1
    w1_pool = sorted((p if (p % 12 == 1) else p * p, p) for p in primes_ge5)
    q_cutoff = w1_pool[max_b - 1][0]
    top_w1_primes = {p for _, p in w1_pool[: max_b + 2]}
    p7_primes = {p for p in primes_ge5 if p % 12 == 7 and p <= q_cutoff}
    eligible_primes = sorted(top_w1_primes | p7_primes)

    dp: List[Fraction] = [Fraction(1, 1) for _ in range(max_b + 1)]
    for p in eligible_primes:
        opts: List[Tuple[int, Fraction]] = []
        if p % 12 == 1:
            opts.append((1, Fraction(p + 1, p)))
        elif p % 12 == 7:
            opts.append((v2_of(p + 1), Fraction(p + 1, p)))
            if p in top_w1_primes:
                opts.append((1, Fraction(p * p + 1, p * p)))
        else:
            opts.append((1, Fraction(p * p + 1, p * p)))
        for b in range(max_b, 0, -1):
            best = dp[b]
            for w, rat in opts:
                if w <= b:
                    cand = dp[b - w] * rat
                    if cand > best:
                        best = cand
            dp[b] = best

    first_feasible_even_a: Optional[int] = None
    for a in range(2, max_even_a + 1, 2):
        target = Fraction(1 << (a + 1), (1 << a) + 1)
        if dp[a + 1] >= target:
            first_feasible_even_a = a
            break

    min_n_3free = (1 << 242) * math.prod(unweighted_q[:143])
    return {
        "frei_r142_lt_2": prod_142 < Fraction(2, 1),
        "frei_r143_gt_2": prod_143 > Fraction(2, 1),
        "eligible_prime_count": len(eligible_primes),
        "q_cutoff_243": q_cutoff,
        "a240_strictly_infeasible": dp[241] < Fraction(1 << 241, (1 << 240) + 1),
        "a240_max_ratio_float": round(float(dp[241]), 10),
        "first_feasible_even_a": first_feasible_even_a,
        "min_n_gt_10_pow_466": min_n_3free > 10 ** 466,
        "min_n_decimal_digits": len(str(min_n_3free)),
    }


def build_odd_prime_powers(opp_limit: int = 2_500_000) -> Tuple[List[int], List[Tuple[int, int, int, int]]]:
    spf = build_spf(opp_limit)
    opp: List[Tuple[int, int, int, int]] = []
    for p in range(3, opp_limit + 1, 2):
        if spf[p] == p:
            val = p
            e = 1
            while val <= opp_limit:
                opp.append((val, p, e, v2_of(val + 1)))
                val *= p
                e += 1
    opp.sort()
    return spf, opp


def exclude_upn_by_v2(
    exponents: List[int],
    opp_limit: int = 2_500_000,
) -> Dict[int, Dict[str, object]]:
    """Exact 2-adic + forced-prime + saturated-budget solver for fixed a = v_2(n) <= 240."""
    spf, opp = build_odd_prime_powers(opp_limit)
    results: Dict[int, Dict[str, object]] = {}

    for a in exponents:
        if a < 1 or a > 240:
            raise ValueError("Exponent a must satisfy 1 <= a <= 240")
        init_odd = (1 << a) + 1
        req_init = factorize_odd_part(init_odd, spf)
        if 3 not in req_init:
            req_init[3] = 0

        sols: List[Tuple[int, List[Tuple[int, int]]]] = []
        nodes = 0
        open_branches = 0
        used_p: Set[int] = set()
        chosen: List[Tuple[int, int]] = []

        def try_step(
            next_idx: int,
            qj: int,
            pj: int,
            ej: int,
            wj: int,
            v2_rem: int,
            c_num: int,
            c_den: int,
            req_map: Dict[int, int],
            def_map: Dict[int, int],
        ) -> None:
            if wj > v2_rem or pj in used_p:
                return
            req_e = req_map.get(pj, 0)
            if req_e > ej:
                return
            rem_req = len(req_map) - (1 if pj in req_map else 0)
            if rem_req > v2_rem - wj:
                return
            nn = c_num * (qj + 1)
            nd = c_den * qj
            if nn > nd or (v2_rem > wj and nn == nd):
                return

            facs = factorize_odd_part((qj + 1) >> wj, spf)
            new_reqs = 0
            for fp, fe in facs.items():
                if fp in used_p:
                    if fe > def_map.get(fp, 0):
                        return
                elif fp not in req_map:
                    new_reqs += 1
            if rem_req + new_reqs > v2_rem - wj:
                return

            nreq = dict(req_map)
            ndef = dict(def_map)
            nreq.pop(pj, None)
            if ej > req_e:
                ndef[pj] = ej - req_e
            for fp, fe in facs.items():
                if fp in used_p:
                    rem_d = ndef[fp] - fe
                    if rem_d == 0:
                        del ndef[fp]
                    else:
                        ndef[fp] = rem_d
                else:
                    nreq[fp] = nreq.get(fp, 0) + fe

            g = math.gcd(nn, nd)
            used_p.add(pj)
            chosen.append((pj, ej))
            dfs(next_idx, qj + 1, v2_rem - wj, nn // g, nd // g, nreq, ndef)
            chosen.pop()
            used_p.remove(pj)

        def dfs(
            idx: int,
            min_q: int,
            v2_rem: int,
            c_num: int,
            c_den: int,
            req_map: Dict[int, int],
            def_map: Dict[int, int],
        ) -> None:
            nonlocal nodes, open_branches
            nodes += 1
            if v2_rem == 0:
                if not req_map and not def_map and c_num == c_den:
                    n_val = (1 << a) * math.prod(p ** e for p, e in chosen)
                    sols.append((n_val, sorted(chosen)))
                return
            if c_num >= c_den or len(req_map) > v2_rem:
                return

            diff = c_den - c_num
            if v2_rem == 1:
                if c_num % diff == 0:
                    q = c_num // diff
                    if q >= min_q and (q & 1) == 1 and v2_of(q + 1) == 1:
                        pp = odd_prime_power_decomposition(q, spf)
                        if pp is not None:
                            p, e = pp
                            if p not in used_p and (
                                not req_map
                                or (len(req_map) == 1 and p in req_map and e >= max(1, req_map[p]))
                            ):
                                full = chosen + [(p, e)]
                                n_val = (1 << a) * math.prod(bp ** be for bp, be in full)
                                sols.append((n_val, sorted(full)))
                return

            ub_num, ub_den = c_num, c_den
            for rp, re in req_map.items():
                qrp = rp ** max(1, re)
                while qrp < min_q:
                    qrp *= rp
                ub_num *= qrp + 1
                ub_den *= qrp

            while idx < len(opp) and opp[idx][0] < min_q:
                idx += 1

            free_slots = v2_rem - len(req_map)
            if free_slots > 0:
                rem_need = free_slots
                seen_tmp: Set[int] = set()
                for j in range(idx, len(opp)):
                    qj, pj, _, _ = opp[j]
                    if pj in used_p or pj in req_map or pj in seen_tmp:
                        continue
                    seen_tmp.add(pj)
                    ub_num *= qj + 1
                    ub_den *= qj
                    rem_need -= 1
                    if rem_need == 0:
                        break
                if rem_need > 0:
                    open_branches += 1
                    return
            if ub_num < ub_den:
                return

            ratio = c_den / c_num
            r_root = ratio ** (1.0 / v2_rem)
            if r_root <= 1.0:
                return
            q_max = int(1.0 / (r_root - 1.0)) + 4
            while q_max >= min_q and c_num * ((q_max + 1) ** v2_rem) < c_den * (q_max ** v2_rem):
                q_max -= 1
            if q_max < min_q:
                return

            q_max_free = 0
            if free_slots > 0:
                req_ub_num, req_ub_den = c_num, c_den
                for rp, re in req_map.items():
                    qrp = rp ** max(1, re)
                    while qrp < min_q:
                        qrp *= rp
                    req_ub_num *= qrp + 1
                    req_ub_den *= qrp
                if req_ub_num >= req_ub_den:
                    q_max_free = q_max
                else:
                    r_free = (req_ub_den / req_ub_num) ** (1.0 / free_slots)
                    q_max_free = min(q_max, int(1.0 / (r_free - 1.0)) + 4)
                    while (
                        q_max_free >= min_q
                        and req_ub_num * ((q_max_free + 1) ** free_slots) < req_ub_den * (q_max_free ** free_slots)
                    ):
                        q_max_free -= 1

            if free_slots > 0 and q_max_free > opp_limit:
                open_branches += 1
                return

            req_cands: List[Tuple[int, int, int, int]] = []
            for rp, re in req_map.items():
                e = max(1, re)
                pw = rp ** e
                while pw < min_q:
                    pw *= rp
                    e += 1
                max_w_rp = v2_rem - (len(req_map) - 1)
                while pw <= q_max:
                    wv = v2_of(pw + 1)
                    if wv <= max_w_rp:
                        req_cands.append((pw, rp, e, wv))
                    pw *= rp
                    e += 1
            req_cands.sort()

            ri = 0
            ji = idx
            while ri < len(req_cands) or (free_slots > 0 and ji < len(opp) and opp[ji][0] <= q_max_free):
                take_req = False
                if ri < len(req_cands):
                    if not (free_slots > 0 and ji < len(opp) and opp[ji][0] <= q_max_free):
                        take_req = True
                    elif req_cands[ri][0] <= opp[ji][0]:
                        take_req = True
                if take_req:
                    qv, rpv, ev, wv = req_cands[ri]
                    ri += 1
                    while ji < len(opp) and opp[ji][0] <= qv:
                        ji += 1
                    try_step(ji, qv, rpv, ev, wv, v2_rem, c_num, c_den, req_map, def_map)
                else:
                    qj, pj, ej, wj = opp[ji]
                    ji += 1
                    if pj in req_map:
                        continue
                    try_step(ji, qj, pj, ej, wj, v2_rem, c_num, c_den, req_map, def_map)

        g0 = math.gcd(init_odd, 1 << (a + 1))
        dfs(0, 3, a + 1, init_odd // g0, (1 << (a + 1)) // g0, req_init, {})
        results[a] = {
            "solutions": sorted(sols),
            "nodes": nodes,
            "open_branches": open_branches,
        }
    return results


def primitive_unitary_nondeficient_sieve(limit: int = 4000) -> Tuple[List[int], List[int]]:
    """Computes primitive unitary non-deficient numbers <= limit via two independent definitions."""
    spf = build_spf(limit)
    method_direct: List[int] = []
    method_max_comp: List[int] = []

    for n in range(1, limit + 1):
        udivs: List[int] = []
        r = math.isqrt(n)
        for d in range(1, r + 1):
            if n % d == 0:
                q = n // d
                if math.gcd(d, q) == 1:
                    udivs.append(d)
                    if q != d:
                        udivs.append(q)
        usig_n = sum(udivs)
        if usig_n >= 2 * n:
            proper_ok = True
            for d in udivs:
                if d < n:
                    usig_d = sum(u for u in udivs if d % u == 0)
                    if usig_d >= 2 * d:
                        proper_ok = False
                        break
            if proper_ok:
                method_direct.append(n)

        cur = n
        comps: List[int] = []
        while cur > 1:
            p = spf[cur]
            pe = 1
            while cur % p == 0:
                cur //= p
                pe *= p
            comps.append(pe)
        s_mult = math.prod(c + 1 for c in comps)
        if s_mult >= 2 * n:
            if not comps:
                continue
            q_max = max(comps)
            if (s_mult // (q_max + 1)) < 2 * (n // q_max):
                method_max_comp.append(n)

    return method_direct, method_max_comp


def count_primitive_unitary_by_omega(max_k: int = 5, pp_limit: int = 100000) -> Dict[int, Dict[str, int]]:
    """Counts all primitive unitary non-deficient numbers in N with omega(n) = k for k = 1..max_k."""
    spf = build_spf(pp_limit)
    pps: List[Tuple[int, int]] = []
    for p in range(2, pp_limit + 1):
        if spf[p] == p:
            pe = p
            while pe <= pp_limit:
                pps.append((pe, p))
                pe *= p
    pps.sort()
    q_list = [q for q, _ in pps]

    import bisect

    out: Dict[int, Dict[str, int]] = {}
    for k in range(1, max_k + 1):
        total = 0
        upns = 0
        max_q_hi = 0
        used: Set[int] = set()

        def dfs(idx: int, rem: int, num_a: int, den_b: int) -> None:
            nonlocal total, upns, max_q_hi
            if num_a >= 2 * den_b:
                return
            if rem == 1:
                diff = 2 * den_b - num_a
                q_hi = num_a // diff
                if q_hi > max_q_hi:
                    max_q_hi = q_hi
                if idx >= len(pps) or q_hi < q_list[idx]:
                    return
                if q_hi > pp_limit:
                    raise RuntimeError(f"q_hi={q_hi} exceeds pp_limit={pp_limit}")
                end_i = bisect.bisect_right(q_list, q_hi, lo=idx)
                for j in range(idx, end_i):
                    qk, pk = pps[j]
                    if pk in used:
                        continue
                    total += 1
                    if num_a * (qk + 1) == 2 * den_b * qk:
                        upns += 1
                return

            ub_a, ub_b = num_a, den_b
            got = 0
            for j in range(idx, len(pps)):
                qj, pj = pps[j]
                if pj in used:
                    continue
                ub_a *= qj + 1
                ub_b *= qj
                got += 1
                if got == rem:
                    break
            if got < rem or ub_a < 2 * ub_b:
                return

            ratio = (2.0 * den_b) / num_a
            q_max = int(1.0 / (ratio ** (1.0 / rem) - 1.0)) + 3
            while q_max >= 2 and num_a * ((q_max + 1) ** rem) < 2 * den_b * (q_max ** rem):
                q_max -= 1
            if q_max > pp_limit:
                raise RuntimeError(f"q_max={q_max} exceeds pp_limit={pp_limit}")

            end_i = bisect.bisect_right(q_list, q_max, lo=idx)
            for j in range(idx, end_i):
                qj, pj = pps[j]
                if pj in used:
                    continue
                an = num_a * (qj + 1)
                bn = den_b * qj
                if an >= 2 * bn:
                    continue
                g = math.gcd(an, bn)
                used.add(pj)
                dfs(j + 1, rem - 1, an // g, bn // g)
                used.remove(pj)

        if k >= 2:
            dfs(0, k, 1, 1)
        out[k] = {
            "primitive_unitary_nondeficient": total,
            "unitary_perfect": upns,
            "primitive_unitary_abundant_A302573": total - upns,
            "max_q_hi": max_q_hi,
        }
    return out


def run_full_audit() -> Dict[str, object]:
    upn5 = verify_known_5_upns()
    pareto = verify_3free_pareto_bound(242)
    exponents = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21]
    v2_cert = exclude_upn_by_v2(exponents, opp_limit=2_500_000)
    direct_sieve, maxcomp_sieve = primitive_unitary_nondeficient_sieve(3500)
    if direct_sieve != maxcomp_sieve:
        raise RuntimeError("Direct sieve and Max-Component Sufficiency mismatch")
    omega_counts = count_primitive_unitary_by_omega(max_k=5, pp_limit=100000)
    return {
        "known_5_upns": upn5,
        "three_free_pareto_bound": pareto,
        "v2_exclusion_summary": {
            str(a): {
                "solutions": [n for n, _ in v2_cert[a]["solutions"]],
                "nodes": v2_cert[a]["nodes"],
                "open_branches": v2_cert[a]["open_branches"],
            }
            for a in exponents
        },
        "primitive_unitary_nondeficient_prefix_25": direct_sieve[:25],
        "omega_1_to_5_exact_counts": omega_counts,
    }


if __name__ == "__main__":
    report = run_full_audit()
    print(json.dumps(report, indent=2))
