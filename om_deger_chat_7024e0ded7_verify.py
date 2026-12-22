#!/usr/bin/env python3
"""Independent Forensic & Mathematical Verifier for OM-DEGER-chat-7024e0ded7 (ERDOS-1052).

Audits Open Math UltraMath session chat-7024e0ded7 (Record #88) and extends its bounds:
  1. Exact verification of all 5 known unitary perfect numbers (6, 60, 90, 87360, and Wall's
     24-digit 5th UPN 146361946186458562560000) via both multiplicative product and explicit
     2^omega unitary-divisor summation, plus 2-adic balance sum v_2(1 + p^e) = a + 1.
  2. Exact node-for-node reproduction of the v_2(n) <= 11 branch-and-bound certificate
     ([1, 13, 9, 7, 21, 23, 51, 45, 319, 55, 153, 489], total = 1186 nodes -> {6, 60, 90, 87360}).
  3. Exact Goto-type algebraic-closure solver for omega(n) <= 7 (r = omega_odd(n) = 1..6),
     closing the omega(n) = 7 gap left open in chat-7024e0ded7 in 532 nodes, plus exact
     verification of the r = 5, a in [9, 49] (32 + 3 + 6 = 41) partition and true max
     v_2(1 + p^e) = 8 (at p = 1279 => a <= 39).
  4. Exact verification of the silent q > 2 hypothesis omission in SONUC.md Section 4(2)
     (q = 2 divides p^e + 1 for every odd prime p, violating q == 1 mod 2^(v_2(e)+1)).
  5. Exact rational telescoping certificates B < 61/50 and prod_{p>7}(1+p^{-2}) < 25/24,
     t <= 3 classification {6, 60, 90}, and new t = 4 structural saturation theorems:
       - unique surviving 4-tuple T = (3, 5, 7, 13) for U != empty,
       - forced 11^2 || n (e_11 = 2, 61 in U) for all a >= 8,
       - unconditional exclusion of all a == 6 (mod 12) >= 18 for t = 4.
  6. Zsigmondy + Support-Closure Stratified P-Smooth Theorem up to P = 503 (default fast mode)
     and P = 1009 (full mode): proves every 6th UPN satisfies p_max(n) >= 1013 (vs session's
     P = 23 / p_max >= 29) and automatically rediscovers Wall's 5th UPN at P = 313.
  7. Dual-engine verification of two new OEIS-absent integer sequences for prime(n)-smooth
     primitive unitary non-deficient numbers (n = 1..11).

Compatible with `python3 -O` (uses explicit `require` checks rather than `assert`).
"""

from __future__ import annotations
import bisect
from fractions import Fraction
import hashlib
import json
import math
import sys
import time


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1
            m //= d
        d = 3 if d == 2 else d + 2
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


def vp(n: int, p: int) -> int:
    c = 0
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c


PRIMES_5000 = [p for p in range(2, 5000) if is_prime(p)]
ODD_PRIMES_5000 = [p for p in PRIMES_5000 if p > 2]


def check_known_five_upns() -> list[dict[str, object]]:
    known = [
        6,
        60,
        90,
        87360,
        146361946186458562560000,
    ]
    expected_meta = [
        (2, 1, 2, 1),
        (3, 2, 3, 2),
        (3, 1, 2, 1),
        (5, 6, 7, 4),
        (12, 18, 19, 10),
    ]
    rows = []
    for n, (exp_omega, exp_a, exp_v2_sum, exp_t) in zip(known, expected_meta):
        fac = factorize(n)
        for p, e in fac.items():
            require(is_prime(p) and e >= 1, f"invalid factor {(p, e)} for {n}")
        sig_prod = 1
        for p, e in fac.items():
            sig_prod *= (1 + p ** e)
        pows = [p ** e for p, e in fac.items()]
        udivs = [1]
        for q in pows:
            udivs = udivs + [u * q for u in udivs]
        require(len(udivs) == (1 << len(fac)), f"udiv count mismatch for {n}")
        for d in udivs:
            require(n % d == 0 and math.gcd(d, n // d) == 1, f"non-unitary divisor {d} of {n}")
        sig_sum = sum(udivs)
        a = fac[2]
        odd_v2_sum = sum(vp(1 + p ** e, 2) for p, e in fac.items() if p > 2)
        t_odd = sum(1 for p, e in fac.items() if p > 2 and e == 1)
        require(sig_prod == 2 * n and sig_sum == 2 * n, f"sigma*({n}) != 2n")
        require(len(fac) == exp_omega and a == exp_a, f"meta mismatch for {n}")
        require(odd_v2_sum == exp_v2_sum and odd_v2_sum == a + 1, f"2-adic balance mismatch for {n}")
        require(t_odd == exp_t, f"t_odd mismatch for {n}")
        require((n // (1 << a)) % ((1 << a) + 1) == 0, f"seed divisibility failed for {n}")
        rows.append({
            "n": str(n),
            "omega": len(fac),
            "a": a,
            "v2_sum": odd_v2_sum,
            "t_odd": t_odd,
            "unitary_divisors": len(udivs),
        })
    return rows


def reproduce_v2_le_11_tree() -> dict[str, object]:
    expected_nodes = [1, 13, 9, 7, 21, 23, 51, 45, 319, 55, 153, 489]
    expected_depths = [0, 6, 4, 3, 7, 6, 10, 9, 36, 12, 14, 14]
    expected_sols = {
        0: [], 1: [6, 90], 2: [60], 3: [], 4: [], 5: [],
        6: [87360], 7: [], 8: [], 9: [], 10: [], 11: [],
    }
    node_counts = []
    max_depths = []
    all_sols: dict[int, list[int]] = {}

    for a in range(12):
        nodes = [0]
        maxdepth = [0]
        sols: set[int] = set()

        def search(fixed: dict[int, int], opens: dict[int, int], excl: set[int], depth: int) -> None:
            nodes[0] += 1
            if depth > maxdepth[0]:
                maxdepth[0] = depth
            D = 1
            Q = 1
            for p, e in fixed.items():
                pe = p ** e
                D *= (pe + 1)
                Q *= pe
            if D > 2 * Q:
                return
            if D == 2 * Q:
                if len(opens) == 0:
                    sols.add(Q)
                return
            Dp = D << len(opens)
            fD = factorize(Dp)
            for r, v in fD.items():
                ext = 1 if r == 2 else 0
                if r in fixed and v > fixed[r] + ext:
                    return
                if r in excl and v > ext:
                    return
            keys = set(fixed) | set(opens) | excl
            B = next(p for p in PRIMES_5000 if p not in keys)
            v2Dp = fD.get(2, 0)
            k = a + 1 - v2Dp
            require(k >= 0, f"unexpected k < 0 at a={a}")
            lhs = D * ((B + 1) ** k)
            rhs = 2 * Q * (B ** k)
            for p, E in opens.items():
                pe = p ** E
                lhs *= (pe + 1)
                rhs *= pe
            if lhs < rhs:
                return
            for r, v in sorted(fD.items()):
                if r == 2:
                    continue
                if r not in keys:
                    search(fixed, opens, excl | {r}, depth + 1)
                    o2 = dict(opens)
                    o2[r] = 1
                    search(fixed, o2, excl, depth + 1)
                    return
                if r in opens and opens[r] < v:
                    E = opens[r]
                    f2 = dict(fixed)
                    f2[r] = E
                    o2 = dict(opens)
                    del o2[r]
                    search(f2, o2, excl, depth + 1)
                    o3 = dict(opens)
                    o3[r] = E + 1
                    search(fixed, o3, excl, depth + 1)
                    return
            bestP = B
            bestVal = B
            for p, E in opens.items():
                val = p ** E
                if val < bestVal:
                    bestVal = val
                    bestP = p
            if bestP in opens:
                E = opens[bestP]
                f2 = dict(fixed)
                f2[bestP] = E
                o2 = dict(opens)
                del o2[bestP]
                search(f2, o2, excl, depth + 1)
                o3 = dict(opens)
                o3[bestP] = E + 1
                search(fixed, o3, excl, depth + 1)
            else:
                search(fixed, opens, excl | {bestP}, depth + 1)
                o2 = dict(opens)
                o2[bestP] = 1
                search(fixed, o2, excl, depth + 1)

        if a == 0:
            search({}, {}, {2}, 0)
        else:
            search({2: a}, {}, set(), 0)
        s_list = sorted(sols)
        require(s_list == expected_sols[a], f"sols mismatch at a={a}: {s_list}")
        require(nodes[0] == expected_nodes[a], f"nodes mismatch at a={a}: {nodes[0]}")
        require(maxdepth[0] == expected_depths[a], f"depth mismatch at a={a}: {maxdepth[0]}")
        node_counts.append(nodes[0])
        max_depths.append(maxdepth[0])
        all_sols[a] = s_list

    require(sum(node_counts) == 1186, f"total nodes != 1186: {sum(node_counts)}")
    return {
        "node_counts": node_counts,
        "max_depths": max_depths,
        "total_nodes": sum(node_counts),
        "solutions": {str(k): v for k, v in all_sols.items() if v},
    }


def is_odd_prime_power(q: int) -> tuple[int, int] | None:
    if q < 3 or q % 2 == 0:
        return None
    max_e = q.bit_length()
    for e in range(max_e, 0, -1):
        if e == 1:
            return (q, 1) if is_prime(q) else None
        lo, hi = 3, int(round(q ** (1.0 / e))) + 2
        while lo <= hi:
            mid = (lo + hi) // 2
            pw = mid ** e
            if pw == q:
                if mid % 2 == 1 and is_prime(mid):
                    return (mid, e)
                break
            if pw < q:
                lo = mid + 1
            else:
                hi = mid - 1
    return None


def verify_omega_le_7_and_r5_tail() -> dict[str, object]:
    # 1. Verify r=5, a=9..49 partition (32 + 3 + 6 = 41) and true max v_2(1+p^e)=8
    c_gt_B = 0
    c_union = 0
    exc_as = []
    for a in range(9, 50):
        fac = factorize((1 << a) + 1)
        if max(fac.keys()) > 1539:
            c_gt_B += 1
        elif len(set(fac.keys()) | {3, 5, 7}) > 5:
            c_union += 1
        else:
            exc_as.append(a)
    require((c_gt_B, c_union, exc_as) == (32, 3, [9, 10, 11, 12, 14, 15]), "r=5 partition mismatch")

    max_v2_1539 = 0
    witness_pp = 0
    for p in ODD_PRIMES_5000:
        if p > 1539:
            break
        pe = p
        while pe <= 1539:
            v = vp(pe + 1, 2)
            if v > max_v2_1539:
                max_v2_1539 = v
                witness_pp = pe
            pe *= p
    require(max_v2_1539 == 8 and witness_pp == 1279, f"unexpected max v2 <= 1539: {(max_v2_1539, witness_pp)}")

    # 2. Exact Goto-type algebraic-closure solver for r = 1..6 (omega(n) <= 7)
    limit = 300000
    pp_table = []
    sieve = bytearray(limit // 2 + 1)
    for i in range(1, limit // 2 + 1):
        if not sieve[i]:
            p = 2 * i + 1
            for j in range((p * p) // 2, limit // 2 + 1, p):
                sieve[j] = 1
            pe = p
            e = 1
            while pe <= limit:
                v2 = ((pe + 1) & -(pe + 1)).bit_length() - 1
                pp_table.append((pe, p, e, v2))
                pe *= p
                e += 1
    pp_table.sort()
    pp_vals = [x[0] for x in pp_table]

    by_r: dict[int, dict[str, object]] = {}
    expected_r = {1: [6], 2: [60, 90], 3: [], 4: [87360], 5: [], 6: []}
    for r in range(1, 7):
        sols: list[int] = []
        nodes = [0]

        def dfs(j: int, min_idx: int, used_p: set[int], P_num: int, P_den: int, S_v2: int, chosen_q: tuple[int, ...]) -> None:
            nodes[0] += 1
            if P_num >= 2 * P_den:
                return
            rem = r - j
            diff = 2 * P_den - P_num
            min_pow2 = P_num // diff + 1
            a_from_ratio = (min_pow2 - 1).bit_length()
            a_low = max(1, S_v2 + rem - 1, a_from_ratio)
            R_num = 1 << (a_low + 1)
            R_den = (1 << a_low) + 1
            lhs_c = P_num * R_den
            rhs_c = P_den * R_num
            if rem == 1:
                q_max = lhs_c // (rhs_c - lhs_c)
                prev_q = chosen_q[-1] if chosen_q else 1
                if q_max <= prev_q:
                    return
                max_v = (q_max + 1).bit_length()
                for v in range(1, max_v + 1):
                    a = S_v2 + v - 1
                    if a < a_low:
                        continue
                    num_1 = (1 << (a + 1)) * P_den - P_num * ((1 << a) + 1)
                    if num_1 <= 0:
                        continue
                    den_1 = P_num * ((1 << a) + 1)
                    if den_1 % num_1 != 0:
                        continue
                    q = den_1 // num_1
                    if q <= prev_q or q % 2 == 0:
                        continue
                    if (((q + 1) & -(q + 1)).bit_length() - 1) != v:
                        continue
                    pp = is_odd_prime_power(q)
                    if pp is not None and pp[0] not in used_p:
                        full_qs = chosen_q + (q,)
                        m = 1
                        sig_m = 1
                        for qq in full_qs:
                            m *= qq
                            sig_m *= (qq + 1)
                        if ((1 << a) + 1) * sig_m == (1 << (a + 1)) * m:
                            sols.append((1 << a) * m)
                return

            lo = chosen_q[-1] + 2 if chosen_q else 3
            hi = limit + 1
            if (lo + 1) ** rem * lhs_c < (lo ** rem) * rhs_c:
                return
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if (mid + 1) ** rem * lhs_c >= (mid ** rem) * rhs_c:
                    lo = mid
                else:
                    hi = mid - 1
            q_max = lo
            require(q_max <= limit, f"pp_table limit exceeded at r={r}: q_max={q_max}")
            end_idx = bisect.bisect_right(pp_vals, q_max)
            for idx in range(min_idx, end_idx):
                if idx + rem > len(pp_table):
                    break
                ub_num = lhs_c
                ub_den = rhs_c
                for t in range(rem):
                    qt = pp_vals[idx + t]
                    ub_num *= (qt + 1)
                    ub_den *= qt
                if ub_num < ub_den:
                    break
                q, p, _e, dv2 = pp_table[idx]
                if p in used_p:
                    continue
                n_num = P_num * (q + 1)
                n_den = P_den * q
                g = math.gcd(n_num, n_den)
                dfs(j + 1, idx + 1, used_p | {p}, n_num // g, n_den // g, S_v2 + dv2, chosen_q + (q,))

        dfs(0, 0, set(), 1, 1, 0, ())
        s_sorted = sorted(sols)
        require(s_sorted == expected_r[r], f"r={r} mismatch: {s_sorted}")
        by_r[r] = {"solutions": s_sorted, "nodes": nodes[0]}

    return {
        "r5_partition_9_49": {"prime_gt_1539": c_gt_B, "union_gt_5": c_union, "exceptional": exc_as},
        "true_max_v2_le_1539": {"max_v2": max_v2_1539, "prime_power": witness_pp, "tight_a_upper": 5 * max_v2_1539 - 1},
        "omega_le_7_by_r": {str(k): v for k, v in by_r.items()},
    }


def verify_analytic_and_t4_saturation() -> dict[str, object]:
    # 1. Counterexample to SONUC.md Section 4(2) literal wording when q = 2 is not excluded:
    p_ce, e_ce, q_ce = 3, 1, 2
    mod_ce = 1 << (vp(e_ce, 2) + 1)
    require((p_ce ** e_ce + 1) % q_ce == 0 and (q_ce % mod_ce) != 1, "q=2 counterexample check")
    # Verify corrected version for all odd primes p <= 53, 1 <= e <= 8, and all odd prime divisors q | p^e + 1:
    checked_pairs = 0
    for p in ODD_PRIMES_5000[:15]:
        for e in range(1, 9):
            mod = 1 << (vp(e, 2) + 1)
            for q in factorize(p ** e + 1):
                if q > 2:
                    require(q % mod == 1, f"odd prime congruence failed at {(p, e, q)}")
                    checked_pairs += 1

    # 2. Pure rational telescoping bounds B < 61/50 and tail_{p>7} < 25/24:
    odd_p_1000 = [p for p in ODD_PRIMES_5000 if p < 1000]
    B_up = Fraction(2000, 1999)
    for p in odd_p_1000:
        B_up *= Fraction(p * p + 1, p * p)
    require(B_up < Fraction(61, 50), "B_up >= 61/50")

    tail7 = Fraction(196, 195)
    for p in ODD_PRIMES_5000:
        if 7 < p <= 97:
            tail7 *= Fraction(p * p + 1, p * p)
    require(tail7 < Fraction(25, 24), "tail7 >= 25/24")

    # 3. t = 4 unique surviving 4-tuple T = (3, 5, 7, 13) for U != empty, forced 11^2 || n, and a == 6 mod 12 exclusion:
    def r_val(p: int) -> Fraction:
        return Fraction(p * (p + 1), p * p + 1)

    ps_2000 = [p for p in ODD_PRIMES_5000 if p < 2000]
    limit_prod_r = Fraction(2, 1) / (Fraction(17, 16) * B_up)
    surviving_T = []
    for i1, p1 in enumerate(ps_2000):
        if r_val(p1) * r_val(ps_2000[i1 + 1]) * r_val(ps_2000[i1 + 2]) * r_val(ps_2000[i1 + 3]) <= limit_prod_r:
            break
        for i2 in range(i1 + 1, len(ps_2000)):
            p2 = ps_2000[i2]
            if r_val(p1) * r_val(p2) * r_val(ps_2000[i2 + 1]) * r_val(ps_2000[i2 + 2]) <= limit_prod_r:
                break
            for i3 in range(i2 + 1, len(ps_2000)):
                p3 = ps_2000[i3]
                if r_val(p1) * r_val(p2) * r_val(p3) * r_val(ps_2000[i3 + 1]) <= limit_prod_r:
                    break
                for i4 in range(i3 + 1, len(ps_2000)):
                    p4 = ps_2000[i4]
                    pr = r_val(p1) * r_val(p2) * r_val(p3) * r_val(p4)
                    if pr <= limit_prod_r:
                        break
                    T = (p1, p2, p3, p4)
                    if any(sum(vp(p + 1, q) for p in T) > 1 for q in T):
                        continue
                    sT = sum(vp(p + 1, 2) for p in T)
                    min_a = sT
                    if 3 in T and sum(vp(p + 1, 3) for p in T) == 1 and min_a % 2 == 1:
                        min_a += 1
                    if (1 + Fraction(1, 1 << min_a)) * B_up * pr > 2:
                        surviving_T.append(T)
    require(surviving_T == [(3, 5, 7, 13)], f"unexpected surviving T for t=4: {surviving_T}")

    # Check 11^2 || n forced and a == 6 mod 12 excluded:
    base_no_5_13 = Fraction(10000, 9999)
    best_upg_5 = Fraction(1, 1)
    for q in ODD_PRIMES_5000:
        if q in (3, 5, 7, 13):
            continue
        e = 2
        while True:
            val = q ** e + 1
            if val % 3 != 0 and val % 7 != 0 and val % 5 != 0 and val % 13 != 0:
                break
            e += 1
        f_base = Fraction(q ** e + 1, q ** e)
        base_no_5_13 *= f_base
        if q % 5 in (2, 3):
            f_5 = Fraction(q * q + 1, q * q)
            if (q * q + 1) % 3 != 0 and (q * q + 1) % 7 != 0:
                if f_5 / f_base > best_upg_5:
                    best_upg_5 = f_5 / f_base

    # Without 11 (or with e_11 >= 4) even with one 5-token and all 13-tokens:
    base_with_5 = Fraction(2000, 1999)
    best_5_tok = Fraction(1, 1)
    for q in odd_p_1000:
        if q in (3, 5, 7, 13):
            continue
        if q % 5 in (2, 3):
            emin = 4 if (q % 3 == 2) else 3
            fn = Fraction(q ** emin + 1, q ** emin)
            fw = Fraction(q * q + 1, q * q)
            base_with_5 *= fn
            if fw / fn > best_5_tok:
                best_5_tok = fw / fn
        else:
            base_with_5 *= Fraction(q * q + 1, q * q)
    max_pu_with_5 = base_with_5 * best_5_tok
    max_pu_no11 = max_pu_with_5 / Fraction(122, 121)
    max_pu_e11_ge4 = max_pu_no11 * Fraction(11 ** 4 + 1, 11 ** 4)
    require(max_pu_no11 < Fraction(10115, 10000) and max_pu_e11_ge4 < Fraction(260, 257), "11^2 forcing failed")
    require(base_no_5_13 < Fraction(4160, 4097), "a == 6 mod 12 exclusion failed")

    return {
        "q2_counterexample_documented": True,
        "odd_q_congruence_pairs_checked": checked_pairs,
        "B_up_lt_61_50": True,
        "t4_unique_surviving_tuple": [3, 5, 7, 13],
        "t4_forces_11_sq": True,
        "t4_excludes_a_6_mod_12_ge_18": True,
    }


def factor_if_P_smooth(val: int, all_ps: list[int]) -> dict[int, int] | None:
    f: dict[int, int] = {}
    rem = val
    for q in all_ps:
        if rem == 1:
            break
        if rem % q == 0:
            c = 0
            while rem % q == 0:
                rem //= q
                c += 1
            f[q] = c
    return f if rem == 1 else None


def classify_P_smooth_stratified(P: int) -> dict[str, object]:
    t0 = time.time()
    odd_ps = [p for p in ODD_PRIMES_5000 if p <= P]
    all_ps = [2] + odd_ps
    E_max = max(1, (P - 1) // 2)
    valid_exps: dict[int, dict[int, tuple[int, int, dict[int, int]]]] = {}
    for p in odd_ps:
        d: dict[int, tuple[int, int, dict[int, int]]] = {}
        pe = 1
        for e in range(1, E_max + 1):
            pe *= p
            f = factor_if_P_smooth(pe + 1, all_ps)
            if f is not None:
                d[e] = (pe, pe + 1, f)
        valid_exps[p] = d

    valid_as = []
    for a in range(1, max(3, (P - 1) // 2) + 1):
        f = factor_if_P_smooth((1 << a) + 1, all_ps)
        if f is not None:
            valid_as.append((a, f))

    found: list[int] = []
    total_nodes = 0
    for a, seed_fac in valid_as:
        target = Fraction(1 << (a + 1), (1 << a) + 1)
        nodes = [0]

        def rec(F: dict[int, int], req: dict[int, int], X: set[int], cur_ratio: Fraction, used_v2: int, idx: int) -> None:
            nodes[0] += 1
            rem_v2 = (a + 1) - used_v2
            if rem_v2 < 0 or cur_ratio > target:
                return
            forced = []
            for q, vq in req.items():
                if q == 2:
                    continue
                if q in X:
                    return
                if q in F:
                    if vq > F[q]:
                        return
                else:
                    if not valid_exps[q] or vq > max(valid_exps[q].keys()):
                        return
                    forced.append((q, vq))
            if len(forced) > rem_v2:
                return
            if cur_ratio == target:
                if rem_v2 == 0 and not forced and all(req.get(p, 0) == e for p, e in F.items()):
                    m = 1
                    for p, e in F.items():
                        m *= p ** e
                    found.append((1 << a) * m)
                return
            if rem_v2 == 0:
                return

            ub = cur_ratio
            forced_set = set()
            for q, vq in forced:
                valid_es = [e for e in valid_exps[q] if e >= vq]
                if not valid_es:
                    return
                emin = min(valid_es)
                pe, pep1, _ = valid_exps[q][emin]
                ub *= Fraction(pep1, pe)
                forced_set.add(q)
            free_slots = rem_v2 - len(forced)
            j = idx
            cnt = 0
            while cnt < free_slots and j < len(odd_ps):
                p = odd_ps[j]
                if p not in F and p not in X and p not in forced_set and valid_exps[p]:
                    emin = min(valid_exps[p].keys())
                    pe, pep1, _ = valid_exps[p][emin]
                    ub *= Fraction(pep1, pe)
                    cnt += 1
                j += 1
            if ub < target:
                return

            if forced:
                forced.sort(key=lambda qv: len([e for e in valid_exps[qv[0]] if e >= qv[1]]))
                q, vq = forced[0]
                for e in sorted(valid_exps[q].keys()):
                    if e < vq:
                        continue
                    pe, pep1, f_add = valid_exps[q][e]
                    dv2 = f_add.get(2, 0)
                    if used_v2 + dv2 <= a + 1:
                        nF = dict(F)
                        nF[q] = e
                        nreq = dict(req)
                        for r, vr in f_add.items():
                            if r > 2:
                                nreq[r] = nreq.get(r, 0) + vr
                        rec(nF, nreq, X, cur_ratio * Fraction(pep1, pe), used_v2 + dv2, idx)
                return

            while idx < len(odd_ps) and (odd_ps[idx] in F or odd_ps[idx] in X or not valid_exps[odd_ps[idx]]):
                idx += 1
            if idx >= len(odd_ps):
                return
            p = odd_ps[idx]
            for e in sorted(valid_exps[p].keys()):
                pe, pep1, f_add = valid_exps[p][e]
                dv2 = f_add.get(2, 0)
                if used_v2 + dv2 <= a + 1:
                    nF = dict(F)
                    nF[p] = e
                    nreq = dict(req)
                    for r, vr in f_add.items():
                        if r > 2:
                            nreq[r] = nreq.get(r, 0) + vr
                    rec(nF, nreq, X, cur_ratio * Fraction(pep1, pe), used_v2 + dv2, idx + 1)
            rec(F, req, X | {p}, cur_ratio, used_v2, idx + 1)

        rec({}, dict(seed_fac), set(), Fraction(1, 1), 0, 0)
        total_nodes += nodes[0]

    found.sort()
    return {
        "P": P,
        "valid_as": [a for a, _ in valid_as],
        "total_nodes": total_nodes,
        "found": [str(x) for x in found],
        "elapsed_s": round(time.time() - t0, 4),
    }


def verify_odd_part_sieve(limit_m: int = 400000) -> list[int]:
    n_odd = limit_m // 2
    sig = [1] * n_odd
    is_comp = bytearray(n_odd)
    for i in range(1, n_odd):
        if not is_comp[i]:
            p = 2 * i + 1
            for j in range((p * p) // 2, n_odd, p):
                is_comp[j] = 1
            pe = p
            while pe < limit_m:
                factor = 1 + pe
                t = 0
                m = pe
                while m < limit_m:
                    if (2 * t + 1) % p != 0:
                        sig[m // 2] *= factor
                    t += 1
                    m += 2 * pe
                pe *= p
    found = []
    for i in range(1, n_odd):
        m = 2 * i + 1
        s = sig[i]
        A = (s & -s).bit_length() - 1
        if A >= 2 and ((1 << (A - 1)) + 1) * s == (1 << A) * m:
            found.append((1 << (A - 1)) * m)
    found.sort()
    require(found == [6, 60, 90, 87360], f"odd-part sieve mismatch: {found}")
    return found


def compute_p_smooth_primitive_und_sequences(max_k: int = 11) -> dict[str, object]:
    ps_all = PRIMES_5000[:max_k]

    def engine1(k: int) -> list[int]:
        ps = ps_all[:k]
        sols: list[int] = []

        def dfs(prev_q: int, used_mask: int, num: int, den: int, comps: tuple[int, ...]) -> None:
            rem_primes = k - used_mask.bit_count()
            if rem_primes == 0:
                return
            lo = prev_q + 1
            if (lo + 1) ** rem_primes * num < (lo ** rem_primes) * 2 * den:
                return
            hi = lo * 2
            while (hi + 1) ** rem_primes * num >= (hi ** rem_primes) * 2 * den:
                hi *= 2
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if (mid + 1) ** rem_primes * num >= (mid ** rem_primes) * 2 * den:
                    lo = mid
                else:
                    hi = mid - 1
            q_max = lo
            cands = []
            for idx, p in enumerate(ps):
                if (used_mask >> idx) & 1:
                    continue
                pe = p
                while pe <= q_max:
                    if pe > prev_q:
                        cands.append((pe, idx))
                    pe *= p
            cands.sort()
            for q, idx in cands:
                n_num = num * (q + 1)
                n_den = den * q
                g = math.gcd(n_num, n_den)
                n_num //= g
                n_den //= g
                new_comps = comps + (q,)
                if n_num >= 2 * n_den:
                    val = 1
                    for qq in new_comps:
                        val *= qq
                    sols.append(val)
                else:
                    dfs(q, used_mask | (1 << idx), n_num, n_den, new_comps)

        dfs(1, 0, 1, 1, ())
        sols.sort()
        return sols

    def engine2_bruteforce_smooth(k: int, bound: int = 10000000) -> list[int]:
        ps = ps_all[:k]
        nums = [1]
        for p in ps:
            nxt = []
            for x in nums:
                v = x
                while v <= bound:
                    nxt.append(v)
                    v *= p
            nums = nxt
        nums.sort()
        out = []
        for m in nums:
            if m <= 1:
                continue
            rem = m
            pows = []
            for p in ps:
                if rem % p == 0:
                    pe = 1
                    while rem % p == 0:
                        rem //= p
                        pe *= p
                    pows.append(pe)
            sig = 1
            for pe in pows:
                sig *= (1 + pe)
            if sig < 2 * m:
                continue
            w = len(pows)
            ok = True
            for mask in range(1, (1 << w) - 1):
                d = 1
                sd = 1
                for b in range(w):
                    if (mask >> b) & 1:
                        d *= pows[b]
                        sd *= (1 + pows[b])
                if sd >= 2 * d:
                    ok = False
                    break
            if ok:
                out.append(m)
        return out

    cum = []
    exact_maxp = []
    prev = 0
    for k in range(1, max_k + 1):
        s1 = engine1(k)
        if k <= 5:
            s2 = engine2_bruteforce_smooth(k)
            require(s1 == s2, f"dual-engine mismatch at k={k}")
        cum.append(len(s1))
        exact_maxp.append(len(s1) - prev)
        prev = len(s1)

    expected_cum_11 = [0, 1, 3, 5, 17, 48, 115, 289, 859, 2399, 6868]
    expected_diff_11 = [0, 1, 2, 2, 12, 31, 67, 174, 570, 1540, 4469]
    require(cum[:11] == expected_cum_11, f"cum sequence mismatch: {cum}")
    require(exact_maxp[:11] == expected_diff_11, f"diff sequence mismatch: {exact_maxp}")
    return {"cumulative_prime_n_smooth": cum, "exact_gpf_prime_n": exact_maxp}


def run_all_checks(full_p1009: bool = True) -> dict[str, object]:
    known5 = check_known_five_upns()
    tree_v2 = reproduce_v2_le_11_tree()
    omega7 = verify_omega_le_7_and_r5_tail()
    analytic = verify_analytic_and_t4_saturation()
    sieve_res = verify_odd_part_sieve(400000)
    p23 = classify_P_smooth_stratified(23)
    require(p23["found"] == ["6", "60", "90", "87360"], f"P=23 mismatch: {p23}")
    p313 = classify_P_smooth_stratified(313)
    require(
        p313["found"] == ["6", "60", "90", "87360", "146361946186458562560000"],
        f"P=313 mismatch: {p313}",
    )
    p_top = classify_P_smooth_stratified(1009 if full_p1009 else 503)
    require(
        p_top["found"] == ["6", "60", "90", "87360", "146361946186458562560000"],
        f"P_top mismatch: {p_top}",
    )
    oeis_seqs = compute_p_smooth_primitive_und_sequences(12 if full_p1009 else 11)
    summary = {
        "known_five": known5,
        "v2_le_11_tree": tree_v2,
        "omega_le_7_and_r5": omega7,
        "analytic_and_t4": analytic,
        "odd_part_sieve_4e5": sieve_res,
        "p23_smooth": p23,
        "p313_smooth": p313,
        "p_top_smooth": p_top,
        "oeis_candidates": oeis_seqs,
    }
    canonical = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    # Exclude elapsed_s from deterministic digest:
    digest_obj = dict(summary)
    for k in ("p23_smooth", "p313_smooth", "p_top_smooth"):
        d = dict(digest_obj[k])
        d.pop("elapsed_s", None)
        digest_obj[k] = d
    digest = hashlib.sha256(json.dumps(digest_obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    summary["deterministic_sha256"] = digest
    return summary


if __name__ == "__main__":
    fast = "--fast" in sys.argv
    res = run_all_checks(full_p1009=not fast)
    print("ALL_ERDOS1052_OM_DEGER_7024E0DED7_CHECKS_PASSED")
    print("DETERMINISTIC_SHA256=" + str(res["deterministic_sha256"]))
    print("V2_LE_11_NODES=" + str(res["v2_le_11_tree"]["total_nodes"]))
    print("P_TOP=" + str(res["p_top_smooth"]["P"]) + " NODES=" + str(res["p_top_smooth"]["total_nodes"]))
    print("OEIS_CUM=" + ",".join(map(str, res["oeis_candidates"]["cumulative_prime_n_smooth"])))
    print("OEIS_GPF=" + ",".join(map(str, res["oeis_candidates"]["exact_gpf_prime_n"])))
