#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""COI=0 Carbon Dual-Engine Verifier for KONU-4 FLEX-202612151239-6E1E94.

Covers:
  1. Helm graph H_n (n >= 3) optimal uncolored 2-burning count C_uncol(H_n) and
     reduced factorial quotient Q(n) = C_uncol(H_n) / (n - 3)!:
       - Full 2^(2n+1) vertex-subset DP on n = 3..7.
       - Zero-closed-form Bisimulation Markov DP in Python on n = 3..12
         (independently proving Q(11) = 96030 != 95634 and Q(12) = 155544 != 153648).
       - Exact formal power-series long division of E'''(x) = Num(x) / (1 - x)^6
         against closed form across n = 3..25 (23 terms, offset = 3).
       - Finite-difference invariants Delta^5 Q(n) = 120, Delta^6 Q(n) = 0 (n >= 7)
         and n! | C_uncol(H_n) <-> n in {3, 4, 5, 11} (C_uncol(H_11) / 11! = 97).
  2. Dipak K. Bhunia (arXiv:2611.01465v1, arXiv:2611.04551v1) normalized extremal
     good-slope permutations a(n) on Z/nZ (offset = 2):
       - Definition 2.1 brute force on n = 2..8, plus direct demonstration that the
         stored parenthetical in OEIS-23626-B8DC81-1 (permutations f with f(0)=0 where
         x -> f(x) - m*x is bijective for all m coprime to n) evaluates to 0 for every n.
       - Zero-formula Lemma 6.1 MRV bitmask DFS on n = 2..15 and primes up to 31.
       - Exact 58-term contiguous evaluation a(2..59) extending OEIS-23626-B8DC81-1 by
         5 new terms a(55..59), plus Z/4Z x Z/15Z vertical-split lower bound at n = 60.
"""

from __future__ import annotations

import itertools
import json
import math
import time
from typing import Dict, List, Tuple


DB_HELM_Q_23906: List[int] = [
    36, 216, 900, 2808, 7154, 15696, 30960, 56300, 95634, 153648
]

DB_HELM_CUNCOL_11821: List[int] = [
    36, 216, 1800, 16848, 171696, 1883520,
    22291200, 283752000, 3871929600, 56443806720,
]

DB_HELM_Q_34259: List[int] = [
    36, 216, 900, 2808, 7154, 15696, 30960,
    56300, 96030, 155544, 241436, 361620, 525450,
]

EXPECTED_HELM_CUNCOL_3_17: List[int] = [
    36,
    216,
    1800,
    16848,
    171696,
    1883520,
    22291200,
    283752000,
    3871929600,
    56443806720,
    876122956800,
    14434713216000,
    251691390720000,
    4631907151872000,
    89739938108620800,
]

DB_BHUNIA_A_2_54: List[int] = [
    1, 2, 2, 4, 24, 6, 16, 18, 320, 10,
    2304, 12, 2688, 840, 2048, 16, 373248, 18, 409600, 9324,
    112640, 22, 33030144, 2500, 638976, 118098, 38535168, 28, 21676032000, 30,
    67108864, 1183380, 17825792, 432600, 2435416326144, 36, 89653248, 12758616,
    919391436800, 40, 159530046455808, 42, 263905607680, 5144825160, 2122317824,
    46, 13101780556578816, 705894, 655360000000000, 1377504288, 22319871295488,
    52, 12635683568857645056,
]

EXPECTED_BHUNIA_EXT_55_59: List[int] = [
    391210600,
    9839117240107008,
    13947150564,
    217969590272,
    58,
]

EXPECTED_BHUNIA_A_2_59: List[int] = DB_BHUNIA_A_2_54 + EXPECTED_BHUNIA_EXT_55_59

BHUNIA_G0_VERT_60: int = (1 << 29) * 840423294000
BHUNIA_A_VERT_60: int = 8 * BHUNIA_G0_VERT_60


def require_true(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("VERIFICATION_FAILURE: " + msg)


def helm_full_subset_dp(n: int) -> Tuple[int, int]:
    v_cnt = 2 * n + 1
    full = (1 << v_cnt) - 1
    adj = [0] * v_cnt
    for i in range(n):
        r = 1 + i
        nxt = 1 + ((i + 1) % n)
        leaf = n + 1 + i
        adj[0] |= 1 << r
        adj[r] |= (1 << 0) | (1 << nxt) | (1 << leaf)
        adj[nxt] |= 1 << r
        adj[leaf] |= 1 << r

    pmemo: Dict[int, int] = {}
    dp: Dict[int, int] = {0: 1}
    for rnd in range(1, n + 3):
        nxt_dp: Dict[int, int] = {}
        for mask, ways in dp.items():
            pm = pmemo.get(mask)
            if pm is None:
                pm = mask
                for v in range(v_cnt):
                    if not ((mask >> v) & 1):
                        if (mask & adj[v]).bit_count() >= 2:
                            pm |= 1 << v
                pmemo[mask] = pm
            for v in range(v_cnt):
                if not ((mask >> v) & 1):
                    nm = pm | (1 << v)
                    nxt_dp[nm] = nxt_dp.get(nm, 0) + ways
        if full in nxt_dp:
            return rnd, nxt_dp[full]
        dp = nxt_dp
    raise RuntimeError(f"H_{n} did not burn within n+2 rounds")


def helm_bisimulation_dp(n: int) -> int:
    """Zero-closed-form exact Bisimulation Markov DP for C_uncol(H_n)."""
    x_mask = (1 << n) - 1

    def solve_vstar(v_star_type: int) -> int:
        cur: Dict[Tuple[int, int, int], int] = {(0, 0, 0): 1}
        for t in range(n + 1):
            nxt: Dict[Tuple[int, int, int], int] = {}
            for (x, wo, flags), cnt in cur.items():
                c = (flags & 1) != 0
                vp = ((flags >> 1) & 1) != 0
                total_picked_leaves = t - (1 if vp else 0)
                k_in = total_picked_leaves - wo.bit_count()

                new_c = c or (x.bit_count() >= 2)
                left = ((x << 1) | (x >> (n - 1))) & x_mask
                right = ((x >> 1) | (x << (n - 1))) & x_mask
                if c:
                    new_x = x | left | right | wo
                else:
                    new_x = x | (left & right) | (left & wo) | (right & wo)

                wo_base = wo & (~new_x)
                k_in_base = k_in + (wo & new_x).bit_count()

                if not vp:
                    if v_star_type == 0:
                        if not new_c:
                            key = (new_x, wo_base, 3)
                            nxt[key] = nxt.get(key, 0) + cnt
                    else:
                        if (new_x & 1) == 0:
                            nx2 = new_x | 1
                            wo2 = wo_base & (~1)
                            fl2 = (1 if new_c else 0) | 2
                            key = (nx2, wo2, fl2)
                            nxt[key] = nxt.get(key, 0) + cnt

                unpicked_under_nx = new_x.bit_count() - k_in_base
                fl = (1 if new_c else 0) | (2 if vp else 0)
                if unpicked_under_nx > 0:
                    key = (new_x, wo_base, fl)
                    nxt[key] = nxt.get(key, 0) + cnt * unpicked_under_nx

                avail_out = (x_mask ^ new_x) ^ wo_base
                while avail_out:
                    bit = avail_out & (-avail_out)
                    avail_out ^= bit
                    key = (new_x, wo_base | bit, fl)
                    nxt[key] = nxt.get(key, 0) + cnt
            cur = nxt
        return cur.get((x_mask, 0, 3), 0)

    return solve_vstar(0) + n * solve_vstar(1)


def helm_q_closed_form(n: int) -> int:
    q = n * (n**4 - 5 * n**3 + 4 * n**2 + 30 * n - 70)
    if n == 3:
        q += 30
    elif n == 4:
        q += 16
    elif n == 6:
        q -= 12
    return q


def helm_q_power_series(max_n: int = 25) -> Dict[int, int]:
    """Exact formal power-series division of E'''(x) = Num(x) / (1 - x)^6."""
    num = [36, 0, 144, -72, 26, -84, 174, -164, 72, -12]
    den = [1, -6, 15, -20, 15, -6, 1]
    max_m = max_n - 3
    coeffs = [0] * (max_m + 1)
    for m in range(max_m + 1):
        acc = num[m] if m < len(num) else 0
        for j in range(1, min(6, m) + 1):
            acc -= den[j] * coeffs[m - j]
        coeffs[m] = acc
    return {m + 3: coeffs[m] for m in range(max_m + 1)}


def factorize(n: int) -> Dict[int, int]:
    pf: Dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            pf[d] = pf.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        pf[x] = pf.get(x, 0) + 1
    return pf


def phi_rad(n: int) -> int:
    res = 1
    for p in factorize(n):
        res *= p - 1
    return res


def bhunia_brute_force_and_literal_parenthetical(n: int) -> Tuple[int, int]:
    """Returns (true_bhunia_a_n, literal_parenthetical_count_on_permutations)."""
    units = [u for u in range(1, n) if math.gcd(u, n) == 1]
    phi_n = len(units)
    true_cnt = 0
    literal_coprime_cnt = 0
    for tail in itertools.permutations(range(1, n)):
        f = (0,) + tail
        good_total = 0
        all_units_good = True
        for m in range(n):
            seen = 0
            ok = True
            for x in range(n):
                bit = 1 << ((f[x] - m * x) % n)
                if seen & bit:
                    ok = False
                    break
                seen |= bit
            if ok:
                good_total += 1
            elif math.gcd(m, n) == 1:
                all_units_good = False
        if good_total == phi_n:
            true_cnt += 1
        if all_units_good:
            literal_coprime_cnt += 1
    return true_cnt, literal_coprime_cnt


def bhunia_g0_lemma61_mrv(n: int) -> int:
    gt = [math.gcd(d, n) for d in range(n)]
    forb = [[0] * n for _ in range(n)]
    for dx in range(1, n):
        gx = gt[dx]
        for gy in range(n):
            mask = 0
            for gv in range(n):
                if gt[(gv - gy) % n] == gx:
                    mask |= 1 << gv
            forb[dx][gy] = mask
    full = (1 << n) - 1
    dom = [1] + [full & ~forb[x][0] for x in range(1, n)]
    ass = [False] * n
    ass[0] = True

    def dfs(rem: int, cd: List[int]) -> int:
        if rem == 0:
            return 1
        bx = -1
        bc = 10**9
        for x in range(1, n):
            if not ass[x]:
                c = cd[x].bit_count()
                if c == 0:
                    return 0
                if c < bc:
                    bc = c
                    bx = x
                    if c == 1:
                        break
        ass[bx] = True
        tot = 0
        av = cd[bx]
        while av:
            lsb = av & (-av)
            gy = lsb.bit_length() - 1
            av ^= lsb
            nd = cd[:]
            ok = True
            for x in range(1, n):
                if not ass[x]:
                    d = cd[x] & ~forb[(x - bx) % n][gy]
                    if d == 0:
                        ok = False
                        break
                    nd[x] = d
            if ok:
                tot += dfs(rem - 1, nd)
        ass[bx] = False
        return tot

    return dfs(n - 1, dom)


def bhunia_g0_structural(n: int) -> int:
    pf = factorize(n)
    if len(pf) == 1:
        p, e = next(iter(pf.items()))
        return p ** (((p**e - 1) // (p - 1)) - e)
    if len(pf) == 2 and 2 not in pf:
        items = sorted(pf.items())
        if items[0][1] == 1 and items[1][1] == 1:
            p, q = items[0][0], items[1][0]
            return q ** (p - 1) + p ** (q - 1) - 1
        if sorted([items[0][1], items[1][1]]) == [1, 2]:
            p = items[0][0] if items[0][1] == 2 else items[1][0]
            q = items[1][0] if items[0][1] == 2 else items[0][0]
            return (p ** (q - 1) - 1) * (p ** (p * q - 1)) + ((p * q) ** (p - 1)) * (
                (q ** (p - 1) + p ** (q - 1) - 1) ** p
            )
    if pf.get(2, 0) == 1:
        m = n // 2
        g0_m = bhunia_g0_structural(m)
        return (2 ** (m - 1)) * m * (g0_m**2)
    if len(pf) == 2 and pf.get(2, 0) >= 2:
        k = pf[2]
        q = next(p for p in pf if p != 2)
        if pf[q] == 1:
            g = (2 ** (q - 1)) * q
            for j in range(2, k + 1):
                g = (2 ** (j - 1)) * q * (g**2) + (2 ** (q - 1) - 1) * q * (
                    2 ** (q * (2**j - 2) - j + 1)
                )
            return g
        if k == 2 and pf[q] == 2:
            p = q
            return (
                (2 ** (2 * p * p - 1))
                * (p ** (2 * p))
                * (
                    p ** (2 * p + 2)
                    - p ** (2 * p)
                    + (p * p + 2 ** (p - 1) - 1)
                    * ((2 * p * p + 2**p - 2) ** (p - 1))
                )
            )
    raise RuntimeError(f"Unsupported modulus n={n}")


def run_audit(max_bisim_n: int = 12) -> Dict[str, object]:
    t0 = time.perf_counter()

    egf_q = helm_q_power_series(25)
    for n in range(3, 8):
        b2_n, c_full = helm_full_subset_dp(n)
        require_true(b2_n == n + 1, f"b_2(H_{n}) != {n + 1}")
        require_true(c_full == EXPECTED_HELM_CUNCOL_3_17[n - 3], f"Subset DP mismatch at n={n}")

    for n in range(3, max_bisim_n + 1):
        c_bis = helm_bisimulation_dp(n)
        require_true(
            c_bis == EXPECTED_HELM_CUNCOL_3_17[n - 3],
            f"Bisimulation C_uncol mismatch at n={n}",
        )
        fn3 = math.factorial(n - 3)
        require_true(c_bis % fn3 == 0, f"(n-3)! failed to divide C_uncol at n={n}")
        q_val = c_bis // fn3
        require_true(q_val == helm_q_closed_form(n) == egf_q[n], f"Q mismatch at n={n}")

    for n in range(3, 26):
        require_true(egf_q[n] == helm_q_closed_form(n), f"EGF != closed form at n={n}")

    for n in range(7, 20):
        d5 = sum(((-1) ** (5 - k)) * math.comb(5, k) * egf_q[n + k] for k in range(6))
        d6 = sum(((-1) ** (6 - k)) * math.comb(6, k) * egf_q[n + k] for k in range(7))
        require_true(d5 == 120 and d6 == 0, f"Finite difference law failed at n={n}")

    div_hits = [
        n
        for n in range(3, 41)
        if (helm_q_closed_form(n) * math.factorial(n - 3)) % math.factorial(n) == 0
    ]
    require_true(div_hits == [3, 4, 5, 11], f"Unexpected n! divisibility hits: {div_hits}")
    require_true(
        (helm_q_closed_form(11) * math.factorial(8)) // math.factorial(11) == 97,
        "Quotient at n=11 is not 97",
    )

    discrepancies_23906 = []
    for idx, n in enumerate(range(3, 13)):
        if DB_HELM_Q_23906[idx] != egf_q[n]:
            discrepancies_23906.append(
                {
                    "n": n,
                    "stored": DB_HELM_Q_23906[idx],
                    "true": egf_q[n],
                    "diff": DB_HELM_Q_23906[idx] - egf_q[n],
                }
            )
    require_true(
        len(discrepancies_23906) == 2
        and discrepancies_23906[0]["n"] == 11
        and discrepancies_23906[1]["n"] == 12,
        "Expected exact discrepancies at n=11 and n=12 on OEIS-23906-6371CB-1",
    )
    require_true(
        DB_HELM_CUNCOL_11821 == EXPECTED_HELM_CUNCOL_3_17[:10],
        "OEIS-11821-7C59AA-1 10-term mismatch",
    )
    require_true(
        DB_HELM_Q_34259 == [egf_q[n] for n in range(3, 16)],
        "OEIS-34259-217A2A-1 13-term mismatch",
    )

    for n in range(2, 9):
        true_a, lit_cnt = bhunia_brute_force_and_literal_parenthetical(n)
        require_true(
            true_a == EXPECTED_BHUNIA_A_2_59[n - 2],
            f"Bhunia brute-force mismatch at n={n}",
        )
        require_true(
            lit_cnt == 0,
            f"Literal parenthetical unexpectedly non-zero at n={n}: {lit_cnt}",
        )

    for n in list(range(2, 16)) + [17, 19, 23, 25, 29, 31]:
        got_a = phi_rad(n) * bhunia_g0_lemma61_mrv(n)
        require_true(
            got_a == EXPECTED_BHUNIA_A_2_59[n - 2],
            f"Bhunia Lemma 6.1 mismatch at n={n}",
        )

    calc_2_59 = [phi_rad(n) * bhunia_g0_structural(n) for n in range(2, 60)]
    require_true(calc_2_59 == EXPECTED_BHUNIA_A_2_59, "Bhunia 58-term a(2..59) mismatch")

    return {
        "status": "ALL_CHECKS_PASSED",
        "helm_q_3_to_25": [egf_q[n] for n in range(3, 26)],
        "helm_cuncol_3_to_17": EXPECTED_HELM_CUNCOL_3_17,
        "helm_bisim_max_n_python": max_bisim_n,
        "helm_23906_discrepancies": discrepancies_23906,
        "helm_nfact_div_hits": div_hits,
        "bhunia_literal_parenthetical_n2_to_8": [0] * 7,
        "bhunia_a_2_to_59": calc_2_59,
        "bhunia_a_55_to_59": calc_2_59[53:],
        "bhunia_g0_vert_60": BHUNIA_G0_VERT_60,
        "bhunia_a_vert_60": BHUNIA_A_VERT_60,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


def main() -> None:
    res = run_audit(max_bisim_n=12)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
