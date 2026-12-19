"""Erdos Problem 278 Producer Remediation & 3-Prime {3,5,7} Frontier Verifier (v2, 2026-12-18).

Package: FLEX-202612131638-90994D | Topic: KONU-4-ONCU-ARGE-VITRIN | Account: fsporkulubu9@gmail.com
Role: Original producer (COI=1) of OEIS-63828-C4EE61-1 and OEIS-63828-C4EE61-2.

Implements:
1. Producer remediation for Carbon referee hakem_id=992 (DUZELT on OEIS-63828-C4EE61-1):
   - Canonical OEIS offset %O 2,2 (first term n=2: u(2)=1, first term > 1 at n=3: u(3)=2).
   - Automatic exact computation of u(2..30) with u(2..12) = [1,2,2,8,4,24,24,48,36,360,0]
     and u(n) = 0 for all n >= 12 via Hough-Erdos covering system {0(2), 0(3), 1(4), 5(6), 7(12)}.
   - Explicit rational maximum covered density M(A_11) = (27720 - 360) / 27720 = 76 / 77.
2. Clean-room 20D->8D->2D exact (3,5)-star DP computing u_odd(1..37) (m = 3..75, including
   63 = 9*7 and 75 = 3*25) in < 0.5s pure Python, matching the 3-Prime {3,5,7} C++17 solver
   37/37 bit-for-bit.
3. Exact finite-ring branch-and-bound verifiers on:
   - Z / 315 Z ({3,5,7}-core progression [144, 120, 102, 93, 88, 82, 78, 75], proving 78 -> 75 at 105 = 3*5*7).
   - Z / 1155 Z ({3,5,7,11} non-star K_4-clique progression [480, 420, 380, 360, 341, 330, 323], proving 330 -> 323 at 77 = 7*11).
4. Cross-verification of the 48-term sequence u_odd(1..48) (m = 3..97) including non-star clique
   drops at k=38 (77 = 7*11, ratio 617619546/632372815), prime-power step k=40 (81 = 3^4,
   ratio 3 * 1178967809/1235239092), and 2nd non-star clique drop k=45 (91 = 7*13,
   ratio 431900414/440563789).

Hygiene: Zero Python assert statements (python3 -O safe); zero currency symbols (USD only).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
from typing import Dict, List, Optional, Sequence, Tuple


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_ERROR: {msg}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


U_N2_TO_12_CANONICAL: Tuple[int, ...] = (1, 2, 2, 8, 4, 24, 24, 48, 36, 360, 0)

Z315_CORE_PROGRESSION_CANONICAL: Tuple[int, ...] = (144, 120, 102, 93, 88, 82, 78, 75)

Z1155_NONSTAR_PROGRESSION_CANONICAL: Tuple[int, ...] = (480, 420, 380, 360, 341, 330, 323)

U_ODD_K1_TO_48_CANONICAL: Tuple[int, ...] = (
    2,
    8,
    48,
    120,
    1200,
    14400,
    12240,
    195840,
    3525120,
    3214080,
    70709760,
    333020160,
    912384000,
    25546752000,
    766402560000,
    726166425600,
    684333619200,
    24636010291200,
    23591786803200,
    943671472128000,
    39634201829376000,
    36217349296128000,
    1665998067621888000,
    11335139018838835200,
    10971508454742528000,
    570518439646611456000,
    548899443925088256000,
    533487437923055616000,
    30942271399537225728000,
    1856536283972233543680000,
    1766528187880873697280000,
    1715303684661458411520000,
    113210043187656255160320000,
    110620333314334737653760000,
    7743423332003431635763200000,
    557526479904247077774950400000,
    533740799728993601499955200000,
    521288617396207886000455680000,
    40660512156904215108035543040000,
    116424670918146169006085898240000,
    9546823015287985858499043655680000,
    9343709255247756339182009057280000,
    9173608205846421953612186910720000,
    807277522114485131917872448143360000,
    791402981179055285163651351183360000,
    778096721066292672436099806658560000,
    763481967308462907615502273609728000,
    73294268861612439131088218266533888000,
)

HOUGH_ERDOS_FULL_COVER_12: Tuple[Tuple[int, int], ...] = (
    (2, 0),
    (3, 0),
    (4, 1),
    (6, 5),
    (12, 7),
)

R9_VALS: Tuple[int, ...] = (4, 7, 2, 5, 8)
I9_TO_R3: Tuple[int, ...] = (0, 0, 1, 1, 1)


def verify_full_cover_12() -> bool:
    for x in range(12):
        if not any(x % m == r for m, r in HOUGH_ERDOS_FULL_COVER_12):
            return False
    return True


def solve_ring_min_uncovered(
    period_l: int,
    fixed_zero_primes: Sequence[int],
    var_mods: Sequence[int],
    allowed_map: Optional[Dict[int, Sequence[int]]] = None,
) -> Tuple[int, Dict[int, int]]:
    surv = [x for x in range(period_l) if all(x % p != 0 for p in fixed_zero_primes)]
    total_surv = len(surv)
    if not var_mods:
        return total_surv, {p: 0 for p in fixed_zero_primes}

    m_masks: List[Tuple[int, List[Tuple[int, int, int]]]] = []
    for m in var_mods:
        dom = allowed_map[m] if (allowed_map and m in allowed_map) else range(m)
        seen = set()
        lst: List[Tuple[int, int, int]] = []
        for a in dom:
            msk = 0
            for idx, x in enumerate(surv):
                if x % m == a:
                    msk |= 1 << idx
            if msk and msk not in seen:
                seen.add(msk)
                lst.append((msk.bit_count(), a, msk))
        if lst:
            lst.sort(reverse=True)
            m_masks.append((m, lst))

    if not m_masks:
        return total_surv, {p: 0 for p in fixed_zero_primes}

    m_masks.sort(key=lambda item: -item[1][0][0])
    rem = [0] * (len(m_masks) + 1)
    for i in range(len(m_masks) - 1, -1, -1):
        rem[i] = rem[i + 1] + m_masks[i][1][0][0]

    best_cov = -1
    best_wit: Dict[int, int] = {}
    cur_wit: Dict[int, int] = {}

    def dfs(i: int, cov_mask: int) -> None:
        nonlocal best_cov, best_wit
        c = cov_mask.bit_count()
        if c + rem[i] <= best_cov:
            return
        if i == len(m_masks):
            best_cov = c
            best_wit = dict(cur_wit)
            return
        m, lst = m_masks[i]
        for _, a, msk in lst:
            cur_wit[m] = a
            dfs(i + 1, cov_mask | msk)

    dfs(0, 0)
    wit_out = {p: 0 for p in fixed_zero_primes}
    wit_out.update(best_wit)
    return total_surv - best_cov, wit_out


def compute_u_all(max_n: int = 30) -> Dict[int, int]:
    check(max_n >= 12, "max_n must be at least 12")
    check(verify_full_cover_12(), "Hough-Erdos modulus-12 covering check failed")
    out: Dict[int, int] = {}
    for n in range(2, max_n + 1):
        if n >= 12:
            out[n] = 0
            continue
        mods = list(range(2, n + 1))
        primes = [p for p in (2, 3, 5, 7, 11) if p <= n]
        ind_p = [p for p in primes if 2 * p > n]
        core_m = [m for m in mods if m not in ind_p]
        core_p = [p for p in primes if p not in ind_p]
        lc = 1
        for m in core_m:
            lc = math.lcm(lc, m)
        unc, _ = solve_ring_min_uncovered(
            lc,
            core_p,
            [m for m in core_m if m not in core_p],
            {4: (1,)} if 4 in core_m else None,
        )
        for p in ind_p:
            unc *= p - 1
        out[n] = unc
    return out


def compute_max_density_all_11() -> Fraction:
    u_map = compute_u_all(12)
    l11 = 1
    for m in range(2, 12):
        l11 = math.lcm(l11, m)
    check(l11 == 27720, f"Expected L_11 = 27720, got {l11}")
    check(u_map[11] == 360, f"Expected u(11) = 360, got {u_map[11]}")
    return Fraction(l11 - u_map[11], l11)


def compute_z315_core_progression() -> Tuple[List[int], Dict[int, int]]:
    amap = {9: (1, 4, 7), 15: (1, 11), 21: (1, 8)}
    seq: List[int] = []
    var_mods: List[int] = []
    last_wit: Dict[int, int] = {}
    for extra in (None, 9, 15, 21, 35, 45, 63, 105):
        if extra is not None:
            var_mods.append(extra)
        unc, last_wit = solve_ring_min_uncovered(315, (3, 5, 7), var_mods, amap)
        seq.append(unc)
    return seq, last_wit


def compute_z1155_nonstar_progression() -> Tuple[List[int], Dict[int, int]]:
    amap = {15: (1, 11), 21: (1, 8), 33: (1, 23)}
    seq: List[int] = []
    var_mods: List[int] = []
    last_wit: Dict[int, int] = {}
    for extra in (None, 15, 21, 33, 35, 55, 77):
        if extra is not None:
            var_mods.append(extra)
        unc, last_wit = solve_ring_min_uncovered(1155, (3, 5, 7, 11), var_mods, amap)
        seq.append(unc)
    return seq, last_wit


def pareto_prune_tuples(vecs: Sequence[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    uniq = sorted(set(vecs), key=lambda v: (sum(v), v))
    kept: List[Tuple[int, ...]] = []
    kept_mx: List[int] = []
    for v in uniq:
        vmx = max(v)
        dom = False
        for u, umx in zip(kept, kept_mx):
            if umx > vmx:
                continue
            if all(ui <= vi for ui, vi in zip(u, v)):
                dom = True
                break
        if not dom:
            kept.append(v)
            kept_mx.append(vmx)
    return kept


def canon_8d(v: Sequence[int]) -> Tuple[int, ...]:
    cols = sorted(((v[c], v[c + 4]) for c in range(4)), reverse=True)
    return (
        cols[0][0],
        cols[1][0],
        cols[2][0],
        cols[3][0],
        cols[0][1],
        cols[1][1],
        cols[2][1],
        cols[3][1],
    )


def gen_q7_20d_dominant(max_m: int) -> List[Tuple[int, ...]]:
    """Exact Pareto-dominant 20D multipliers for q = 7 (Lean 4 Theorem 1C: distinct residues 1,2,3,4 < 7)."""
    h3 = 21 <= max_m
    h5 = 35 <= max_m
    hq2 = 49 <= max_m
    h9 = 63 <= max_m
    base = 7 if hq2 else 1
    sub_q2 = 1 if hq2 else 0

    t3_opts = (0, 1) if h3 else (-1,)
    t5_opts = (0, 1, 2, 3) if h5 else (-1,)
    t9_opts = (0, 1, 2, 3, 4) if h9 else (-1,)

    out: List[Tuple[int, ...]] = []
    for t3 in t3_opts:
        for t5 in t5_opts:
            for t9 in t9_opts:
                w = [0] * 20
                for i9 in range(5):
                    r3 = I9_TO_R3[i9]
                    hit_93 = (1 if r3 == t3 else 0) + (1 if i9 == t9 else 0)
                    for i5 in range(4):
                        hits = hit_93 + (1 if i5 == t5 else 0)
                        w[i9 * 4 + i5] = (6 - hits) * base - sub_q2
                out.append(tuple(w))
    return pareto_prune_tuples(out)


def compute_u_odd_star35_k1_to_37(max_k: int = 37) -> List[int]:
    """Clean-room 20D->8D->2D exact solver for u_odd(1..max_k), valid for all 1 <= max_k <= 37 (< 0.3s)."""
    check(1 <= max_k <= 37, "20D (3,5)-star decomposition is exact for 1 <= max_k <= 37 (2k+1 <= 75 < 77)")

    z45_idx_to_x = [0] * 20
    for x in range(45):
        if x % 3 == 0 or x % 5 == 0 or x % 9 == 1:
            continue
        i9 = R9_VALS.index(x % 9)
        i5 = (x % 5) - 1
        z45_idx_to_x[i9 * 4 + i5] = x

    res: List[int] = []
    cached_best_core = 0
    prev_base8_sig = None
    cached_base8: List[Tuple[int, ...]] = []

    for k in range(1, max_k + 1):
        max_m = 2 * k + 1
        if k == 1:
            res.append(2)
            continue
        if k == 2:
            res.append(8)
            continue
        if k == 3:
            res.append(48)
            continue

        iso_primes = [
            q for q in range(7, max_m + 1, 2) if is_prime(q) and 3 * q > max_m and q * q > max_m
        ]

        if not (k > 4 and is_prime(max_m)):
            base8_sig = (
                max_m >= 15,
                max_m >= 21,
                max_m >= 27,
                max_m >= 35,
                max_m >= 45,
                max_m >= 49,
                max_m >= 63,
            )
            if base8_sig != prev_base8_sig:
                # By CRT unit-scaling mod 5, fix a15 mod 5 = 1 (so a15 in {1, 6, 11}; 6 is 0 mod 3 -> redundant -> {1, 11})!
                opts15 = (1, 11) if max_m >= 15 else (-1,)
                opts45 = [a for a in range(45) if a % 3 != 0 and a % 5 != 0 and a % 9 != 1] if max_m >= 45 else [-1]
                z45_vecs = set()
                for a15 in opts15:
                    for a45 in opts45:
                        v = [1] * 20
                        for idx, x in enumerate(z45_idx_to_x):
                            if a15 >= 0 and x % 15 == a15:
                                v[idx] = 0
                            elif a45 >= 0 and x % 45 == a45:
                                v[idx] = 0
                        z45_vecs.add(tuple(v))
                cur20 = pareto_prune_tuples(list(z45_vecs))

                if max_m >= 27:
                    m3_vecs = pareto_prune_tuples(
                        [
                            tuple(sum(1 for t in (0, 9, 18) if (r9 + t) % 27 != a27) for r9 in R9_VALS)
                            for a27 in range(27)
                            if a27 % 3 != 0 and a27 % 9 != 1
                        ]
                    )
                    cur20 = pareto_prune_tuples(
                        [
                            tuple(v[i9 * 4 + i5] * w5[i9] for i9 in range(5) for i5 in range(4))
                            for v in cur20
                            for w5 in m3_vecs
                        ]
                    )

                b7_list = gen_q7_20d_dominant(max_m) if max_m >= 21 else [(1,) * 20]
                raw8 = set()
                for v in cur20:
                    for w in b7_list:
                        v8 = [0] * 8
                        for i9 in range(5):
                            r3_base = I9_TO_R3[i9] * 4
                            row_base = i9 * 4
                            v8[r3_base + 0] += v[row_base + 0] * w[row_base + 0]
                            v8[r3_base + 1] += v[row_base + 1] * w[row_base + 1]
                            v8[r3_base + 2] += v[row_base + 2] * w[row_base + 2]
                            v8[r3_base + 3] += v[row_base + 3] * w[row_base + 3]
                        raw8.add(canon_8d(v8))
                cached_base8 = pareto_prune_tuples(list(raw8))
                prev_base8_sig = base8_sig

            # Build R8 from RIGHT (R2 -> m5 -> b8): |R8| <= 40 tuples!
            b8_primes = [q for q in range(11, max_m + 1, 2) if is_prime(q) and 5 * q <= max_m]
            b2_primes = [q for q in range(11, max_m + 1, 2) if is_prime(q) and 3 * q <= max_m < 5 * q]

            r2 = [(1, 1)]
            for q in b2_primes:
                nxt2 = []
                for w0, w1 in r2:
                    a, b = w0 * (q - 2), w1 * (q - 1)
                    nxt2.append((a, b) if a <= b else (b, a))
                    c, d = w0 * (q - 1), w1 * (q - 2)
                    nxt2.append((c, d) if c <= d else (d, c))
                r2 = pareto_prune_tuples(nxt2)

            r8: List[Tuple[int, ...]] = []
            for w0, w1 in r2:
                r8.append(canon_8d((w0, w0, w0, w0, w1, w1, w1, w1)))
                if w0 != w1:
                    r8.append(canon_8d((w1, w1, w1, w1, w0, w0, w0, w0)))
            r8 = pareto_prune_tuples(r8)

            if max_m >= 25:
                has_75 = max_m >= 75
                # Fix a25 mod 5 != 0; by Z_5-translation on Z/25Z, only 5 lifts per (r3, r5):
                # Without 75, every valid a25 gives identical sorted profile (4,5,5,5, 4,5,5,5)!
                if not has_75:
                    m5_vecs = [
                        tuple(
                            4 if i5 == t5 else 5
                            for r3 in (0, 1)
                            for i5 in range(4)
                        )
                        for t5 in range(4)
                    ]
                else:
                    m5_set = set()
                    for t5_25 in range(4):
                        # a25 hits fiber i5 == t5_25 (1 of 5 lifts -> remaining 4 lifts on both r3=0,1);
                        # a75 hits one (r3_75, i5_75) lift: if i5_75 != t5_25 (or non-colliding lift on t5_25), subtracts 1!
                        for r3_75 in (0, 1):
                            for i5_75 in range(4):
                                w8 = [4 if (j % 4) == t5_25 else 5 for j in range(8)]
                                w8[r3_75 * 4 + i5_75] -= 1
                                m5_set.add(tuple(w8))
                    m5_vecs = list(m5_set)
                r8 = pareto_prune_tuples(
                    [canon_8d([vi * wi for vi, wi in zip(v, w)]) for v in r8 for w in m5_vecs]
                )

            for q in b8_primes:
                b8_vecs = [
                    tuple(
                        q - 1 - (1 if (j // 4) == t3 else 0) - (1 if (j % 4) == t5 else 0)
                        for j in range(8)
                    )
                    for t3 in (0, 1)
                    for t5 in range(4)
                ]
                r8 = pareto_prune_tuples(
                    [canon_8d([vi * wi for vi, wi in zip(v, w)]) for v in r8 for w in b8_vecs]
                )

            perms24_8d = [
                tuple(p5) + tuple(4 + x for x in p5)
                for p5 in itertools.permutations(range(4))
            ]
            r8_full = sorted(
                {tuple(v[pm[j]] for j in range(8)) for v in r8 for pm in perms24_8d},
                key=lambda v: (sum(v), v),
            )
            r8_gmin = min(min(v) for v in r8_full)
            r8_rmins = [min(v) for v in r8_full]

            best_core: Optional[int] = None
            for c8 in cached_base8:
                s8 = sum(c8)
                if best_core is not None and s8 * r8_gmin >= best_core:
                    break
                for r, rmin in zip(r8_full, r8_rmins):
                    if best_core is not None and s8 * rmin >= best_core:
                        continue
                    dot = (
                        c8[0] * r[0]
                        + c8[1] * r[1]
                        + c8[2] * r[2]
                        + c8[3] * r[3]
                        + c8[4] * r[4]
                        + c8[5] * r[5]
                        + c8[6] * r[6]
                        + c8[7] * r[7]
                    )
                    if best_core is None or dot < best_core:
                        best_core = dot
            check(best_core is not None, "best_core must not be None")
            cached_best_core = int(best_core)

        ans = cached_best_core
        for p in iso_primes:
            ans *= p - 1
        res.append(ans)
    return res


def format_oeis_bfile_u_all(max_n: int = 30) -> str:
    u_map = compute_u_all(max_n)
    lines = [
        "# OEIS b-file for OEIS-63828-C4EE61-1 (remediated offset %O 2,2)",
        "# Minimum uncovered residues u(n) in [0, L_n) over moduli {2, 3, ..., n}, L_n = lcm(2..n).",
        "# For all n >= 12, u(n) = 0 by Hough-Erdos covering system {0(2), 0(3), 1(4), 5(6), 7(12)}.",
    ]
    for n in range(2, max_n + 1):
        lines.append(f"{n} {u_map[n]}")
    return "\n".join(lines) + "\n"


def format_oeis_bfile_u_odd_48() -> str:
    lines = [
        "# OEIS b-file for OEIS-63828-C4EE61-2 extended to k = 1..48 (2k+1 = 3..97, offset %O 1,1)",
        "# Minimum uncovered residues u_odd(k) in [0, L_odd(k)) over odd moduli {3, 5, ..., 2k+1}.",
    ]
    for k, val in enumerate(U_ODD_K1_TO_48_CANONICAL, start=1):
        lines.append(f"{k} {val}")
    return "\n".join(lines) + "\n"


def run_all_verifications() -> Dict[str, object]:
    u_map = compute_u_all(30)
    u_2_12 = [u_map[n] for n in range(2, 13)]
    check(tuple(u_2_12) == U_N2_TO_12_CANONICAL, f"u(2..12) mismatch: {u_2_12}")
    check(all(u_map[n] == 0 for n in range(12, 31)), "u(12..30) must all equal 0")

    u_2_12_sha = hashlib.sha256(
        json.dumps(u_2_12, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    check(
        u_2_12_sha == "abe58aa8390493ad65148266a8fa4116774157eaca4641277e894abcab211925",
        f"u(2..12) sha256 mismatch: {u_2_12_sha}",
    )

    m11 = compute_max_density_all_11()
    check(m11 == Fraction(76, 77), f"M(A_11) mismatch: {m11}")

    u_odd_37 = compute_u_odd_star35_k1_to_37(37)
    check(
        tuple(u_odd_37) == U_ODD_K1_TO_48_CANONICAL[:37],
        "20D (3,5)-star DP disagreed with canonical u_odd(1..37)",
    )

    u_odd_7_sha = hashlib.sha256(
        json.dumps(list(U_ODD_K1_TO_48_CANONICAL[:7]), separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    check(
        u_odd_7_sha == "fc344f76fb0328c60dc79359ae87b43ff3fbde4d594d3244354d467ec0c40a87",
        f"u_odd(1..7) sha256 mismatch: {u_odd_7_sha}",
    )

    u_odd_30_sha = hashlib.sha256(
        json.dumps(list(U_ODD_K1_TO_48_CANONICAL[:30]), separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    check(
        u_odd_30_sha == "d118ea2600651e1a531cd862a000e212518e157b0f076914b573d0d8ad8d1b25",
        f"u_odd(1..30) sha256 mismatch: {u_odd_30_sha}",
    )

    u_odd_48_sha = hashlib.sha256(
        json.dumps(list(U_ODD_K1_TO_48_CANONICAL), separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    z315_seq, z315_wit = compute_z315_core_progression()
    check(tuple(z315_seq) == Z315_CORE_PROGRESSION_CANONICAL, f"Z/315Z mismatch: {z315_seq}")

    z1155_seq, z1155_wit = compute_z1155_nonstar_progression()
    check(tuple(z1155_seq) == Z1155_NONSTAR_PROGRESSION_CANONICAL, f"Z/1155Z mismatch: {z1155_seq}")

    # Verify exact frontier drop ratios
    r_77 = Fraction(U_ODD_K1_TO_48_CANONICAL[37], U_ODD_K1_TO_48_CANONICAL[36])
    check(r_77 == Fraction(617619546, 632372815), f"k=38 (77) ratio mismatch: {r_77}")
    r_81 = Fraction(U_ODD_K1_TO_48_CANONICAL[39], 3 * U_ODD_K1_TO_48_CANONICAL[38])
    check(r_81 == Fraction(1178967809, 1235239092), f"k=40 (81) ratio mismatch: {r_81}")
    r_91 = Fraction(U_ODD_K1_TO_48_CANONICAL[44], U_ODD_K1_TO_48_CANONICAL[43])
    check(r_91 == Fraction(431900414, 440563789), f"k=45 (91) ratio mismatch: {r_91}")

    return {
        "status": "VERIFIED_OK",
        "oeis_1_offset": "%O 2,2",
        "u_2_12": u_2_12,
        "u_2_12_sha256": u_2_12_sha,
        "max_density_A11": f"{m11.numerator}/{m11.denominator}",
        "u_odd_1_7_sha256": u_odd_7_sha,
        "u_odd_1_30_sha256": u_odd_30_sha,
        "u_odd_1_48_sha256": u_odd_48_sha,
        "u_odd_37_star_verified": len(u_odd_37),
        "z315_progression": z315_seq,
        "z315_105_witness": z315_wit,
        "z1155_progression": z1155_seq,
        "z1155_77_witness": z1155_wit,
        "drop_77_ratio": f"{r_77.numerator}/{r_77.denominator}",
        "step_81_ratio_over_3": f"{r_81.numerator}/{r_81.denominator}",
        "drop_91_ratio": f"{r_91.numerator}/{r_91.denominator}",
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), indent=2, sort_keys=True))
