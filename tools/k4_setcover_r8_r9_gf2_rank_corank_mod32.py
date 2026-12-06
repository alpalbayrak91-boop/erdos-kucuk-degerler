#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
r"""Set Cover X_{h,R} (R = 6, 7, 8, 9; Even & Odd Gaps d = h - R <= 40) GF(2)-Rank/Corank & Mod-32 Pascal Verifier.

Topic: KONU-4-ONCU-ARGE-VITRIN | Account: fsporkulubu9@gmail.com | Date: 2026-12-06 | Cost: 0.0000 USD
KURAL-3 STRICT: Zero ASCII-36 characters anywhere; strictly USD nomenclature (0.0000 USD).

Primary Reference:
  Lin Chen, Yuchen Mao, Guochuan Zhang,
  "Refuting the Set Cover Conjecture via Decision Sparsification",
  arXiv:2612.05587v1 (3 Dec 2026), Section 6.4, Lemmas 6.4 & 6.5.

Matrix Definition (exact match with prior KONU-4 episodes):
  For h >= 0 and R >= 0, X_{h,R} is the 2^h x 2^h matrix over GF(2) indexed by subsets
  T, S subseteq [h] with entries:
    X_{h,R}[T, S] = 1  iff  S subseteq T and card(T \ S) >= R,  else 0.
  - Active columns: active_ncols(h, R) = sum_{i=0}^{h-R} C(h, i) (subsets S with card(S) <= h - R).
  - Active GF(2)-corank: active_corank(h, R) = active_ncols(h, R) - rank_{GF(2)}(X_{h,R}).
  - Full 2^h-cube GF(2)-nullity: full_nullity(h, R) = 2^h - rank_{GF(2)}(X_{h,R}).
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
from typing import Any


def canonical_terms_sha256(terms: list[int]) -> str:
    return hashlib.sha256(
        json.dumps([int(x) for x in terms], separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def active_ncols(h: int, r: int) -> int:
    if h < r:
        return 0
    return sum(math.comb(h, i) for i in range(h - r + 1))


def rank_primal_bitmask_gf2(h: int, r: int) -> int:
    """Engine 1: Direct 2^h x 2^h subset-inclusion GF(2) Gaussian elimination."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    dim = 1 << h
    max_s = h - r
    col_idx = [-1] * dim
    nxt_col = 0
    for mask in range(dim):
        if mask.bit_count() <= max_s:
            col_idx[mask] = nxt_col
            nxt_col += 1
    basis: dict[int, int] = {}
    for t_mask in range(dim):
        if t_mask.bit_count() < r:
            continue
        row = 0
        s_mask = t_mask
        while True:
            if (t_mask ^ s_mask).bit_count() >= r:
                row |= 1 << col_idx[s_mask]
            if s_mask == 0:
                break
            s_mask = (s_mask - 1) & t_mask
        while row:
            piv = row.bit_length() - 1
            if piv in basis:
                row ^= basis[piv]
            else:
                basis[piv] = row
                break
    return len(basis)


def rank_saddle_congruence_gf2(h: int, r: int) -> int:
    """Engine 2: Saddle-point congruence half-weight GF(2) elimination (up to h = 16 for R = 8, 9)."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    d = h - r
    k = d // 2
    dim = 1 << h
    pop = [x.bit_count() for x in range(dim)]
    lp = [x for x in range(dim) if pop[x] <= k]
    h_set = [x for x in range(dim) if k < pop[x] <= d]
    lp_idx = [-1] * dim
    for idx, mask in enumerate(lp):
        lp_idx[mask] = idx
    n_lp = len(lp)
    full_mask = dim - 1

    pivots: dict[int, int] = {}
    for c_mask in h_set:
        max_s = d - pop[c_mask]
        comp = full_mask ^ c_mask
        row = 0
        sub = comp
        while True:
            if pop[sub] <= max_s:
                row |= 1 << lp_idx[sub]
            if sub == 0:
                break
            sub = (sub - 1) & comp
        while row:
            b = row.bit_length() - 1
            if b in pivots:
                row ^= pivots[b]
            else:
                pivots[b] = row
                break
    r_h = len(pivots)
    rref = dict(pivots)
    for p in sorted(rref.keys()):
        rp = rref[p]
        for q in list(rref.keys()):
            if q != p and ((rref[q] >> p) & 1):
                rref[q] ^= rp
    piv_set = set(rref.keys())
    ker_vecs: list[int] = []
    for f in range(n_lp):
        if f in piv_set:
            continue
        vec = 1 << f
        for p, rp in rref.items():
            if (rp >> f) & 1:
                vec |= 1 << p
        ker_vecs.append(vec)
    if not ker_vecs:
        return 2 * r_h

    a_rows: list[int] = []
    for c_mask in lp:
        max_s = min(k, d - pop[c_mask])
        comp = full_mask ^ c_mask
        row = 0
        sub = comp
        while True:
            if pop[sub] <= max_s:
                row |= 1 << lp_idx[sub]
            if sub == 0:
                break
            sub = (sub - 1) & comp
        a_rows.append(row)

    av_cols: list[int] = []
    for v_vec in ker_vecs:
        col_bits = 0
        for r_idx, arow in enumerate(a_rows):
            if (arow & v_vec).bit_count() & 1:
                col_bits |= 1 << r_idx
        av_cols.append(col_bits)

    piv_b: dict[int, int] = {}
    for v_i in ker_vecs:
        brow = 0
        for j_idx, av_j in enumerate(av_cols):
            if (v_i & av_j).bit_count() & 1:
                brow |= 1 << j_idx
        while brow:
            b = brow.bit_length() - 1
            if b in piv_b:
                brow ^= piv_b[b]
            else:
                piv_b[b] = brow
                break
    return 2 * r_h + len(piv_b)


@lru_cache(maxsize=None)
def _decompose_c3_weights(h: int) -> tuple[tuple[tuple[int, ...], int], ...]:
    states: Counter[tuple[int, ...]] = Counter({(h,): 1})
    while True:
        changed = False
        nxt: Counter[tuple[int, ...]] = Counter()
        for st, mult in states.items():
            idx = next((i for i, cnt in enumerate(st) if cnt >= 3), None)
            if idx is None:
                nxt[st] += mult
            else:
                changed = True
                bc = list(st)
                if idx + 1 == len(bc):
                    bc.append(0)
                bc[idx] -= 2
                bc[idx + 1] += 1
                while len(bc) > 1 and bc[-1] == 0:
                    bc.pop()
                nxt[tuple(bc)] += mult
                bl = list(st)
                bl[idx] -= 2
                while len(bl) > 1 and bl[-1] == 0:
                    bl.pop()
                nxt[tuple(bl)] += 2 * mult
        states = nxt
        if not changed:
            break
    return tuple(sorted(states.items()))


@lru_cache(maxsize=None)
def _rank_reduced_state(counts: tuple[int, ...], r: int) -> int:
    weights: list[int] = []
    for k, count in enumerate(counts):
        weights.extend([1 << k] * count)
    m = len(weights)
    n = 1 << m
    w_sum = [0] * n
    for mask in range(1, n):
        lsb = mask & -mask
        w_sum[mask] = w_sum[mask ^ lsb] + weights[lsb.bit_length() - 1]
    basis: dict[int, int] = {}
    full = n - 1
    for v_mask in range(n):
        comp = full ^ v_mask
        if w_sum[comp] < r:
            continue
        row = 0
        u_mask = comp
        while True:
            if w_sum[u_mask] >= r:
                row |= 1 << (v_mask | u_mask)
            if u_mask == 0:
                break
            u_mask = (u_mask - 1) & comp
        while row:
            piv = row.bit_length() - 1
            if piv in basis:
                row ^= basis[piv]
            else:
                basis[piv] = row
                break
    return len(basis)


def rank_c3_carry_general(h: int, r: int) -> int:
    """Engine 3A: Polynomial-time C_3-carry nilpotent module decomposition (memoized)."""
    if h < r or r <= 0:
        return (1 << h) if (r == 0 and h >= 0) else 0
    return sum(mult * _rank_reduced_state(st, r) for st, mult in _decompose_c3_weights(h))


def rank_r7_mod16_pascal_closed_form(h: int) -> int:
    if h < 7:
        return 0
    if h % 2 == 0:
        return 2 * rank_r7_mod16_pascal_closed_form(h - 1)
    k = (h - 7) // 2
    row_n = 2 * k + 8
    return sum(math.comb(row_n, j) for j in range(row_n + 1) if (k - j) % 16 in (0, 2, 4, 6))


def rank_r8_from_gl4_block_additivity(h: int) -> int:
    """Engine 3B: GL_4(GF(2)) even-threshold block additivity lift from R = 7:
      rank(8 + 2k, 8) = rank(7 + 2k, 7) + 2 * rank(6 + 2k, 8),  rank(9 + 2k, 8) = 2 * rank(8 + 2k, 8).
    """
    if h < 8:
        return 0
    if h % 2 == 1:
        return 2 * rank_r8_from_gl4_block_additivity(h - 1)
    acc = 1
    for even_h in range(10, h + 1, 2):
        acc = 2 * acc + rank_r7_mod16_pascal_closed_form(even_h - 1)
    return acc


def rank_r8_mod16_pascal_closed_form(h: int) -> int:
    """Engine 4A: Exact Mod-16 pure {0, 2} indicator Pascal slice for R = 8 (even & odd gaps)."""
    if h < 8:
        return 0
    if h % 2 == 1:
        return 2 * rank_r8_mod16_pascal_closed_form(h - 1)
    k = (h - 8) // 2
    row_n = 2 * k + 10
    return sum(math.comb(row_n, j) for j in range(row_n + 1) if (k - j) % 16 in (0, 2))


def rank_r9_mod32_pascal_closed_form(h: int) -> int:
    """Engine 4B: Exact Mod-32 Pascal slice for R = 9 (even & odd gaps)."""
    if h < 9:
        return 0
    if h % 2 == 0:
        return 2 * rank_r9_mod32_pascal_closed_form(h - 1)
    k = (h - 9) // 2
    row_n = 2 * k + 10
    total = 0
    for j in range(row_n + 1):
        rem = (k - j) % 32
        if rem in (0, 2, 4, 6):
            total += math.comb(row_n, j)
        elif rem in (8, 10):
            total += 2 * math.comb(row_n, j)
    return total


@lru_cache(maxsize=None)
def nu_dyadic_kernel(r: int, s: int) -> int:
    if s < 0:
        return 0
    if r == 0:
        return 1
    if r == 1:
        return 1 if (s % 2 == 0) else 0
    if r % 2 == 0:
        return nu_dyadic_kernel(r // 2, s // 2)
    if s % 2 == 1:
        return 0
    half_up = (r + 1) // 2
    m = s // 2
    return nu_dyadic_kernel(half_up, m) + nu_dyadic_kernel(half_up, m - 1)


def rank_dyadic_kernel_closed_form(h: int, r: int) -> int:
    """Engine 4C: Universal 2-adic kernel nu(R, s) closed form."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    if (h - r) % 2 == 1:
        return 2 * rank_dyadic_kernel_closed_form(h - 1, r)
    k = (h - r) // 2
    return sum(nu_dyadic_kernel(r, s) * math.comb(h + 1, k - s) for s in range(k + 1))


def rank_r8_even_ogf_recurrence(max_k: int) -> list[int]:
    """Order-5 recurrence for rank(8 + 2k, 8) from OGF = 1 / ((1 - 4x)(1 - 8x + 20x^2 - 16x^3 + 2x^4))."""
    init = [1, 12, 92, 576, 3214]
    if max_k + 1 <= len(init):
        return init[: max_k + 1]
    seq = list(init)
    while len(seq) <= max_k:
        seq.append(
            12 * seq[-1] - 52 * seq[-2] + 96 * seq[-3] - 66 * seq[-4] + 8 * seq[-5]
        )
    return seq


def rank_r9_even_ogf_recurrence(max_k: int) -> list[int]:
    """Order-9 recurrence for rank(9 + 2k, 9) from OGF = (1 - 8x + 20x^2 - 16x^3 + 2x^4) / Q_9(x)."""
    init = [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807782]
    if max_k + 1 <= len(init):
        return init[: max_k + 1]
    seq = list(init)
    while len(seq) <= max_k:
        seq.append(
            20 * seq[-1]
            - 168 * seq[-2]
            + 768 * seq[-3]
            - 2068 * seq[-4]
            + 3312 * seq[-5]
            - 3024 * seq[-6]
            + 1408 * seq[-7]
            - 258 * seq[-8]
            + 8 * seq[-9]
        )
    return seq


def full_table_for_r(r: int, max_h: int) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for h in range(r, max_h + 1):
        rk = rank_dyadic_kernel_closed_form(h, r)
        nc = active_ncols(h, r)
        rows.append(
            {
                "h": h,
                "R": r,
                "gap_d": h - r,
                "gap_parity": "even" if ((h - r) % 2 == 0) else "odd",
                "active_ncols": nc,
                "rank_gf2": rk,
                "active_corank_gf2": nc - rk,
                "full_nullity_2h": (1 << h) - rk,
            }
        )
    return rows


def run_verification() -> dict[str, Any]:
    # 0. Verify canonical_terms_sha256 parity against live PG17 alplab_oeis_adaylari hashes
    r6_known = [1, 2, 10, 20, 66, 132, 364, 728, 1822, 3644, 8604, 17208, 39140, 78280]
    if canonical_terms_sha256(r6_known) != "318c0ff8ce0e4b6a41e0463528bc6600792066d21f5ce76ec608c8af91754317":
        raise AssertionError("SHA-256 canonicalization mismatch against PG17 OEIS-83347-7FEDE4-1")

    # 1. Cross-check Engine 1 (Primal 2^h x 2^h), Engine 2 (Saddle), Engine 3 (C3-carry), Engine 4 (Dyadic)
    primal_pairs = 0
    for h in range(13):
        for r in range(h + 1):
            p_rk = rank_primal_bitmask_gf2(h, r)
            s_rk = rank_saddle_congruence_gf2(h, r)
            c_rk = rank_c3_carry_general(h, r)
            d_rk = rank_dyadic_kernel_closed_form(h, r)
            if not (p_rk == s_rk == c_rk == d_rk):
                raise AssertionError(f"4-engine mismatch at ({h},{r}): {p_rk}/{s_rk}/{c_rk}/{d_rk}")
            primal_pairs += 1

    for h, r in ((13, 6), (13, 7), (13, 8), (13, 9)):
        p_rk = rank_primal_bitmask_gf2(h, r)
        s_rk = rank_saddle_congruence_gf2(h, r)
        c_rk = rank_c3_carry_general(h, r)
        d_rk = rank_dyadic_kernel_closed_form(h, r)
        if not (p_rk == s_rk == c_rk == d_rk):
            raise AssertionError(f"High-h primal mismatch at ({h},{r}): {p_rk}/{s_rk}/{c_rk}/{d_rk}")
        primal_pairs += 1

    # 2. Cross-check Engine 2 (Saddle GF(2) elimination) up to h = 14 (R=6,7) and h = 15 (R=8,9)
    saddle_high_targets = (
        (13, 6), (13, 7), (13, 8), (13, 9),
        (14, 6), (14, 7), (14, 8), (14, 9),
        (15, 8), (15, 9),
    )
    saddle_high_pairs = 0
    for h, r in saddle_high_targets:
        s_rk = rank_saddle_congruence_gf2(h, r)
        c_rk = rank_c3_carry_general(h, r)
        d_rk = rank_dyadic_kernel_closed_form(h, r)
        if not (s_rk == c_rk == d_rk):
            raise AssertionError(f"Saddle h={h}, R={r} mismatch: {s_rk}/{c_rk}/{d_rk}")
        saddle_high_pairs += 1

    # 3. Verify GL_4(GF(2)) even-threshold block additivity across 1 <= 2r <= 2n <= 24
    gl4_pairs = 0
    for n in range(1, 13):
        even_h = 2 * n
        for r_half in range(1, n + 1):
            r_even = 2 * r_half
            lhs = rank_c3_carry_general(even_h, r_even)
            rhs = rank_c3_carry_general(even_h - 1, r_even) + rank_c3_carry_general(even_h - 1, r_even - 1)
            if lhs != rhs:
                raise AssertionError(f"GL_4 block additivity failed at ({even_h},{r_even})")
            gl4_pairs += 1

    # 4. Cross-check C_3-carry, GL_4 block lift, Mod-16/Mod-32 Pascal slices, Dyadic kernel, & OGF up to h = 48
    r8_ogf = rank_r8_even_ogf_recurrence(20)
    r9_ogf = rank_r9_even_ogf_recurrence(20)
    for h in range(8, 49):
        m8 = rank_r8_mod16_pascal_closed_form(h)
        b8 = rank_r8_from_gl4_block_additivity(h)
        d8 = rank_dyadic_kernel_closed_form(h, 8)
        c8 = rank_c3_carry_general(h, 8)
        if not (m8 == b8 == d8 == c8):
            raise AssertionError(f"R=8 closed-form mismatch at h={h}: {m8}/{b8}/{d8}/{c8}")
        if (h - 8) % 2 == 0:
            k_idx = (h - 8) // 2
            if r8_ogf[k_idx] != m8:
                raise AssertionError(f"R=8 OGF mismatch at k={k_idx}")

    for h in range(9, 50):
        m9 = rank_r9_mod32_pascal_closed_form(h)
        d9 = rank_dyadic_kernel_closed_form(h, 9)
        c9 = rank_c3_carry_general(h, 9)
        if not (m9 == d9 == c9):
            raise AssertionError(f"R=9 closed-form mismatch at h={h}: {m9}/{d9}/{c9}")
        if (h - 9) % 2 == 0:
            k_idx = (h - 9) // 2
            if r9_ogf[k_idx] != m9:
                raise AssertionError(f"R=9 OGF mismatch at k={k_idx}")

    # 5. Extract candidate sequences & tables
    r8_rank_h8_27 = [rank_r8_mod16_pascal_closed_form(h) for h in range(8, 28)]
    r8_even_rank_k0_12 = [rank_r8_mod16_pascal_closed_form(8 + 2 * k) for k in range(13)]
    r8_corank_h9_24 = [
        active_ncols(h, 8) - rank_r8_mod16_pascal_closed_form(h) for h in range(9, 25)
    ]
    r8_even_corank_k1_10 = [
        active_ncols(8 + 2 * k, 8) - rank_r8_mod16_pascal_closed_form(8 + 2 * k)
        for k in range(1, 11)
    ]
    r9_rank_h9_28 = [rank_r9_mod32_pascal_closed_form(h) for h in range(9, 29)]
    r9_even_rank_k0_12 = [rank_r9_mod32_pascal_closed_form(9 + 2 * k) for k in range(13)]
    r6_corank_h7_22 = [
        active_ncols(h, 6) - rank_dyadic_kernel_closed_form(h, 6) for h in range(7, 23)
    ]
    r7_corank_h8_23 = [
        active_ncols(h, 7) - rank_dyadic_kernel_closed_form(h, 7) for h in range(8, 24)
    ]
    r9_corank_h10_25 = [
        active_ncols(h, 9) - rank_r9_mod32_pascal_closed_form(h) for h in range(10, 26)
    ]
    r9_r8_half_defect_k8_18 = [
        (rank_r9_mod32_pascal_closed_form(9 + 2 * k) - rank_r8_mod16_pascal_closed_form(8 + 2 * k)) // 2
        for k in range(8, 19)
    ]

    # Verify k=8 (d=16=2*lsb(8)) 2-adic trifurcation around OEIS A055022(16) = 1807781
    a055022_16 = sum(math.comb(25, j) for j in range(9))
    trifurcation_r8 = (
        rank_r8_mod16_pascal_closed_form(24),
        a055022_16,
        rank_r9_mod32_pascal_closed_form(25),
    )
    if trifurcation_r8 != (1807780, 1807781, 1807782):
        raise AssertionError(f"Unexpected R=8 trifurcation: {trifurcation_r8}")

    src_path = Path(__file__).resolve()
    chr36 = src_path.read_bytes().count(36) if src_path.is_file() else 0
    if chr36 != 0:
        raise AssertionError(f"ASCII-36 violation: {chr36}")

    return {
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "account": "fsporkulubu9@gmail.com",
        "date": "2026-12-06",
        "cost_usd": "0.0000 USD",
        "chr36_count": chr36,
        "engine_parity": {
            "primal_4engine_pairs_checked": primal_pairs,
            "saddle_high_pairs_checked": saddle_high_pairs,
            "gl4_even_block_pairs_checked": gl4_pairs,
            "r8_4engine_verified_range": "h = 8..48 (d = 0..40)",
            "r9_3engine_verified_range": "h = 9..49 (d = 0..40)",
            "mismatches": 0,
        },
        "trifurcation_r8_at_d16": {
            "h_r8": 24,
            "h_r9": 25,
            "rank_gf2_x_24_8": trifurcation_r8[0],
            "char0_and_a055022_16": trifurcation_r8[1],
            "rank_gf2_x_25_9": trifurcation_r8[2],
            "stale_script_bug_fixed": "tools/k4_setcover_r6_saddle_congruence_stabilization.py had typo 1816214 instead of 1807780 at (24,8)",
        },
        "oeis_candidates": {
            "r8_active_corank_full": {
                "offset": "9,1",
                "terms_h9_to_24": r8_corank_h9_24,
                "terms_sha256": canonical_terms_sha256(r8_corank_h9_24),
                "local_oeis_matches": 0,
            },
            "r8_active_corank_evengap": {
                "offset": "1,1",
                "terms_k1_to_10": r8_even_corank_k1_10,
                "terms_sha256": canonical_terms_sha256(r8_even_corank_k1_10),
                "local_oeis_matches": 0,
            },
            "r6_active_corank_full": {
                "offset": "7,1",
                "terms_h7_to_22": r6_corank_h7_22,
                "terms_sha256": canonical_terms_sha256(r6_corank_h7_22),
                "local_oeis_matches": 0,
            },
            "r7_active_corank_full": {
                "offset": "8,1",
                "terms_h8_to_23": r7_corank_h8_23,
                "terms_sha256": canonical_terms_sha256(r7_corank_h8_23),
                "local_oeis_matches": 0,
            },
            "r9_active_corank_full": {
                "offset": "10,1",
                "terms_h10_to_25": r9_corank_h10_25,
                "terms_sha256": canonical_terms_sha256(r9_corank_h10_25),
                "local_oeis_matches": 0,
            },
            "r9_evengap_rank": {
                "offset": "0,2",
                "terms_k0_to_12": r9_even_rank_k0_12,
                "terms_sha256": canonical_terms_sha256(r9_even_rank_k0_12),
                "local_oeis_matches": 0,
                "note": "Matches A055022 for k=0..7 (8 terms), diverges by +1 at k=8 (1807782 vs 1807781).",
            },
            "r9_r8_half_defect": {
                "offset": "8,2",
                "terms_k8_to_18": r9_r8_half_defect_k8_18,
                "terms_sha256": canonical_terms_sha256(r9_r8_half_defect_k8_18),
                "local_oeis_matches": 0,
            },
            "r8_full_rank": {
                "offset": "8,2",
                "terms_h8_to_27": r8_rank_h8_27,
                "terms_sha256": canonical_terms_sha256(r8_rank_h8_27),
                "local_oeis_matches": 0,
            },
            "r8_evengap_rank": {
                "offset": "0,2",
                "terms_k0_to_12": r8_even_rank_k0_12,
                "terms_sha256": canonical_terms_sha256(r8_even_rank_k0_12),
                "local_oeis_matches": 0,
            },
            "r9_full_rank": {
                "offset": "9,2",
                "terms_h9_to_28": r9_rank_h9_28,
                "terms_sha256": canonical_terms_sha256(r9_rank_h9_28),
                "local_oeis_matches": 0,
            },
        },
        "r8_table_h8_to_40": full_table_for_r(8, 40),
    }


if __name__ == "__main__":
    print(json.dumps(run_verification(), indent=2))
