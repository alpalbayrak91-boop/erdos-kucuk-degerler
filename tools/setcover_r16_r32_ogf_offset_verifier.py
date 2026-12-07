#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Independent Dual-Method Verifier for Set Cover R = 16, 32 (and R = 8, 9 Audit).

Task: DUZELT-OEIS-62924-CD8B64-R16-R32-20261206 | ozel_direktif Item (3)
Account: fsporkulubu9@gmail.com | Cost: 0.0000 USD | KURAL-3: zero chr(36).

Primary Mathematical Reference:
  Lin Chen, Yuchen Mao, and Guochuan Zhang,
  "Refuting the Set Cover Conjecture via Decision Sparsification",
  arXiv:2612.05587v1 (December 2026), Section 6.4, Lemmas 6.4 and 6.5.

Matrix Definition:
  For integers h >= 0 and R >= 0, X_{h, R} is the 2^h x 2^h matrix over GF(2)
  indexed by subsets T, S of {1, ..., h} with entry
    X_{h, R}[T, S] = 1  iff  S is a subset of T and card(T \\ S) >= R,  else 0.

Two Independent Method Families Implemented Here:
  Method 1 (Exact Rational OGF and Mod-2^(m+1) Half-Period Pascal Closed Form):
    - Chebyshev-Lucas polynomial tower: P_0(x) = 1, P_1(x) = 1 - 2x,
      P_{m+1}(x) = P_m(x)^2 - 2 * x^(2^m) (deg P_m = 2^(m-1)).
    - Even-gap OGF for R = 2^m (h = 2^m + 2k, k >= 0):
        G_{2^m}(x) = sum_{k>=0} rank_{GF(2)}(X_{2^m+2k, 2^m}) x^k = 1 / ((1 - 4x) * P_m(x)).
    - Next odd threshold R = 2^m + 1 even-gap OGF (h = 2^m + 1 + 2k, k >= 0):
        G_{2^m+1}(x) = P_m(x) / ((1 - 4x) * P_{m+1}(x)),
      satisfying G_{2^m+1}(x) - G_{2^m}(x) = 2 * x^(2^m) / ((1 - 4x) * P_m(x) * P_{m+1}(x)).
    - Mod-2^(m+1) half-period Pascal slice:
        rank_{GF(2)}(X_{2^m+2k, 2^m}) = sum_{0<=j<=k, ((k-j) mod 2^(m+1)) < 2^m} C(2^m + 2k + 1, j).

  Method 2 (Direct GF(2) Combinatorial and Nilpotent Block-Rank Verification):
    - Method 2A (Unreduced Active Kneser-Disjointness Schur-Block GF(2) Elimination):
      Strips zero rows/columns via U = [h] \\ T (card(U), card(S) <= d = h - R) to form
      M_{h, d}[U, S] = [U & S == 0 and card(U) + card(S) <= d] over GF(2), and computes
      exact GF(2) rank = 2 * rank(B) + rank(V^T A V) on LP (size <= d // 2) vs HP
      (d // 2 < size <= d) using bit-parallel incidence masks (verifies R = 16 for
      h = 16..22 and R = 32 for h = 32..37, both even and odd h).
    - Method 2B (C_3 Frobenius Carry-Module Weighted Subset-Inclusion GF(2) Elimination):
      Applies semisimple GF(2)[C_3] decomposition V_w^(x3) ~= 2 V_w (+) (V_w (x) V_{2w})
      and computes direct GF(2) Gaussian elimination on each reduced weighted-nilpotent
      summand (verifies all 35 even-gap terms k = 0..34 for R = 16 and R = 32, plus
      R = 17, 33 trifurcation witnesses and R = 8, 9 full/even/corank series).
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
import hashlib
import itertools
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple


def canonical_terms_sha256(terms: Sequence[int]) -> str:
    payload = json.dumps([int(x) for x in terms], separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    if not a or not b:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            out[i + j] += int(x) * int(y)
    return out


def poly_series_div(num: Sequence[int], den: Sequence[int], n_terms: int) -> List[int]:
    if n_terms <= 0:
        return []
    if not den or den[0] != 1:
        raise ValueError("Denominator constant term must be 1 for exact integer division")
    c = [0] * n_terms
    for k in range(n_terms):
        acc = int(num[k]) if k < len(num) else 0
        limit = min(len(den), k + 1)
        for j in range(1, limit):
            acc -= int(den[j]) * c[k - j]
        c[k] = acc
    return c


def chebyshev_lucas_poly(m: int) -> List[int]:
    """Returns coefficient list of P_m(x), where P_0=1, P_1=1-2x, P_{m+1}=P_m^2 - 2*x^(2^m)."""
    if m < 0:
        raise ValueError("m must be non-negative")
    if m == 0:
        return [1]
    p = [1, -2]
    for step in range(1, m):
        sq = poly_mul(p, p)
        shift = 1 << step
        if len(sq) <= shift:
            sq.extend([0] * (shift + 1 - len(sq)))
        sq[shift] -= 2
        p = sq
    return p


def ogf_denominator_two_pow(m: int) -> List[int]:
    """Returns Q_m(x) = (1 - 4x) * P_m(x), degree 2^(m-1) + 1."""
    return poly_mul([1, -4], chebyshev_lucas_poly(m))


def rank_even_ogf_two_pow(m: int, n_terms: int) -> List[int]:
    """Method 1A: Even-gap GF(2)-rank of X_{2^m + 2k, 2^m} via OGF 1 / ((1 - 4x) * P_m(x))."""
    return poly_series_div([1], ogf_denominator_two_pow(m), n_terms)


def rank_even_ogf_two_pow_plus_one(m: int, n_terms: int) -> List[int]:
    """Even-gap GF(2)-rank of X_{2^m + 1 + 2k, 2^m + 1} via OGF P_m(x) / ((1 - 4x) * P_{m+1}(x))."""
    num = chebyshev_lucas_poly(m)
    den = ogf_denominator_two_pow(m + 1)
    return poly_series_div(num, den, n_terms)


def rank_full_ogf_two_pow(m: int, n_terms: int) -> List[int]:
    """Full-gap GF(2)-rank of X_{2^m + d, 2^m} for d = 0..n_terms-1 via (1+2z)/((1-4z^2)P_m(z^2))."""
    q_even = ogf_denominator_two_pow(m)
    den_z = [0] * (2 * len(q_even) - 1)
    for idx, coeff in enumerate(q_even):
        den_z[2 * idx] = coeff
    return poly_series_div([1, 2], den_z, n_terms)


def rank_pascal_half_period(m: int, k: int) -> int:
    """Method 1B: Mod-2^(m+1) half-period Pascal slice for rank_{GF(2)}(X_{2^m + 2k, 2^m})."""
    if m < 1 or k < 0:
        raise ValueError("Require m >= 1 and k >= 0")
    r_val = 1 << m
    h = r_val + 2 * k
    mod = 1 << (m + 1)
    return sum(math.comb(h + 1, j) for j in range(k + 1) if ((k - j) % mod) < r_val)


def unrestricted_binomial_ceiling(r_thresh: int, k: int) -> int:
    """Roth-Sylvester / Wilson-Lucas ceiling U(R, k) = sum_{j=0}^k C(R + 2k + 1, j)."""
    if r_thresh < 0 or k < 0:
        raise ValueError("Require r_thresh >= 0 and k >= 0")
    h = r_thresh + 2 * k
    val1 = sum(math.comb(h + 1, j) for j in range(k + 1))
    val2 = 2 * sum(math.comb(h, i) for i in range(k)) + math.comb(h, k)
    if val1 != val2:
        raise AssertionError("Pascal ceiling identity mismatch")
    return val1


def active_ncols(h: int, r_thresh: int) -> int:
    if h < r_thresh:
        return 0
    return sum(math.comb(h, i) for i in range(h - r_thresh + 1))


@lru_cache(maxsize=None)
def rank_primal_subset_gf2(h: int, r_thresh: int) -> int:
    """Direct full 2^h x 2^h subset-inclusion GF(2) Gaussian elimination (small h <= 12)."""
    if h < r_thresh or r_thresh < 0:
        return 0
    if r_thresh == 0:
        return 1 << h
    dim = 1 << h
    max_s = h - r_thresh
    col_idx = [-1] * dim
    nxt = 0
    for mask in range(dim):
        if mask.bit_count() <= max_s:
            col_idx[mask] = nxt
            nxt += 1
    basis: Dict[int, int] = {}
    for t_mask in range(dim):
        if t_mask.bit_count() < r_thresh:
            continue
        row = 0
        s_mask = t_mask
        while True:
            if (t_mask ^ s_mask).bit_count() >= r_thresh:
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


@lru_cache(maxsize=None)
def rank_kneser_schur_block_gf2(h: int, r_thresh: int) -> int:
    """Method 2A: Unreduced active Kneser-disjointness Schur-saddle GF(2) elimination."""
    if h < r_thresh or r_thresh < 0:
        return 0
    if r_thresh == 0:
        return 1 << h
    d = h - r_thresh
    if d == 0:
        return 1
    k = d // 2
    lp_masks: List[int] = []
    size_prefix_mask = [0] * (k + 1)
    for sz in range(k + 1):
        for comb in itertools.combinations(range(h), sz):
            mask = 0
            for bit in comb:
                mask |= 1 << bit
            lp_masks.append(mask)
        size_prefix_mask[sz] = (1 << len(lp_masks)) - 1
    n_lp = len(lp_masks)

    contain_lp = [0] * h
    for i, m_val in enumerate(lp_masks):
        bit_i = 1 << i
        tmp = m_val
        while tmp:
            lsb = tmp & -tmp
            contain_lp[lsb.bit_length() - 1] |= bit_i
            tmp ^= lsb

    pivots_b: Dict[int, int] = {}
    for sz_u in range(k + 1, d + 1):
        pref = size_prefix_mask[d - sz_u]
        if pref == 0:
            continue
        for comb in itertools.combinations(range(h), sz_u):
            hit = 0
            for bit in comb:
                hit |= contain_lp[bit]
            row = pref & ~hit
            while row:
                b = row.bit_length() - 1
                if b in pivots_b:
                    row ^= pivots_b[b]
                else:
                    pivots_b[b] = row
                    break

    rank_b = len(pivots_b)
    rref = dict(pivots_b)
    for p in sorted(rref.keys()):
        rp = rref[p]
        for q in list(rref.keys()):
            if q != p and ((rref[q] >> p) & 1):
                rref[q] ^= rp
    piv_set = set(rref.keys())
    ker_vecs: List[int] = []
    for f in range(n_lp):
        if f in piv_set:
            continue
        vec = 1 << f
        for p, rp in rref.items():
            if (rp >> f) & 1:
                vec |= 1 << p
        ker_vecs.append(vec)
    if not ker_vecs:
        return 2 * rank_b

    a_rows: List[int] = []
    for u_mask in lp_masks:
        sz_u = u_mask.bit_count()
        pref = size_prefix_mask[min(k, d - sz_u)]
        hit = 0
        tmp = u_mask
        while tmp:
            lsb = tmp & -tmp
            hit |= contain_lp[lsb.bit_length() - 1]
            tmp ^= lsb
        a_rows.append(pref & ~hit)

    av_cols: List[int] = []
    for v_vec in ker_vecs:
        col_bits = 0
        for r_idx, arow in enumerate(a_rows):
            if (arow & v_vec).bit_count() & 1:
                col_bits |= 1 << r_idx
        av_cols.append(col_bits)

    pivots_a: Dict[int, int] = {}
    for v_i in ker_vecs:
        brow = 0
        for j_idx, av_j in enumerate(av_cols):
            if (v_i & av_j).bit_count() & 1:
                brow |= 1 << j_idx
        while brow:
            b = brow.bit_length() - 1
            if b in pivots_a:
                brow ^= pivots_a[b]
            else:
                pivots_a[b] = brow
                break
    return 2 * rank_b + len(pivots_a)


@lru_cache(maxsize=None)
def decompose_c3_frobenius(h: int) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    """Decomposes V_1^(xh) under semisimple GF(2)[C_3] action: 3 @ w -> 2*(w) + 1*(w, 2w)."""
    if h < 0:
        return ()
    states: Counter[Tuple[int, ...]] = Counter({(h,): 1})
    while True:
        changed = False
        nxt: Counter[Tuple[int, ...]] = Counter()
        for st, mult in states.items():
            idx = next((i for i, cnt in enumerate(st) if cnt >= 3), -1)
            if idx == -1:
                nxt[st] += mult
            else:
                changed = True
                branch_lin = list(st)
                branch_lin[idx] -= 2
                while branch_lin and branch_lin[-1] == 0:
                    branch_lin.pop()
                nxt[tuple(branch_lin)] += 2 * mult

                branch_carry = list(st)
                branch_carry[idx] -= 2
                if idx + 1 == len(branch_carry):
                    branch_carry.append(1)
                else:
                    branch_carry[idx + 1] += 1
                while branch_carry and branch_carry[-1] == 0:
                    branch_carry.pop()
                nxt[tuple(branch_carry)] += mult
        states = nxt
        if not changed:
            break
    return tuple(sorted(states.items()))


@lru_cache(maxsize=None)
def _weighted_module_gf2_rank(counts: Tuple[int, ...], r_thresh: int) -> int:
    weights = [1 << j for j, cnt in enumerate(counts) for _ in range(cnt)]
    total_w = sum(weights)
    if total_w < r_thresh:
        return 0
    if r_thresh <= 0:
        return 1 << len(weights)
    dim = 1 << len(weights)
    w_sum = [0] * dim
    for mask in range(1, dim):
        lsb = mask & -mask
        w_sum[mask] = w_sum[mask ^ lsb] + weights[lsb.bit_length() - 1]
    max_s = total_w - r_thresh
    col_idx = [-1] * dim
    nxt = 0
    for mask in range(dim):
        if w_sum[mask] <= max_s:
            col_idx[mask] = nxt
            nxt += 1
    basis: Dict[int, int] = {}
    for v_mask in range(dim):
        if w_sum[v_mask] < r_thresh:
            continue
        row = 0
        u_mask = v_mask
        while True:
            if w_sum[v_mask ^ u_mask] >= r_thresh:
                row |= 1 << col_idx[u_mask]
            if u_mask == 0:
                break
            u_mask = (u_mask - 1) & v_mask
        while row:
            b = row.bit_length() - 1
            if b in basis:
                row ^= basis[b]
            else:
                basis[b] = row
                break
    return len(basis)


def rank_c3_frobenius_block_gf2(h: int, r_thresh: int) -> int:
    """Method 2B: Direct GF(2) block-rank via C_3 Frobenius carry-module decomposition."""
    if h < r_thresh or r_thresh < 0:
        return 0
    if r_thresh == 0:
        return 1 << h
    return sum(mult * _weighted_module_gf2_rank(st, r_thresh) for st, mult in decompose_c3_frobenius(h))


def compute_oeis_offset_tag(terms: Sequence[int], start_index: int) -> Tuple[str, int, int]:
    """Returns ('%O A000000 start_index,pos', start_index, pos) per OEIS %O specification."""
    if not terms:
        raise ValueError("terms must be non-empty")
    pos_gt_1 = 1
    for idx_1based, val in enumerate(terms, start=1):
        if abs(int(val)) > 1:
            pos_gt_1 = idx_1based
            break
    return f"%O A000000 {start_index},{pos_gt_1}", int(start_index), int(pos_gt_1)


def analyze_two_pow_candidate(m: int, n_terms: int = 35) -> Dict[str, Any]:
    """Computes and cross-verifies R = 2^m candidate up to n_terms (>= R + 3)."""
    r_val = 1 << m
    if n_terms <= r_val:
        raise ValueError(f"n_terms ({n_terms}) must exceed R = {r_val} to cross first 2-adic drop")

    terms_ogf = rank_even_ogf_two_pow(m, n_terms)
    terms_pascal = [rank_pascal_half_period(m, k) for k in range(n_terms)]
    terms_c3 = [rank_c3_frobenius_block_gf2(r_val + 2 * k, r_val) for k in range(n_terms)]
    if not (terms_ogf == terms_pascal == terms_c3):
        raise AssertionError(f"Engine mismatch for m={m} (R={r_val})")

    ceilings = [unrestricted_binomial_ceiling(r_val, k) for k in range(n_terms)]
    r_plus_1_ogf = rank_even_ogf_two_pow_plus_one(m, n_terms)
    r_plus_1_c3 = [rank_c3_frobenius_block_gf2(r_val + 1 + 2 * k, r_val + 1) for k in range(n_terms)]
    if r_plus_1_ogf != r_plus_1_c3:
        raise AssertionError(f"R+1 OGF vs C3 mismatch for m={m}")

    drops = [ceilings[k] - terms_ogf[k] for k in range(n_terms)]
    first_drop_k = next((k for k, d in enumerate(drops) if d != 0), -1)
    if first_drop_k != r_val:
        raise AssertionError(f"Expected first 2-adic drop at k={r_val}, got {first_drop_k}")
    if drops[r_val] != 1:
        raise AssertionError(f"Expected drop=1 at k={r_val}, got {drops[r_val]}")
    if r_plus_1_ogf[:r_val] != terms_ogf[:r_val]:
        raise AssertionError(f"Expected X_{{R+1+2k,R+1}} == X_{{R+2k,R}} on k=0..{r_val - 1}")
    if r_plus_1_ogf[r_val] != ceilings[r_val] + 1:
        raise AssertionError(f"Trifurcation +1 failed at k={r_val}")

    oeis_tag, start_idx, pos_gt_1 = compute_oeis_offset_tag(terms_ogf, start_index=0)
    if (start_idx, pos_gt_1) != (0, 2):
        raise AssertionError(f"Expected %O 0,2, got {(start_idx, pos_gt_1)}")

    return {
        "m": m,
        "R": r_val,
        "offset_tag": oeis_tag,
        "offset_pair": [start_idx, pos_gt_1],
        "n_terms": n_terms,
        "P_m": chebyshev_lucas_poly(m),
        "Q_m": ogf_denominator_two_pow(m),
        "recurrence_order": len(ogf_denominator_two_pow(m)) - 1,
        "terms": terms_ogf,
        "terms_sha256": canonical_terms_sha256(terms_ogf),
        "prefix_9_sha256": canonical_terms_sha256(terms_ogf[:9]),
        "first_2adic_drop_k": first_drop_k,
        "first_2adic_drop_h": r_val + 2 * first_drop_k,
        "trifurcation_at_k_eq_R": {
            "k": r_val,
            "h_even": 3 * r_val,
            "rank_R": terms_ogf[r_val],
            "unrestricted_ceiling_U": ceilings[r_val],
            "rank_R_plus_1": r_plus_1_ogf[r_val],
            "drop_U_minus_rank_R": drops[r_val],
        },
        "post_drop_drops_k_R_to_end": {
            str(k): drops[k] for k in range(r_val, n_terms)
        },
    }


def verify_small_h_direct_combinatorial() -> Dict[str, Any]:
    """Cross-verifies unreduced Kneser-Schur GF(2) and primal 2^h GF(2) at small h."""
    for m, h_max in ((1, 10), (2, 10), (3, 11)):
        r_val = 1 << m
        full_ogf = rank_full_ogf_two_pow(m, h_max - r_val + 1)
        for h in range(r_val, h_max + 1):
            rp = rank_primal_subset_gf2(h, r_val)
            rk = rank_kneser_schur_block_gf2(h, r_val)
            rc = rank_c3_frobenius_block_gf2(h, r_val)
            ro = full_ogf[h - r_val]
            if not (rp == rk == rc == ro):
                raise AssertionError(f"Small-h mismatch m={m}, h={h}: {rp}, {rk}, {rc}, {ro}")

    r16_full_ogf = rank_full_ogf_two_pow(4, 7)
    r16_schur = [rank_kneser_schur_block_gf2(16 + d, 16) for d in range(7)]
    r16_c3 = [rank_c3_frobenius_block_gf2(16 + d, 16) for d in range(7)]
    if not (r16_full_ogf == r16_schur == r16_c3):
        raise AssertionError(f"R=16 small-h Schur mismatch: {r16_schur} vs {r16_full_ogf}")

    r32_full_ogf = rank_full_ogf_two_pow(5, 6)
    r32_schur = [rank_kneser_schur_block_gf2(32 + d, 32) for d in range(6)]
    r32_c3 = [rank_c3_frobenius_block_gf2(32 + d, 32) for d in range(6)]
    if not (r32_full_ogf == r32_schur == r32_c3):
        raise AssertionError(f"R=32 small-h Schur mismatch: {r32_schur} vs {r32_full_ogf}")

    return {
        "primal_2h_verified": "m=1..3, h<=11 EXACT_MATCH",
        "r16_h16_to_22_unreduced_schur_gf2": r16_schur,
        "r32_h32_to_37_unreduced_schur_gf2": r32_schur,
    }


def audit_r8_r9_candidates() -> Dict[str, Any]:
    """Re-verifies all R=8 and R=9 canonical OEIS candidates and SHA-256 digests."""
    r8_full_20 = rank_full_ogf_two_pow(3, 20)
    r8_full_20_c3 = [rank_c3_frobenius_block_gf2(8 + d, 8) for d in range(20)]
    if r8_full_20 != r8_full_20_c3:
        raise AssertionError("R=8 full 20 mismatch")

    r9_even_15 = rank_even_ogf_two_pow_plus_one(3, 15)
    r9_full_20 = [rank_c3_frobenius_block_gf2(9 + d, 9) for d in range(20)]
    for d in range(20):
        expected = r9_even_15[d // 2] * (2 if d % 2 == 1 else 1)
        if r9_full_20[d] != expected:
            raise AssertionError(f"R=9 odd-gap doubling mismatch at d={d}")

    r8_even_15 = rank_even_ogf_two_pow(3, 15)
    corank_r8_16 = [active_ncols(8 + d, 8) - rank_c3_frobenius_block_gf2(8 + d, 8) for d in range(1, 17)]
    corank_r9_16 = [active_ncols(9 + d, 9) - rank_c3_frobenius_block_gf2(9 + d, 9) for d in range(1, 17)]
    diag_gap8_13 = [rank_c3_frobenius_block_gf2(r_val + 8, r_val) for r_val in range(1, 14)]

    expected_hashes = {
        "OEIS-95559-03F03B-1": (r8_full_20, "9bb2953e3f061afa7b091ffc0668eb44e8f3d93b07c3a78596a41eea3d3df793"),
        "OEIS-95559-03F03B-2": (r9_full_20, "557dc82a771d9ae1c73c029386d892a24b41b51af9c35d2b901472612886b858"),
        "OEIS-94545-B97CC5-1": (r8_even_15, "e1702f5e85d3edf4605d26da613bb03355429fe706cbe745f5e5d152e7897c16"),
        "OEIS-V169-SETCOVER-R9-EVEN": (r9_even_15, "d95537b767cfc1f73801f616a3694fe5af563ac636e6a4de08eae6d801dad156"),
        "OEIS-V169-SETCOVER-CORANK-R8": (corank_r8_16, "2f95b363605bf2fe28a347481e57e07c508aa0573ababf6b1075e7285ac64b6a"),
        "OEIS-V169-SETCOVER-CORANK-R9": (corank_r9_16, "71e5eaccd2abe2b9c20b2025809e77fc6956f2820463c7bc41f22df84d91669d"),
        "OEIS-94545-B97CC5-2": (diag_gap8_13[:12], "148840eae6e15acdedf6d9935b4693d2ffc3c35b859c1925e82ab7d8a2c10dd7"),
    }
    verified_hashes: Dict[str, str] = {}
    for cid, (seq, exp_sha) in expected_hashes.items():
        got_sha = canonical_terms_sha256(seq)
        if got_sha != exp_sha:
            raise AssertionError(f"PG17 SHA-256 mismatch on {cid}: {got_sha} != {exp_sha}")
        verified_hashes[cid] = got_sha

    return {
        "r8_full_20": r8_full_20,
        "r9_full_20": r9_full_20,
        "r8_even_15": r8_even_15,
        "r9_even_15": r9_even_15,
        "corank_r8_16": corank_r8_16,
        "corank_r9_16": corank_r9_16,
        "diag_gap8_1_to_13": diag_gap8_13,
        "verified_pg17_sha256": verified_hashes,
    }


def format_bfile(m: int, max_k: int = 100) -> str:
    """Formats OEIS b-file lines 'k a(k)' for k = 0..max_k."""
    terms = rank_even_ogf_two_pow(m, max_k + 1)
    lines = [
        f"# OEIS b-file for rank_{{GF(2)}}(X_{{{1 << m} + 2*k, {1 << m}}}), k = 0..{max_k} (offset 0,2)",
    ]
    for k, val in enumerate(terms):
        lines.append(f"{k} {val}")
    return "\n".join(lines) + "\n"


def run_verification_suite(n_terms: int = 35) -> Dict[str, Any]:
    small_h = verify_small_h_direct_combinatorial()
    r8 = analyze_two_pow_candidate(3, n_terms=25)
    r16 = analyze_two_pow_candidate(4, n_terms=n_terms)
    r32 = analyze_two_pow_candidate(5, n_terms=n_terms)
    r8_r9 = audit_r8_r9_candidates()

    if r16["prefix_9_sha256"] != "93e94967c4b5140bf73deee019a074713a41329f884549e688a98d0c3db48530":
        raise AssertionError("Original 9-term SHA-256 mismatch for OEIS-62924-CD8B64-1")
    if r32["prefix_9_sha256"] != "4daf0df576e84596564a787cf5bf80329c943c31aa8c83093681b659a43961ac":
        raise AssertionError("Original 9-term SHA-256 mismatch for OEIS-62924-CD8B64-2")

    return {
        "status": "ALL_CHECKS_PASSED",
        "small_h_combinatorial": small_h,
        "R8_summary": r8,
        "R16_OEIS_62924_CD8B64_1": r16,
        "R32_OEIS_62924_CD8B64_2": r32,
        "R8_R9_audit": r8_r9,
    }


if __name__ == "__main__":
    report = run_verification_suite(n_terms=35)
    print(json.dumps(report, indent=2))
