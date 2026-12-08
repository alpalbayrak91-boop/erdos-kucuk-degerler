# SPDX-License-Identifier: MIT
"""KONU-12 Ultra-2 Wave-22 Independent Verification & Discovery Suite.

Covers five pillars:
  1. Original KONU-12 Discovery: Degree-(3,4) Endpoint Moore Wall (n = 13 -> 14),
     Double-Endpoint Wiener Lower Bound W >= n^2 - n - 26, and Finite-Support
     OEIS-Absent Sequences on n-Tone Serial Row Graphs C_n U P_pi (n = 3..15).
  2. COI=0 Audit #69 (mulayimabi98, arXiv:2612.11244v1): Orthogonal Multi-Head
     Softmax Attention First-Token vs Cross-Token Probe-Complexity Dichotomy,
     RoPE Skew-Symmetric Gram Recovery, and Traceless SVD-Commutant Weyl Estimator.
  3. COI=0 Audit #70 (pro-7, Curto et al. 2017 / Cruz et al. 2019 / Liu 2026):
     1D (R^1) & Circular (S^1) Convex Neural Codes Cut-vs-Covering Partition,
     n = 4 Covering Majority Crossover, and Liu (2026) Sharp n = 5 Witness.
  4. COI=0 Audit #71 (pro-12 Faz 3-4, Ghosh-Kadelka 2026 / Kadelka et al. 2017):
     Multistate k_r >= 1 Fubini-Stirling Bijection Repair (OEIS A050351-A050353)
     and Biological Hill-Threshold MNCF Subcritical Reversal Theorem.
  5. COI=0 Audit #72 (pro-12 Faz 1-2, Wannier 1950 / Shokef-Lubensky 2009):
     Jammed Wannier Defect-Charge Balance n_3 = 2*n_0 + n_1, Single-Rattler
     (3,1)-Dipole Law, and Orientable vs Klein-Bottle Melting Verification.
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
from itertools import permutations, product
import math
from typing import Dict, List, Sequence, Tuple
import numpy as np


# ============================================================================
# PILLAR 1: n-Tone Serial Row Graphs C_n U P_pi — Moore Wall & Wiener Transition
# ============================================================================

D2_ROW_PI0_EXACT: Dict[int, int] = {
    3: 2, 4: 6, 5: 24, 6: 98, 7: 404, 8: 1512,
    9: 4154, 10: 6946, 11: 5276, 12: 1380, 13: 248, 14: 0, 15: 0,
}

MOORE_UNDIR_PI0_EXACT: Dict[int, int] = {
    4: 0, 5: 1, 6: 5, 7: 33, 8: 221, 9: 995,
    10: 2371, 11: 2308, 12: 640, 13: 124, 14: 0, 15: 0,
}

WIENER_MIN_SERIAL_EXACT: Dict[int, int] = {
    3: 3, 4: 6, 5: 11, 6: 19, 7: 29, 8: 41, 9: 55,
    10: 71, 11: 89, 12: 109, 13: 131, 14: 157, 15: 184,
}

WITNESS_ROW_N13: Tuple[int, ...] = (0, 4, 6, 2, 11, 3, 8, 1, 9, 5, 10, 12, 7)
WITNESS_ROW_N14: Tuple[int, ...] = (0, 9, 5, 12, 2, 10, 6, 13, 3, 8, 11, 4, 1, 7)
WITNESS_ROW_N15: Tuple[int, ...] = (0, 10, 3, 7, 14, 5, 9, 2, 13, 11, 6, 1, 4, 12, 8)


def evaluate_serial_row_graph(row: Sequence[int]) -> Dict[str, int]:
    """Compute edge count, diameter, Wiener index, and dist>=3 pair count of C_n U P_row."""
    n = len(row)
    if sorted(row) != list(range(n)):
        raise ValueError(f"Row must be a permutation of 0..{n - 1}")
    adj = [0] * n
    edges = 0
    for u in range(n):
        v = (u + 1) % n
        if not ((adj[u] >> v) & 1):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            edges += 1
    for i in range(n - 1):
        u, v = row[i], row[i + 1]
        if not ((adj[u] >> v) & 1):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            edges += 1
    full = (1 << n) - 1
    max_d = 0
    double_w = 0
    double_p3plus = 0
    for s in range(n):
        vis = 1 << s
        cur = 1 << s
        dist = 0
        while vis != full:
            dist += 1
            nxt = 0
            m = cur
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                nxt |= adj[v]
                m ^= lsb
            nxt &= ~vis
            cnt = nxt.bit_count()
            double_w += dist * cnt
            if dist >= 3:
                double_p3plus += cnt
            vis |= nxt
            cur = nxt
        if dist > max_d:
            max_d = dist
    return {
        "n": n,
        "edges": edges,
        "diameter": max_d,
        "wiener": double_w // 2,
        "pairs_dist_ge_3": double_p3plus // 2,
    }


def enumerate_small_serial_rows(n: int) -> Dict[str, int]:
    """Exact cyclic-anchored (pi_0 = 0) census of C_n U P_pi for 3 <= n <= 8."""
    if n < 3 or n > 8:
        raise ValueError("Small exact Python enumeration expects 3 <= n <= 8")
    d2_cnt = 0
    moore_pi0 = 0
    w_min = 10**9
    moore_target = n * n - 3 * n + 1
    for tail in permutations(range(1, n)):
        info = evaluate_serial_row_graph((0,) + tail)
        if info["wiener"] < w_min:
            w_min = info["wiener"]
        if info["diameter"] <= 2:
            d2_cnt += 1
            if info["edges"] == 2 * n - 1 and info["wiener"] == moore_target:
                moore_pi0 += 1
    return {
        "n": n,
        "d2_pi0": d2_cnt,
        "moore_undir": moore_pi0 // 2,
        "w_min": w_min,
    }


# ============================================================================
# PILLAR 2: COI=0 Audit #69 — Hessian-Commutant Multi-Head Softmax Attention
# ============================================================================

def _sigmoid(z: float) -> float:
    zc = max(-30.0, min(30.0, float(z)))
    return 1.0 / (1.0 + math.exp(-zc))


def make_orthogonal_heads(
    head_dims: Sequence[int],
    skew_scores: bool = False,
    seed: int = 17,
) -> Tuple[List[np.ndarray], List[Tuple[np.ndarray, np.ndarray]]]:
    """Construct orthogonal head bases B_h and score/value pairs (S_h, v_h)."""
    d = sum(head_dims)
    rng = np.random.default_rng(seed)
    q_mat, _ = np.linalg.qr(rng.normal(size=(d, d)))
    bases: List[np.ndarray] = []
    heads: List[Tuple[np.ndarray, np.ndarray]] = []
    off = 0
    for dh in head_dims:
        bh = q_mat[:, off:off + dh]
        bases.append(bh)
        off += dh
        if skew_scores:
            if dh % 2 != 0:
                raise ValueError("Skew-symmetric invertible RoPE head requires even d_h")
            mh = np.zeros((dh, dh), dtype=float)
            for k in range(0, dh, 2):
                omega = float(rng.uniform(0.7, 1.5))
                mh[k, k + 1] = omega
                mh[k + 1, k] = -omega
        else:
            raw = rng.uniform(-0.35, 0.35, size=(dh, dh))
            mh = 0.5 * (raw + raw.T) + np.diag(rng.uniform(0.8, 1.5, size=dh))
        sh = bh @ mh @ bh.T
        vh = bh @ rng.uniform(0.6, 1.4, size=dh)
        heads.append((sh, vh))
    return bases, heads


def analytic_first_token_hessian(
    x1: np.ndarray,
    x2: np.ndarray,
    heads: Sequence[Tuple[np.ndarray, np.ndarray]],
) -> np.ndarray:
    """Exact analytic pure first-token Hessian d^2 f / dx_1^2 (arXiv:2612.11244v1)."""
    d = x1.shape[0]
    hess = np.zeros((d, d), dtype=float)
    for sh, vh in heads:
        qh = sh @ x2
        z = float(x1 @ qh)
        s = _sigmoid(z)
        sp = s * (1.0 - s)
        spp = sp * (1.0 - 2.0 * s)
        vx = float(vh @ x1)
        hess += spp * vx * np.outer(qh, qh) + sp * (np.outer(qh, vh) + np.outer(vh, qh))
    return hess


def analytic_cross_token_hessian(
    x1: np.ndarray,
    x2: np.ndarray,
    heads: Sequence[Tuple[np.ndarray, np.ndarray]],
) -> np.ndarray:
    """Exact analytic mixed derivative d^2 f / (dx_1 dx_2) carrying full-rank S_h."""
    d = x1.shape[0]
    h_mix = np.zeros((d, d), dtype=float)
    for sh, vh in heads:
        qh = sh @ x2
        kt = sh.T @ x1
        z = float(x1 @ qh)
        s = _sigmoid(z)
        sp = s * (1.0 - s)
        spp = sp * (1.0 - 2.0 * s)
        vx = float(vh @ x1)
        h_mix += sp * vx * sh + sp * np.outer(vh, kt) + spp * vx * np.outer(qh, kt)
    return h_mix


def commutator_operator_on_sym(
    probes: Sequence[np.ndarray],
    traceless_only: bool = False,
) -> Tuple[np.ndarray, List[np.ndarray]]:
    """Build orthonormal basis of S_d (or traceless S_d^0) and stacked commutator matrix L."""
    d = probes[0].shape[0]
    sym_basis: List[np.ndarray] = []
    if not traceless_only:
        for i in range(d):
            e = np.zeros((d, d), dtype=float)
            e[i, i] = 1.0
            sym_basis.append(e)
    else:
        for k in range(1, d):
            e = np.zeros((d, d), dtype=float)
            norm = math.sqrt(k * (k + 1))
            for j in range(k):
                e[j, j] = 1.0 / norm
            e[k, k] = -float(k) / norm
            sym_basis.append(e)
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    for i in range(d):
        for j in range(i + 1, d):
            e = np.zeros((d, d), dtype=float)
            e[i, j] = inv_sqrt2
            e[j, i] = inv_sqrt2
            sym_basis.append(e)

    n_b = len(sym_basis)
    m = len(probes)
    op = np.zeros((m * d * d, n_b), dtype=float)
    for col, b_mat in enumerate(sym_basis):
        for k_idx, hk in enumerate(probes):
            comm = b_mat @ hk - hk @ b_mat
            op[k_idx * d * d:(k_idx + 1) * d * d, col] = comm.reshape(-1)
    return op, sym_basis


def svd_traceless_commutant_recover(
    probes: Sequence[np.ndarray],
    bases_true: Sequence[np.ndarray],
    known_heads: int | None = None,
) -> Dict[str, object]:
    """Recover head count H and orthogonal subspaces via traceless S_d^0 SVD + Weyl gap."""
    d = probes[0].shape[0]
    op0, basis0 = commutator_operator_on_sym(probes, traceless_only=True)
    _, svals, vt = np.linalg.svd(op0, full_matrices=False)
    s_asc = svals[::-1]
    v_asc = vt[::-1, :]

    if known_heads is None:
        max_r = min(d - 1, len(s_asc) - 1)
        best_r = 1
        best_ratio = -1.0
        for r in range(1, max_r + 1):
            ratio = float(s_asc[r]) / max(float(s_asc[r - 1]), 1e-12)
            if ratio > best_ratio:
                best_ratio = ratio
                best_r = r
        h_est = 1 + best_r
    else:
        h_est = known_heads

    c_mix = np.zeros((d, d), dtype=float)
    for idx in range(h_est - 1):
        coeff = 1.0 + 0.77 * idx
        vec = v_asc[idx]
        mat = sum(float(vec[b_i]) * basis0[b_i] for b_i in range(len(basis0)))
        c_mix += coeff * mat
    _, eigvecs = np.linalg.eigh(0.5 * (c_mix + c_mix.T))

    max_sin_theta = 0.0
    for col in range(d):
        u = eigvecs[:, col]
        norms = [float(np.linalg.norm(bh.T @ u)) for bh in bases_true]
        norms.sort(reverse=True)
        if len(norms) >= 2:
            max_sin_theta = max(max_sin_theta, norms[1])

    return {
        "estimated_heads": h_est,
        "sigma_signal_max": float(s_asc[h_est - 2]) if h_est >= 2 else 0.0,
        "sigma_bulk_min": float(s_asc[h_est - 1]),
        "max_cross_head_sin_theta": max_sin_theta,
    }


# ============================================================================
# PILLAR 3: COI=0 Audit #70 — 1D (R^1) & Circular (S^1) Convex Neural Codes
# ============================================================================

LIU_2026_C4_MASKS: Tuple[int, ...] = (30, 7, 13, 25, 5, 9, 6, 12, 24, 4, 8, 0)
LIU_2026_C5_PRIME_MASKS: Tuple[int, ...] = (18,) + LIU_2026_C4_MASKS


def _canonicalize_code(code_masks: frozenset[int], n: int) -> Tuple[int, ...]:
    best: Tuple[int, ...] | None = None
    for perm in permutations(range(n)):
        mapped = []
        for m in code_masks:
            nm = 0
            for i in range(n):
                if (m >> i) & 1:
                    nm |= 1 << perm[i]
            mapped.append(nm)
        tup = tuple(sorted(mapped))
        if best is None or tup < best:
            best = tup
    if best is None:
        raise ValueError("Empty canonicalization")
    return best


def enumerate_1d_and_s1_neural_codes_small(n: int) -> Dict[str, int]:
    """Cleanroom exact enumeration of generic R^1, open R^1, and generic S^1 codes (1 <= n <= 3)."""
    if n < 1 or n > 3:
        raise ValueError("Cleanroom small check expects 1 <= n <= 3")

    def gen_pairings(rem_pos: Tuple[int, ...]) -> List[List[Tuple[int, int]]]:
        if not rem_pos:
            return [[]]
        first = rem_pos[0]
        out = []
        for idx in range(1, len(rem_pos)):
            second = rem_pos[idx]
            rest = rem_pos[1:idx] + rem_pos[idx + 1:]
            for sub in gen_pairings(rest):
                out.append([(first, second)] + sub)
        return out

    pairings = gen_pairings(tuple(range(2 * n)))
    r1_gen_labeled: set[frozenset[int]] = set()
    for intervals_unlab in pairings:
        for perm in permutations(range(n)):
            iv = [intervals_unlab[perm[i]] for i in range(n)]
            code = set()
            for k in range(2 * n + 1):
                x2 = 2 * k - 1
                mask = 0
                for i, (l, r) in enumerate(iv):
                    if 2 * l < x2 < 2 * r:
                        mask |= 1 << i
                code.add(mask)
            r1_gen_labeled.add(frozenset(code))

    r1_open_labeled: set[frozenset[int]] = set()
    pts = [(l, r) for l in range(2 * n) for r in range(l + 1, 2 * n + 1)]
    for tup in product(pts, repeat=n):
        code = set()
        for x2 in range(-1, 4 * n + 2):
            mask = 0
            for i, (l, r) in enumerate(tup):
                if 2 * l < x2 < 2 * r:
                    mask |= 1 << i
            code.add(mask)
        r1_open_labeled.add(frozenset(code))

    s1_all_labeled: set[frozenset[int]] = set()
    s1_cov_labeled: set[frozenset[int]] = set()
    for intervals_unlab in pairings:
        for orient_mask in range(1 << n):
            arcs_base = []
            for idx, (a, b) in enumerate(intervals_unlab):
                if (orient_mask >> idx) & 1:
                    arcs_base.append((b, a))
                else:
                    arcs_base.append((a, b))
            for perm in permutations(range(n)):
                arcs = [arcs_base[perm[i]] for i in range(n)]
                code = set()
                for k in range(2 * n):
                    x2 = 2 * k + 1
                    mask = 0
                    for i, (st, en) in enumerate(arcs):
                        if st < en:
                            hit = (2 * st < x2 < 2 * en)
                        else:
                            hit = (x2 > 2 * st) or (x2 < 2 * en)
                        if hit:
                            mask |= 1 << i
                    code.add(mask)
                fc = frozenset(code)
                s1_all_labeled.add(fc)
                if 0 not in fc:
                    s1_cov_labeled.add(fc)

    return {
        "n": n,
        "u_r1_gen": len({_canonicalize_code(c, n) for c in r1_gen_labeled}),
        "l_r1_gen": len(r1_gen_labeled),
        "u_r1_open": len({_canonicalize_code(c, n) for c in r1_open_labeled}),
        "u_s1_cov": len({_canonicalize_code(c, n) for c in s1_cov_labeled}),
        "l_s1_cov": len(s1_cov_labeled),
        "u_s1_all": len({_canonicalize_code(c, n) for c in s1_all_labeled}),
        "l_s1_all": len(s1_all_labeled),
    }


def verify_liu_2026_n5_witness() -> Dict[str, object]:
    """Verify Weida Liu (2026, arXiv:2612.03391v1) sharp n = 5 pair C_4 subsetneq C_5'."""
    c4 = set(LIU_2026_C4_MASKS)
    c5 = set(LIU_2026_C5_PRIME_MASKS)
    delta_c4 = {f for f in range(32) if any((f & c) == f for c in c4)}
    delta_c5 = {f for f in range(32) if any((f & c) == f for c in c5)}
    missing_inter_c5 = (7 & 18) not in c5
    return {
        "len_c4": len(c4),
        "len_c5": len(c5),
        "same_simplicial_complex": delta_c4 == delta_c5,
        "simplicial_face_count": len(delta_c4),
        "missing_max_intersection_mask2": missing_inter_c5,
    }


# ============================================================================
# PILLAR 4: COI=0 Audit #71 — Multistate Fubini Repair & Hill-Threshold Reversal
# ============================================================================

def mu_spike_closed_form(p: int) -> float:
    """Asymptotic uniform-jump sensitivity of singleton-spike p-state MNCFs."""
    if p < 2:
        raise ValueError("p must be >= 2")
    q = (p - 1.0) / p
    num = 2.0 * q * math.log(p / (p - 1.0))
    den = p - (p - 1.0) * ((p / (p - 1.0)) ** q)
    return num / den


def mu_hill_closed_forms(p: int) -> Tuple[float, float]:
    """Exact closed-form asymptotic (uniform-jump, graded-step) sensitivities of Hill-Threshold MNCFs."""
    if p < 2:
        raise ValueError("p must be >= 2")
    factor = (1.0 + math.sqrt(1.0 - 1.0 / p)) * math.log(p / (p - 1.0))
    return ((p + 1.0) / 3.0) * factor, factor


def hill_mncf_exact_egf(p: int, n_max: int = 45) -> Dict[int, Tuple[int, Fraction, Fraction]]:
    """Exact rational EGF recurrence for canonical Hill-Threshold MNCFs (Kadelka et al. 2017)."""
    if p < 2:
        raise ValueError("p must be >= 2")
    alpha_u = Fraction(p + 1, 3 * (p - 1))
    alpha_g = Fraction(1, p - 1)
    w1_rem = Fraction(p - 2, 2 * (p - 1))
    W: Dict[int, Fraction] = {}
    WP0: Dict[int, Fraction] = {}
    SU: Dict[int, Fraction] = {}
    SG: Dict[int, Fraction] = {}
    out: Dict[int, Tuple[int, Fraction, Fraction]] = {}

    for n in range(2, n_max + 1):
        hn = Fraction(1, 1 << n)
        w = Fraction(1)
        wp0 = 1 - hn
        su = Fraction(n) * Fraction(1, 1 << (n - 1)) * alpha_u
        sg = Fraction(n) * Fraction(1, 1 << (n - 1)) * alpha_g
        if p >= 3:
            k = n - 1
            hk = Fraction(1, 1 << k)
            m1 = Fraction(n * (p - 1)) * w1_rem
            w += m1
            wp0 += m1 * (1 - hk)
            su += m1 * (Fraction(k) * Fraction(1, 1 << (k - 1)) * alpha_u + hk * alpha_u)
            sg += m1 * (Fraction(k) * Fraction(1, 1 << (k - 1)) * alpha_g + hk * alpha_g)
        for k in range(1, n - 1):
            m = n - k
            hk = Fraction(1, 1 << k)
            mult = Fraction(math.comb(n, k) * (p - 1))
            weq = (W[m] - WP0[m]) / (p - 1)
            wneq = W[m] - weq
            w += mult * W[m]
            wp0 += mult * ((1 - hk) * W[m] + hk * weq)
            su += mult * (Fraction(k) * Fraction(1, 1 << (k - 1)) * alpha_u * wneq + hk * SU[m])
            sg += mult * (Fraction(k) * Fraction(1, 1 << (k - 1)) * alpha_g * wneq + hk * SG[m])
        W[n], WP0[n], SU[n], SG[n] = w, wp0, su, sg
        total_funcs = int(w * ((2 * (p - 1)) ** n) * p * (p - 1))
        out[n] = (total_funcs, su / w, sg / w)
    return out


def enumerate_mncf_truth_tables_n2(p: int, mode: str) -> Tuple[int, Fraction, Fraction]:
    """Brute-force truth-table deduplicated count and (unif, graded) sensitivity at n = 2."""
    if mode == "spike":
        sets = [1 << a for a in range(p)]
    elif mode == "hill":
        s_tmp = set()
        for m in range(1, p):
            s_tmp.add(sum(1 << a for a in range(m)))
            s_tmp.add(sum(1 << a for a in range(m, p)))
        sets = sorted(s_tmp)
    else:
        raise ValueError(f"Unsupported mode: {mode}")
    inputs = [(x0, x1) for x0 in range(p) for x1 in range(p)]
    seen: set[Tuple[int, ...]] = set()
    for s0, s1 in product(sets, repeat=2):
        for b0 in range(p):
            for b1 in range(p):
                if b1 == b0:
                    continue
                tt = tuple(b0 if (((s0 >> x0) & 1) or ((s1 >> x1) & 1)) else b1 for x0, x1 in inputs)
                seen.add(tt)
    for pi in ((0, 1), (1, 0)):
        for s0, s1 in product(sets, repeat=2):
            for b0 in range(p):
                for b1 in range(p):
                    if b1 == b0:
                        continue
                    for b2 in range(p):
                        if b2 == b1:
                            continue
                        tt_list = []
                        for x in inputs:
                            if (s0 >> x[pi[0]]) & 1:
                                tt_list.append(b0)
                            elif (s1 >> x[pi[1]]) & 1:
                                tt_list.append(b1)
                            else:
                                tt_list.append(b2)
                        seen.add(tuple(tt_list))
    ess_tables = []
    for tt in seen:
        ok0 = any(tt[a * p + x1] != tt[0 * p + x1] for x1 in range(p) for a in range(1, p))
        ok1 = any(tt[x0 * p + a] != tt[x0 * p + 0] for x0 in range(p) for a in range(1, p))
        if ok0 and ok1:
            ess_tables.append(tt)
    tot_u = 0
    tot_g = Fraction(0)
    for tt in ess_tables:
        for idx, (x0, x1) in enumerate(inputs):
            fx = tt[idx]
            for coord in (0, 1):
                xv = x0 if coord == 0 else x1
                og = 0
                cg = 0
                for a in range(p):
                    if a == xv:
                        continue
                    nidx = (a * p + x1) if coord == 0 else (x0 * p + a)
                    if tt[nidx] != fx:
                        tot_u += 1
                    if abs(a - xv) == 1:
                        og += 1
                        if tt[nidx] != fx:
                            cg += 1
                tot_g += Fraction(cg, og)
    cnt = len(ess_tables)
    m_pts = p * p
    return cnt, Fraction(tot_u, cnt * m_pts * (p - 1)), tot_g / (cnt * m_pts)


# ============================================================================
# PILLAR 5: COI=0 Audit #72 — Jammed Wannier Defect Balance & Glauber Topology
# ============================================================================

def build_triangular_surface(w: int, length: int, kleinian: bool = False, twist: int = 0) -> List[Tuple[int, int]]:
    """Build undirected edge list of orientable Dehn-twisted torus T_(W,L)^(twist) or Klein bottle K_(W,L)."""
    edge_set: set[Tuple[int, int]] = set()
    for i in range(length):
        for r in range(w):
            u = i * w + r
            v_ring = i * w + ((r + 1) % w)
            a, b = (u, v_ring) if u < v_ring else (v_ring, u)
            if a != b:
                edge_set.add((a, b))
            if i + 1 < length:
                r_v = r
                r_d = (r + 1) % w
                ni = i + 1
            else:
                ni = 0
                if kleinian:
                    r_v = (-r) % w
                    r_d = (-(r + 1)) % w
                else:
                    r_v = (r - twist) % w
                    r_d = (r + 1 - twist) % w
            for nr in (r_v, r_d):
                v2 = ni * w + nr
                a2, b2 = (u, v2) if u < v2 else (v2, u)
                if a2 != b2:
                    edge_set.add((a2, b2))
    return sorted(edge_set)


def analyze_wannier_glauber_small(w: int, length: int, kleinian: bool = False, twist: int = 0) -> Dict[str, object]:
    """Exact Wannier ground-state defect-charge & Glauber Z2 component census for W*L <= 16."""
    n = w * length
    if n > 16:
        raise ValueError("Python cleanroom brute force expects W*L <= 16")
    edges = build_triangular_surface(w, length, kleinian=kleinian, twist=twist)
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    full = (1 << n) - 1
    gs_list: List[int] = []
    for half in range(1 << (n - 1)):
        s = half << 1
        fr = 0
        for u, v in edges:
            if ((s >> u) & 1) == ((s >> v) & 1):
                fr += 1
                if fr > n:
                    break
        if fr == n:
            gs_list.append(s)
            gs_list.append(s ^ full)
    gs_set = set(gs_list)
    jammed = 0
    single_rattler = 0
    charge_law_ok = True
    for s in gs_set:
        counts = [0, 0, 0, 0]
        for v in range(n):
            nb = adj[v]
            same = (s & nb) if ((s >> v) & 1) else ((~s) & nb)
            dv = same.bit_count()
            if dv > 3:
                charge_law_ok = False
            else:
                counts[dv] += 1
        if counts[3] != 2 * counts[0] + counts[1]:
            charge_law_ok = False
        if counts[3] == 0:
            jammed += 1
        elif counts[3] == 1:
            single_rattler += 1
            if not (counts[0] == 0 and counts[1] == 1):
                charge_law_ok = False

    vis: set[int] = set()
    nonfrz_self = 0
    nonfrz_split = 0
    for s in gs_set:
        if s in vis:
            continue
        q = deque([s])
        vis.add(s)
        comp = []
        while q:
            cur = q.popleft()
            comp.append(cur)
            for v in range(n):
                nb = adj[v]
                same = (cur & nb) if ((cur >> v) & 1) else ((~cur) & nb)
                if same.bit_count() == 3:
                    nxt = cur ^ (1 << v)
                    if nxt in gs_set and nxt not in vis:
                        vis.add(nxt)
                        q.append(nxt)
        if len(comp) > 1:
            if (s ^ full) in comp:
                nonfrz_self += 1
            else:
                nonfrz_split += 1
    return {
        "ground_states": len(gs_set),
        "jammed": jammed,
        "single_rattler": single_rattler,
        "charge_balance_holds": charge_law_ok,
        "nonfrz_self_conjugate": nonfrz_self,
        "nonfrz_z2_split": nonfrz_split,
    }
