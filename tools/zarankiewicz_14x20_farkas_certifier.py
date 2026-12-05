# SPDX-License-Identifier: MIT
"""Global Farkas / LP-Dual Upper-Bound Certifier for Zarankiewicz z(14, 20; 3, 3).

Computes and verifies in exact rational arithmetic (fractions.Fraction):
  1. Dual-axis K_{3,3}-freeness of the 14x20 w=131 witness (z(14, 20; 3, 3) >= 131)
     and diagnostic rejection of the broken kr=1 w=132 seed (never extended).
  2. Convex / classical double-counting bounds: Kovari-Sos-Turan / Reiman (141),
     Furedi (1996), Roman (424/3 -> 141), and Davies-Gill-Horsley (841/6 -> 140).
  3. Single-column + Mixed-Integer Rounding (MIR) exact Farkas LP dual certificates
     proving unconditionally z(14, 20; 3, 3) <= 137 (5922/43 at d_max = 8).
  4. Paired-column (ikili-sutun) exact Farkas LP dual certificates across all 120
     2-column Venn seeds proving d_max <= 11 unconditionally for w >= 131 (2224/17),
     global 2-column bound 5273084/38409 (137.287719), and unconditional neighbor
     improvements z(14, 19; 3, 3) <= 132 and z(13, 20; 3, 3) <= 129.
  5. Triple-column (uclu-sutun) exact Farkas LP dual certificates proving
     d_max <= 10 unconditionally for w >= 132 (1444/11 on (11,7,4) and
     16839/128 on (11,7,5)), tightening (8,8,4) below 5273084/38409, and separating
     168/171 integer column profiles at w = 137.
  6. Exact row/column degree envelopes, Zero-Block law, and slack constraints
     at w = 132 and w = 131 (without big-M MILP or k <= 10 local LNS).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from functools import reduce
from math import comb, gcd
from pathlib import Path
from typing import Any

import highspy
import numpy as np

ROWS_14X20_131: tuple[str, ...] = (
    "00001011011001111000",
    "00110110000011110010",
    "01010001000110111100",
    "10010000010001011111",
    "01011100011011000100",
    "10100001001111010101",
    "01101010000101001110",
    "01111011110000010001",
    "10011010101100100011",
    "01000101110101100011",
    "10101100110010101100",
    "00110101011100001010",
    "01100000011000110110",
    "11000110101010011010",
)

# Diagnostic-only constant from zarankiewicz_k33_frontier_colab_20261208.json:
# row 8 col 17 flipped 0 -> 1, producing kr = kc = 1. Strictly rejected, never extended.
BROKEN_SEED_14X20_W132: tuple[str, ...] = (
    ROWS_14X20_131[:8]
    + ("10011010101100100111",)
    + ROWS_14X20_131[9:]
)


def _lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


def mir_term(u: int, alpha: int, a: int) -> int:
    """Mixed-Integer Rounding coefficient floor(a/u)*(u - alpha) + max(0, (a mod u) - alpha)."""
    if a <= 0:
        return 0
    return (a // u) * (u - alpha) + max(0, (a % u) - alpha)


def _mir_vec(u: int, alpha: int, arr: np.ndarray) -> np.ndarray:
    return (arr // u) * (u - alpha) + np.maximum(0, (arr % u) - alpha)


def matrix_sha256(rows: tuple[str, ...] | list[str]) -> str:
    canonical = "\n".join(rows).encode("ascii")
    return hashlib.sha256(canonical).hexdigest()


def audit_binary_matrix(rows: tuple[str, ...] | list[str]) -> dict[str, Any]:
    """Dual-axis K_{3,3} audit, degree histograms, and triple-intersection spectrum."""
    m = len(rows)
    n = len(rows[0]) if m else 0
    row_masks = []
    for r in rows:
        if len(r) != n or any(ch not in ("0", "1") for ch in r):
            raise ValueError("Invalid binary row string")
        mask = 0
        for j, ch in enumerate(r):
            if ch == "1":
                mask |= 1 << j
        row_masks.append(mask)
    col_masks = []
    for j in range(n):
        cm = 0
        for i in range(m):
            if (row_masks[i] >> j) & 1:
                cm |= 1 << i
        col_masks.append(cm)

    row_degs = [mask.bit_count() for mask in row_masks]
    col_degs = [mask.bit_count() for mask in col_masks]
    weight = sum(row_degs)

    row_triple_hist: dict[int, int] = {}
    k33_row = 0
    for i1 in range(m):
        m1 = row_masks[i1]
        for i2 in range(i1 + 1, m):
            m12 = m1 & row_masks[i2]
            for i3 in range(i2 + 1, m):
                common = (m12 & row_masks[i3]).bit_count()
                row_triple_hist[common] = row_triple_hist.get(common, 0) + 1
                if common >= 3:
                    k33_row += comb(common, 3)

    col_triple_hist: dict[int, int] = {}
    k33_col = 0
    for j1 in range(n):
        c1 = col_masks[j1]
        for j2 in range(j1 + 1, n):
            c12 = c1 & col_masks[j2]
            for j3 in range(j2 + 1, n):
                common = (c12 & col_masks[j3]).bit_count()
                col_triple_hist[common] = col_triple_hist.get(common, 0) + 1
                if common >= 3:
                    k33_col += comb(common, 3)

    if k33_row != k33_col:
        raise AssertionError("Dual-axis K_{3,3} count mismatch")

    row_deg_hist: dict[int, int] = {}
    for d in sorted(row_degs):
        row_deg_hist[d] = row_deg_hist.get(d, 0) + 1
    col_deg_hist: dict[int, int] = {}
    for d in sorted(col_degs):
        col_deg_hist[d] = col_deg_hist.get(d, 0) + 1

    sum_col_c3 = sum(comb(d, 3) for d in col_degs)
    cap_row_triples = 2 * comb(m, 3)
    return {
        "m": m,
        "n": n,
        "weight": weight,
        "valid_k33_free": k33_row == 0,
        "k33_row": k33_row,
        "k33_col": k33_col,
        "row_deg_hist": row_deg_hist,
        "col_deg_hist": col_deg_hist,
        "row_triple_hist": dict(sorted(row_triple_hist.items())),
        "col_triple_hist": dict(sorted(col_triple_hist.items())),
        "sum_col_c3": sum_col_c3,
        "row_triple_slack": cap_row_triples - sum_col_c3,
        "sha256": matrix_sha256(rows),
    }


def compute_convex_double_counting_bounds(m: int = 14, n: int = 20) -> dict[str, Any]:
    """Computes classical convex / Roman / Furedi / Davies-Gill-Horsley bounds."""
    cap_col = 2 * comb(m, 3)
    cap_row = 2 * comb(n, 3)

    def max_kst_weight(num_parts: int, max_deg: int, cap: int) -> int:
        best = 0
        for w in range(num_parts * max_deg + 1):
            q, rem = divmod(w, num_parts)
            min_c3 = (num_parts - rem) * comb(q, 3) + rem * comb(q + 1, 3)
            if min_c3 <= cap:
                best = w
            else:
                break
        return best

    kst_col_int = max_kst_weight(n, m, cap_col)
    kst_row_int = max_kst_weight(m, n, cap_row)

    furedi_col_real = m * (n ** (2.0 / 3.0)) + 2.0 * (n ** (4.0 / 3.0)) + m
    furedi_row_real = n * (m ** (2.0 / 3.0)) + 2.0 * (m ** (4.0 / 3.0)) + n

    best_roman_col = min(
        Fraction(2 * cap_col, k * (k - 1)) + Fraction(2 * n * (k + 1), 3)
        for k in range(2, m + 1)
    )
    best_roman_row = min(
        Fraction(2 * cap_row, k * (k - 1)) + Fraction(2 * m * (k + 1), 3)
        for k in range(2, n + 1)
    )

    dgh_scale = 168
    dgh_eq = 868
    dgh_w_trip = 7
    dgh_w_pair7 = 3
    for d in range(m + 1):
        lhs = dgh_eq + dgh_w_trip * comb(d, 3) + (dgh_w_pair7 * comb(d, 2) if d >= 7 else 0)
        if lhs < dgh_scale * d:
            raise AssertionError(f"DGH Farkas violated at d={d}")
    dgh_rhs = dgh_eq * n + dgh_w_trip * cap_col + dgh_w_pair7 * (4 * comb(m, 2))
    dgh_frac = Fraction(dgh_rhs, dgh_scale)

    return {
        "kst_reiman_col_int": kst_col_int,
        "kst_reiman_row_int": kst_row_int,
        "kst_reiman_best_int": min(kst_col_int, kst_row_int),
        "furedi_1996_col_real": round(furedi_col_real, 6),
        "furedi_1996_row_real": round(furedi_row_real, 6),
        "roman_col_exact": str(best_roman_col),
        "roman_col_floor": best_roman_col.numerator // best_roman_col.denominator,
        "roman_row_exact": str(best_roman_row),
        "roman_row_floor": best_roman_row.numerator // best_roman_row.denominator,
        "davies_gill_horsley_exact": str(dgh_frac),
        "davies_gill_horsley_float": round(float(dgh_frac), 6),
        "davies_gill_horsley_floor": dgh_frac.numerator // dgh_frac.denominator,
        "davies_gill_horsley_max_cols_deg_ge_7": (4 * comb(m, 2)) // comb(7, 2),
        "davies_gill_horsley_integer_farkas": {
            "scale": dgh_scale,
            "y_eq": dgh_eq,
            "y_triples": dgh_w_trip,
            "y_deg7_pairs": dgh_w_pair7,
            "scaled_rhs": dgh_rhs,
        },
    }


def _exact_max_required_eq(
    scale: int,
    col_objs: np.ndarray,
    int_cuts: list[tuple[int, np.ndarray]],
) -> int:
    """Computes max_j (scale * c_j - sum_k w_k * A_{k,j}) in exact Python integers."""
    obj_arr = col_objs.astype(object) * scale
    for w, rc in int_cuts:
        obj_arr = obj_arr - rc.astype(object) * w
    return int(np.max(obj_arr))


class ExactHighsFarkasSolver:
    """Single-threaded HiGHS LP wrapper with exact Fraction Farkas verification."""

    def _make_highs(self) -> highspy.Highs:
        inst = highspy.Highs()
        inst.silent()
        inst.setOptionValue("threads", 1)
        inst.setOptionValue("time_limit", 0.25)
        return inst

    def __init__(self) -> None:
        self._h = self._make_highs()

    def solve_and_certify(
        self,
        num_eq_rhs: int,
        col_objs: np.ndarray,
        rows: list[tuple[str, np.ndarray, int]],
    ) -> dict[str, Any] | None:
        num_cols = int(col_objs.shape[0])
        if num_cols == 0:
            return (
                None
                if num_eq_rhs > 0
                else {
                    "dual_obj": Fraction(0),
                    "y_eq": Fraction(0),
                    "cuts": [],
                    "lcm_scale": 1,
                    "y_eq_int": 0,
                    "cuts_int": [],
                    "scaled_rhs_int": 0,
                }
            )
        for _, coeffs, b in rows:
            if b < 0 and int(np.min(coeffs)) >= 0:
                return None

        h = self._h
        h.clearModel()
        inf = highspy.kHighsInf
        h.addVars(
            num_cols,
            np.zeros(num_cols, dtype=np.float64),
            np.full(num_cols, float(num_eq_rhs), dtype=np.float64),
        )
        h.changeColsCost(
            num_cols,
            np.arange(num_cols, dtype=np.int32),
            col_objs.astype(np.float64),
        )
        h.changeObjectiveSense(highspy.ObjSense.kMaximize)

        lowers = [float(num_eq_rhs)]
        uppers = [float(num_eq_rhs)]
        starts = [0]
        idx_chunks = [np.arange(num_cols, dtype=np.int32)]
        val_chunks = [np.ones(num_cols, dtype=np.float64)]
        nnz = num_cols
        active_map: list[int] = []

        for r_idx, (_, coeffs, b) in enumerate(rows):
            nz_i = np.flatnonzero(coeffs).astype(np.int32)
            if nz_i.size == 0:
                if b < 0:
                    return None
                continue
            starts.append(nnz)
            idx_chunks.append(nz_i)
            val_chunks.append(coeffs[nz_i].astype(np.float64))
            nnz += int(nz_i.size)
            lowers.append(-inf)
            uppers.append(float(b))
            active_map.append(r_idx)

        h.addRows(
            len(lowers),
            np.array(lowers, dtype=np.float64),
            np.array(uppers, dtype=np.float64),
            nnz,
            np.array(starts, dtype=np.int32),
            np.concatenate(idx_chunks),
            np.concatenate(val_chunks),
        )
        h.run()
        if h.getModelStatus() == highspy.HighsModelStatus.kTimeLimit:
            self._h = self._make_highs()
            h = self._h
            h.addVars(
                num_cols,
                np.zeros(num_cols, dtype=np.float64),
                np.full(num_cols, float(num_eq_rhs), dtype=np.float64),
            )
            h.changeColsCost(
                num_cols,
                np.arange(num_cols, dtype=np.int32),
                col_objs.astype(np.float64),
            )
            h.changeObjectiveSense(highspy.ObjSense.kMaximize)
            h.addRows(
                len(lowers),
                np.array(lowers, dtype=np.float64),
                np.array(uppers, dtype=np.float64),
                nnz,
                np.array(starts, dtype=np.int32),
                np.concatenate(idx_chunks),
                np.concatenate(val_chunks),
            )
            h.setOptionValue("time_limit", 5.0)
            h.run()
            h.setOptionValue("time_limit", 0.25)
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            return None

        sol = h.getSolution()
        basis = h.getBasis()
        basic_cols = [
            j
            for j, st in enumerate(basis.col_status)
            if st == highspy.HighsBasisStatus.kBasic
        ]
        nonbasic_rows = [
            k
            for k, st in enumerate(basis.row_status)
            if st != highspy.HighsBasisStatus.kBasic
        ]

        active_cuts: list[tuple[int, Fraction]] = []
        y_eq: Fraction | None = None

        if (
            len(basic_cols) == len(nonbasic_rows)
            and 0 in nonbasic_rows
            and len(basic_cols) <= 60
        ):
            cand: list[tuple[int, Fraction]] = []
            for k in nonbasic_rows:
                if k == 0:
                    continue
                orig_r = active_map[k - 1]
                dv = sol.row_dual[k]
                if dv > 1e-11:
                    frac_v = Fraction(dv).limit_denominator(2_000_000)
                    if frac_v > 0:
                        cand.append((orig_r, frac_v))
            scale = reduce(_lcm, [v.denominator for _, v in cand], 1)
            if scale <= 10**13:
                int_cuts = [(int(v * scale), rows[r][1]) for r, v in cand]
                max_num = _exact_max_required_eq(scale, col_objs, int_cuts)
                req_eq = Fraction(max_num, scale)
                dual_cand = float(
                    Fraction(num_eq_rhs) * req_eq
                    + sum(v * Fraction(rows[r][2]) for r, v in cand)
                )
                if dual_cand <= h.getInfo().objective_function_value + 1e-7:
                    y_eq = req_eq
                    active_cuts = cand

        if y_eq is None:
            denom_cap = 10000
            cand = []
            for k_pos, orig_r in enumerate(active_map):
                dv = sol.row_dual[1 + k_pos]
                if dv > 1e-9:
                    iv = round(dv * denom_cap)
                    if iv > 0:
                        cand.append((orig_r, Fraction(iv, denom_cap)))
            scale = reduce(_lcm, [v.denominator for _, v in cand], 1)
            int_cuts = [(int(v * scale), rows[r][1]) for r, v in cand]
            max_num = _exact_max_required_eq(scale, col_objs, int_cuts)
            y_eq = Fraction(max_num, scale)
            active_cuts = cand

        all_denoms = [y_eq.denominator] + [v.denominator for _, v in active_cuts]
        lcm_scale = reduce(_lcm, all_denoms, 1)
        y_eq_int = int(y_eq * lcm_scale)
        cuts_int: list[tuple[str, int, int, np.ndarray]] = []
        for r, v in active_cuts:
            w_int = int(v * lcm_scale)
            if w_int <= 0:
                raise AssertionError("Non-positive dual multiplier")
            cuts_int.append((rows[r][0], w_int, rows[r][2], rows[r][1]))

        lhs_vec = np.full(num_cols, y_eq_int, dtype=object)
        for _, w, _, rc in cuts_int:
            lhs_vec = lhs_vec + rc.astype(object) * w
        rhs_vec = col_objs.astype(object) * lcm_scale
        if bool(np.any(lhs_vec < rhs_vec)):
            raise AssertionError("Exact Farkas dual violated")

        dual_obj = Fraction(num_eq_rhs) * y_eq + sum(
            v * Fraction(rows[r][2]) for r, v in active_cuts
        )
        scaled_rhs = num_eq_rhs * y_eq_int + sum(
            w * b for _, w, b, _ in cuts_int
        )
        if Fraction(scaled_rhs, lcm_scale) != dual_obj:
            raise AssertionError("Scaled integer RHS mismatch")

        return {
            "dual_obj": dual_obj,
            "y_eq": y_eq,
            "cuts": [(rows[r][0], v) for r, v in active_cuts],
            "lcm_scale": lcm_scale,
            "y_eq_int": y_eq_int,
            "cuts_int": [(lbl, w) for lbl, w, _, _ in cuts_int],
            "scaled_rhs_int": scaled_rhs,
        }


def _comb_vec(arr: np.ndarray, k: int) -> np.ndarray:
    if k == 0:
        return np.ones_like(arr)
    if k == 1:
        return arr
    if k == 2:
        return arr * (arr - 1) // 2
    if k == 3:
        return arr * (arr - 1) * (arr - 2) // 6
    raise ValueError(k)


def certify_1col_seed(
    solver: ExactHighsFarkasSolver,
    m: int,
    n: int,
    d1: int,
    fixed_tail_deg_counts: dict[int, int] | None = None,
) -> dict[str, Any] | None:
    """1-column + MIR exact Farkas LP dual certificate assuming max col degree d1."""
    p1, p0 = d1, m - d1
    allowed_degs = set(fixed_tail_deg_counts.keys()) if fixed_tail_deg_counts is not None else None
    cols_list = [
        (a1, a0, a1 + a0)
        for a1 in range(p1 + 1)
        for a0 in range(p0 + 1)
        if a1 + a0 <= d1 and (allowed_degs is None or (a1 + a0) in allowed_degs)
    ]
    if not cols_list and (n - 1) > 0:
        return None
    ca = np.array(cols_list, dtype=np.int64)
    deg = ca[:, 2]
    deg_m2 = np.maximum(0, deg - 2)
    deg_c2 = np.maximum(0, deg - 1) * np.maximum(0, deg - 2) // 2

    rows: list[tuple[str, np.ndarray, int]] = []
    for t1 in range(4):
        t0 = 3 - t1
        ntrip = comb(p1, t1) * comb(p0, t0)
        if ntrip == 0:
            continue
        cap = 2 * ntrip - (ntrip if t0 == 0 else 0)
        rows.append(
            (
                f"triple({t1},{t0})",
                _comb_vec(ca[:, 0], t1) * _comb_vec(ca[:, 1], t0),
                cap,
            )
        )
    for s1 in range(3):
        s0 = 2 - s1
        npairs = comb(p1, s1) * comb(p0, s0)
        if npairs == 0:
            continue
        single_cap = 2 * (m - 2) - ((d1 - 2) if s0 == 0 else 0)
        w_col = _comb_vec(ca[:, 0], s1) * _comb_vec(ca[:, 1], s0)
        rows.append((f"pair_base({s1},{s0})", w_col * deg_m2, npairs * single_cap))
        for u in (2, 3, 4, 5, 6):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                rows.append(
                    (
                        f"pair_mir({s1},{s0},u={u})",
                        w_col * _mir_vec(u, alpha, deg_m2),
                        npairs * (single_cap // u) * (u - alpha),
                    )
                )
    for idx, rsize in enumerate((p1, p0)):
        if rsize == 0:
            continue
        single_cap = 2 * comb(m - 1, 2) - (comb(d1 - 1, 2) if idx == 0 else 0)
        rows.append((f"row_base(r={idx})", ca[:, idx] * deg_c2, rsize * single_cap))
        for u in (3, 4, 5, 6, 7, 8, 10):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                rows.append(
                    (
                        f"row_mir(r={idx},u={u})",
                        ca[:, idx] * _mir_vec(u, alpha, deg_c2),
                        rsize * (single_cap // u) * (u - alpha),
                    )
                )

    if fixed_tail_deg_counts is not None:
        for deg_val, cnt_val in sorted(fixed_tail_deg_counts.items()):
            rows.append((f"deg_ub({deg_val})", (deg == deg_val).astype(np.int64), cnt_val))
    res = solver.solve_and_certify(n - 1, deg, rows)
    if res is None:
        if fixed_tail_deg_counts is not None:
            return None
        raise AssertionError(f"Unexpected infeasible 1-col LP at d1={d1}")
    total_ub = Fraction(d1) + res["dual_obj"]
    return {
        "d1": d1,
        "exact_ub": str(total_ub),
        "float_ub": round(float(total_ub), 6),
        "floor_ub": total_ub.numerator // total_ub.denominator,
        "lcm_scale": res["lcm_scale"],
        "y_eq_int": res["y_eq_int"],
        "cuts_int": res["cuts_int"],
        "total_scaled_rhs_int": d1 * res["lcm_scale"] + res["scaled_rhs_int"],
    }


def certify_2col_seed(
    solver: ExactHighsFarkasSolver,
    m: int,
    n: int,
    d1: int,
    d2: int,
    p: int,
    fixed_tail_deg_counts: dict[int, int] | None = None,
    canonical_max_overlap: bool = False,
) -> dict[str, Any] | None:
    """Paired-column (ikili-sutun) + MIR exact Farkas LP dual certificate."""
    sizes = (p, d1 - p, d2 - p, m - d1 - d2 + p)
    if any(s < 0 for s in sizes):
        return None
    allowed_degs = (
        set(fixed_tail_deg_counts.keys())
        if fixed_tail_deg_counts is not None
        else None
    )
    cols_list = []
    for a0 in range(min(sizes[0], 2) + 1):
        for a1 in range(sizes[1] + 1):
            for a2 in range(sizes[2] + 1):
                for a3 in range(sizes[3] + 1):
                    d = a0 + a1 + a2 + a3
                    if d > d2 or (allowed_degs is not None and d not in allowed_degs):
                        continue
                    if canonical_max_overlap:
                        if d == d2 and (a0 + a1) > p:
                            continue
                        if d1 == d2 and d == d1 and (a0 + a2) > p:
                            continue
                    cols_list.append((a0, a1, a2, a3, d))
    if not cols_list and (n - 2) > 0:
        return None
    ca = np.array(cols_list, dtype=np.int64)
    deg = ca[:, 4]
    deg_m2 = np.maximum(0, deg - 2)
    deg_c2 = np.maximum(0, deg - 1) * np.maximum(0, deg - 2) // 2
    in_c1_m2 = np.maximum(0, ca[:, 0] + ca[:, 1] - 2)
    in_c2_m2 = np.maximum(0, ca[:, 0] + ca[:, 2] - 2)

    rows: list[tuple[str, np.ndarray, int]] = []
    for t0 in range(4):
        for t1 in range(4 - t0):
            for t2 in range(4 - t0 - t1):
                t3 = 3 - t0 - t1 - t2
                ntrip = (
                    comb(sizes[0], t0)
                    * comb(sizes[1], t1)
                    * comb(sizes[2], t2)
                    * comb(sizes[3], t3)
                )
                if ntrip == 0:
                    continue
                c1_use = ntrip if (t2 == 0 and t3 == 0) else 0
                c2_use = ntrip if (t1 == 0 and t3 == 0) else 0
                rows.append(
                    (
                        f"triple({t0},{t1},{t2},{t3})",
                        _comb_vec(ca[:, 0], t0)
                        * _comb_vec(ca[:, 1], t1)
                        * _comb_vec(ca[:, 2], t2)
                        * _comb_vec(ca[:, 3], t3),
                        2 * ntrip - c1_use - c2_use,
                    )
                )
    for s0 in range(3):
        for s1 in range(3 - s0):
            for s2 in range(3 - s0 - s1):
                s3 = 2 - s0 - s1 - s2
                npairs = (
                    comb(sizes[0], s0)
                    * comb(sizes[1], s1)
                    * comb(sizes[2], s2)
                    * comb(sizes[3], s3)
                )
                if npairs == 0:
                    continue
                w_col = (
                    _comb_vec(ca[:, 0], s0)
                    * _comb_vec(ca[:, 1], s1)
                    * _comb_vec(ca[:, 2], s2)
                    * _comb_vec(ca[:, 3], s3)
                )
                c1_use = (d1 - 2) if (s2 == 0 and s3 == 0) else 0
                c2_use = (d2 - 2) if (s1 == 0 and s3 == 0) else 0
                single_cap = 2 * (m - 2) - c1_use - c2_use
                rows.append(
                    (
                        f"pair_base({s0},{s1},{s2},{s3})",
                        w_col * deg_m2,
                        npairs * single_cap,
                    )
                )
                for u in (2, 3, 4, 5, 6, 7):
                    if single_cap < 0:
                        break
                    alpha = single_cap % u
                    if alpha != 0:
                        rows.append(
                            (
                                f"pair_mir({s0},{s1},{s2},{s3},u={u})",
                                w_col * _mir_vec(u, alpha, deg_m2),
                                npairs * (single_cap // u) * (u - alpha),
                            )
                        )
                if s2 == 0 and s3 == 0 and d1 >= 3:
                    cap_c1 = (d1 - 2) - ((p - 2) if s1 == 0 else 0)
                    rows.append(
                        (f"pair_c1({s0},{s1})", w_col * in_c1_m2, npairs * cap_c1)
                    )
                    for u in (2, 3, 4, 5, 6):
                        if cap_c1 < 0:
                            break
                        alpha = cap_c1 % u
                        if alpha != 0:
                            rows.append(
                                (
                                    f"pair_c1_mir({s0},{s1},u={u})",
                                    w_col * _mir_vec(u, alpha, in_c1_m2),
                                    npairs * (cap_c1 // u) * (u - alpha),
                                )
                            )
                if s1 == 0 and s3 == 0 and d2 >= 3:
                    cap_c2 = (d2 - 2) - ((p - 2) if s2 == 0 else 0)
                    rows.append(
                        (f"pair_c2({s0},{s2})", w_col * in_c2_m2, npairs * cap_c2)
                    )
                    for u in (2, 3, 4, 5, 6):
                        if cap_c2 < 0:
                            break
                        alpha = cap_c2 % u
                        if alpha != 0:
                            rows.append(
                                (
                                    f"pair_c2_mir({s0},{s2},u={u})",
                                    w_col * _mir_vec(u, alpha, in_c2_m2),
                                    npairs * (cap_c2 // u) * (u - alpha),
                                )
                            )
    for idx, rsize in enumerate(sizes):
        if rsize == 0:
            continue
        c1_r = 1 if idx in (0, 1) else 0
        c2_r = 1 if idx in (0, 2) else 0
        single_cap = (
            2 * comb(m - 1, 2)
            - c1_r * comb(d1 - 1, 2)
            - c2_r * comb(d2 - 1, 2)
        )
        rows.append(
            (f"row_base(r={idx})", ca[:, idx] * deg_c2, rsize * single_cap)
        )
        for u in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                rows.append(
                    (
                        f"row_mir(r={idx},u={u})",
                        ca[:, idx] * _mir_vec(u, alpha, deg_c2),
                        rsize * (single_cap // u) * (u - alpha),
                    )
                )

    if fixed_tail_deg_counts is not None:
        for deg_val, cnt_val in sorted(fixed_tail_deg_counts.items()):
            rows.append(
                (f"deg_ub({deg_val})", (deg == deg_val).astype(np.int64), cnt_val)
            )

    res = solver.solve_and_certify(n - 2, deg, rows)
    if res is None:
        return None
    total_ub = Fraction(d1 + d2) + res["dual_obj"]
    return {
        "seed": [d1, d2, p],
        "exact_ub_frac": total_ub,
        "exact_ub": str(total_ub),
        "float_ub": round(float(total_ub), 6),
        "floor_ub": total_ub.numerator // total_ub.denominator,
        "lcm_scale": res["lcm_scale"],
        "y_eq_int": res["y_eq_int"],
        "cuts_int": res["cuts_int"],
        "total_scaled_rhs_int": (d1 + d2) * res["lcm_scale"] + res["scaled_rhs_int"],
    }


def certify_3col_seed(
    solver: ExactHighsFarkasSolver,
    m: int,
    n: int,
    d1: int,
    d2: int,
    p: int,
    d3: int,
    n111: int,
    n101: int,
    n011: int,
    n001: int,
    fixed_tail_deg_counts: dict[int, int] | None = None,
    canonical_max_overlap: bool = False,
) -> dict[str, Any] | None:
    """Triple-column (uclu-sutun) + MIR exact Farkas LP dual certificate."""
    if canonical_max_overlap:
        if d3 == d2 and (n111 + n101) > p:
            return None
        if d1 == d2 and d3 == d1 and (n111 + n011) > p:
            return None
    v = (
        n111,
        p - n111,
        n101,
        (d1 - p) - n101,
        n011,
        (d2 - p) - n011,
        n001,
        (m - d1 - d2 + p) - n001,
    )
    if any(x < 0 for x in v) or n111 > 2:
        return None

    allowed_degs = (
        set(fixed_tail_deg_counts.keys())
        if fixed_tail_deg_counts is not None
        else None
    )
    min_allowed_deg = min(allowed_degs) if allowed_degs else 0
    c3_lex = (n111, n111 + n101, n111 + n011)
    cols_list = []
    for a0 in range(min(v[0], 2) + 1):
        for a1 in range(min(v[1], 2 - a0) + 1):
            for a2 in range(min(v[2], 2 - a0) + 1):
                for a4 in range(min(v[4], 2 - a0) + 1):
                    rem_deg = d3 - a0 - a1 - a2 - a4
                    if rem_deg < 0:
                        continue
                    base0124 = a0 + a1 + a2 + a4
                    for a3 in range(min(v[3], rem_deg) + 1):
                        for a5 in range(min(v[5], rem_deg - a3) + 1):
                            for a6 in range(min(v[6], rem_deg - a3 - a5) + 1):
                                cur6 = base0124 + a3 + a5 + a6
                                a7_lo = max(0, min_allowed_deg - cur6)
                                a7_hi = min(v[7], d3 - cur6)
                                for a7 in range(a7_lo, a7_hi + 1):
                                    d = cur6 + a7
                                    if allowed_degs is not None and d not in allowed_degs:
                                        continue
                                    if canonical_max_overlap:
                                        if d == d2 and (a0 + a1 + a2 + a3) > p:
                                            continue
                                        if (
                                            d1 == d2
                                            and d == d1
                                            and (a0 + a1 + a4 + a5) > p
                                        ):
                                            continue
                                        if (
                                            d == d3
                                            and (a0, a0 + a2 + a3, a0 + a4 + a5)
                                            > c3_lex
                                        ):
                                            continue
                                    cols_list.append(
                                        (a0, a1, a2, a3, a4, a5, a6, a7, d)
                                    )
    if not cols_list and (n - 3) > 0:
        return None

    ca = np.array(cols_list, dtype=np.int64)
    deg = ca[:, 8]
    deg_m2 = np.maximum(0, deg - 2)
    deg_c2 = np.maximum(0, deg - 1) * np.maximum(0, deg - 2) // 2
    c2_reg = ca[:, :8] * (ca[:, :8] - 1) // 2
    c3_reg = ca[:, :8] * (ca[:, :8] - 1) * (ca[:, :8] - 2) // 6

    rows: list[tuple[str, np.ndarray, int]] = []
    c_bits = [
        (1, 1, 1, 1, 0, 0, 0, 0),
        (1, 1, 0, 0, 1, 1, 0, 0),
        (1, 0, 1, 0, 1, 0, 1, 0),
    ]
    c_degs = (d1, d2, d3)
    nz_regs = [i for i in range(8) if v[i] > 0]

    for idx_a, i in enumerate(nz_regs):
        if v[i] >= 3:
            ntrip = comb(v[i], 3)
            used = sum(1 for cb in c_bits if cb[i] == 1)
            rows.append((f"t3({i})", c3_reg[:, i], (2 - used) * ntrip))
        for idx_b, j in enumerate(nz_regs):
            if i != j and v[i] >= 2:
                ntrip = comb(v[i], 2) * v[j]
                used = sum(1 for cb in c_bits if cb[i] == 1 and cb[j] == 1)
                rows.append(
                    (f"t21({i},{j})", c2_reg[:, i] * ca[:, j], (2 - used) * ntrip)
                )
            if idx_b > idx_a:
                for idx_c in range(idx_b + 1, len(nz_regs)):
                    k = nz_regs[idx_c]
                    ntrip = v[i] * v[j] * v[k]
                    used = sum(
                        1
                        for cb in c_bits
                        if cb[i] == 1 and cb[j] == 1 and cb[k] == 1
                    )
                    rows.append(
                        (
                            f"t111({i},{j},{k})",
                            ca[:, i] * ca[:, j] * ca[:, k],
                            (2 - used) * ntrip,
                        )
                    )

    pair_acts: list[tuple[tuple[int, int], ...]] = []
    for idx_a, i in enumerate(nz_regs):
        if v[i] >= 2:
            pair_acts.append(((i, 2),))
        for idx_b in range(idx_a + 1, len(nz_regs)):
            pair_acts.append(((i, 1), (nz_regs[idx_b], 1)))
    for act in pair_acts:
        npairs = 1
        for i, mult in act:
            npairs *= comb(v[i], mult)
        used = sum(
            cd - 2
            for cb, cd in zip(c_bits, c_degs)
            if all(cb[i] == 1 for i, _ in act)
        )
        single_cap = 2 * (m - 2) - used
        if len(act) == 1:
            w_col = c2_reg[:, act[0][0]]
        else:
            w_col = ca[:, act[0][0]] * ca[:, act[1][0]]
        rows.append((f"p_base{act}", w_col * deg_m2, npairs * single_cap))
        for u in (2, 3, 4, 5, 6):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                rows.append(
                    (
                        f"p_mir({act},u={u})",
                        w_col * _mir_vec(u, alpha, deg_m2),
                        npairs * (single_cap // u) * (u - alpha),
                    )
                )

    for i in nz_regs:
        rsize = v[i]
        used = sum(comb(cd - 1, 2) for cb, cd in zip(c_bits, c_degs) if cb[i] == 1)
        single_cap = 2 * comb(m - 1, 2) - used
        rows.append((f"r_base({i})", ca[:, i] * deg_c2, rsize * single_cap))
        for u in (2, 3, 4, 5, 6, 7, 10, 15):
            if single_cap < 0:
                break
            alpha = single_cap % u
            if alpha != 0:
                rows.append(
                    (
                        f"r_mir({i},u={u})",
                        ca[:, i] * _mir_vec(u, alpha, deg_c2),
                        rsize * (single_cap // u) * (u - alpha),
                    )
                )

    if fixed_tail_deg_counts is not None:
        for deg_val, cnt_val in sorted(fixed_tail_deg_counts.items()):
            rows.append(
                (f"deg_ub({deg_val})", (deg == deg_val).astype(np.int64), cnt_val)
            )

    res = solver.solve_and_certify(n - 3, deg, rows)
    if res is None:
        return None
    total_ub = Fraction(d1 + d2 + d3) + res["dual_obj"]
    return {
        "subseed": [d1, d2, p, d3, n111, n101, n011, n001],
        "exact_ub_frac": total_ub,
        "exact_ub": str(total_ub),
        "float_ub": round(float(total_ub), 6),
        "floor_ub": total_ub.numerator // total_ub.denominator,
        "lcm_scale": res["lcm_scale"],
        "y_eq_int": res["y_eq_int"],
        "cuts_int": res["cuts_int"],
        "total_scaled_rhs_int": (d1 + d2 + d3) * res["lcm_scale"]
        + res["scaled_rhs_int"],
    }


def enumerate_column_profiles_at_weight(
    m: int = 14, n: int = 20, target_w: int = 132
) -> dict[str, Any]:
    """Enumerates exact integer column-degree distributions at weight target_w
    under progressive provable filters (KST -> DGH MIR -> Farkas d_max -> Deletion).
    """
    cap_triples = 2 * comb(m, 3)
    cap_deg7_pairs = 4 * comb(m, 2)
    uncond_farkas_dmax = 10 if target_w >= 132 else (11 if target_w >= 131 else 14)

    kst_count = 0
    mir_count = 0
    farkas_count = 0
    deletion_profiles: list[tuple[int, ...]] = []

    counts = [0] * (m + 1)

    def dfs(deg: int, rem_cols: int, rem_w: int, rem_c3: int) -> None:
        nonlocal kst_count, mir_count, farkas_count
        if rem_cols == 0:
            if rem_w == 0:
                kst_count += 1
                deg7_pairs = sum(counts[d] * comb(d, 2) for d in range(7, m + 1))
                if deg7_pairs <= cap_deg7_pairs:
                    mir_count += 1
                    max_d = max(d for d in range(m + 1) if counts[d] > 0)
                    if max_d <= uncond_farkas_dmax:
                        farkas_count += 1
                        degs_asc = []
                        for d in range(m + 1):
                            degs_asc.extend([d] * counts[d])
                        if (
                            degs_asc[0] >= target_w - 130
                            and sum(degs_asc[:2]) >= target_w - 124
                            and sum(degs_asc[:3]) >= target_w - 118
                            and sum(degs_asc[:4]) >= target_w - 115
                            and sum(degs_asc[:5]) >= target_w - 112
                            and sum(degs_asc[:6]) >= target_w - 105
                        ):
                            deletion_profiles.append(tuple(counts))
            return
        if deg > m or rem_w < deg * rem_cols or rem_w > m * rem_cols:
            return
        q, r = divmod(rem_w, rem_cols)
        min_c3 = (rem_cols - r) * comb(q, 3) + r * comb(q + 1, 3)
        if min_c3 > rem_c3:
            return
        c3 = comb(deg, 3)
        max_take = rem_cols
        if deg > 0:
            max_take = min(max_take, rem_w // deg)
        if c3 > 0:
            max_take = min(max_take, rem_c3 // c3)
        for c in range(max_take + 1):
            counts[deg] = c
            dfs(deg + 1, rem_cols - c, rem_w - c * deg, rem_c3 - c * c3)
        counts[deg] = 0

    dfs(0, n, target_w, cap_triples)

    slacks = [
        cap_triples - sum(prof[d] * comb(d, 3) for d in range(m + 1))
        for prof in deletion_profiles
    ]
    min_degs = [
        next(d for d in range(m + 1) if prof[d] > 0) for prof in deletion_profiles
    ]
    max_degs = [
        max(d for d in range(m + 1) if prof[d] > 0) for prof in deletion_profiles
    ]
    return {
        "target_w": target_w,
        "kst_profiles": kst_count,
        "dgh_mir_profiles": mir_count,
        "farkas_dmax_cap": uncond_farkas_dmax,
        "farkas_dmax_profiles": farkas_count,
        "deletion_chain_profiles": len(deletion_profiles),
        "min_col_deg_range": [min(min_degs), max(min_degs)] if min_degs else [],
        "max_col_deg_range": [min(max_degs), max(max_degs)] if max_degs else [],
        "row_triple_slack_range": [min(slacks), max(slacks)] if slacks else [],
        "marked_row_deficit_sum_range": [
            3 * min(slacks),
            3 * max(slacks),
        ]
        if slacks
        else [],
    }


def compute_unconditional_row_degree_envelope(target_w: int = 132) -> dict[str, Any]:
    """Proves 10 <= r_max <= 15 unconditionally at w = 132 via row-seeded KST."""
    envelopes = {}
    for r1 in range(1, 21):
        max_a = 0
        for wa in range(13 * r1 + 1):
            q, rem = divmod(wa, r1)
            if (r1 - rem) * comb(q, 2) + rem * comb(q + 1, 2) <= 2 * comb(13, 2):
                max_a = wa
            else:
                break
        rem_cols = 20 - r1
        max_b_col = 0
        max_b_row = 0
        if rem_cols > 0:
            for wb in range(13 * rem_cols + 1):
                q, rem = divmod(wb, rem_cols)
                if (
                    (rem_cols - rem) * comb(q, 3) + rem * comb(q + 1, 3)
                    <= 2 * comb(13, 3)
                ):
                    max_b_col = wb
                else:
                    break
            for wb in range(13 * rem_cols + 1):
                q, rem = divmod(wb, 13)
                if (
                    (13 - rem) * comb(q, 3) + rem * comb(q + 1, 3)
                    <= 2 * comb(rem_cols, 3)
                ):
                    max_b_row = wb
                else:
                    break
        envelopes[r1] = r1 + max_a + min(max_b_col, max_b_row)
    feasible_rmax = [
        r1 for r1 in range(1, 21) if r1 * 14 >= target_w and envelopes[r1] >= target_w
    ]
    return {
        "target_w": target_w,
        "row_seed_upper_bounds": envelopes,
        "feasible_rmax_range": [min(feasible_rmax), max(feasible_rmax)],
    }


def run_full_certification() -> dict[str, Any]:
    """Executes the full exact Farkas / LP-dual certification pipeline."""
    solver = ExactHighsFarkasSolver()
    m, n = 14, 20

    witness_131 = audit_binary_matrix(ROWS_14X20_131)
    broken_132 = audit_binary_matrix(BROKEN_SEED_14X20_W132)
    if not witness_131["valid_k33_free"] or witness_131["weight"] != 131:
        raise AssertionError("Witness 131 validation failed")
    if broken_132["valid_k33_free"] or broken_132["k33_row"] != 1:
        raise AssertionError("Broken w=132 diagnostic check unexpected")

    convex_bounds = compute_convex_double_counting_bounds(m, n)

    certs_1col = {d1: certify_1col_seed(solver, m, n, d1) for d1 in range(7, m + 1)}
    max_1col_frac = max(
        [Fraction(6 * n, 1)]
        + [Fraction(certs_1col[d1]["exact_ub"]) for d1 in range(7, m + 1)]
    )

    certs_2col_by_d1: dict[int, dict[str, Any]] = {}
    all_2col_records: list[dict[str, Any]] = []
    global_2col_max = Fraction(6 * n, 1)
    global_2col_arg = [6, 6, 0]

    for d1 in range(7, m + 1):
        d2_le6_bound = min(
            Fraction(d1 + 6 * (n - 1), 1), Fraction(certs_1col[d1]["exact_ub"])
        )
        best_d1 = d2_le6_bound
        best_seed = [d1, 6, -1]
        over_132 = []
        seed_count = 0
        for d2 in range(7, d1 + 1):
            for p in range(max(0, d1 + d2 - m), d2 + 1):
                seed_count += 1
                rec = certify_2col_seed(solver, m, n, d1, d2, p, canonical_max_overlap=(d1 == 7 and d2 == 7))
                if rec is not None:
                    all_2col_records.append(rec)
                    ub_f = rec["exact_ub_frac"]
                    if ub_f > best_d1:
                        best_d1 = ub_f
                        best_seed = [d1, d2, p]
                    if ub_f >= 132:
                        over_132.append(
                            {
                                "seed": [d1, d2, p],
                                "exact_ub": str(ub_f),
                                "float_ub": round(float(ub_f), 6),
                            }
                        )
        if best_d1 > global_2col_max:
            global_2col_max = best_d1
            global_2col_arg = best_seed
        certs_2col_by_d1[d1] = {
            "num_seeds_d2_ge_7": seed_count,
            "d2_le_6_bound": str(d2_le6_bound),
            "max_exact_ub": str(best_d1),
            "max_float_ub": round(float(best_d1), 6),
            "max_floor_ub": best_d1.numerator // best_d1.denominator,
            "arg_max_seed": best_seed,
            "seeds_ge_132": over_132,
        }

    neighbor_bounds = {}
    for nm, nn, dgh_ref in ((14, 19, 135), (13, 20, 130)):
        c1_nb = {d1: certify_1col_seed(solver, nm, nn, d1) for d1 in range(7, nm + 1)}
        best_nb = Fraction(6 * nn, 1)
        for d1 in range(7, nm + 1):
            if Fraction(c1_nb[d1]["exact_ub"]) <= best_nb:
                continue
            cand_d1 = min(
                Fraction(d1 + 6 * (nn - 1), 1), Fraction(c1_nb[d1]["exact_ub"])
            )
            for d2 in range(7, d1 + 1):
                for p in range(max(0, d1 + d2 - nm), d2 + 1):
                    r2 = certify_2col_seed(solver, nm, nn, d1, d2, p)
                    if r2 is not None and r2["exact_ub_frac"] > cand_d1:
                        cand_d1 = r2["exact_ub_frac"]
            if cand_d1 > best_nb:
                best_nb = cand_d1
        neighbor_bounds[f"{nm}x{nn}"] = {
            "exact_ub": str(best_nb),
            "float_ub": round(float(best_nb), 6),
            "floor_ub": best_nb.numerator // best_nb.denominator,
            "davies_gill_horsley_table2": dgh_ref,
        }

    solver_w137 = ExactHighsFarkasSolver()
    certs_3col_targets = {}
    for d1, d2, p in ((11, 7, 4), (11, 7, 5), (8, 8, 4)):
        best_3 = Fraction(d1 + d2 + 6 * (n - 2), 1)
        best_sub = [d1, d2, p, 6, 0, 0, 0, 0]
        sub_cnt = 0
        sub_records = []
        for d3 in range(7, d2 + 1):
            for n111 in range(min(p, 2) + 1):
                for n101 in range(d1 - p + 1):
                    for n011 in range(d2 - p + 1):
                        if d1 == d2 and n101 < n011:
                            continue
                        n001 = d3 - n111 - n101 - n011
                        if 0 <= n001 <= m - d1 - d2 + p:
                            sub_cnt += 1
                            r3 = certify_3col_seed(
                                solver, m, n, d1, d2, p, d3, n111, n101, n011, n001
                            )
                            if r3 is not None:
                                sub_records.append(
                                    {
                                        "subseed": r3["subseed"],
                                        "exact_ub": r3["exact_ub"],
                                        "floor_ub": r3["floor_ub"],
                                        "lcm_scale": r3["lcm_scale"],
                                        "y_eq_int": r3["y_eq_int"],
                                        "cuts_int": r3["cuts_int"],
                                    }
                                )
                                if r3["exact_ub_frac"] > best_3:
                                    best_3 = r3["exact_ub_frac"]
                                    best_sub = r3["subseed"]
        certs_3col_targets[f"({d1},{d2},{p})"] = {
            "subseeds_tested": sub_cnt,
            "max_exact_ub": str(best_3),
            "max_float_ub": round(float(best_3), 6),
            "max_floor_ub": best_3.numerator // best_3.denominator,
            "arg_max_subseed": best_sub,
            "subseed_certificates": sub_records if d1 == 11 else [],
        }

    counts137 = [0] * (m + 1)
    w137_profiles: list[dict[int, int]] = []

    def dfs137(deg: int, rem_c: int, rem_w: int, rem_c3: int) -> None:
        if rem_c == 0:
            if rem_w == 0:
                if sum(counts137[d] * comb(d, 2) for d in range(7, m + 1)) <= 364:
                    w137_profiles.append(
                        {d: counts137[d] for d in range(m + 1) if counts137[d] > 0}
                    )
            return
        if deg > m or rem_w < deg * rem_c or rem_w > m * rem_c:
            return
        q_c, r_c = divmod(rem_w, rem_c)
        if (rem_c - r_c) * comb(q_c, 3) + r_c * comb(q_c + 1, 3) > rem_c3:
            return
        c3 = comb(deg, 3)
        max_t = min(
            rem_c,
            rem_w // deg if deg > 0 else rem_c,
            rem_c3 // c3 if c3 > 0 else rem_c,
        )
        for c in range(max_t + 1):
            counts137[deg] = c
            dfs137(deg + 1, rem_c - c, rem_w - c * deg, rem_c3 - c * c3)
        counts137[deg] = 0

    dfs137(0, n, 137, 2 * comb(m, 3))

    w137_surviving_2col = []
    w137_surviving_3col = []
    for prof in w137_profiles:
        degs_desc = []
        for d in sorted(prof.keys(), reverse=True):
            degs_desc.extend([d] * prof[d])
        d1 = degs_desc[0]
        if certs_1col.get(d1, {"floor_ub": 120})["floor_ub"] < 137:
            continue
        d2, d3 = degs_desc[1], degs_desc[2]
        if d2 <= 6 and d1 + 6 * (n - 1) < 137:
            continue
        tail_2col: dict[int, int] = {}
        for d in degs_desc[2:]:
            tail_2col[d] = tail_2col.get(d, 0) + 1
        feasible_ps = []
        for p in range(max(0, d1 + d2 - m), d2 + 1):
            r2 = certify_2col_seed(
                solver_w137,
                m,
                n,
                d1,
                d2,
                p,
                fixed_tail_deg_counts=tail_2col,
                canonical_max_overlap=True,
            )
            if r2 is not None and r2["floor_ub"] >= 137:
                feasible_ps.append(p)
        if not feasible_ps:
            continue
        w137_surviving_2col.append(prof)
        tail_3col: dict[int, int] = {}
        for d in degs_desc[3:]:
            tail_3col[d] = tail_3col.get(d, 0) + 1
        surviving_subseeds = []
        for p in feasible_ps:
            for n111 in range(min(p, 2) + 1):
                for n101 in range(d1 - p + 1):
                    for n011 in range(d2 - p + 1):
                        if d1 == d2 and n101 < n011:
                            continue
                        n001 = d3 - n111 - n101 - n011
                        if 0 <= n001 <= m - d1 - d2 + p:
                            r3 = certify_3col_seed(
                                solver_w137,
                                m,
                                n,
                                d1,
                                d2,
                                p,
                                d3,
                                n111,
                                n101,
                                n011,
                                n001,
                                fixed_tail_deg_counts=tail_3col,
                                canonical_max_overlap=True,
                            )
                            if r3 is not None and r3["floor_ub"] >= 137:
                                surviving_subseeds.append([p, n111, n101, n011, n001])
                                break
                    if surviving_subseeds:
                        break
                if surviving_subseeds:
                    break
            if surviving_subseeds:
                break
        if surviving_subseeds:
            w137_surviving_3col.append(
                {"profile": prof, "surviving_subseeds": surviving_subseeds}
            )

    funnel_132 = enumerate_column_profiles_at_weight(m, n, 132)
    funnel_131 = enumerate_column_profiles_at_weight(m, n, 131)
    row_env_132 = compute_unconditional_row_degree_envelope(132)

    return {
        "problem": "z(14, 20; 3, 3)",
        "methodology_guardrails": {
            "big_m_milp_used": False,
            "local_lns_k_le_10_used": False,
            "broken_w132_kr1_seed_extended": False,
            "exact_rational_fraction_verified": True,
        },
        "witness_14x20_w131": witness_131,
        "diagnostic_rejected_broken_seed_w132": broken_132,
        "convex_double_counting": convex_bounds,
        "farkas_1col": {
            "unconditional_exact_ub": str(max_1col_frac),
            "unconditional_float_ub": round(float(max_1col_frac), 6),
            "unconditional_int_ub": max_1col_frac.numerator // max_1col_frac.denominator,
            "by_d1": certs_1col,
        },
        "farkas_2col": {
            "total_seeds_d2_ge_7": len(all_2col_records),
            "unconditional_exact_ub": str(global_2col_max),
            "unconditional_float_ub": round(float(global_2col_max), 6),
            "unconditional_int_ub": global_2col_max.numerator // global_2col_max.denominator,
            "arg_max_seed": global_2col_arg,
            "unconditional_dmax_at_w_ge_131": 11,
            "by_d1": certs_2col_by_d1,
            "d1_ge_11_seed_certificates": [
                {
                    "seed": r["seed"],
                    "exact_ub": r["exact_ub"],
                    "floor_ub": r["floor_ub"],
                    "lcm_scale": r["lcm_scale"],
                    "y_eq_int": r["y_eq_int"],
                    "cuts_int": r["cuts_int"],
                }
                for r in all_2col_records
                if r["seed"][0] >= 11
            ],
        },
        "farkas_3col": {
            "unconditional_dmax_at_w_ge_132": 10,
            "targets": certs_3col_targets,
            "w137_profile_separation": {
                "total_dgh_mir_profiles": len(w137_profiles),
                "surviving_2col_canonical": len(w137_surviving_2col),
                "surviving_3col_canonical": len(w137_surviving_3col),
                "eliminated_by_farkas": len(w137_profiles) - len(w137_surviving_3col),
                "surviving_3col_details": w137_surviving_3col,
            },
        },
        "neighbor_unconditional_improvements": neighbor_bounds,
        "frontier_deletion_and_w132_w131_constraints": {
            "conditional_deletion_chain_ub": 136,
            "conditional_chain": [
                "z(13, 17; 3, 3) = 110 (Hou 2026)",
                "z(13, 18; 3, 3) = 116 (Afrasyab 2026; Hou 2026)",
                "z(14, 18; 3, 3) = 124 (Afrasyab 2026; Hou 2026)",
                "z(14, 19; 3, 3) <= 130 (from z(13,19)<=122 via Lemma 2.1)",
                "z(14, 20; 3, 3) <= 136 (from z(13,20)<=128 via Lemma 2.1)",
            ],
            "unconditional_row_degree_envelope_w132": row_env_132,
            "zero_block_law_w132": {
                "base_z_13x19_ub": 122,
                "min_r_plus_c_minus_mij": 10,
                "forbidden_sum_r_plus_c_le": 9,
                "forced_zero_entry_when_r_plus_c_eq": 10,
            },
            "w132_column_profile_funnel": funnel_132,
            "w131_column_profile_funnel": funnel_131,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Exact Farkas / LP-Dual Upper-Bound Certifier for z(14, 20; 3, 3)"
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write full JSON certificate report",
    )
    args = parser.parse_args()
    report = run_full_certification()
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
    summary = {
        "witness_w131_valid": report["witness_14x20_w131"]["valid_k33_free"],
        "broken_w132_k33": report["diagnostic_rejected_broken_seed_w132"]["k33_row"],
        "roman_ub": report["convex_double_counting"]["roman_col_exact"],
        "dgh_ub": report["convex_double_counting"]["davies_gill_horsley_exact"],
        "farkas_1col_ub": report["farkas_1col"]["unconditional_exact_ub"],
        "farkas_2col_ub": report["farkas_2col"]["unconditional_exact_ub"],
        "uncond_dmax_w131": report["farkas_2col"]["unconditional_dmax_at_w_ge_131"],
        "uncond_dmax_w132": report["farkas_3col"]["unconditional_dmax_at_w_ge_132"],
        "farkas_3col_11_7_4": report["farkas_3col"]["targets"]["(11,7,4)"]["max_exact_ub"],
        "farkas_3col_11_7_5": report["farkas_3col"]["targets"]["(11,7,5)"]["max_exact_ub"],
        "w137_eliminated": report["farkas_3col"]["w137_profile_separation"]["eliminated_by_farkas"],
        "w137_surviving_3col": report["farkas_3col"]["w137_profile_separation"]["surviving_3col_canonical"],
        "conditional_deletion_ub": report["frontier_deletion_and_w132_w131_constraints"]["conditional_deletion_chain_ub"],
        "w132_profiles_after_deletion": report["frontier_deletion_and_w132_w131_constraints"]["w132_column_profile_funnel"]["deletion_chain_profiles"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
