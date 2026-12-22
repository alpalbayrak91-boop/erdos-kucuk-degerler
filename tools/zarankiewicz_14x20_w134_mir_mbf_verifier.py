#!/usr/bin/env python3
"""Independent Pure-Python Stdlib Verifier for Zarankiewicz 14x20 w = 134 Certificates.

100% Python 3 standard library, python3 -O safe (zero assert usage), zero external runtime
dependencies, zero ASCII-36 bytes (USD only).
"""

from __future__ import annotations

import base64
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time
import zlib

TARGET_W = 134
GLOBAL_SIN_LB = 1152
S_IN = {12: 98, 11: 83, 10: 79, 9: 75, 8: 69, 7: 62, 6: 57, 5: 48, 4: 42, 3: 39, 2: 38, 1: 19, 0: 0}
S_OUT = {13: 19, 12: 38, 11: 40, 10: 46, 9: 57, 8: 64, 7: 72, 6: 82, 5: 91, 4: 100, 3: 109, 2: 120, 1: 126}

TRIPLES_14 = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))
TR_IDX = {m: i for i, m in enumerate(TRIPLES_14)}
PAIRS_14 = tuple((1 << a) | (1 << b) for a, b in itertools.combinations(range(14), 2))
QUINTS_14 = tuple(
    (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e)
    for a, b, c, d, e in itertools.combinations(range(14), 5)
)
MASKS_BY_WT = {d: tuple(m for m in range(1 << 14) if m.bit_count() == d) for d in range(1, 10)}

DEFAULT_BUNDLE = (
    Path(__file__).resolve().parent.parent / "data" / "zarankiewicz_14x20_w134_certificates_20261208.json"
)


class VerificationError(ValueError):
    """Raised whenever any certificate or census check fails (-O safe)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def c2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0


def c3(x: int) -> int:
    return x * (x - 1) * (x - 2) // 6 if x >= 3 else 0


def mir_val(val: int, um: int, al: int) -> int:
    if val <= 0:
        return 0
    return (val // um) * (um - al) + max(0, (val % um) - al)


def parse_pkey(pk: str) -> dict[int, int]:
    out: dict[int, int] = {}
    for kv in pk.split(","):
        ds, cs = kv.split(":")
        d, cnt = int(ds), int(cs)
        require(d >= 0 and cnt > 0 and d not in out, f"Malformed profile key {pk}")
        out[d] = cnt
    return out


def format_pkey(p: dict[int, int]) -> str:
    return ",".join(f"{d}:{p[d]}" for d in sorted(p.keys(), reverse=True) if p[d] > 0)


def enum_kst(n_parts: int, w: int, max_d: int, cap_c3: int) -> list[dict[int, int]]:
    out: list[dict[int, int]] = []

    def rec(md: int, rem_k: int, rem_w: int, rem_tri: int, acc: list[tuple[int, int]]) -> None:
        if rem_k == 0:
            if rem_w == 0:
                out.append(dict(acc))
            return
        if rem_w < 0 or rem_w > rem_k * md:
            return
        q, r = divmod(rem_w, rem_k)
        if r * c3(q + 1) + (rem_k - r) * c3(q) > rem_tri:
            return
        for d in range(min(md, rem_w), -1, -1):
            tri = c3(d)
            max_cnt = rem_k if tri == 0 else min(rem_k, rem_tri // tri)
            for cnt in range(1, max_cnt + 1):
                nw = rem_w - cnt * d
                nk = rem_k - cnt
                if nw < 0:
                    break
                if d == 0 and nk > 0:
                    continue
                if d > 0 and nw > nk * (d - 1):
                    continue
                rec(d - 1, nk, nw, rem_tri - cnt * tri, acc + [(d, cnt)])

    rec(max_d, n_parts, w, cap_c3, [])
    return out


def max_tail_hits_per_row(tail: dict[int, int], rem_c2_budget: int) -> int:
    if rem_c2_budget < 0:
        return -1
    costs = sorted(c2(d - 1) for d, cnt in tail.items() for _ in range(cnt))
    acc, k = 0, 0
    for cost in costs:
        if acc + cost <= rem_c2_budget:
            acc += cost
            k += 1
        else:
            break
    return k


def verify_witness_matrix(cols: list[int], n_rows: int, n_cols: int, expected_w: int, max_tri_cov: int) -> None:
    require(len(cols) == n_cols, f"Witness col count {len(cols)} != {n_cols}")
    require(all(0 <= m < (1 << n_rows) for m in cols), "Witness column mask out of row range")
    tot_w = sum(m.bit_count() for m in cols)
    require(tot_w == expected_w, f"Witness weight {tot_w} != {expected_w}")
    for a, b, c in itertools.combinations(range(n_rows), 3):
        tr = (1 << a) | (1 << b) | (1 << c)
        cov = sum(1 for m in cols if (m & tr) == tr)
        require(cov <= max_tri_cov, f"Triple ({a},{b},{c}) covered {cov} > {max_tri_cov} times")


def verify_subbounds_and_witnesses(witnesses: dict[str, list[int]]) -> dict[str, int]:
    verify_witness_matrix(witnesses["z11x19_k32_83"], 11, 19, 83, 1)
    verify_witness_matrix(witnesses["z10x19_k32_79"], 10, 19, 79, 1)
    verify_witness_matrix(witnesses["z9x19_k32_75"], 9, 19, 75, 1)
    verify_witness_matrix(witnesses["z7x19_k33_72"], 7, 19, 72, 2)

    row_profs = enum_kst(14, 134, 20, 2280)
    min_sin = min(sum(cnt * 2 * c2(r) for r, cnt in rp.items()) for rp in row_profs)
    require(min_sin == GLOBAL_SIN_LB, f"Row GLOBAL_SIN_LB mismatch: {min_sin} != {GLOBAL_SIN_LB}")
    return {"row_kst_profiles": len(row_profs), "global_sin_lb": min_sin}


_VENN_COLS_CACHE: dict[tuple, tuple[list[tuple[int, ...]], list[int]]] = {}


def enum_valid_venn_cols(
    fixed_degs: tuple[int, ...],
    cells: tuple[tuple[int, int], ...],
    allowed_degs: tuple[int, ...],
    ap_key: tuple | None,
) -> tuple[list[tuple[int, ...]], list[int]]:
    ck = (fixed_degs, cells, allowed_degs, ap_key)
    if ck in _VENN_COLS_CACHE:
        return _VENN_COLS_CACHE[ck]
    ap_map = None if ap_key is None else {k: set(v) for k, v in ap_key}
    k = len(fixed_degs)
    nc = len(cells)
    szs = [sz for _, sz in cells]
    ms = [m for m, _ in cells]
    q_idx = [[i for i in range(nc) if (ms[i] >> q) & 1] for q in range(k)]
    pq_idx = [
        [i for i in range(nc) if ((ms[i] >> q1) & 1) and ((ms[i] >> q2) & 1)]
        for q1 in range(k)
        for q2 in range(q1 + 1, k)
    ]
    sat_idx = [i for i in range(nc) if ms[i].bit_count() >= 2]
    for q1, q2, q3 in itertools.combinations(range(k), 3):
        m3 = (1 << q1) | (1 << q2) | (1 << q3)
        require(
            sum(szs[i] for i in range(nc) if (ms[i] & m3) == m3) <= 2,
            "Fixed columns violate K_{3,3}-freeness (3 fixed columns share >= 3 rows)",
        )
    col_vecs: list[tuple[int, ...]] = []
    col_degs: list[int] = []

    for d in allowed_degs:
        ov_allow = []
        for q in range(k):
            dq = fixed_degs[q]
            if ap_map is not None:
                ov_allow.append(ap_map[(min(d, dq), max(d, dq))])
            else:
                ov_allow.append(set(range(min(d, dq, 6) + 1)))
        cur = [0] * nc

        def dfs(idx: int, rem: int) -> None:
            if idx == nc:
                if rem != 0:
                    return
                for q in range(k):
                    if sum(cur[i] for i in q_idx[q]) not in ov_allow[q]:
                        return
                for pi_l in pq_idx:
                    if sum(cur[i] for i in pi_l) > 2:
                        return
                col_vecs.append(tuple(cur))
                col_degs.append(d)
                return
            ub = min(rem, szs[idx], 2 if idx in sat_idx else szs[idx])
            rem_cap_after = sum(szs[j] for j in range(idx + 1, nc))
            lb = max(0, rem - rem_cap_after)
            for v in range(lb, ub + 1):
                cur[idx] = v
                dfs(idx + 1, rem - v)
            cur[idx] = 0

        dfs(0, d)

    res = (col_vecs, col_degs)
    if len(_VENN_COLS_CACHE) < 4096:
        _VENN_COLS_CACHE[ck] = res
    return res


def eval_venn_tag(
    tag: list,
    col_vecs: list[tuple[int, ...]],
    col_degs: list[int],
    fixed_degs: list[int],
    cells: list[tuple[int, int]],
    tail: dict[int, int],
) -> tuple[list[int], int]:
    k = len(fixed_degs)
    n_cols = len(col_degs)
    ov_fixed = [
        [
            0 if q == r else sum(szi for mi, szi in cells if ((mi >> q) & 1) and ((mi >> r) & 1))
            for r in range(k)
        ]
        for q in range(k)
    ]
    t0 = tag[0]
    if t0 == "cnt":
        dv = int(tag[1])
        require(dv in tail, f"cnt tag degree {dv} not in tail")
        return [1 if d == dv else 0 for d in col_degs], tail[dv]
    if t0 == "sin":
        const_inner = sum(ov_fixed[q][r] for q in range(k) for r in range(k) if q != r)
        rem_sin_cap = sum(cv * S_IN[dv] for dv, cv in tail.items())
        q_cells = [[i for i, (mi, _) in enumerate(cells) if (mi >> q) & 1] for q in range(k)]
        row = [-sum(sum(v[i] for i in q_cells[q]) for q in range(k)) for v in col_vecs]
        return row, -(GLOBAL_SIN_LB - rem_sin_cap - const_inner)
    if t0 == "th":
        i = int(tag[1])
        mi, szi = cells[i]
        th = max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1))
        return [v[i] for v in col_vecs], szi * th
    if t0 in ("in", "fin", "sin_f", "s_in"):
        q = int(tag[1])
        dq = fixed_degs[q]
        q_c = [i for i, (mi, _) in enumerate(cells) if (mi >> q) & 1]
        rhs = S_IN[dq] - sum(ov_fixed[q][r] for r in range(k) if r != q)
        return [sum(v[i] for i in q_c) for v in col_vecs], rhs
    if t0 in ("out", "fout", "sout", "sout_f", "s_out"):
        q = int(tag[1])
        dq = fixed_degs[q]
        require(dq in S_OUT, f"dq={dq} not in S_OUT")
        oq_c = [i for i, (mi, _) in enumerate(cells) if not ((mi >> q) & 1)]
        rhs = S_OUT[dq] - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q)
        return [sum(v[i] for i in oq_c) for v in col_vecs], rhs
    if t0 in ("c3", "c300"):
        i = int(tag[1])
        mi, szi = cells[i]
        require(szi >= 3, "c3 tag on cell with size < 3")
        return [c3(v[i]) for v in col_vecs], (2 - mi.bit_count()) * c3(szi)
    if t0 in ("c21", "c210", "c2c1"):
        i, j = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        mj, szj = cells[j]
        require(i != j and szi >= 2, "Invalid c21 tag")
        return [c2(v[i]) * v[j] for v in col_vecs], (2 - (mi & mj).bit_count()) * c2(szi) * szj
    if t0 == "c12":
        i, j = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        mj, szj = cells[j]
        require(i != j and szj >= 2, "Invalid c12 tag")
        return [v[i] * c2(v[j]) for v in col_vecs], (2 - (mi & mj).bit_count()) * szi * c2(szj)
    if t0 == "c111":
        i, j, l = int(tag[1]), int(tag[2]), int(tag[3])
        require(0 <= i < j < l < len(cells), "Invalid c111 indices")
        mi, szi = cells[i]
        mj, szj = cells[j]
        ml, szl = cells[l]
        return [v[i] * v[j] * v[l] for v in col_vecs], (2 - (mi & mj & ml).bit_count()) * szi * szj * szl
    if t0 == "sc1":
        i, um = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        scap = 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        if um == 1:
            return [v[i] * c2(d - 1) for v, d in zip(col_vecs, col_degs)], szi * scap
        require(um > 1 and scap > 0 and scap % um != 0, "Invalid sc1 MIR modulus")
        al = scap % um
        return [v[i] * mir_val(c2(d - 1), um, al) for v, d in zip(col_vecs, col_degs)], szi * (scap // um) * (um - al)
    if t0 == "ic2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        require(((mi >> q) & 1) == 1, "ic2 requires cell inside fixed col q")
        q_c = [idx for idx, (m2, _) in enumerate(cells) if (m2 >> q) & 1]
        cc = c2(dq - 1) - sum(c2(ov_fixed[q][r] - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [v[i] * c2(sum(v[idx] for idx in q_c) - 1) for v in col_vecs], szi * cc
        require(um > 1 and cc > 0 and cc % um != 0, "Invalid ic2 MIR")
        al = cc % um
        return [v[i] * mir_val(c2(sum(v[idx] for idx in q_c) - 1), um, al) for v in col_vecs], szi * (cc // um) * (um - al)
    if t0 == "oc2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        require(((mi >> q) & 1) == 0, "oc2 requires cell outside fixed col q")
        oq_c = [idx for idx, (m2, _) in enumerate(cells) if not ((m2 >> q) & 1)]
        cco = 2 * c2(14 - dq - 1) - sum(c2((fixed_degs[r] - ov_fixed[q][r]) - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [v[i] * c2(sum(v[idx] for idx in oq_c) - 1) for v in col_vecs], szi * cco
        require(um > 1 and cco > 0 and cco % um != 0, "Invalid oc2 MIR")
        al = cco % um
        return [v[i] * mir_val(c2(sum(v[idx] for idx in oq_c) - 1), um, al) for v in col_vecs], szi * (cco // um) * (um - al)
    if t0 in ("sc2", "icm2", "ocov", "ocm2"):
        i1, i2 = int(tag[1]), int(tag[2])
        mi1, szi1 = cells[i1]
        mi2, szi2 = cells[i2]
        if i1 == i2:
            require(szi1 >= 2, "Pair tag i1==i2 requires szi>=2")
            mij = mi1
            npairs = c2(szi1)
            wcol = [c2(v[i1]) for v in col_vecs]
        else:
            require(0 <= i1 < i2 < len(cells), "Invalid pair cell order")
            mij = mi1 & mi2
            npairs = szi1 * szi2
            wcol = [v[i1] * v[i2] for v in col_vecs]
        if t0 == "sc2":
            um = int(tag[3])
            scap2 = 24 - sum(fixed_degs[q] - 2 for q in range(k) if (mij >> q) & 1)
            if um == 1:
                return [wcol[c] * max(0, col_degs[c] - 2) for c in range(n_cols)], npairs * scap2
            require(um > 1 and scap2 > 0 and scap2 % um != 0, "Invalid sc2 MIR")
            al = scap2 % um
            return [wcol[c] * mir_val(max(0, col_degs[c] - 2), um, al) for c in range(n_cols)], npairs * (scap2 // um) * (um - al)
        q = int(tag[3])
        dq = fixed_degs[q]
        q_c = [idx for idx, (m2, _) in enumerate(cells) if (m2 >> q) & 1]
        oq_c = [idx for idx, (m2, _) in enumerate(cells) if not ((m2 >> q) & 1)]
        if t0 == "icm2":
            require(((mij >> q) & 1) == 1, "icm2 requires mij inside q")
            cc = (dq - 2) - sum(max(0, ov_fixed[q][r] - 2) for r in range(k) if r != q and ((mij >> r) & 1))
            return [wcol[c] * max(0, sum(col_vecs[c][idx] for idx in q_c) - 2) for c in range(n_cols)], npairs * cc
        if t0 == "ocov":
            require(((mij >> q) & 1) == 1, "ocov requires mij inside q")
            ccr = 2 * (14 - dq) - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q and ((mij >> r) & 1))
            return [wcol[c] * sum(col_vecs[c][idx] for idx in oq_c) for c in range(n_cols)], npairs * ccr
        if t0 == "ocm2":
            require(((mi1 >> q) & 1) == 0 and ((mi2 >> q) & 1) == 0, "ocm2 requires both cells outside q")
            cco = 2 * (14 - dq - 2) - sum(max(0, (fixed_degs[r] - ov_fixed[q][r]) - 2) for r in range(k) if r != q and ((mij >> r) & 1))
            return [wcol[c] * max(0, sum(col_vecs[c][idx] for idx in oq_c) - 2) for c in range(n_cols)], npairs * cco
    raise VerificationError(f"Unknown Venn tag: {tag}")


def verify_venn_cert(
    p: dict[int, int],
    fixed_degs: list[int],
    cells: list[tuple[int, int]],
    cert: dict,
    ap: dict[tuple[int, int], set[int]] | None = None,
) -> None:
    require(cert["fixed_degs"] == fixed_degs, "fixed_degs mismatch in cert")
    require([tuple(c) for c in cert["cells"]] == cells, "cells mismatch in cert")
    require(sum(sz for _, sz in cells) == 14 and all(sz > 0 for _, sz in cells), "Invalid cells partition of 14")
    k = len(fixed_degs)
    for q in range(k):
        require(sum(sz for m, sz in cells if (m >> q) & 1) == fixed_degs[q], "Cell degree sum mismatch")
    tail = dict(p)
    for d in fixed_degs:
        require(tail.get(d, 0) > 0, "fixed_degs not available in profile")
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    allowed_degs = tuple(sorted(tail.keys()))
    ap_key = None if ap is None else tuple((kk, tuple(sorted(vv))) for kk, vv in sorted(ap.items()))
    kind = cert["kind"]
    if kind == "empty":
        reason = cert["reason"]
        if reason[0] == "th_neg":
            i = int(reason[1])
            mi, _ = cells[i]
            th = max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1))
            require(th < 0, "th_neg claimed when th >= 0")
            return
        col_vecs, col_degs = enum_valid_venn_cols(tuple(fixed_degs), tuple(cells), allowed_degs, ap_key)
        if reason[0] == "no_valid_cols":
            require(len(col_vecs) == 0, "no_valid_cols claimed when valid cols exist")
            return
        if reason[0] == "missing_deg":
            dv = int(reason[1])
            require(dv in tail and dv not in set(col_degs), f"missing_deg {dv} actually present")
            return
        raise VerificationError(f"Unknown empty reason {reason}")

    col_vecs, col_degs = enum_valid_venn_cols(tuple(fixed_degs), tuple(cells), allowed_degs, ap_key)
    n_cols = len(col_degs)
    require(n_cols > 0, "Farkas cert on empty column system")
    lhs = [0] * n_cols
    rhs_acc = 0
    require(len(cert["terms"]) > 0, "Empty Farkas terms")
    for tag, w in cert["terms"]:
        wi = int(w)
        require(wi > 0, "Non-positive Farkas weight")
        t_row, t_rhs = eval_venn_tag(tag, col_vecs, col_degs, fixed_degs, cells, tail)
        rhs_acc += wi * t_rhs
        for j in range(n_cols):
            lhs[j] += wi * t_row[j]
    if kind == "infeas_farkas":
        require(rhs_acc == int(cert["rhs_num"]) and rhs_acc < 0, f"Invalid infeas_farkas rhs {rhs_acc}")
        require(all(v >= 0 for v in lhs), "Negative LHS entry in infeas_farkas")
        return
    if kind == "obj_farkas":
        scale = int(cert["scale"])
        require(scale > 0, "Non-positive scale")
        tot_rhs = scale * sum(fixed_degs) + rhs_acc
        require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < TARGET_W * scale, "obj_farkas bound does not refute 134")
        require(all(lhs[j] >= scale * col_degs[j] for j in range(n_cols)), "obj_farkas LHS < scale * deg")
        return
    raise VerificationError(f"Unknown Venn cert kind {kind}")


def cells_to_fcols(k: int, cells: list[tuple[int, int]]) -> list[int]:
    cur = 0
    fcols = [0] * k
    for m, sz in cells:
        cmask = ((1 << sz) - 1) << cur
        for q in range(k):
            if (m >> q) & 1:
                fcols[q] |= cmask
        cur += sz
    require(cur == 14, "MBF cells sum != 14")
    return fcols


def box_ub_for_deg(d: int, tail_p: dict[int, int], ap: dict[tuple[int, int], set[int]]) -> int:
    cnt = tail_p[d]
    if d <= 2:
        return cnt
    if cnt == 1 or d not in ap[(d, d)]:
        return 1
    return min(2, cnt)


def filter_kept_masks(fcols: list[int], tail_p: dict[int, int], ap: dict[tuple[int, int], set[int]]):
    fdegs = [fc.bit_count() for fc in fcols]
    fps = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
    ftri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
    if any(u > 2 for u in ftri):
        return None, ftri
    sat_tri = tuple(TRIPLES_14[i] for i, u in enumerate(ftri) if u == 2)
    out: dict[int, list[int]] = {}
    for d in sorted(tail_p.keys(), reverse=True):
        km = []
        for m in MASKS_BY_WT[d]:
            if any((m & fc).bit_count() not in ap[(min(d, dq), max(d, dq))] for fc, dq in zip(fcols, fdegs)):
                continue
            if any((m & fp).bit_count() > 2 for fp in fps):
                continue
            if any((m & tr) == tr for tr in sat_tri):
                continue
            km.append(m)
        out[d] = km
    return out, ftri


def eval_mbf_tag(
    tag: list,
    all_masks: list[int],
    all_degs: list[int],
    fcols: list[int],
    fdegs: list[int],
    ftri: list[int],
    tail_p: dict[int, int],
    max_tail_ov: int,
) -> tuple[list[int], int]:
    t0 = tag[0]
    if t0 == "deg_ub":
        d = int(tag[1])
        return [1 if x == d else 0 for x in all_degs], tail_p[d]
    if t0 == "deg_lb":
        d = int(tag[1])
        return [-1 if x == d else 0 for x in all_degs], -tail_p[d]
    if t0 == "tri":
        ti = int(tag[1])
        tr = TRIPLES_14[ti]
        return [1 if (m & tr) == tr else 0 for m in all_masks], 2 - ftri[ti]
    if t0 == "r_th":
        r = int(tag[1])
        bit = 1 << r
        scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
        return [1 if (m & bit) else 0 for m in all_masks], max_tail_hits_per_row(tail_p, scap)
    if t0 == "r_sc1":
        r, um = int(tag[1]), int(tag[2])
        bit = 1 << r
        scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
        if um == 1:
            return [c2(d - 1) if (m & bit) else 0 for m, d in zip(all_masks, all_degs)], scap
        require(um > 1 and scap > 0 and scap % um != 0, "Invalid r_sc1 MIR")
        al = scap % um
        return [mir_val(c2(d - 1), um, al) if (m & bit) else 0 for m, d in zip(all_masks, all_degs)], (scap // um) * (um - al)
    if t0 == "p_sc2":
        pi, um = int(tag[1]), int(tag[2])
        pm = PAIRS_14[pi]
        scap2 = 24 - sum(dq - 2 for fc, dq in zip(fcols, fdegs) if (fc & pm) == pm)
        if um == 1:
            return [max(0, d - 2) if (m & pm) == pm else 0 for m, d in zip(all_masks, all_degs)], scap2
        require(um > 1 and scap2 > 0 and scap2 % um != 0, "Invalid p_sc2 MIR")
        al = scap2 % um
        return [mir_val(max(0, d - 2), um, al) if (m & pm) == pm else 0 for m, d in zip(all_masks, all_degs)], (scap2 // um) * (um - al)
    if t0 == "f_sin":
        q = int(tag[1])
        fc, dq = fcols[q], fdegs[q]
        ov_f = sum((fc & fc2).bit_count() for q2, fc2 in enumerate(fcols) if q2 != q)
        return [(m & fc).bit_count() for m in all_masks], S_IN[dq] - ov_f
    if t0 == "f_sout":
        q = int(tag[1])
        fc, dq = fcols[q], fdegs[q]
        out_f = sum(dq2 - (fc & fc2).bit_count() for q2, (fc2, dq2) in enumerate(zip(fcols, fdegs)) if q2 != q)
        return [d - (m & fc).bit_count() for m, d in zip(all_masks, all_degs)], S_OUT[dq] - out_f
    if t0 == "f_icm2":
        q, pi, um = int(tag[1]), int(tag[2]), int(tag[3])
        fc, pm = fcols[q], PAIRS_14[pi]
        require((fc & pm) == pm and um > 1, "Invalid f_icm2")
        in_rows = [r for r in range(14) if (fc >> r) & 1]
        cap_ab = sum(2 - ftri[TR_IDX[pm | (1 << r)]] for r in in_rows if not ((pm >> r) & 1))
        require(cap_ab > 0 and cap_ab % um != 0, "Invalid f_icm2 cap")
        al = cap_ab % um
        return [mir_val(max(0, (m & fc).bit_count() - 2), um, al) if (m & pm) == pm else 0 for m in all_masks], (cap_ab // um) * (um - al)
    if t0 == "f_ocm2":
        q, pi, um = int(tag[1]), int(tag[2]), int(tag[3])
        fc, pm = fcols[q], PAIRS_14[pi]
        require((fc & pm) == 0 and um > 1, "Invalid f_ocm2")
        out_rows = [r for r in range(14) if not ((fc >> r) & 1)]
        cap_out = sum(2 - ftri[TR_IDX[pm | (1 << r)]] for r in out_rows if not ((pm >> r) & 1))
        require(cap_out > 0 and cap_out % um != 0, "Invalid f_ocm2 cap")
        al = cap_out % um
        return [mir_val(max(0, (d - (m & fc).bit_count()) - 2), um, al) if (m & pm) == pm else 0 for m, d in zip(all_masks, all_degs)], (cap_out // um) * (um - al)
    if t0 == "f_ic2":
        q, r, um = int(tag[1]), int(tag[2]), int(tag[3])
        fc, bit = fcols[q], 1 << r
        require((fc & bit) != 0 and um > 1, "Invalid f_ic2")
        rem_r = [rr for rr in range(14) if rr != r and ((fc >> rr) & 1)]
        cap_ic2 = sum(2 - ftri[TR_IDX[bit | (1 << a) | (1 << b)]] for a, b in itertools.combinations(rem_r, 2))
        require(cap_ic2 > 0 and cap_ic2 % um != 0, "Invalid f_ic2 cap")
        al = cap_ic2 % um
        return [mir_val(c2((m & fc).bit_count() - 1), um, al) if (m & bit) else 0 for m in all_masks], (cap_ic2 // um) * (um - al)
    if t0 == "f_oc2":
        q, r, um = int(tag[1]), int(tag[2]), int(tag[3])
        fc, bit = fcols[q], 1 << r
        require((fc & bit) == 0 and um > 1, "Invalid f_oc2")
        rem_r = [rr for rr in range(14) if rr != r and not ((fc >> rr) & 1)]
        cap_oc2 = sum(2 - ftri[TR_IDX[bit | (1 << a) | (1 << b)]] for a, b in itertools.combinations(rem_r, 2))
        require(cap_oc2 > 0 and cap_oc2 % um != 0, "Invalid f_oc2 cap")
        al = cap_oc2 % um
        return [mir_val(c2((d - (m & fc).bit_count()) - 1), um, al) if (m & bit) else 0 for m, d in zip(all_masks, all_degs)], (cap_oc2 // um) * (um - al)
    if t0 == "g_sin":
        k_fix = len(fcols)
        const_in = sum((fcols[a] & fcols[b]).bit_count() for a in range(k_fix) for b in range(k_fix) if a != b)
        rem_sin = sum(cnt * S_IN[d] for d, cnt in tail_p.items())
        return [-sum((m & fc).bit_count() for fc in fcols) for m in all_masks], -(GLOBAL_SIN_LB - rem_sin - const_in)
    if t0 == "q5":
        require(max_tail_ov <= 4, "q5 cut used when max_tail_ov > 4")
        qm = QUINTS_14[int(tag[1])]
        return [1 if (m & qm) == qm else 0 for m in all_masks], 1
    raise VerificationError(f"Unknown MBF tag {tag}")


def verify_mbf_cert(fcols: list[int], tail_p: dict[int, int], ap: dict[tuple[int, int], set[int]], cert: dict) -> None:
    kept_by_d, ftri = filter_kept_masks(fcols, tail_p, ap)
    kind = cert["kind"]
    if kind == "fixed_k33_violation":
        require(kept_by_d is None, "fixed_k33_violation claimed when ftri <= 2")
        return
    require(kept_by_d is not None, "Unexpected K33 violation in fixed cols")
    degs_sorted = sorted(tail_p.keys(), reverse=True)
    if kind == "mask_pool_shortage":
        d = int(cert["deg"])
        ub_d = box_ub_for_deg(d, tail_p, ap)
        require(len(kept_by_d[d]) * ub_d < tail_p[d], "mask_pool_shortage false claim")
        return
    fdegs = [fc.bit_count() for fc in fcols]
    if kind == "mbf_row_th_neg":
        r = int(cert["row"])
        scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & (1 << r)))
        require(max_tail_hits_per_row(tail_p, scap) < 0, "mbf_row_th_neg false claim")
        return
    require(kind == "mask_box_infeas_farkas", f"Unknown MBF cert kind {kind}")
    all_masks, all_degs = [], []
    for d in degs_sorted:
        all_masks.extend(kept_by_d[d])
        all_degs.extend([d] * len(kept_by_d[d]))
    n_m = len(all_masks)
    require(n_m == int(cert["n_masks"]), f"MBF mask count mismatch {n_m} != {cert['n_masks']}")
    mask_to_idx = {m: idx for idx, m in enumerate(all_masks)}
    ub_by_d = {d: box_ub_for_deg(d, tail_p, ap) for d in degs_sorted}
    max_tail_ov = max(
        max(ap[(min(d1, d2), max(d1, d2))])
        for i1, d1 in enumerate(degs_sorted)
        for d2 in degs_sorted[i1:]
        if (d1 != d2 or tail_p[d1] >= 2)
    )
    lhs = [0] * n_m
    rhs_tot = 0
    require(len(cert["terms"]) > 0, "Empty MBF terms")
    for tag, w in cert["terms"]:
        wi = int(w)
        require(wi > 0, "Non-positive MBF term weight")
        row, trhs = eval_mbf_tag(tag, all_masks, all_degs, fcols, fdegs, ftri, tail_p, max_tail_ov)
        rhs_tot += wi * trhs
        for j in range(n_m):
            lhs[j] += wi * row[j]
    seen_box = set()
    for m_val, u_val in cert["box_terms"]:
        mi, ui = int(m_val), int(u_val)
        require(ui > 0 and mi in mask_to_idx and mi not in seen_box, "Invalid MBF box term")
        seen_box.add(mi)
        j = mask_to_idx[mi]
        lhs[j] += ui
        rhs_tot += ui * ub_by_d[all_degs[j]]
    require(rhs_tot == int(cert["rhs_num"]) and rhs_tot < 0, f"Invalid MBF rhs_tot {rhs_tot}")
    require(all(v >= 0 for v in lhs), "Negative LHS entry in MBF")


def replay_pair_certs(p: dict[int, int], pair_certs: dict) -> tuple[dict[tuple[int, int], set[int]], bool]:
    ds_desc = sorted(p.keys(), reverse=True)
    pairs_order = [(b, a) for i, a in enumerate(ds_desc) for b in ds_desc[i:] if (a != b or p[a] >= 2)]
    ap: dict[tuple[int, int], set[int]] = {}
    for d1, d2 in pairs_order:
        pk = f"{d1}_{d2}"
        if pk not in pair_certs:
            break
        entry = pair_certs[pk]
        refuted = entry["refuted"]
        allowed = set()
        for p12 in range(min(d1, d2, 6) + 1):
            raw = [(3, p12), (1, d1 - p12), (2, d2 - p12), (0, 14 - d1 - d2 + p12)]
            if any(sz < 0 for _, sz in raw):
                continue
            cells = [(m, sz) for m, sz in raw if sz > 0]
            sp = str(p12)
            if sp in refuted:
                verify_venn_cert(p, [d1, d2], cells, refuted[sp], ap=None)
            else:
                allowed.add(p12)
        require(sorted(allowed) == entry["allowed"], f"Pair allowed mismatch on {pk}")
        ap[(d1, d2)] = allowed
        if not allowed:
            return ap, True
    return ap, False


def replay_tri_steps(p: dict[int, int], ap: dict[tuple[int, int], set[int]], tri_steps: list[dict]) -> bool:
    for step in tri_steps:
        d1, d2, d3 = [int(x) for x in step["triple"]]
        need = Counter((d1, d2, d3))
        require(all(p.get(d, 0) >= c for d, c in need.items()), "Triple exceeds profile counts")
        k12 = (min(d1, d2), max(d1, d2))
        k13 = (min(d1, d3), max(d1, d3))
        k23 = (min(d2, d3), max(d2, d3))
        ref_map = {tuple(int(x) for x in item["params"]): item["cert"] for item in step["refuted"]}
        s12, s13, s23 = set(), set(), set()
        checked_refs = 0
        for p12 in sorted(ap[k12]):
            for p13 in sorted(ap[k13]):
                if d2 == d3 and p12 < p13:
                    continue
                for p23 in sorted(ap[k23]):
                    if d1 == d2 and p13 < p23:
                        continue
                    for n111 in (0, 1, 2):
                        raw = [
                            (7, n111), (3, p12 - n111), (5, p13 - n111), (1, d1 - p12 - p13 + n111),
                            (6, p23 - n111), (2, d2 - p12 - p23 + n111), (4, d3 - p13 - p23 + n111),
                            (0, 14 - (d1 + d2 + d3 - p12 - p13 - p23 + n111)),
                        ]
                        if any(sz < 0 for _, sz in raw):
                            continue
                        cells = [(m, sz) for m, sz in raw if sz > 0]
                        prm = (p12, p13, p23, n111)
                        if prm in ref_map:
                            verify_venn_cert(p, [d1, d2, d3], cells, ref_map[prm], ap=ap)
                            checked_refs += 1
                        else:
                            s12.add(p12); s13.add(p13); s23.add(p23)
                            if d2 == d3:
                                s12.add(p13); s13.add(p12)
                            if d1 == d2:
                                s13.add(p23); s23.add(p13)
                            if d1 == d2 == d3:
                                for x in (p12, p13, p23):
                                    s12.add(x); s13.add(x); s23.add(x)
        require(checked_refs == len(ref_map), "Unused refuted tuple in tri_steps")
        n12, n13, n23 = ap[k12] & s12, ap[k13] & s13, ap[k23] & s23
        require(sorted(n12) == step["new_12"] and sorted(n13) == step["new_13"] and sorted(n23) == step["new_23"], "tri_step narrowing mismatch")
        ap[k12], ap[k13], ap[k23] = n12, n13, n23
        if not n12 or not n13 or not n23:
            return True
    return False


def verify_profile_record(p: dict[int, int], rec: dict) -> str:
    stage = rec["stage"]
    if stage == "stage1_1col":
        cert = rec["cert"]
        d1 = int(cert["fixed_degs"][0])
        cells = [(m, sz) for m, sz in [(1, d1), (0, 14 - d1)] if sz > 0]
        verify_venn_cert(p, [d1], cells, cert, ap=None)
        return stage

    if stage == "stage2_2col_empty_pair" and "ov_certs" in rec:
        d1, d2 = [int(x) for x in rec["pair"]]
        require(d1 <= d2, "Expected sorted pair [d1, d2]")
        require(p.get(d1, 0) >= (2 if d1 == d2 else 1) and p.get(d2, 0) >= 1, "Pair not in profile")
        lo = max(0, d1 + d2 - 14)
        hi = min(d1, d2)
        ov_certs = rec["ov_certs"]
        require(isinstance(ov_certs, dict), "ov_certs must be a dict")
        expected_keys = {str(ov) for ov in range(lo, hi + 1)}
        require(
            set(ov_certs.keys()) == expected_keys,
            f"ov_certs keys mismatch on pair ({d1},{d2}): got {sorted(ov_certs.keys())}, expected {sorted(expected_keys)}",
        )
        for ov in range(lo, hi + 1):
            sk = str(ov)
            require(sk in ov_certs, f"Missing ov_cert for ov={ov} on pair ({d1},{d2})")
            raw2 = [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)]
            cells2 = [(m, sz) for m, sz in raw2 if sz > 0]
            verify_venn_cert(p, [d1, d2], cells2, ov_certs[sk], ap=None)
        return stage

    ap, empty_pair = replay_pair_certs(p, rec["pair_certs"])
    if stage == "stage2_2col_empty_pair":
        require(empty_pair, "stage2_2col_empty_pair did not reach empty pair")
        return stage
    require(not empty_pair, "Unexpected empty pair before later stage")
    ds_desc = sorted(p.keys(), reverse=True)
    all_pairs = [(b, a) for i, a in enumerate(ds_desc) for b in ds_desc[i:] if (a != b or p[a] >= 2)]
    require(all(pr in ap for pr in all_pairs), "Incomplete pair_certs map")

    if stage == "stage2_narrowed_1col":
        cert = rec["final_1col"]
        d0 = int(cert["fixed_degs"][0])
        cells = [(m, sz) for m, sz in [(1, d0), (0, 14 - d0)] if sz > 0]
        verify_venn_cert(p, [d0], cells, cert, ap=ap)
        return stage

    if stage == "stage2_2col_mbf":
        d1, d2 = [int(x) for x in rec["mbf2_pair"]]
        k2 = (min(d1, d2), max(d1, d2))
        tp2 = dict(p)
        for dd in (d1, d2):
            tp2[dd] -= 1
            if tp2[dd] == 0:
                del tp2[dd]
        ref_map = {int(item["p12"]): item for item in rec["mbf2_refuted"]}
        for p12 in sorted(ap[k2]):
            require(p12 in ref_map, f"Missing p12={p12} in stage2_2col_mbf")
            raw2 = [(3, p12), (1, d1 - p12), (2, d2 - p12), (0, 14 - d1 - d2 + p12)]
            cells2 = [(m, sz) for m, sz in raw2 if sz > 0]
            require([tuple(c) for c in ref_map[p12]["cells"]] == cells2, "cells2 mismatch")
            verify_mbf_cert(cells_to_fcols(2, cells2), tp2, ap, ref_map[p12]["mbf_cert"])
        return stage

    for mstep in rec.get("mbf2_steps", []):
        d1, d2 = [int(x) for x in mstep["pair"]]
        k2 = (min(d1, d2), max(d1, d2))
        tp2 = dict(p)
        for dd in (d1, d2):
            tp2[dd] -= 1
            if tp2[dd] == 0:
                del tp2[dd]
        ref_map = {int(item["p12"]): item for item in mstep["refuted"]}
        surv2 = set()
        for p12 in sorted(ap[k2]):
            raw2 = [(3, p12), (1, d1 - p12), (2, d2 - p12), (0, 14 - d1 - d2 + p12)]
            cells2 = [(m, sz) for m, sz in raw2 if sz > 0]
            if p12 in ref_map:
                verify_mbf_cert(cells_to_fcols(2, cells2), tp2, ap, ref_map[p12]["mbf_cert"])
            else:
                surv2.add(p12)
        require(sorted(surv2) == mstep["new_allowed"], "mbf2_step new_allowed mismatch")
        ap[k2] = surv2

    if stage == "stage2_mbf_narrowed_1col":
        cert = rec["final_1col"]
        d0 = int(cert["fixed_degs"][0])
        cells = [(m, sz) for m, sz in [(1, d0), (0, 14 - d0)] if sz > 0]
        verify_venn_cert(p, [d0], cells, cert, ap=ap)
        return stage

    empty_tri = replay_tri_steps(p, ap, rec.get("tri_steps", []))
    if stage == "stage3_3col_empty":
        require(empty_tri, "stage3_3col_empty did not reach empty pair")
        return stage
    require(not empty_tri, "Unexpected empty_tri before final check")

    if stage == "stage3_narrowed_1col":
        cert = rec["final_1col"]
        d0 = int(cert["fixed_degs"][0])
        cells = [(m, sz) for m, sz in [(1, d0), (0, 14 - d0)] if sz > 0]
        verify_venn_cert(p, [d0], cells, cert, ap=ap)
        return stage

    if stage == "stage3_narrowed_pigeonhole_in":
        d0 = int(rec["d0"])
        tl = dict(p); tl[d0] -= 1
        lb = sum(cnt * c3(min(ap[(min(d, d0), max(d, d0))])) for d, cnt in tl.items() if cnt > 0)
        require(lb > c3(d0), "pigeonhole_in false claim")
        return stage

    if stage == "stage3_narrowed_pigeonhole_out":
        d0 = int(rec["d0"])
        tl = dict(p); tl[d0] -= 1
        lb = sum(cnt * c3(d - max(ap[(min(d, d0), max(d, d0))])) for d, cnt in tl.items() if cnt > 0)
        require(lb > 2 * c3(14 - d0), "pigeonhole_out false claim")
        return stage

    if stage == "stage3_3col_venn_plus_mbf":
        d1, d2, d3 = [int(x) for x in rec["mbf_triple"]]
        need = Counter((d1, d2, d3))
        require(all(p.get(d, 0) >= c for d, c in need.items()), "mbf_triple exceeds profile counts")
        k12, k13, k23 = (min(d1, d2), max(d1, d2)), (min(d1, d3), max(d1, d3)), (min(d2, d3), max(d2, d3))
        venn_map = {tuple(int(x) for x in item["params"]): item["cert"] for item in rec["venn_refuted"]}
        mbf_map = {tuple(int(x) for x in item["params"]): item for item in rec["mbf_refuted"]}
        tp3 = dict(p)
        for dd in (d1, d2, d3):
            tp3[dd] -= 1
            if tp3[dd] == 0:
                del tp3[dd]
        for p12 in sorted(ap[k12]):
            for p13 in sorted(ap[k13]):
                if d2 == d3 and p12 < p13:
                    continue
                for p23 in sorted(ap[k23]):
                    if d1 == d2 and p13 < p23:
                        continue
                    for n111 in (0, 1, 2):
                        raw = [
                            (7, n111), (3, p12 - n111), (5, p13 - n111), (1, d1 - p12 - p13 + n111),
                            (6, p23 - n111), (2, d2 - p12 - p23 + n111), (4, d3 - p13 - p23 + n111),
                            (0, 14 - (d1 + d2 + d3 - p12 - p13 - p23 + n111)),
                        ]
                        if any(sz < 0 for _, sz in raw):
                            continue
                        cells = [(m, sz) for m, sz in raw if sz > 0]
                        prm = (p12, p13, p23, n111)
                        if prm in venn_map:
                            verify_venn_cert(p, [d1, d2, d3], cells, venn_map[prm], ap=ap)
                        elif prm in mbf_map:
                            item = mbf_map[prm]
                            require([tuple(c) for c in item["cells"]] == cells, "3col MBF cells mismatch")
                            verify_mbf_cert(cells_to_fcols(3, cells), tp3, ap, item["mbf_cert"])
                        else:
                            raise VerificationError(f"Uncovered 3-col tuple {prm} in {format_pkey(p)}")
        return stage

    raise VerificationError(f"Unknown stage {stage}")


def load_bundle(bundle_path: Path = DEFAULT_BUNDLE) -> dict:
    env = json.loads(bundle_path.read_text(encoding="utf-8"))
    raw = zlib.decompress(base64.b64decode(env["payload_zlib_b64"].encode("ascii")))
    digest = hashlib.sha256(raw).hexdigest()
    require(digest == env["uncompressed_sha256"], "Payload SHA-256 mismatch")
    return json.loads(raw.decode("utf-8"))


def verify_bundle(bundle_path: Path = DEFAULT_BUNDLE) -> dict:
    t0 = time.time()
    data = load_bundle(bundle_path)
    require(data["target_matrix"] == [14, 20] and data["target_weight"] == 134, "Target metadata mismatch")
    sub_info = verify_subbounds_and_witnesses(data["witnesses"])

    profs = enum_kst(20, 134, 14, 728)
    require(len(profs) == 1857, f"Expected 1,857 KST profiles, got {len(profs)}")
    by_cmax = Counter(max(p.keys()) for p in profs)
    require(dict(by_cmax) == {12: 3, 11: 119, 10: 500, 9: 822, 8: 402, 7: 11}, f"Unexpected slice breakdown {by_cmax}")

    p_by_k = {format_pkey(p): p for p in profs}
    certs = data["certificates"]
    open_list = data["open_profiles"]
    require(set(certs.keys()).isdisjoint(set(open_list)), "Overlap between closed and open sets")
    require(set(certs.keys()) | set(open_list) == set(p_by_k.keys()), "Closed + open != 1,857 KST census")

    by_stage: Counter[str] = Counter()
    closed_by_cmax: Counter[int] = Counter()
    open_by_cmax: Counter[int] = Counter()

    for pk, rec in certs.items():
        p = p_by_k[pk]
        st = verify_profile_record(p, rec)
        by_stage[st] += 1
        closed_by_cmax[max(p.keys())] += 1

    for pk in open_list:
        open_by_cmax[max(p_by_k[pk].keys())] += 1

    dt = time.time() - t0
    return {
        "total_kst_col_profiles": 1857,
        "row_kst_profiles": sub_info["row_kst_profiles"],
        "global_sin_lb": sub_info["global_sin_lb"],
        "closed_count": len(certs),
        "open_count": len(open_list),
        "by_cmax_total": dict(sorted(by_cmax.items(), reverse=True)),
        "by_cmax_closed": {d: closed_by_cmax[d] for d in sorted(by_cmax.keys(), reverse=True)},
        "by_cmax_open": {d: open_by_cmax[d] for d in sorted(by_cmax.keys(), reverse=True)},
        "by_stage": dict(sorted(by_stage.items())),
        "open_profiles": open_list,
        "elapsed_s": round(dt, 3),
    }


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_BUNDLE
    summary = verify_bundle(path)
    print(json.dumps({k: v for k, v in summary.items() if k != "open_profiles"}, indent=2))
    print(f"Open c_max>=9 profiles: {[k for k in summary['open_profiles'] if not (k.startswith('8:') or k.startswith('7:'))]}")
    print(f"Open top-10 profiles: {summary['open_profiles'][:10]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
