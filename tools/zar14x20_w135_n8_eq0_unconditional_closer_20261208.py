#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""AlpLab Bulut v15 | KONU-4-ONCU-ARGE-VITRIN
Task: KONU-4 Ozel Direktif (1) — Soundness Repairs, Complete Case-A Elimination (ov(7,7)=5),
and Exact Integer Farkas Case-B Reduction on Both n_8 = 0 Profiles ('7:16,6:3,5:1' and '7:15,6:5')
of 14x20 K_{3,3}-Free Matrices at Weight w = 135.

Pure Python 3.12 stdlib verifier (zero external pip dependencies, zero chr(36), zero ast.Assert).
"""
from __future__ import annotations

import argparse
import ast
import base64
from collections import Counter
import hashlib
import itertools
import json
import time
import zlib
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

S_IN = {11: 83, 10: 79, 9: 75, 8: 69, 7: 62, 6: 57, 5: 48, 4: 42, 3: 39, 2: 38, 1: 19, 0: 0}
S_OUT = {11: 40, 10: 46, 9: 57, 8: 64, 7: 74, 6: 82, 5: 91, 4: 100, 3: 109}
GLOBAL_SIN_LB = 1170
STRICT_CAP = 135
PROFILES_N8_EQ0: Tuple[str, ...] = ("7:16,6:3,5:1", "7:15,6:5")

TRIPLES = tuple((1 << r1) | (1 << r2) | (1 << r3) for r1, r2, r3 in itertools.combinations(range(14), 3))
PAIRS = tuple((1 << r1) | (1 << r2) for r1, r2 in itertools.combinations(range(14), 2))
MASKS_BY_WT = {d: tuple(m for m in range(1 << 14) if m.bit_count() == d) for d in (4, 5, 6, 7, 8)}

DEFAULT_BUNDLE_PATH = Path(__file__).resolve().parent.parent / "data" / "zar14x20_w135_n8_eq0_certificates_20261208.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def c2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0


def c3(x: int) -> int:
    return x * (x - 1) * (x - 2) // 6 if x >= 3 else 0


def mir_int(u: int, alpha: int, val: int) -> int:
    return 0 if val <= 0 else (val // u) * (u - alpha) + max(0, (val % u) - alpha)


def parse_pk(pk: str) -> Dict[int, int]:
    return {int(a): int(b) for a, b in (kv.split(":") for kv in pk.split(","))}


def max_tail_hits_per_row(tail: Dict[int, int], rem_c2_budget: int) -> int:
    if rem_c2_budget < 0:
        return -1
    costs = sorted(c2(d - 1) for d, cnt in tail.items() for _ in range(cnt))
    acc, k = 0, 0
    for c in costs:
        if acc + c <= rem_c2_budget:
            acc += c
            k += 1
        else:
            break
    return k


def verify_top_3block_automorphisms() -> Dict[str, Any]:
    top_3blks = [
        ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5)),
        ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)),
        ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 6)),
    ]
    s7 = list(itertools.permutations(range(7)))
    orders: List[int] = []
    groups: List[List[Tuple[int, ...]]] = []
    for rep in top_3blks:
        b2i = {b: i for i, b in enumerate(rep)}
        auts: Set[Tuple[int, ...]] = set()
        for p in s7:
            mapped = [tuple(sorted(p[x] for x in b)) for b in rep]
            if all(m in b2i for m in mapped):
                auts.add(tuple(b2i[m] for m in mapped))
        orders.append(len(auts))
        groups.append(sorted(auts))
    require(orders == [6, 24, 4], f"Unexpected S_7-induced column aut orders: {orders}")
    require(sum(5040 // ord_i for ord_i in orders) == 2310, "Orbit-Stabilizer total mismatch")
    return {"orders": orders, "top2_aut_group": [list(g) for g in groups[2]], "total_linear_4blocks": 2310}


def enumerate_exact_caseB_254_orbits() -> Tuple[List[List[int]], List[int]]:
    top_3blks = [
        ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5)),
        ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)),
        ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 6)),
    ]
    top_col_auts = [
        [p + (3,) for p in itertools.permutations(range(3))],
        list(itertools.permutations(range(4))),
        [(0, 1, 2, 3), (0, 1, 3, 2), (1, 0, 2, 3), (1, 0, 3, 2)],
    ]
    top7_masks = [[sum(1 << x for x in ({0, 1, 2, 3, 4, 5, 6} - set(b))) for b in bs] for bs in top_3blks]
    bot3 = list(itertools.combinations(range(7), 3))
    bot_masks35 = [sum(1 << x for x in b) for b in bot3]
    bot_idx = {m: i for i, m in enumerate(bot_masks35)}
    stab_b1 = [p1 + p2 for p1 in itertools.permutations([0, 1, 2]) for p2 in itertools.permutations([3, 4, 5, 6])]
    stab_tbl = [[sum(1 << p[x] for x in range(7) if (m >> x) & 1) for m in bot_masks35] for p in stab_b1]
    to_b0_tbl: Dict[int, List[int]] = {}
    for m in bot_masks35:
        ones = [x for x in range(7) if (m >> x) & 1]
        zeros = [x for x in range(7) if not ((m >> x) & 1)]
        mp_arr = [0] * 7
        for idx, x in enumerate(ones):
            mp_arr[x] = idx
        for idx, x in enumerate(zeros):
            mp_arr[x] = 3 + idx
        to_b0_tbl[m] = [bot_idx[sum(1 << mp_arr[x] for x in range(7) if (mm >> x) & 1)] for mm in bot_masks35]

    def canon_b234(i2: int, i3: int, i4: int) -> Tuple[int, int, int]:
        best: Optional[Tuple[int, int, int]] = None
        for row in stab_tbl:
            t = (row[i2], row[i3], row[i4])
            if best is None or t < best:
                best = t
        require(best is not None, "Empty stab_tbl")
        return best  # type: ignore[return-value]

    def canon_bot_aut(ms: Sequence[int], col_auts: Sequence[Tuple[int, ...]]) -> Tuple[int, int, int]:
        best: Optional[Tuple[int, int, int]] = None
        for ca in col_auts:
            c0, c1, c2_, c3_ = ms[ca[0]], ms[ca[1]], ms[ca[2]], ms[ca[3]]
            tb = to_b0_tbl[c0]
            i1, i2, i3 = tb[bot_idx[c1]], tb[bot_idx[c2_]], tb[bot_idx[c3_]]
            for row in stab_tbl:
                t = (row[i1], row[i2], row[i3])
                if best is None or t < best:
                    best = t
        require(best is not None, "Empty col_auts")
        return best  # type: ignore[return-value]

    m1 = 7
    b2_cands = [(0, 1, 3), (0, 3, 4), (3, 4, 5)]
    orbs5: List[List[int]] = []
    per_top: List[int] = []
    for top_idx, tms in enumerate(top7_masks):
        top_ovs = {(i, j): (tms[i] & tms[j]).bit_count() for i in range(4) for j in range(i + 1, 4)}
        seen_b234: Set[Tuple[int, int, int]] = set()
        cands: List[List[int]] = []
        for b2 in b2_cands:
            m2 = sum(1 << x for x in b2)
            if not (1 <= top_ovs[(0, 1)] + (m1 & m2).bit_count() <= 4):
                continue
            i2 = bot_idx[m2]
            for b3 in bot3:
                m3 = sum(1 << x for x in b3)
                if not (1 <= top_ovs[(0, 2)] + (m1 & m3).bit_count() <= 4) or not (1 <= top_ovs[(1, 2)] + (m2 & m3).bit_count() <= 4):
                    continue
                if ((tms[0] & tms[1] & tms[2]).bit_count() + (m1 & m2 & m3).bit_count()) > 2:
                    continue
                i3 = bot_idx[m3]
                for b4 in bot3:
                    m4 = sum(1 << x for x in b4)
                    if (
                        not (1 <= top_ovs[(0, 3)] + (m1 & m4).bit_count() <= 4)
                        or not (1 <= top_ovs[(1, 3)] + (m2 & m4).bit_count() <= 4)
                        or not (1 <= top_ovs[(2, 3)] + (m3 & m4).bit_count() <= 4)
                    ):
                        continue
                    if (
                        ((tms[0] & tms[1] & tms[3]).bit_count() + (m1 & m2 & m4).bit_count()) > 2
                        or ((tms[0] & tms[2] & tms[3]).bit_count() + (m1 & m3 & m4).bit_count()) > 2
                        or ((tms[1] & tms[2] & tms[3]).bit_count() + (m2 & m3 & m4).bit_count()) > 2
                    ):
                        continue
                    cb = canon_b234(i2, i3, bot_idx[m4])
                    if cb not in seen_b234:
                        seen_b234.add(cb)
                        cands.append([m1, cb[0], cb[1], cb[2]])
        seen_aut: Set[Tuple[int, int, int]] = set()
        cauts = top_col_auts[top_idx]
        cnt = 0
        for ms in cands:
            ca = canon_bot_aut(ms, cauts)
            if ca not in seen_aut:
                seen_aut.add(ca)
                cnt += 1
                orbs5.append([127] + [tms[0] | (m1 << 7), tms[1] | (ca[0] << 7), tms[2] | (ca[1] << 7), tms[3] | (ca[2] << 7)])
        per_top.append(cnt)
    require(len(orbs5) == 254 and per_top == [83, 31, 140], f"Unexpected Case-B orbit count: {len(orbs5)}, {per_top}")
    return orbs5, per_top


def split_cells(cells: Sequence[Tuple[int, int]], a: Sequence[int], bit: int) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    for (m, sz), ai in zip(cells, a):
        if sz - ai > 0:
            out.append((m, sz - ai))
        if ai > 0:
            out.append((m | (1 << bit), ai))
    return out


def canon_vecs(cells: Sequence[Tuple[int, int]], k: int, fixed_degs: Sequence[int], valid_vs: Sequence[Tuple[int, ...]]) -> Dict[Tuple[int, ...], List[Tuple[int, ...]]]:
    m2i = {m: i for i, (m, _) in enumerate(cells)}
    nc = len(cells)
    perms: List[Tuple[int, ...]] = []
    for cp in itertools.permutations(range(k)):
        if any(fixed_degs[cp[q]] != fixed_degs[q] for q in range(k)):
            continue
        p_idx, ok = [], True
        for m, sz in cells:
            nm = sum(1 << cp[q] for q in range(k) if (m >> q) & 1)
            if nm not in m2i or cells[m2i[nm]][1] != sz:
                ok = False
                break
            p_idx.append(m2i[nm])
        if ok:
            perms.append(tuple(p_idx))
    if not perms:
        perms = [tuple(range(nc))]
    by_orb: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
    for v in valid_vs:
        rep = min(tuple(v[p[i]] for i in range(nc)) for p in perms)
        by_orb.setdefault(rep, []).append(v)
    return by_orb


def proj_vecs(ext_cells, base_cells, k_base, d_target, surv_base, fdegs_ext, ap):
    if not surv_base:
        return set()
    mask_base = (1 << k_base) - 1
    m2i = {m: i for i, (m, _) in enumerate(base_cells)}
    b_idx = [m2i[m & mask_base] for m, _ in ext_cells]
    k_ext, nc = len(fdegs_ext), len(ext_cells)
    col_c = [[i for i, (m, _) in enumerate(ext_cells) if (m >> q) & 1] for q in range(k_ext)]
    pair_c = [[i for i, (m, _) in enumerate(ext_cells) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(k_ext) for q2 in range(q1 + 1, k_ext)]
    ubs = [min(sz, 2 if m.bit_count() >= 2 else sz) for m, sz in ext_cells]
    rem_max = [0] * (nc + 1)
    for ii in range(nc - 1, -1, -1):
        rem_max[ii] = rem_max[ii + 1] + ubs[ii]
    ap_q = [ap[(min(d_target, fdegs_ext[q]), max(d_target, fdegs_ext[q]))] for q in range(k_ext)]
    res, cur, pr = set(), [0] * nc, [0] * len(base_cells)

    def dfs(idx: int, s_cur: int) -> None:
        if s_cur > d_target or s_cur + rem_max[idx] < d_target:
            return
        if idx == nc:
            if tuple(pr) not in surv_base:
                return
            for pc in pair_c:
                if sum(cur[i] for i in pc) > 2:
                    return
            for q in range(k_ext):
                if sum(cur[i] for i in col_c[q]) not in ap_q[q]:
                    return
            res.add(tuple(cur))
            return
        bi = b_idx[idx]
        for vv in range(min(ubs[idx], d_target - s_cur) + 1):
            cur[idx] = vv
            pr[bi] += vv
            dfs(idx + 1, s_cur + vv)
            pr[bi] -= vv

    dfs(0, 0)
    return res


def enumerate_venn_cols(p, fixed_degs, cells, ap, allowed_vecs=None):
    tail = dict(p)
    for d in fixed_degs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    k, nc = len(fixed_degs), len(cells)
    allowed_t = tuple(sorted(tail.keys()))
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    pair_cells = [[i for i, (m, _) in enumerate(cells) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(k) for q2 in range(q1 + 1, k)]
    cols = []
    max_d, min_d = max(allowed_t), min(allowed_t)
    ubs = [min(sz, 2 if m.bit_count() >= 2 else sz) for m, sz in cells]
    rem_max = [0] * (nc + 1)
    for ii in range(nc - 1, -1, -1):
        rem_max[ii] = rem_max[ii + 1] + ubs[ii]
    cur, ad_set = [0] * nc, set(allowed_t)

    def dfs(idx: int, s_cur: int) -> None:
        if s_cur > max_d or s_cur + rem_max[idx] < min_d:
            return
        if idx == nc:
            if s_cur not in ad_set:
                return
            for pc in pair_cells:
                if sum(cur[i] for i in pc) > 2:
                    return
            for q in range(k):
                dq = fixed_degs[q]
                key = (min(s_cur, dq), max(s_cur, dq))
                if key in ap and sum(cur[i] for i in col_cells[q]) not in ap[key]:
                    return
            tcur = tuple(cur)
            if allowed_vecs is not None and s_cur in allowed_vecs and tcur not in allowed_vecs[s_cur]:
                return
            cols.append(tcur)
            return
        for vv in range(min(ubs[idx], max_d - s_cur) + 1):
            cur[idx] = vv
            dfs(idx + 1, s_cur + vv)

    dfs(0, 0)
    return tail, cols, col_cells


def eval_venn_tag_strict(tag, tail, fixed_degs, cells, cols, degs_list, col_cells, ov_fixed, ic_ov, oc_ov):
    k, nc, ncols = len(fixed_degs), len(cells), len(cols)
    op = tag[0]
    if op == "cnt":
        dv = int(tag[1])
        return [1 if d == dv else 0 for d in degs_list], tail[dv]
    if op == "sin":
        rem_sin_cap = sum(cv * S_IN[dv] for dv, cv in tail.items())
        const_inner = sum(ov_fixed[q1][q2] for q1 in range(k) for q2 in range(k) if q1 != q2)
        mbits = [m.bit_count() for m, _ in cells]
        return [-sum(xv[i] * mbits[i] for i in range(nc)) for xv in cols], -(GLOBAL_SIN_LB - rem_sin_cap - const_inner)
    if op == "th":
        i = int(tag[1])
        mi, szi = cells[i]
        th_i = max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1))
        return [xv[i] for xv in cols], szi * th_i
    if op == "s_in":
        q = int(tag[1])
        dq = fixed_degs[q]
        return ic_ov[q], S_IN[dq] - sum(ov_fixed[q][r] for r in range(k) if r != q)
    if op == "s_out":
        q = int(tag[1])
        dq = fixed_degs[q]
        return oc_ov[q], S_OUT[dq] - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q)
    if op == "c3":
        i = int(tag[1])
        mi, szi = cells[i]
        return [c3(xv[i]) for xv in cols], (2 - mi.bit_count()) * c3(szi)
    if op == "c2c1":
        i, j = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        mj, szj = cells[j]
        return [c2(xv[i]) * xv[j] for xv in cols], (2 - (mi & mj).bit_count()) * c2(szi) * szj
    if op == "c111":
        i, j, l = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        mj, szj = cells[j]
        ml, szl = cells[l]
        return [xv[i] * xv[j] * xv[l] for xv in cols], (2 - (mi & mj & ml).bit_count()) * szi * szj * szl
    if op == "sc1":
        i, um = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        scap = 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        if um == 1:
            return [xv[i] * c2(d - 1) for xv, d in zip(cols, degs_list)], szi * scap
        al = scap % um
        return [xv[i] * mir_int(um, al, c2(d - 1)) for xv, d in zip(cols, degs_list)], szi * (scap // um) * (um - al)
    if op in ("ic2", "oc2"):
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        if op == "ic2":
            require(((mi >> q) & 1) == 1, f"Domain guard failed on ic2: cell mask {mi} not inside col {q}")
            cc = c2(dq - 1) - sum(c2(ov_fixed[q][r] - 1) for r in range(k) if r != q and ((mi >> r) & 1))
            src_ov = ic_ov[q]
        else:
            require(((mi >> q) & 1) == 0, f"Domain guard failed on oc2: cell mask {mi} inside col {q}")
            cc = 2 * c2(14 - dq - 1) - sum(c2((fixed_degs[r] - ov_fixed[q][r]) - 1) for r in range(k) if r != q and ((mi >> r) & 1))
            src_ov = oc_ov[q]
        if um == 1:
            return [cols[idx][i] * c2(src_ov[idx] - 1) for idx in range(ncols)], szi * cc
        al = cc % um
        return [cols[idx][i] * mir_int(um, al, c2(src_ov[idx] - 1)) for idx in range(ncols)], szi * (cc // um) * (um - al)
    i1, i2 = int(tag[1]), int(tag[2])
    if i1 == i2:
        mij, npairs = cells[i1][0], c2(cells[i1][1])
        wcol = [c2(xv[i1]) for xv in cols]
    else:
        mij, npairs = cells[i1][0] & cells[i2][0], cells[i1][1] * cells[i2][1]
        wcol = [xv[i1] * xv[i2] for xv in cols]
    mior = cells[i1][0] | cells[i2][0]
    if op == "sc2":
        um = int(tag[3])
        scap2 = 24 - sum(fixed_degs[q] - 2 for q in range(k) if (mij >> q) & 1)
        if um == 1:
            return [wcol[idx] * max(0, degs_list[idx] - 2) for idx in range(ncols)], npairs * scap2
        al = scap2 % um
        return [wcol[idx] * mir_int(um, al, max(0, degs_list[idx] - 2)) for idx in range(ncols)], npairs * (scap2 // um) * (um - al)
    q, um = int(tag[3]), int(tag[4])
    dq = fixed_degs[q]
    if op == "icm2":
        require(((mij >> q) & 1) == 1, f"Domain guard failed on icm2: {tag}")
        cc = (dq - 2) - sum(max(0, ov_fixed[q][r] - 2) for r in range(k) if r != q and ((mij >> r) & 1))
        vals = [max(0, ic_ov[q][idx] - 2) for idx in range(ncols)]
    elif op == "ocov":
        require(((mij >> q) & 1) == 1, f"Domain guard failed on ocov: {tag}")
        cc = 2 * (14 - dq) - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q and ((mij >> r) & 1))
        vals = oc_ov[q]
    elif op == "ocm2":
        require(((mior >> q) & 1) == 0, f"Domain guard failed on ocm2: {tag}")
        cc = 2 * (14 - dq - 2) - sum(max(0, (fixed_degs[r] - ov_fixed[q][r]) - 2) for r in range(k) if r != q and ((mij >> r) & 1))
        vals = [max(0, oc_ov[q][idx] - 2) for idx in range(ncols)]
    else:
        raise ValueError(f"Unknown Venn tag {tag}")
    if um == 1:
        return [wcol[idx] * vals[idx] for idx in range(ncols)], npairs * cc
    al = cc % um
    return [wcol[idx] * mir_int(um, al, vals[idx]) for idx in range(ncols)], npairs * (cc // um) * (um - al)


def verify_venn_cert_strict(p, fixed_degs, cells, cert, ap, allowed_vecs=None) -> int:
    tail, cols, col_cells = enumerate_venn_cols(p, fixed_degs, cells, ap, allowed_vecs)
    degs_list = [sum(xv) for xv in cols]
    k = len(fixed_degs)
    kind = cert["kind"]
    if kind == "empty":
        rsn = cert["reason"]
        if rsn[0] == "th_neg":
            i = int(rsn[1])
            mi = cells[i][0]
            require(max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)) < 0, "th_neg false")
            return 1
        if rsn[0] == "no_valid_cols":
            require(len(cols) == 0, "no_valid_cols false")
            return 1
        if rsn[0] == "missing_deg":
            dv = int(rsn[1])
            require(dv in tail and not any(d == dv for d in degs_list), "missing_deg false")
            return 1
        raise ValueError(f"Unknown empty reason {rsn}")
    ov_fixed = [[sum(sz for m, sz in cells if ((m >> q1) & 1) and ((m >> q2) & 1)) if q1 != q2 else 0 for q2 in range(k)] for q1 in range(k)]
    ic_ov = [[sum(xv[i] for i in col_cells[q]) for xv in cols] for q in range(k)]
    oc_ov = [[degs_list[idx] - ic_ov[q][idx] for idx in range(len(cols))] for q in range(k)]
    lhs = [0] * len(cols)
    rhs_sum = 0
    for tag, wt in cert["terms"]:
        wi = int(wt)
        require(wi > 0, "Non-positive Venn weight")
        cf, bv = eval_venn_tag_strict(tag, tail, fixed_degs, cells, cols, degs_list, col_cells, ov_fixed, ic_ov, oc_ov)
        rhs_sum += wi * bv
        for idx, cv in enumerate(cf):
            if cv:
                lhs[idx] += wi * cv
    if kind == "obj_farkas":
        scale, rhs_num = int(cert["scale"]), int(cert["rhs_num"])
        require(scale > 0, "Non-positive scale")
        require(all(lhs[j] >= scale * degs_list[j] for j in range(len(cols))), "obj_farkas dominance failed")
        require(scale * sum(fixed_degs) + rhs_sum == rhs_num and rhs_num < STRICT_CAP * scale, "obj_farkas bound failed")
        return 1
    if kind == "infeas_farkas":
        rhs_num = int(cert["rhs_num"])
        require(all(x >= 0 for x in lhs) and rhs_sum == rhs_num and rhs_num < 0, "infeas_farkas failed")
        return 1
    raise ValueError(f"Unknown Venn cert kind {kind}")


def verify_multi_round_venn_strict(p, base_degs, base_cells, ap, proof) -> int:
    k = len(base_degs)
    tail = dict(p)
    for d in base_degs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    tdegs = sorted(tail.keys())
    col_c = [[i for i, (m, _) in enumerate(base_cells) if (m >> q) & 1] for q in range(k)]
    pair_c = [[i for i, (m, _) in enumerate(base_cells) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(k) for q2 in range(q1 + 1, k)]
    surv = {
        d: {
            v
            for v in itertools.product(*[range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in base_cells])
            if sum(v) == d
            and all(sum(v[i] for i in pc) <= 2 for pc in pair_c)
            and all(sum(v[i] for i in col_c[q]) in ap[(min(d, base_degs[q]), max(d, base_degs[q]))] for q in range(k))
        }
        for d in tdegs
    }
    cnt = 0
    for r_entry in proof.get("rounds", []):
        prev = {d: set(surv[d]) for d in tdegs}
        for d in tdegs:
            by_orb = canon_vecs(base_cells, k, base_degs, sorted(prev[d]))
            killed_d = r_entry["killed"][str(d)]
            surv_orbs = {tuple(int(x) for x in s) for s in r_entry["surviving"][str(d)]}
            kill_orbs = {tuple(int(x) for x in kk.split(",")) for kk in killed_d.keys()}
            require(set(by_orb.keys()) == (surv_orbs | kill_orbs) and not (surv_orbs & kill_orbs), "Orbit partition mismatch")
            for kk, ct in killed_d.items():
                rep = tuple(int(x) for x in kk.split(","))
                ext_c = split_cells(base_cells, rep, k)
                fdegs_ext = list(base_degs) + [d]
                av_ext = {
                    dt: proj_vecs(ext_c, base_cells, k, dt, prev[dt], fdegs_ext, ap)
                    for dt in tdegs
                    if tail[dt] - (1 if dt == d else 0) > 0
                }
                cnt += verify_venn_cert_strict(p, fdegs_ext, ext_c, ct, ap, allowed_vecs=av_ext)
            surv[d] = {v for o in surv_orbs for v in by_orb[o]}
    cnt += verify_venn_cert_strict(p, base_degs, base_cells, proof["final_cert"], ap, allowed_vecs=surv)
    return cnt


def build_mask_pool_general(p, fixed_cols, ap, cand_pool=None):
    fdegs = [fc.bit_count() for fc in fixed_cols]
    tail = dict(p)
    for d in fdegs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    k = len(fixed_cols)
    f_pairs = tuple(fixed_cols[i] & fixed_cols[j] for i, j in itertools.combinations(range(k), 2))
    f_tri = [sum(1 for fc in fixed_cols if (fc & tr) == tr) for tr in TRIPLES]
    if any(u > 2 for u in f_tri):
        return tail, [], [], f_tri
    fcounts = Counter(fixed_cols)
    sat_tris = tuple(TRIPLES[ti] for ti in range(364) if f_tri[ti] == 2)
    keep, ubs = [], []
    degs_order = sorted(tail.keys(), reverse=True)
    for d in degs_order:
        src_d = MASKS_BY_WT[d] if cand_pool is None else [m for m in sorted(cand_pool) if m.bit_count() == d]
        allow_same = d in ap.get((d, d), set())
        ub_base = 1 if (tail[d] == 1 or not allow_same) else 2
        ap_checks = tuple((fc, ap[(min(d, dq), max(d, dq))]) for fc, dq in zip(fixed_cols, fdegs))
        for m in src_d:
            fc_cnt = fcounts.get(m, 0)
            if fc_cnt >= 2 or (fc_cnt > 0 and not allow_same):
                continue
            bad = False
            for fc, aset in ap_checks:
                if (m & fc).bit_count() not in aset:
                    bad = True
                    break
            if bad:
                continue
            for fp in f_pairs:
                if (m & fp).bit_count() > 2:
                    bad = True
                    break
            if bad:
                continue
            for tr in sat_tris:
                if (m & tr) == tr:
                    bad = True
                    break
            if bad:
                continue
            keep.append(m)
            ubs.append(1 if fc_cnt > 0 else ub_base)
    return tail, keep, ubs, f_tri


def verify_mask_box_cert(p, fixed_cols, ap, cert, cand_pool=None) -> int:
    fdegs = [fc.bit_count() for fc in fixed_cols]
    k = len(fixed_cols)
    tail, keep, ubs, f_tri = build_mask_pool_general(p, fixed_cols, ap, cand_pool=cand_pool)
    ctype = cert["type"]
    if ctype == "FIXED_K33":
        require(any(u > 2 for u in f_tri), "FIXED_K33 false")
        return 1
    if ctype == "INSUFFICIENT_CANDIDATES":
        d = int(cert["deg"])
        require(sum(ub for m, ub in zip(keep, ubs) if m.bit_count() == d) < tail[d], "INSUFFICIENT_CANDIDATES false")
        return 1
    if ctype == "ROW_TH_NEG":
        r = int(cert["row"])
        require(max_tail_hits_per_row(tail, 156 - sum(c2(dq - 1) for fc, dq in zip(fixed_cols, fdegs) if (fc >> r) & 1)) < 0, "ROW_TH_NEG false")
        return 1
    require(ctype == "MASK_BOX_FARKAS" and len(keep) == int(cert["keep_len"]), "Mask cert header mismatch")
    degs = [m.bit_count() for m in keep]
    z_map = {int(dk): int(zv) for dk, zv in cert["z"].items()}
    col_c = [z_map[d] for d in degs]
    rhs_val = sum(tail[d] * z_map[d] for d in sorted(tail.keys()))
    for cname, wt in cert["cuts"]:
        wi = int(wt)
        require(wi > 0, "Non-positive mask cut weight")
        if cname == "sin_1170":
            rem_sin_cap = sum(cv * S_IN[dv] for dv, cv in tail.items())
            const_inner = sum((fixed_cols[q1] & fixed_cols[q2]).bit_count() for q1 in range(k) for q2 in range(k) if q1 != q2)
            rhs_val += wi * (-((GLOBAL_SIN_LB - rem_sin_cap) - const_inner))
            for idx, m in enumerate(keep):
                s_ov = 0
                for fc in fixed_cols:
                    s_ov += (m & fc).bit_count()
                col_c[idx] -= wi * s_ov
        else:
            pts = cname.split(":")
            op = pts[0]
            if op == "tri":
                ti = int(pts[1])
                tr = TRIPLES[ti]
                rhs_val += wi * (2 - f_tri[ti])
                for idx, m in enumerate(keep):
                    if (m & tr) == tr:
                        col_c[idx] += wi
            elif op in ("pair", "pmir"):
                pi = int(pts[1])
                pr = PAIRS[pi]
                scap = 24 - sum(dq - 2 for fc, dq in zip(fixed_cols, fdegs) if (fc & pr) == pr)
                if op == "pair":
                    rhs_val += wi * scap
                    lut = {d: wi * (d - 2) for d in tail}
                else:
                    u = int(pts[2])
                    al = scap % u
                    rhs_val += wi * ((scap // u) * (u - al))
                    lut = {d: wi * mir_int(u, al, d - 2) for d in tail}
                for idx, m in enumerate(keep):
                    if (m & pr) == pr:
                        col_c[idx] += lut[degs[idx]]
            elif op in ("th", "row", "rmir"):
                r = int(pts[1])
                bit = 1 << r
                scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fixed_cols, fdegs) if (fc & bit))
                if op == "th":
                    rhs_val += wi * max_tail_hits_per_row(tail, scap)
                    for idx, m in enumerate(keep):
                        if m & bit:
                            col_c[idx] += wi
                else:
                    if op == "row":
                        rhs_val += wi * scap
                        lut = {d: wi * c2(d - 1) for d in tail}
                    else:
                        u = int(pts[2])
                        al = scap % u
                        rhs_val += wi * ((scap // u) * (u - al))
                        lut = {d: wi * mir_int(u, al, c2(d - 1)) for d in tail}
                    for idx, m in enumerate(keep):
                        if m & bit:
                            col_c[idx] += lut[degs[idx]]
            elif op == "sin":
                q = int(pts[1])
                fc, dq = fixed_cols[q], fdegs[q]
                ov_o = sum((fc & fixed_cols[r]).bit_count() for r in range(k) if r != q)
                rhs_val += wi * (S_IN[dq] - ov_o)
                for idx, m in enumerate(keep):
                    ov = (m & fc).bit_count()
                    if ov:
                        col_c[idx] += wi * ov
            elif op == "sout":
                q = int(pts[1])
                fc, dq = fixed_cols[q], fdegs[q]
                out_o = sum(fdegs[r] - (fc & fixed_cols[r]).bit_count() for r in range(k) if r != q)
                rhs_val += wi * (S_OUT[dq] - out_o)
                for idx, m in enumerate(keep):
                    vout = degs[idx] - (m & fc).bit_count()
                    if vout:
                        col_c[idx] += wi * vout
            else:
                raise ValueError(f"Unknown mask cut {cname}")
    tot_rhs = rhs_val + sum(ubs[idx] * (-val) for idx, val in enumerate(col_c) if val < 0)
    require(tot_rhs == int(cert["rhs"]) and tot_rhs < 0, "Mask Box-Farkas rhs check failed")
    return 1


def verify_bundle(bundle_path: Optional[Path] = None) -> Dict[str, Any]:
    t0 = time.time()
    if bundle_path is None:
        bundle_path = DEFAULT_BUNDLE_PATH
    env_bytes = bundle_path.read_bytes()
    require(36 not in env_bytes, "ASCII-36 forbidden in envelope")
    env = json.loads(env_bytes.decode("utf-8"))
    raw_bytes = zlib.decompress(base64.b64decode(env["zlib_b64"]))
    require(36 not in raw_bytes, "ASCII-36 forbidden in inner JSON")
    require(hashlib.sha256(raw_bytes).hexdigest() == env["uncompressed_sha256"], "Inner SHA-256 mismatch")
    inner = json.loads(raw_bytes.decode("utf-8"))

    aut_audit = verify_top_3block_automorphisms()
    orbs5, per_top = enumerate_exact_caseB_254_orbits()

    per_profile_summary: Dict[str, Any] = {}
    tot_venn = tot_mask = tot_open = 0
    for pk in PROFILES_N8_EQ0:
        rec = inner["profiles"][pk]
        p = parse_pk(pk)
        ds = sorted(p.keys())
        ap: Dict[Tuple[int, int], Set[int]] = {}
        venn_c = mask_c = open_c = 0
        for i, d1 in enumerate(ds):
            for d2 in ds[i:]:
                if d1 == d2 and p[d1] < 2:
                    continue
                key = f"{d1}_{d2}"
                pv = rec["pair_2col"][key]
                lo, hi = max(0, d1 + d2 - 14), min(d1, d2)
                allowed = [int(x) for x in pv["allowed"]]
                cert_ovs = [int(k) for k in pv["certs"].keys()]
                require(sorted(allowed + cert_ovs) == list(range(lo, hi + 1)) and not (set(allowed) & set(cert_ovs)), f"2-col partition mismatch on {pk} {key}")
                for ok, ct in pv["certs"].items():
                    ov = int(ok)
                    c2c = [(m, s) for m, s in [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)] if s > 0]
                    venn_c += verify_venn_cert_strict(p, [d1, d2], c2c, ct, {})
                ap[(d1, d2)] = set(allowed)

        for ns in rec.get("narrow_steps", []):
            require(ns["kind"] == "pair_proj_kill", f"Unsupported narrow step {ns['kind']}")
            d1, d2 = int(ns["pair"][0]), int(ns["pair"][1])
            ov = int(ns["ov"])
            c2c = [(m, s) for m, s in [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)] if s > 0]
            venn_c += verify_multi_round_venn_strict(p, [d1, d2], c2c, ap, ns["proof"])
            ap[(d1, d2)].remove(ov)

        require(ap[(7, 7)] == {1, 2, 3, 4}, f"Expected narrowed ap[(7,7)] == {{1..4}}, got {ap[(7,7)]}")

        orbits_rec = rec["caseB_ov77_le_4"]["orbits"]
        require(len(orbits_rec) == 254, f"Expected 254 Case-B orbits, got {len(orbits_rec)}")
        open_idxs: List[int] = []
        for idx, (exp_fcols, orec) in enumerate(zip(orbs5, orbits_rec)):
            require(int(orec["orbit_idx"]) == idx and orec["fixed_cols"] == exp_fcols, f"Orbit {idx} mismatch on {pk}")
            out_kind = orec["outcome"]
            if out_kind == "MASK5_FARKAS":
                mask_c += verify_mask_box_cert(p, exp_fcols, ap, orec["cert"])
            elif out_kind == "OPEN_LP_SURVIVOR":
                _, keep_chk, _, _ = build_mask_pool_general(p, exp_fcols, ap)
                require(len(keep_chk) == int(orec["keep_len"]), f"keep_len mismatch on open orbit {idx} of {pk}")
                open_c += 1
                open_idxs.append(idx)
            else:
                raise ValueError(f"Unknown Case-B outcome {out_kind}")

        require(open_idxs == rec["caseB_ov77_le_4"]["open_lp_survivor_indices"], "Open orbit index list mismatch")
        tot_venn += venn_c
        tot_mask += mask_c
        tot_open += open_c
        per_profile_summary[pk] = {
            "caseA_ov77_eq_5_status": "CLOSED_VERIFIED",
            "narrowed_allowed_overlaps": {f"{k[0]}_{k[1]}": sorted(v) for k, v in ap.items()},
            "caseB_total_orbits": 254,
            "caseB_closed_mask5_farkas": mask_c,
            "caseB_open_lp_survivors": open_c,
            "caseB_open_lp_survivor_indices": open_idxs,
            "venn_certs_verified": venn_c,
        }

    return {
        "top_3block_automorphism_audit": aut_audit,
        "caseB_orbits_per_top_type": per_top,
        "caseB_total_orbits": 254,
        "profiles_audited": list(PROFILES_N8_EQ0),
        "caseA_ov77_eq_5_closed_on_both_profiles": True,
        "total_venn_certs_verified": tot_venn,
        "total_caseB_mask_box_farkas_closed": tot_mask,
        "total_caseB_open_lp_survivors": tot_open,
        "bundle_envelope_bytes": len(env_bytes),
        "bundle_envelope_sha256": hashlib.sha256(env_bytes).hexdigest(),
        "bundle_inner_sha256": env["uncompressed_sha256"],
        "profiles": per_profile_summary,
        "all_verified": True,
        "elapsed_s": round(time.time() - t0, 3),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle", type=Path, default=None)
    args = ap.parse_args(argv)
    rep = verify_bundle(args.bundle)
    txt = json.dumps(rep, indent=2)
    require(chr(36) not in txt, "ASCII-36 in output")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
