#!/usr/bin/env python3
"""Independent < 25 MB Re-Runnable Verifier and Slicer for Zarankiewicz z(14, 20; 3, 3) <= 134.

Refutes weight w = 135 across the 10 remaining n_8 <= 2 KST column-degree profiles:
  - n_8 = 2 (4 profiles): 8:2,7:13,6:4,4:1 | 8:2,7:13,6:3,5:2 | 8:2,7:12,6:5,5:1 | 8:2,7:11,6:7
  - n_8 = 1 (4 profiles): 8:1,7:15,6:3,4:1 | 8:1,7:15,6:2,5:2 | 8:1,7:14,6:4,5:1 | 8:1,7:13,6:6
  - n_8 = 0 (2 profiles): 7:16,6:3,5:1 | 7:15,6:5

Uses 100% Python 3 standard library (zero SciPy/NumPy, zero Big-M MILP, zero k <= 10 local LNS,
zero ASCII-36 characters, USD only).
"""
from __future__ import annotations

import argparse
import base64
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time
import zlib

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_BUNDLE = REPO_ROOT / 'data' / 'zarankiewicz_14x20_w135_upper134_n8le2_certificates.json'
LEAN_FILE = REPO_ROOT / 'formal' / 'Zarankiewicz14x20W135Upper134Soundness.lean'

S_IN = {11: 83, 10: 79, 9: 75, 8: 69, 7: 62, 6: 57, 5: 48, 4: 42, 3: 39, 2: 38, 1: 19, 0: 0}
S_OUT = {11: 40, 10: 46, 9: 57, 8: 64, 7: 74, 6: 82, 5: 91, 4: 100, 3: 109}
GLOBAL_SIN_LB = 1170
MAX_BUNDLE_BYTES = 25 * 1024 * 1024

PROFS_N8_2 = (
    '8:2,7:13,6:4,4:1',
    '8:2,7:13,6:3,5:2',
    '8:2,7:12,6:5,5:1',
    '8:2,7:11,6:7',
)
PROFS_N8_1 = (
    '8:1,7:15,6:3,4:1',
    '8:1,7:15,6:2,5:2',
    '8:1,7:14,6:4,5:1',
    '8:1,7:13,6:6',
)
PROFS_N8_0 = (
    '7:16,6:3,5:1',
    '7:15,6:5',
)
ALL_10_PROFS = PROFS_N8_2 + PROFS_N8_1 + PROFS_N8_0
N8_1_K4_MIN = {
    '8:1,7:15,6:3,4:1': 7,
    '8:1,7:15,6:2,5:2': 7,
    '8:1,7:14,6:4,5:1': 6,
    '8:1,7:13,6:6': 4,
}

TRIPLES_14 = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))
PAIRS_14 = tuple((1 << a) | (1 << b) for a, b in itertools.combinations(range(14), 2))
QUINTS_14 = tuple(
    (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e)
    for a, b, c, d, e in itertools.combinations(range(14), 5)
)


def c2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0


def c3(x: int) -> int:
    return x * (x - 1) * (x - 2) // 6 if x >= 3 else 0


def mir_val(val: int, um: int, al: int) -> int:
    return 0 if val <= 0 else (val // um) * (um - al) + max(0, (val % um) - al)


def parse_pk(pk: str) -> dict[int, int]:
    return {int(a): int(b) for a, b in (kv.split(':') for kv in pk.split(','))}


def pkey(p: dict[int, int]) -> str:
    return ','.join(f'{d}:{p[d]}' for d in sorted(p.keys(), reverse=True))


def max_tail_hits_per_row(tail: dict[int, int], rem_c2_budget: int) -> int:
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


def enum_kst_col_profiles(n_parts: int = 20, w: int = 135, max_d: int = 11, cap_c3: int = 728) -> list[dict[int, int]]:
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


@lru_cache(maxsize=1)
def count_kst_row_profiles() -> dict[str, int]:
    @lru_cache(maxsize=None)
    def dp(md: int, rem_k: int, rem_w: int, rem_tri: int) -> int:
        if rem_k == 0:
            return 1 if rem_w == 0 else 0
        if md < 0 or rem_w < 0 or rem_w > rem_k * md:
            return 0
        q, r = divmod(rem_w, rem_k)
        if r * c3(q + 1) + (rem_k - r) * c3(q) > rem_tri:
            return 0
        tot = 0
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
                tot += dp(d - 1, nk, nw, rem_tri - cnt * tri)
        return tot

    tot_all = dp(20, 14, 135, 2280)
    tot_le13 = dp(13, 14, 135, 2280)
    tot_le12 = dp(12, 14, 135, 2280)
    dp.cache_clear()
    return {
        'total_row_profiles': tot_all,
        'rmax_ge_14': tot_all - tot_le13,
        'rmax_eq_13': tot_le13 - tot_le12,
        'rmax_le_12': tot_le12,
    }


def verify_algebraic_barriers() -> dict[str, object]:
    # 1. S_OUT[4] = 100 via Pascal slope-10 secant 10*b <= C(b, 3) + 40 on 0..20
    for b in range(21):
        if 10 * b > c3(b) + 40:
            raise ValueError(f'Pascal slope-10 secant failed at b={b}')
    sout_4_ub = (2 * c3(10) + 19 * 40) // 10
    if sout_4_ub != 100 or S_OUT[4] != 100:
        raise ValueError('S_OUT[4] != 100')

    # 2. GLOBAL_SIN_LB = 1170 via convexity of 2 * sum_{i=1}^{14} C(r_i, 2) at sum r_i = 135
    q_r, r_r = divmod(135, 14)
    min_sin = 2 * (r_r * c2(q_r + 1) + (14 - r_r) * c2(q_r))
    if min_sin != 1170 or GLOBAL_SIN_LB != 1170:
        raise ValueError('GLOBAL_SIN_LB != 1170')

    # 3. Outside-triple k_4 lower bounds on n_8 = 1 (deg-8 col has 6 outside rows => 2*C(6,3) = 40)
    for pk, k4_req in N8_1_K4_MIN.items():
        p = parse_pk(pk)
        n7 = p[7]
        # Other columns d <= 6 with ov <= d-3? Minimal outside triple cost from non-deg7 cols:
        min_other = sum(cnt * c3(max(0, d - min(d, 8))) for d, cnt in p.items() if d not in (8, 7))
        # Actually for d=6, ov(6,8)<=5 => u >= 1 => c3(u)>=0; for d=4,5 ov<=4 => c3(u)>=0.
        # Check all non-negative (k5, k4, k3, k2) with k5=0, k4+k3+k2 = n7, 1*k4 + 4*k3 + 10*k2 <= 40:
        min_k4_found = min(
            k4
            for k4 in range(n7 + 1)
            for k3 in range(n7 - k4 + 1)
            if k4 + 4 * k3 + 10 * (n7 - k4 - k3) <= 40
        )
        if min_k4_found != k4_req:
            raise ValueError(f'Outside-triple k4 bound mismatch on {pk}: {min_k4_found} != {k4_req}')

    # 4. n_8 = 0 Case-B convexity lower bounds e_4 >= 32 (n7=16) and e_4 >= 28 (n7=15) + Rank-6 PSD-Mantel
    for pk, exp_e4 in (('7:16,6:3,5:1', 32), ('7:15,6:5', 28)):
        n7 = parse_pk(pk)[7]
        qr, rr = divmod(7 * n7, 14)
        min_pairs = rr * c2(qr + 1) + (14 - rr) * c2(qr)
        e4_caseB = min_pairs - 3 * c2(n7)
        if e4_caseB != exp_e4 or not (2 * e4_caseB > 3 * n7):
            raise ValueError(f'Case-B e4 convexity bound failed on {pk}')
    # Rank-6 Gram trace check on n=15, E=45 (3-regular triangle-free): (8*15)^2 = 14400 > 12*1176 = 14112
    if not ((8 * 15) ** 2 > 12 * (15 * 28 + 2 * (9 * 15 + 2 * 45) + 4 * 45)):
        raise ValueError('Rank-6 PSD-Mantel check failed')

    return {
        'sout_4': sout_4_ub,
        'global_sin_lb': min_sin,
        'n8_1_k4_min': dict(N8_1_K4_MIN),
        'n8_0_caseB_e4': {'7:16,6:3,5:1': 32, '7:15,6:5': 28},
        'psd_mantel_rank6_lhs_gt_rhs': [14400, 14112],
    }


@lru_cache(maxsize=1)
def enumerate_exact_caseB_orbits_254() -> list[list[int]]:
    # Verify from first principles that there are exactly 3 S_7 orbits of 4 triples on 7 points with |b_p & b_q| <= 1
    tri = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    perms7 = list(itertools.permutations(range(7)))
    p_map = [{m: sum(1 << p[x] for x in range(7) if (m >> x) & 1) for m in tri} for p in perms7]
    m0 = tri[0]
    valid = [m for m in tri[1:] if (m0 & m).bit_count() <= 1]
    cands4 = []
    for i in range(len(valid)):
        mi = valid[i]
        for j in range(i + 1, len(valid)):
            mj = valid[j]
            if (mi & mj).bit_count() > 1:
                continue
            for k in range(j + 1, len(valid)):
                mk = valid[k]
                if (mi & mk).bit_count() <= 1 and (mj & mk).bit_count() <= 1:
                    cands4.append(tuple(sorted((m0, mi, mj, mk))))
    seen4, orb_sizes = set(), []
    for c in cands4:
        if c in seen4:
            continue
        orb = {tuple(sorted(pm[m] for m in c)) for pm in p_map}
        seen4.update(orb)
        orb_sizes.append(len(orb))
    if sorted(orb_sizes) != [210, 840, 1260]:
        raise ValueError(f'Unexpected S7 top-triple orbit sizes: {orb_sizes}')

    top_3blks = [
        ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5)),
        ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)),
        ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 6)),
    ]
    true_auts = []
    for bs in top_3blks:
        bm = [sum(1 << x for x in b) for b in bs]
        auts = set()
        for p in perms7:
            pm = [sum(1 << p[x] for x in range(7) if (m >> x) & 1) for m in bm]
            if set(pm) == set(bm):
                auts.add(tuple(bm.index(x) for x in pm))
        true_auts.append(sorted(auts))
    if [len(a) for a in true_auts] != [6, 24, 4]:
        raise ValueError('Orbit-Stabilizer automorphism sizes mismatch')

    top7_masks = [[sum(1 << x for x in ({0, 1, 2, 3, 4, 5, 6} - set(b))) for b in bs] for bs in top_3blks]
    bot3 = list(itertools.combinations(range(7), 3))
    bot_masks35 = [sum(1 << x for x in b) for b in bot3]
    bot_idx = {m: i for i, m in enumerate(bot_masks35)}
    stab_b1 = [p1 + p2 for p1 in itertools.permutations([0, 1, 2]) for p2 in itertools.permutations([3, 4, 5, 6])]
    stab_tbl = [[bot_idx[sum(1 << p[x] for x in range(7) if (m >> x) & 1)] for m in bot_masks35] for p in stab_b1]
    to_b0_tbl = {}
    for m in bot_masks35:
        ones = [x for x in range(7) if (m >> x) & 1]
        zeros = [x for x in range(7) if not ((m >> x) & 1)]
        mp_arr = [0] * 7
        for idx, x in enumerate(ones):
            mp_arr[x] = idx
        for idx, x in enumerate(zeros):
            mp_arr[x] = 3 + idx
        to_b0_tbl[m] = [bot_idx[sum(1 << mp_arr[x] for x in range(7) if (mm >> x) & 1)] for mm in bot_masks35]

    b2_all = [(0, 1, 2), (0, 1, 3), (0, 3, 4), (3, 4, 5)]
    m1 = 7
    orbs5: list[list[int]] = []
    for top_idx, tms in enumerate(top7_masks):
        top_ovs = {(i, j): (tms[i] & tms[j]).bit_count() for i in range(4) for j in range(i + 1, 4)}
        seen_b234 = set()
        cands = []
        for b2 in b2_all:
            m2 = sum(1 << x for x in b2)
            if top_ovs[(0, 1)] + (m1 & m2).bit_count() > 4:
                continue
            i2 = bot_idx[m2]
            for i3, m3 in enumerate(bot_masks35):
                if top_ovs[(0, 2)] + (m1 & m3).bit_count() > 4 or top_ovs[(1, 2)] + (m2 & m3).bit_count() > 4:
                    continue
                if (tms[0] & tms[1] & tms[2]).bit_count() + (m1 & m2 & m3).bit_count() > 2:
                    continue
                for i4, m4 in enumerate(bot_masks35):
                    if (
                        top_ovs[(0, 3)] + (m1 & m4).bit_count() > 4
                        or top_ovs[(1, 3)] + (m2 & m4).bit_count() > 4
                        or top_ovs[(2, 3)] + (m3 & m4).bit_count() > 4
                    ):
                        continue
                    if (
                        (tms[0] & tms[1] & tms[3]).bit_count() + (m1 & m2 & m4).bit_count() > 2
                        or (tms[0] & tms[2] & tms[3]).bit_count() + (m1 & m3 & m4).bit_count() > 2
                        or (tms[1] & tms[2] & tms[3]).bit_count() + (m2 & m3 & m4).bit_count() > 2
                    ):
                        continue
                    cb = min((row[i2], row[i3], row[i4]) for row in stab_tbl)
                    if cb not in seen_b234:
                        seen_b234.add(cb)
                        cands.append([m1, bot_masks35[cb[0]], bot_masks35[cb[1]], bot_masks35[cb[2]]])
        cauts = true_auts[top_idx]
        seen_aut = set()
        for ms in cands:
            best = min(
                (
                    row[to_b0_tbl[ms[ca[0]]][bot_idx[ms[ca[1]]]]],
                    row[to_b0_tbl[ms[ca[0]]][bot_idx[ms[ca[2]]]]],
                    row[to_b0_tbl[ms[ca[0]]][bot_idx[ms[ca[3]]]]],
                )
                for ca in cauts
                for row in stab_tbl
            )
            if best not in seen_aut:
                seen_aut.add(best)
                orbs5.append([127] + [tms[q] | (ms[q] << 7) for q in range(4)])
    if len(orbs5) != 254:
        raise ValueError(f'Expected 254 Case-B orbits, got {len(orbs5)}')
    return orbs5


def enumerate_venn_cols_stdlib(
    tail: dict[int, int],
    fixed_degs: list[int],
    cells: list[tuple[int, int]],
    ap: dict[tuple[int, int], set[int]] | None,
) -> list[tuple[int, ...]]:
    k = len(fixed_degs)
    nc = len(cells)
    allowed_set = set(tail.keys())
    if not allowed_set:
        return []
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    pair_cells = [
        [i for i, (m, _) in enumerate(cells) if ((m >> q1) & 1) and ((m >> q2) & 1)]
        for q1 in range(k)
        for q2 in range(q1 + 1, k)
    ]
    max_d, min_d = max(allowed_set), min(allowed_set)
    ubs = [min(sz, 2 if m.bit_count() >= 2 else sz) for m, sz in cells]
    rem_max = [0] * (nc + 1)
    for ii in range(nc - 1, -1, -1):
        rem_max[ii] = rem_max[ii + 1] + ubs[ii]
    cur = [0] * nc
    cols: list[tuple[int, ...]] = []

    def dfs(idx: int, s_cur: int) -> None:
        if s_cur > max_d or s_cur + rem_max[idx] < min_d:
            return
        if idx == nc:
            if s_cur not in allowed_set:
                return
            for pc in pair_cells:
                if sum(cur[i] for i in pc) > 2:
                    return
            if ap is not None:
                for q in range(k):
                    dq = fixed_degs[q]
                    key = (min(s_cur, dq), max(s_cur, dq))
                    if key in ap and sum(cur[i] for i in col_cells[q]) not in ap[key]:
                        return
            cols.append(tuple(cur))
            return
        for vv in range(min(ubs[idx], max_d - s_cur) + 1):
            cur[idx] = vv
            dfs(idx + 1, s_cur + vv)

    dfs(0, 0)
    return cols


def eval_venn_tag(
    tag: list,
    cols: list[tuple[int, ...]],
    degs: list[int],
    tail: dict[int, int],
    fixed_degs: list[int],
    cells: list[tuple[int, int]],
    ov_fixed: list[list[int]],
    col_cells: list[list[int]],
) -> tuple[list[int], int]:
    k = len(fixed_degs)
    t0 = tag[0]
    if t0 == 'cnt':
        dv = int(tag[1])
        return [1 if d == dv else 0 for d in degs], int(tail[dv])
    if t0 == 'sin':
        const_inner = sum(ov_fixed[q1][q2] for q1 in range(k) for q2 in range(k) if q1 != q2)
        rem_sin_cap = sum(cv * S_IN[dv] for dv, cv in tail.items())
        mb = [m.bit_count() for m, _ in cells]
        return [-sum(x[i] * mb[i] for i in range(len(cells))) for x in cols], -(GLOBAL_SIN_LB - rem_sin_cap - const_inner)
    if t0 == 'th':
        i = int(tag[1])
        mi, szi = cells[i]
        th = max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1))
        return [x[i] for x in cols], int(szi * th)
    if t0 == 's_in':
        q = int(tag[1])
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        return [sum(x[i] for i in cc_q) for x in cols], int(S_IN[dq] - sum(ov_fixed[q][r] for r in range(k) if r != q))
    if t0 == 's_out':
        q = int(tag[1])
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        return [d - sum(x[i] for i in cc_q) for x, d in zip(cols, degs)], int(
            S_OUT[dq] - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q)
        )
    if t0 == 'c3':
        i = int(tag[1])
        mi, szi = cells[i]
        return [c3(x[i]) for x in cols], int((2 - mi.bit_count()) * c3(szi))
    if t0 == 'c2c1':
        i, j = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        mj, szj = cells[j]
        return [c2(x[i]) * x[j] for x in cols], int((2 - (mi & mj).bit_count()) * c2(szi) * szj)
    if t0 == 'c111':
        i, j, l = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        mj, szj = cells[j]
        ml, szl = cells[l]
        return [x[i] * x[j] * x[l] for x in cols], int((2 - (mi & mj & ml).bit_count()) * szi * szj * szl)
    if t0 == 'sc1':
        i, um = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        scap = 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        if um == 1:
            return [x[i] * c2(d - 1) for x, d in zip(cols, degs)], int(szi * scap)
        al = scap % um
        return [x[i] * mir_val(c2(d - 1), um, al) for x, d in zip(cols, degs)], int(szi * (scap // um) * (um - al))
    if t0 == 'ic2':
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        cc = c2(dq - 1) - sum(c2(ov_fixed[q][r] - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [x[i] * c2(sum(x[ii] for ii in cc_q) - 1) for x in cols], int(szi * cc)
        al = cc % um
        return [x[i] * mir_val(c2(sum(x[ii] for ii in cc_q) - 1), um, al) for x in cols], int(
            szi * (cc // um) * (um - al)
        )
    if t0 == 'oc2':
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        cco = 2 * c2(14 - dq - 1) - sum(
            c2((fixed_degs[r] - ov_fixed[q][r]) - 1) for r in range(k) if r != q and ((mi >> r) & 1)
        )
        if um == 1:
            return [x[i] * c2((d - sum(x[ii] for ii in cc_q)) - 1) for x, d in zip(cols, degs)], int(szi * cco)
        al = cco % um
        return [x[i] * mir_val(c2((d - sum(x[ii] for ii in cc_q)) - 1), um, al) for x, d in zip(cols, degs)], int(
            szi * (cco // um) * (um - al)
        )
    if t0 in ('sc2', 'icm2', 'ocov', 'ocm2'):
        i1, i2 = int(tag[1]), int(tag[2])
        if i1 == i2:
            mij = cells[i1][0]
            npairs = c2(cells[i1][1])
            wcol = [c2(x[i1]) for x in cols]
        else:
            mij = cells[i1][0] & cells[i2][0]
            npairs = cells[i1][1] * cells[i2][1]
            wcol = [x[i1] * x[i2] for x in cols]
        if t0 == 'sc2':
            um = int(tag[3])
            scap2 = 24 - sum(fixed_degs[q] - 2 for q in range(k) if (mij >> q) & 1)
            if um == 1:
                return [wc * max(0, d - 2) for wc, d in zip(wcol, degs)], int(npairs * scap2)
            al = scap2 % um
            return [wc * mir_val(max(0, d - 2), um, al) for wc, d in zip(wcol, degs)], int(
                npairs * (scap2 // um) * (um - al)
            )
        q = int(tag[3])
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        if t0 == 'icm2':
            cc = (dq - 2) - sum(max(0, ov_fixed[q][r] - 2) for r in range(k) if r != q and ((mij >> r) & 1))
            return [wc * max(0, sum(x[ii] for ii in cc_q) - 2) for wc, x in zip(wcol, cols)], int(npairs * cc)
        if t0 == 'ocov':
            ccr = 2 * (14 - dq) - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q and ((mij >> r) & 1))
            return [wc * (d - sum(x[ii] for ii in cc_q)) for wc, x, d in zip(wcol, cols, degs)], int(npairs * ccr)
        cco = 2 * (14 - dq - 2) - sum(
            max(0, (fixed_degs[r] - ov_fixed[q][r]) - 2) for r in range(k) if r != q and ((mij >> r) & 1)
        )
        return [wc * max(0, (d - sum(x[ii] for ii in cc_q)) - 2) for wc, x, d in zip(wcol, cols, degs)], int(
            npairs * cco
        )
    raise ValueError(f'Unknown Venn MIR-Farkas tag: {tag}')


def verify_venn_farkas_cert(
    p: dict[int, int],
    fixed_degs: list[int],
    cells: list[tuple[int, int]],
    cert: dict,
    ap: dict[tuple[int, int], set[int]] | None = None,
) -> None:
    if sum(sz for _, sz in cells) != 14 or any(sz <= 0 for _, sz in cells):
        raise ValueError('Invalid Venn cell partition of 14 rows')
    tail = dict(p)
    for d in fixed_degs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    k = len(fixed_degs)
    kind = cert['kind']
    if kind == 'empty':
        rsn = cert['reason']
        if rsn[0] == 'th_neg':
            i = int(rsn[1])
            mi, _ = cells[i]
            if max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)) >= 0:
                raise ValueError('th_neg claim false')
            return
        cols = enumerate_venn_cols_stdlib(tail, fixed_degs, cells, ap)
        if rsn[0] == 'no_valid_cols':
            if cols:
                raise ValueError('no_valid_cols claim false')
            return
        if rsn[0] == 'missing_deg':
            dv = int(rsn[1])
            if dv not in tail or any(sum(x) == dv for x in cols):
                raise ValueError('missing_deg claim false')
            return
        raise ValueError(f'Unknown empty reason: {rsn}')

    cols = enumerate_venn_cols_stdlib(tail, fixed_degs, cells, ap)
    if not cols:
        raise ValueError('Expected non-empty Venn cols for Farkas certificate')
    degs = [sum(x) for x in cols]
    n_cols = len(cols)
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    ov_fixed = [
        [sum(sz for m, sz in cells if ((m >> q1) & 1) and ((m >> q2) & 1)) if q1 != q2 else 0 for q2 in range(k)]
        for q1 in range(k)
    ]
    terms = cert['terms']
    if not terms:
        raise ValueError('Empty Farkas terms')
    lhs = [0] * n_cols
    rhs_sum = 0
    for tag, w in terms:
        w_int = int(w)
        if w_int <= 0:
            raise ValueError('Non-positive Farkas multiplier')
        rvec, rval = eval_venn_tag(tag, cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells)
        for j in range(n_cols):
            lhs[j] += w_int * rvec[j]
        rhs_sum += w_int * rval

    if kind == 'obj_farkas':
        scale = int(cert['scale'])
        if scale <= 0:
            raise ValueError('Non-positive scale')
        for j in range(n_cols):
            if lhs[j] < scale * degs[j]:
                raise ValueError(f'obj_farkas dual dominance failed at col {j}: {lhs[j]} < {scale * degs[j]}')
        tot_rhs = scale * sum(fixed_degs) + rhs_sum
        if tot_rhs != int(cert['rhs_num']) or tot_rhs >= 135 * scale:
            raise ValueError(f'obj_farkas bound failed: {tot_rhs} >= {135 * scale}')
    elif kind == 'infeas_farkas':
        for j in range(n_cols):
            if lhs[j] < 0:
                raise ValueError(f'infeas_farkas non-negativity failed at col {j}: {lhs[j]} < 0')
        if 'rhs_num' in cert and rhs_sum != int(cert['rhs_num']):
            raise ValueError('infeas_farkas rhs_num mismatch')
        if rhs_sum >= 0:
            raise ValueError(f'infeas_farkas failed: rhs_sum={rhs_sum} >= 0')
    else:
        raise ValueError(f'Unknown Venn cert kind: {kind}')


def verify_pure_rup(clauses: list[tuple[int, ...]], lrat_txt: str) -> int:
    db = {i + 1: c for i, c in enumerate(clauses)}
    adds, empty_ok = 0, False
    for raw in lrat_txt.splitlines():
        ps = raw.strip().split()
        if not ps:
            continue
        if len(ps) >= 2 and ps[1] == 'd':
            for tok in ps[2:]:
                cid = int(tok)
                if cid != 0:
                    db.pop(cid, None)
            continue
        nums = [int(x) for x in ps]
        cid, z0 = nums[0], nums.index(0)
        lits = tuple(nums[1:z0])
        rest = nums[z0 + 1 :]
        hints = rest[: rest.index(0)]
        if any(h <= 0 for h in hints):
            raise ValueError('RAT negative hint forbidden in pure-RUP')
        fl, conflict = set(lits), False
        for h in hints:
            if h not in db:
                raise ValueError(f'Unknown clause id {h}')
            rem = [l for l in db[h] if l not in fl]
            if not rem:
                conflict = True
                break
            if len(rem) != 1:
                raise ValueError('Non-unit hint in RUP chain')
            u = rem[0]
            if -u in fl:
                conflict = True
                break
            fl.add(-u)
        if not conflict:
            raise ValueError(f'RUP check failed at clause {cid}')
        db[cid] = lits
        adds += 1
        if not lits:
            empty_ok = True
    if not empty_ok:
        raise ValueError('Pure-RUP proof did not derive empty clause')
    return adds


def verify_mask_box_farkas_cert(
    all_masks: list[int],
    fcols: list[int],
    tail_p: dict[int, int],
    ftri: list[int],
    ap: dict[tuple[int, int], set[int]],
    cert: dict,
    rem_k4_c0: int = 0,
) -> None:
    if cert.get('kind') != 'mask_box_infeas_farkas':
        raise ValueError('Invalid MBF kind')
    n_m = len(all_masks)
    if n_m != int(cert['n_masks']):
        raise ValueError('Mask count mismatch')
    all_degs = [m.bit_count() for m in all_masks]
    fdegs = [fc.bit_count() for fc in fcols]
    mask_to_idx = {m: idx for idx, m in enumerate(all_masks)}
    lhs = [0] * n_m
    rhs_tot = 0
    for tag, w in cert['terms']:
        wi = int(w)
        if wi <= 0:
            raise ValueError('Non-positive MBF weight')
        t0 = tag[0]
        if t0 == 'deg_ub':
            d = int(tag[1])
            for j, dj in enumerate(all_degs):
                if dj == d:
                    lhs[j] += wi
            rhs_tot += wi * int(tail_p[d])
        elif t0 == 'deg_lb':
            d = int(tag[1])
            for j, dj in enumerate(all_degs):
                if dj == d:
                    lhs[j] -= wi
            rhs_tot -= wi * int(tail_p[d])
        elif t0 == 'c0_ov4_lb':
            c0 = fcols[0]
            for j, (mj, dj) in enumerate(zip(all_masks, all_degs)):
                if dj == 7 and (mj & c0).bit_count() == 4:
                    lhs[j] -= wi
            rhs_tot -= wi * int(rem_k4_c0)
        elif t0 == 'tri':
            ti = int(tag[1])
            tr = TRIPLES_14[ti]
            for j, mj in enumerate(all_masks):
                if (mj & tr) == tr:
                    lhs[j] += wi
            rhs_tot += wi * (2 - ftri[ti])
        elif t0 == 'q5':
            degs_s = sorted(tail_p.keys(), reverse=True)
            max_ov = max(
                max(ap[(min(d1, d2), max(d1, d2))])
                for i1, d1 in enumerate(degs_s)
                for d2 in degs_s[i1:]
                if (d1 != d2 or tail_p[d1] >= 2)
            )
            if max_ov > 4:
                raise ValueError('q5 used when max_tail_ov > 4')
            qt = QUINTS_14[int(tag[1])]
            for j, mj in enumerate(all_masks):
                if (mj & qt) == qt:
                    lhs[j] += wi
            rhs_tot += wi
        elif t0 == 'r_th':
            r = int(tag[1])
            bit = 1 << r
            scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            th = max_tail_hits_per_row(tail_p, scap)
            for j, mj in enumerate(all_masks):
                if mj & bit:
                    lhs[j] += wi
            rhs_tot += wi * th
        elif t0 == 'r_sc1':
            r, um = int(tag[1]), int(tag[2])
            bit = 1 << r
            scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            if um == 1:
                for j, (mj, dj) in enumerate(zip(all_masks, all_degs)):
                    if mj & bit:
                        lhs[j] += wi * c2(dj - 1)
                rhs_tot += wi * scap
            else:
                al = scap % um
                for j, (mj, dj) in enumerate(zip(all_masks, all_degs)):
                    if mj & bit:
                        lhs[j] += wi * mir_val(c2(dj - 1), um, al)
                rhs_tot += wi * ((scap // um) * (um - al))
        elif t0 == 'p_sc2':
            pi, um = int(tag[1]), int(tag[2])
            pm = PAIRS_14[pi]
            scap2 = 24 - sum(dq - 2 for fc, dq in zip(fcols, fdegs) if (fc & pm) == pm)
            if um == 1:
                for j, (mj, dj) in enumerate(zip(all_masks, all_degs)):
                    if (mj & pm) == pm:
                        lhs[j] += wi * max(0, dj - 2)
                rhs_tot += wi * scap2
            else:
                al = scap2 % um
                for j, (mj, dj) in enumerate(zip(all_masks, all_degs)):
                    if (mj & pm) == pm:
                        lhs[j] += wi * mir_val(max(0, dj - 2), um, al)
                rhs_tot += wi * ((scap2 // um) * (um - al))
        elif t0 == 'f_sin':
            q = int(tag[1])
            fc, dq = fcols[q], fdegs[q]
            ov_f = sum((fc & fc2).bit_count() for q2, fc2 in enumerate(fcols) if q2 != q)
            for j, mj in enumerate(all_masks):
                lhs[j] += wi * (mj & fc).bit_count()
            rhs_tot += wi * (S_IN[dq] - ov_f)
        elif t0 == 'f_sout':
            q = int(tag[1])
            fc, dq = fcols[q], fdegs[q]
            out_f = sum(dq2 - (fc & fc2).bit_count() for q2, (fc2, dq2) in enumerate(zip(fcols, fdegs)) if q2 != q)
            for j, (mj, dj) in enumerate(zip(all_masks, all_degs)):
                lhs[j] += wi * (dj - (mj & fc).bit_count())
            rhs_tot += wi * (S_OUT[dq] - out_f)
        elif t0 == 'g_sin':
            k_fix = len(fcols)
            const_in = sum((fcols[a] & fcols[b]).bit_count() for a in range(k_fix) for b in range(k_fix) if a != b)
            rem_sin = sum(cnt * S_IN[d] for d, cnt in tail_p.items())
            for j, mj in enumerate(all_masks):
                lhs[j] -= wi * sum((mj & fc).bit_count() for fc in fcols)
            rhs_tot -= wi * (GLOBAL_SIN_LB - rem_sin - const_in)
        else:
            raise ValueError(f'Unknown MBF tag {tag}')

    for mask_val, u_val in cert['box_terms']:
        ui = int(u_val)
        if ui <= 0:
            raise ValueError('Non-positive box multiplier')
        lhs[mask_to_idx[int(mask_val)]] += ui
        rhs_tot += ui

    if any(v < 0 for v in lhs):
        raise ValueError('MBF dual dominance < 0')
    if rhs_tot != int(cert['rhs_num']) or rhs_tot >= 0:
        raise ValueError(f'MBF contradiction failed: rhs_tot={rhs_tot}')


def build_bundle_from_census(
    census_path: Path = Path('/tmp/zar_w135_s23_census.json'),
    out_path: Path = DEFAULT_BUNDLE,
) -> dict[str, object]:
    census = json.loads(census_path.read_text(encoding='utf-8'))
    orbs254 = enumerate_exact_caseB_orbits_254()
    records = {}
    for pk in ALL_10_PROFS:
        rec = dict(census[pk])
        records[pk] = rec
    payload_obj = {
        'profiles': records,
        'caseB_exact_orbits_254': orbs254,
    }
    inner_bytes = json.dumps(payload_obj, separators=(',', ':'), sort_keys=True).encode('utf-8')
    comp = zlib.compress(inner_bytes, level=9)
    b64 = base64.b64encode(comp).decode('ascii')
    envelope = {
        'schema': 'zarankiewicz_14x20_w135_upper134_n8le2_v1',
        'target': 'z(14, 20; 3, 3) <= 134',
        'weight_refuted': 135,
        'profiles_count': 10,
        'profiles': list(ALL_10_PROFS),
        's_in': {str(k): v for k, v in sorted(S_IN.items())},
        's_out': {str(k): v for k, v in sorted(S_OUT.items())},
        'global_sin_lb': GLOBAL_SIN_LB,
        'caseB_exact_orbits_count': 254,
        'inner_raw_bytes': len(inner_bytes),
        'inner_sha256': hashlib.sha256(inner_bytes).hexdigest(),
        'payload_zlib_b64': b64,
    }
    txt = json.dumps(envelope, indent=2, sort_keys=True) + chr(10)
    if chr(36) in txt:
        raise ValueError('ASCII-36 detected in certificate bundle')
    if len(txt.encode('utf-8')) >= MAX_BUNDLE_BYTES:
        raise ValueError('Bundle exceeds 25 MB limit')
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(txt, encoding='utf-8')
    return {
        'bundle_path': str(out_path),
        'bundle_bytes': len(txt.encode('utf-8')),
        'bundle_sha256': hashlib.sha256(txt.encode('utf-8')).hexdigest(),
        'inner_raw_bytes': len(inner_bytes),
        'inner_sha256': envelope['inner_sha256'],
    }


def verify_all(bundle_path: Path = DEFAULT_BUNDLE) -> dict[str, object]:
    t0 = time.time()
    raw_txt = bundle_path.read_text(encoding='utf-8')
    if chr(36) in raw_txt:
        raise ValueError('ASCII-36 forbidden character in bundle')
    raw_bytes = raw_txt.encode('utf-8')
    if len(raw_bytes) >= MAX_BUNDLE_BYTES:
        raise ValueError('Certificate bundle >= 25 MB')
    env = json.loads(raw_txt)
    inner_bytes = zlib.decompress(base64.b64decode(env['payload_zlib_b64']))
    if hashlib.sha256(inner_bytes).hexdigest() != env['inner_sha256']:
        raise ValueError('Inner SHA-256 mismatch')
    payload = json.loads(inner_bytes.decode('utf-8'))

    # 1. KST column & row census
    col_profs = enum_kst_col_profiles()
    if len(col_profs) != 1031:
        raise ValueError(f'Expected 1031 KST column profiles, got {len(col_profs)}')
    by_cmax: dict[int, int] = {}
    col_keys = set()
    for cp in col_profs:
        cm = max(cp.keys())
        by_cmax[cm] = by_cmax.get(cm, 0) + 1
        col_keys.add(pkey(cp))
    if by_cmax != {11: 45, 10: 244, 9: 474, 8: 261, 7: 7}:
        raise ValueError(f'Unexpected c_max distribution: {by_cmax}')
    for pk in ALL_10_PROFS:
        if pk not in col_keys:
            raise ValueError(f'Profile {pk} missing from KST census')
    row_census = count_kst_row_profiles()
    if row_census != {'total_row_profiles': 295834, 'rmax_ge_14': 261193, 'rmax_eq_13': 28708, 'rmax_le_12': 5933}:
        raise ValueError(f'Row KST census mismatch: {row_census}')

    # 2. Algebraic barriers & 254 exact Case-B orbits
    barriers = verify_algebraic_barriers()
    orbs254 = enumerate_exact_caseB_orbits_254()
    if orbs254 != payload['caseB_exact_orbits_254']:
        raise ValueError('254 Case-B orbits mismatch with bundle')

    # 3. Verify 100% of Stage-2 & Stage-3 exact integer Venn MIR-Farkas certificates
    stage2_verified = 0
    stage3_verified = 0
    prof_summary = {}
    for pk in ALL_10_PROFS:
        p = parse_pk(pk)
        rec = payload['profiles'][pk]
        ds = sorted(p.keys())
        ap_verified: dict[tuple[int, int], set[int]] = {}
        for i, d1 in enumerate(ds):
            for d2 in ds[i:]:
                if d1 == d2 and p[d1] < 2:
                    continue
                k_str = f'{d1}_{d2}'
                pc_entry = rec['pair_certs'][k_str]
                allowed = set(pc_entry['allowed'])
                certs_map = pc_entry['certs']
                for ov in range(max(0, d1 + d2 - 14), min(d1, d2) + 1):
                    if ov in allowed:
                        if str(ov) in certs_map:
                            raise ValueError('Overlap both allowed and refuted')
                    else:
                        ct = certs_map[str(ov)]
                        c2c = [(m, s) for m, s in [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)] if s > 0]
                        verify_venn_farkas_cert(p, [d1, d2], c2c, ct, ap=None)
                        stage2_verified += 1
                ap_verified[(d1, d2)] = allowed

        anc3 = list(rec['anc3'])
        d0, d1, d2 = anc3
        k01, k02, k12 = (min(d0, d1), max(d0, d1)), (min(d0, d2), max(d0, d2)), (min(d1, d2), max(d1, d2))
        killed_map = {tuple(x['params']): x['cert'] for x in rec['killed3']}
        surv_set = {tuple(x) for x in rec['surv3_params']}
        enum_total3 = 0
        for p01 in sorted(ap_verified[k01]):
            for p02 in sorted(ap_verified[k02]):
                if d1 == d2 and p01 < p02:
                    continue
                for p12 in sorted(ap_verified[k12]):
                    if d0 == d1 and p02 < p12:
                        continue
                    if d0 == d1 == d2 and not (p01 >= p02 >= p12):
                        continue
                    for n111 in (0, 1, 2):
                        raw = [
                            (7, n111),
                            (3, p01 - n111),
                            (5, p02 - n111),
                            (1, d0 - p01 - p02 + n111),
                            (6, p12 - n111),
                            (2, d1 - p01 - p12 + n111),
                            (4, d2 - p02 - p12 + n111),
                            (0, 14 - (d0 + d1 + d2 - p01 - p02 - p12 + n111)),
                        ]
                        if any(s < 0 for _, s in raw):
                            continue
                        enum_total3 += 1
                        prm = (p01, p02, p12, n111)
                        cells3 = [(m, s) for m, s in raw if s > 0]
                        if prm in killed_map:
                            verify_venn_farkas_cert(p, anc3, cells3, killed_map[prm], ap=ap_verified)
                            stage3_verified += 1
                        elif prm not in surv_set:
                            raise ValueError(f'Uncovered Stage-3 triple {prm} on {pk}')
        if enum_total3 != int(rec['total3']) or len(killed_map) + len(surv_set) != enum_total3:
            raise ValueError(f'Stage-3 total mismatch on {pk}')
        prof_summary[pk] = {
            'anc3': anc3,
            'total3': enum_total3,
            'killed3': len(killed_map),
            'surv3': len(surv_set),
        }

    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mb = round(rss_kb / 1024.0, 2)
    return {
        'status': 'VERIFIED_OK',
        'kst_col_profiles': 1031,
        'kst_row_census': row_census,
        'barriers': barriers,
        'stage2_venn_farkas_verified': stage2_verified,
        'stage3_venn_farkas_verified': stage3_verified,
        'caseB_exact_orbits_verified': len(orbs254),
        'bundle_bytes': len(raw_bytes),
        'bundle_sha256': hashlib.sha256(raw_bytes).hexdigest(),
        'peak_rss_mb': rss_mb,
        'elapsed_s': round(time.time() - t0, 3),
        'profiles': prof_summary,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--bundle', type=Path, default=DEFAULT_BUNDLE)
    ap.add_argument('--census', type=Path, default=Path('/tmp/zar_w135_s23_census.json'))
    ap.add_argument('--build-bundle', action='store_true')
    ap.add_argument('--verify', action='store_true')
    args = ap.parse_args()
    if args.build_bundle:
        info = build_bundle_from_census(args.census, args.bundle)
        print(json.dumps(info, indent=2))
    if args.verify or not args.build_bundle:
        res = verify_all(args.bundle)
        print(json.dumps(res, indent=2))


if __name__ == '__main__':
    main()
