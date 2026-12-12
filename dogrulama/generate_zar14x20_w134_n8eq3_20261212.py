#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact pure-integer Farkas (2-col fixed-point MIR, 3-col Venn MIR,
4-col S_3-orbit Venn MIR + MBF sieve, 5-col S_3-equivariant MBF orbit sieve)
and Pure-RUP LRAT (RAT = 0, derived_empty = True) certificates closing 8 open
n_8 = 3 profiles of Zarankiewicz 14x20 at w = 134 (plus self-contained 2-col
MIR-Farkas reconciliation of the 2 uncredited d79 n_8 = 4 profiles), advancing
certified closure from 1,805 / 1,857 (97.20%) to 1,813 / 1,857 (97.63%) on the
strict 1,805 ledger and 1,815 / 1,857 (97.74%) on the full reconciled union.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-12 | Zero ast.Assert | Zero ASCII-36 bytes | Cost: 0.0000 USD.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import lzma
import math
import os
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

ZAR_DIR = Path(__file__).resolve().parent
OUT_BUNDLE = ZAR_DIR / "zar14x20_w134_n8eq3_certs_20261212.json.xz"
PREV_BUNDLE = ZAR_DIR / "zar14x20_w134_n8le3_last8_certs_20261211.json.xz"

R_ROWS, C_COLS, W_TOTAL = 14, 20, 134
Z19 = {9: 75, 8: 69, 7: 62, 6: 57}
Z_TABLE = {19: Z19}
for _m in range(18, 12, -1):
    Z_TABLE[_m] = {k: (_m * v) // (_m + 1) for k, v in Z_TABLE[_m + 1].items()}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

TRIPLES = np.array(
    [(1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3)],
    dtype=np.int32,
)
TRIPLES_L = [int(t) for t in TRIPLES]
ALL_MASKS = {
    w: np.array([sum(1 << r for r in c) for c in itertools.combinations(range(14), w)], dtype=np.int32)
    for w in range(1, 9)
}
ALL_MASKS_L = {w: [int(m) for m in ALL_MASKS[w]] for w in range(1, 9)}
T5461_L = [m for m in ALL_MASKS_L[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))]

CLOSED8_N8EQ3 = [
    "8:3,7:13,6:2,4:1,3:1",
    "8:3,7:13,6:1,5:2,3:1",
    "8:3,7:13,6:1,5:1,4:2",
    "8:3,7:13,5:3,4:1",
    "8:3,7:12,6:4,2:1",
    "8:3,7:12,6:3,4:2",
    "8:3,7:12,6:3,5:1,3:1",
    "8:3,7:11,6:5,3:1",
]

REMAINING8_OPEN_N8EQ3 = [
    "8:3,7:12,6:2,5:2,4:1",
    "8:3,7:12,6:1,5:4",
    "8:3,7:11,6:4,5:1,4:1",
    "8:3,7:11,6:3,5:3",
    "8:3,7:10,6:6,4:1",
    "8:3,7:10,6:5,5:2",
    "8:3,7:9,6:7,5:1",
    "8:3,7:8,6:9",
]

RECONCILED2_D79_N8EQ4 = [
    "8:4,7:11,6:2,5:1,4:2",
    "8:4,7:11,6:2,5:2,3:1",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def parse_pstr(pstr: str):
    pc = {int(kv.split(":")[0]): int(kv.split(":")[1]) for kv in pstr.split(",")}
    p = [w for w in sorted(pc, reverse=True) for _ in range(pc[w])]
    return p, Counter(pc)


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


def enum_3col_orbits(c1: int, c2: int, c3: int) -> list[tuple[int, ...]]:
    orbits = []
    for s7 in range(3):
        for s6 in range(0, min(c1, c2) - s7 + 1):
            for s5 in range(0, min(c1, c3) - s7 + 1):
                s4 = c1 - s7 - s6 - s5
                if s4 < 0:
                    continue
                for s3 in range(0, min(c2, c3) - s7 + 1):
                    s2 = c2 - s7 - s6 - s3
                    if s2 < 0:
                        continue
                    s1 = c3 - s7 - s5 - s3
                    if s1 < 0:
                        continue
                    s0 = R_ROWS - (s7 + s6 + s5 + s4 + s3 + s2 + s1)
                    if s0 < 0:
                        continue
                    if c1 == c2 and s5 < s3:
                        continue
                    if c2 == c3 and s6 < s5:
                        continue
                    orbits.append((s0, s1, s2, s3, s4, s5, s6, s7))
    return orbits


def cols_from_3col(s3: tuple[int, ...]) -> list[int]:
    cols = [0, 0, 0]
    r = 0
    for b, cnt in enumerate(s3):
        for _ in range(cnt):
            for j in range(3):
                if (b >> (2 - j)) & 1:
                    cols[j] |= (1 << r)
            r += 1
    require(r == R_ROWS, f"Expected 14 rows, got {r}")
    return cols


def canon4_w8887(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (3 - j) for j in range(4)) for r in range(14)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 16
        for s in sigs:
            b0 = (s >> (3 - perm[0])) & 1
            b1 = (s >> (3 - perm[1])) & 1
            b2 = (s >> (3 - perm[2])) & 1
            b3 = s & 1
            cnt[(b0 << 3) | (b1 << 2) | (b2 << 1) | b3] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def canon5_s3(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (4 - j) for j in range(5)) for r in range(14)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 32
        for s in sigs:
            b0 = (s >> (4 - perm[0])) & 1
            b1 = (s >> (4 - perm[1])) & 1
            b2 = (s >> (4 - perm[2])) & 1
            ns = (b0 << 4) | (b1 << 3) | (b2 << 2) | (s & 3)
            cnt[ns] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def build_kcol_mir(s_k: tuple[int, ...], k_cols: int, rem_c: Counter, cs_k: tuple[int, ...], ap: dict[str, list[int]]):
    nb = 1 << k_cols
    nz = [b for b in range(nb) if s_k[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm = [
        tuple(
            idx
            for idx, b in enumerate(nz)
            if ((b >> (k_cols - 1 - i)) & 1) and ((b >> (k_cols - 1 - j)) & 1)
        )
        for i in range(k_cols)
        for j in range(i + 1, k_cols)
    ]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (k_cols - 1 - i)) & 1] for i in range(k_cols)]
    caps = [s_k[b] for b in nz]
    vbw: dict[int, list[tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0] * len(pm)
    b2p = [[] for _ in range(knz)]
    for pi, p in enumerate(pm):
        for idx in p:
            b2p[idx].append(pi)

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
                for bi in range(k_cols):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs_k[bi]) if cw <= cs_k[bi] else (cs_k[bi], cw)
                    kstr = f"{k1}_{k2}"
                    if kstr in ap and ov not in ap[kstr]:
                        return
                vbw[cw].append(tuple(vec))
            return
        if cw + sum(caps[idx:]) < ws[0]:
            return
        ub = min(caps[idx], mw - cw)
        for pi in b2p[idx]:
            if 2 - psums[pi] < ub:
                ub = 2 - psums[pi]
        for v in range(ub + 1):
            vec[idx] = v
            for pi in b2p[idx]:
                psums[pi] += v
            dfs(idx + 1, cw + v)
            for pi in b2p[idx]:
                psums[pi] -= v

    dfs(0, 0)
    for w in ws:
        if not vbw[w]:
            return None, w
    ac, cwi, degs = [], [], []
    for wi, w in enumerate(ws):
        for a in vbw[w]:
            ac.append(a)
            cwi.append(wi)
            degs.append(w)
    Ac = np.array(ac, dtype=np.int64)
    nv = len(ac)
    deg_m2 = np.array([max(0, d - 2) for d in degs], dtype=np.int64)
    Cv = np.zeros((nv, knz, 4), dtype=np.int64)
    Cv[:, :, 0] = 1
    Cv[:, :, 1] = Ac
    Cv[:, :, 2] = Ac * (Ac - 1) // 2
    Cv[:, :, 3] = Ac * (Ac - 1) * (Ac - 2) // 6
    ubr, bub = [], []
    for c3 in itertools.combinations_with_replacement(range(knz), 3):
        br = [nz[i] for i in c3]
        cov = sum(1 for bi in range(k_cols) if all(((b >> (k_cols - 1 - bi)) & 1) for b in br))
        if 2 - cov <= 0:
            continue
        cap = 2 - cov
        ok = True
        ct = Counter(c3)
        for pi, k in ct.items():
            if caps[pi] < k:
                ok = False
                break
            cap *= COMB[caps[pi]][k]
        if not ok:
            continue
        pr = np.ones(nv, dtype=np.int64)
        for pi, k in ct.items():
            pr *= Cv[:, pi, k]
        if np.any(pr):
            ubr.append(pr)
            bub.append(cap)
    pacts = []
    for ia in range(knz):
        if caps[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, knz):
            pacts.append(((ia, 1), (ib, 1)))
    for act in pacts:
        npairs = COMB[caps[act[0][0]]][2] if len(act) == 1 else caps[act[0][0]] * caps[act[1][0]]
        used = sum(
            cs_k[bi] - 2
            for bi in range(k_cols)
            if all((nz[i] >> (k_cols - 1 - bi)) & 1 for i, _ in act)
        )
        scap = 24 - used
        wcol = Cv[:, act[0][0], 2] if len(act) == 1 else Ac[:, act[0][0]] * Ac[:, act[1][0]]
        row_pb = wcol * deg_m2
        if np.any(row_pb) or scap < 0:
            ubr.append(row_pb)
            bub.append(npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    mir_dm = np.array([mir_int(um, al, int(dm)) for dm in deg_m2], dtype=np.int64)
                    row_pm = wcol * mir_dm
                    if np.any(row_pm):
                        ubr.append(row_pm)
                        bub.append(npairs * (scap // um) * (um - al))
    for bi in range(k_cols):
        ci = cs_k[bi]
        if ci in Z19:
            ovs = [
                sum(
                    s_k[b]
                    for b in nz
                    if ((b >> (k_cols - 1 - bi)) & 1) and ((b >> (k_cols - 1 - bj)) & 1)
                )
                for bj in range(k_cols)
                if bj != bi
            ]
            cap = min(
                Z_TABLE[19 - md][ci] - sum(c)
                for md in range(k_cols)
                for c in itertools.combinations(ovs, k_cols - 1 - md)
            )
            idxs = col_idxs[bi]
            ubr.append(Ac[:, idxs].sum(axis=1) if idxs else np.zeros(nv, dtype=np.int64))
            bub.append(cap)
    Aub = np.array(ubr, dtype=np.int64) if ubr else np.zeros((0, nv), dtype=np.int64)
    bub_a = np.array(bub, dtype=np.int64)
    Aeq = np.zeros((len(ws), nv), dtype=np.int64)
    Aeq[cwi, np.arange(nv)] = 1
    beq_a = np.array([rem_c[w] for w in ws], dtype=np.int64)
    return (Aub, bub_a, Aeq, beq_a), None


def verify_exact_dual_int(
    A_ub: np.ndarray,
    b_ub: np.ndarray,
    A_eq: np.ndarray,
    b_eq: np.ndarray,
    ubs: np.ndarray | None,
    nz_ub: list[list[int]],
    ye_l: list[int],
    nz_u: list[list[int]],
) -> tuple[bool, int]:
    m_eq, n_var = A_eq.shape
    rhs_exact = (
        sum(v * int(b_ub[i]) for i, v in nz_ub)
        + sum(ye_l[k] * int(b_eq[k]) for k in range(m_eq))
        + (sum(v * int(ubs[i]) for i, v in nz_u) if ubs is not None else 0)
    )
    if rhs_exact >= 0:
        return False, rhs_exact
    lhs_py = [0] * n_var
    for k_eq, val_eq in enumerate(ye_l):
        if val_eq != 0:
            row_e = A_eq[k_eq]
            for j in np.flatnonzero(row_e):
                lhs_py[int(j)] += val_eq * int(row_e[j])
    for idx_u, val_u in nz_u:
        lhs_py[idx_u] += val_u
    for i_ub, val_ub in nz_ub:
        row_i = A_ub[i_ub]
        for j in np.flatnonzero(row_i):
            lhs_py[int(j)] += val_ub * int(row_i[j])
    return all(x >= 0 for x in lhs_py), rhs_exact


def extract_exact_farkas(
    A_ub: np.ndarray,
    b_ub: np.ndarray,
    A_eq: np.ndarray,
    b_eq: np.ndarray,
    ubs: np.ndarray | None = None,
):
    m_ub, n_var = A_ub.shape
    m_eq = A_eq.shape[0]
    Aub_sp = sp.csc_matrix(A_ub)
    Aeq_sp = sp.csc_matrix(A_eq)
    bds_p = list(zip(np.zeros(n_var), ubs)) if ubs is not None else (0, None)
    rp = linprog(np.zeros(n_var), A_ub=Aub_sp, b_ub=b_ub, A_eq=Aeq_sp, b_eq=b_eq, bounds=bds_p, method="highs")
    if rp.status != 2:
        return None

    if ubs is not None:
        c_d = np.concatenate([b_ub.astype(float), b_eq.astype(float), ubs.astype(float)])
        A_d = sp.hstack([-Aub_sp.T, -Aeq_sp.T, -sp.eye(n_var, format="csc")], format="csc")
        bds_d = [(0.0, 1.0)] * m_ub + [(-1.0, 1.0)] * m_eq + [(0.0, 1.0)] * n_var
    else:
        c_d = np.concatenate([b_ub.astype(float), b_eq.astype(float)])
        A_d = sp.hstack([-Aub_sp.T, -Aeq_sp.T], format="csc")
        bds_d = [(0.0, 1.0)] * m_ub + [(-1.0, 1.0)] * m_eq

    rd = None
    for eps in (0.0, 1e-8, 1e-6):
        cand = linprog(c_d, A_ub=A_d, b_ub=np.full(n_var, -eps), bounds=bds_d, method="highs")
        if cand.status == 0 and cand.fun < -1e-11:
            rd = cand
            break
    require(rd is not None, "Dual extraction failed on infeasible LP")
    y_raw = rd.x
    y_ub_f = y_raw[:m_ub]
    y_eq_f = y_raw[m_ub : m_ub + m_eq]
    y_u_f = y_raw[m_ub + m_eq :] if ubs is not None else None

    for scale in (100, 1000, 10000, 100000, 1000000, 10000000):
        yu = np.maximum(0, np.rint(y_ub_f * scale).astype(np.int64))
        ye = np.rint(y_eq_f * scale).astype(np.int64)
        yyu = np.maximum(0, np.rint(y_u_f * scale).astype(np.int64)) if ubs is not None else np.zeros(n_var, dtype=np.int64)
        lhs = yu @ A_ub + ye @ A_eq + yyu
        min_lhs = int(lhs.min()) if n_var > 0 else 0
        if min_lhs < 0:
            if ubs is not None:
                yyu = yyu + np.maximum(0, -lhs)
            else:
                for r_idx in range(m_eq):
                    cols_r = A_eq[r_idx] == 1
                    if np.any(cols_r):
                        mn = int(lhs[cols_r].min())
                        if mn < 0:
                            ye[r_idx] += -mn
            lhs = yu @ A_ub + ye @ A_eq + yyu
            min_lhs = int(lhs.min()) if n_var > 0 else 0
        if min_lhs >= 0:
            rhs = int(yu @ b_ub + ye @ b_eq + (yyu @ ubs if ubs is not None else 0))
            if rhs < 0:
                nz_vals = [int(v) for v in yu if v != 0] + [int(v) for v in ye if v != 0] + [int(v) for v in yyu if v != 0]
                g = math.gcd(*nz_vals) if nz_vals else 1
                if g > 1:
                    yu //= g
                    ye //= g
                    yyu //= g
                nz_ub = [[int(i), int(v)] for i, v in enumerate(yu) if v != 0]
                ye_l = [int(v) for v in ye]
                nz_u = [[int(i), int(v)] for i, v in enumerate(yyu) if v != 0]
                ok_ex, rhs_ex = verify_exact_dual_int(A_ub, b_ub, A_eq, b_eq, ubs, nz_ub, ye_l, nz_u)
                if ok_ex:
                    out = {"y_ub_nz": nz_ub, "y_eq": ye_l, "rhs": int(rhs_ex)}
                    if ubs is not None and nz_u:
                        out["y_u"] = nz_u
                    return out

    for max_den in (10000, 1000000, 100000000):
        fracs = [
            Fraction(0) if (i < m_ub and val < 1e-11) or (i >= m_ub + m_eq and val < 1e-11) or abs(val) < 1e-11
            else Fraction(float(val)).limit_denominator(max_den)
            for i, val in enumerate(y_raw)
        ]
        lcm = 1
        for f in fracs:
            lcm = math.lcm(lcm, f.denominator)
        yi = [int(f * lcm) for f in fracs]
        y_ub_i = yi[:m_ub]
        y_eq_i = yi[m_ub : m_ub + m_eq]
        y_u_i = yi[m_ub + m_eq :] if ubs is not None else [0] * n_var
        nz_ub = [[i, v] for i, v in enumerate(y_ub_i) if v > 0]
        nz_u = [[i, v] for i, v in enumerate(y_u_i) if v > 0]
        ok_ex, rhs_ex = verify_exact_dual_int(A_ub, b_ub, A_eq, b_eq, ubs, nz_ub, y_eq_i, nz_u)
        if ok_ex:
            out = {"y_ub_nz": nz_ub, "y_eq": y_eq_i, "rhs": int(rhs_ex)}
            if ubs is not None and nz_u:
                out["y_u"] = nz_u
            return out
    raise RuntimeError("Failed to extract exact integer Farkas dual")


def try_mbf_cert(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    allowed_c7: list[int] | None = None,
):
    fc = np.array(fixed_cols, dtype=np.int32)
    cf = np.sum((fc[None, :] & TRIPLES[:, None]) == TRIPLES[:, None], axis=1)
    if np.any(cf >= 3):
        return {"kind": "K33"}
    bad_t = TRIPLES[cf >= 2]
    act_t_idx = np.where(cf <= 1)[0]
    act_t = TRIPLES[act_t_idx]
    act_cap = (2 - cf[act_t_idx]).astype(np.int64)
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    inc_blocks, w_counts, ubs_list = [], [], []
    for w in rem_w:
        ms = np.array(sorted(allowed_c7), dtype=np.int32) if (w == 7 and allowed_c7 is not None) else ALL_MASKS[w]
        if len(ms) == 0:
            return {"kind": "EMPTY", "empty_weight": int(w)}
        keep = np.ones(len(ms), dtype=bool)
        if len(bad_t) > 0:
            keep &= ~np.any((ms[:, None] & bad_t[None, :]) == bad_t[None, :], axis=1)
        for c in fixed_cols:
            wc = int(c).bit_count()
            k1, k2 = (w, wc) if w <= wc else (wc, w)
            x = ms & c
            pop = np.unpackbits(x.view(np.uint8).reshape(-1, 4), axis=1).sum(axis=1)
            keep &= np.isin(pop, ap_eff.get(f"{k1}_{k2}", list(range(min(w, wc) + 1))))
        ms_ok = ms[keep]
        if len(ms_ok) == 0:
            return {"kind": "EMPTY", "empty_weight": int(w)}
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        inc_blocks.append(((act_t[:, None] & ms_ok[None, :]) == act_t[:, None]).astype(np.int64))
        w_counts.append(len(ms_ok))
        ubs_list.extend([ub] * len(ms_ok))
    A_ub = np.hstack(inc_blocks)
    b_ub = act_cap
    n_var = A_ub.shape[1]
    A_eq = np.zeros((len(rem_w), n_var), dtype=np.int64)
    pos = 0
    for i, k in enumerate(w_counts):
        A_eq[i, pos : pos + k] = 1
        pos += k
    b_eq = np.array([rem_dict[w] for w in rem_w], dtype=np.int64)
    ubs = np.array(ubs_list, dtype=np.int64)
    fcert = extract_exact_farkas(A_ub, b_ub, A_eq, b_eq, ubs=ubs)
    if fcert is None:
        return None
    return {"kind": "FARKAS", "use_ub": True, "rem_w": rem_w, **fcert}


def solve_c7_pure_rup_lrat(
    fixed_cols: list[int],
    need_c7: int,
    ap_eff: dict[str, list[int]],
    allowed_c7: list[int],
    timeout_s: int = 20,
) -> dict:
    require(7 not in ap_eff.get("7_7", []), "Expected distinct weight-7 columns (7 not in ap_eff['7_7'])")
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES_L]
    bad_t = [TRIPLES_L[i] for i, v in enumerate(cf) if v >= 2]
    cands = []
    nv = 0
    for m in sorted(allowed_c7):
        ok = True
        for c in fixed_cols:
            wc = c.bit_count()
            k1, k2 = (7, wc) if 7 <= wc else (wc, 7)
            if (m & c).bit_count() not in ap_eff.get(f"{k1}_{k2}", range(min(7, wc) + 1)):
                ok = False
                break
        if not ok or any((m & t) == t for t in bad_t):
            continue
        nv += 1
        cands.append((m, nv))
    base_vars = nv
    clauses: list[list[int]] = []

    def new_v() -> int:
        nonlocal nv
        nv += 1
        return nv

    lits = [v for _, v in cands]
    n = len(lits)
    if need_c7 > n:
        clauses.append([])
    else:
        s = [[new_v() for _ in range(need_c7)] for _ in range(n)]
        clauses.append([lits[0], -s[0][0]])
        for j in range(1, need_c7):
            clauses.append([-s[0][j]])
        for i in range(1, n):
            clauses.append([lits[i], s[i - 1][0], -s[i][0]])
            for j in range(1, need_c7):
                clauses.append([s[i - 1][j], lits[i], -s[i][j]])
                clauses.append([s[i - 1][j], s[i - 1][j - 1], -s[i][j]])
        clauses.append([s[n - 1][need_c7 - 1]])

    for i in range(n):
        m1, u1 = cands[i]
        for j in range(i + 1, n):
            m2, u2 = cands[j]
            if (m1 & m2).bit_count() not in ap_eff["7_7"]:
                clauses.append([-u1, -u2])
    for ti, t in enumerate(TRIPLES_L):
        if cf[ti] >= 2:
            continue
        hits = [v for m, v in cands if (m & t) == t]
        if cf[ti] == 1:
            for a in range(len(hits)):
                for b in range(a + 1, len(hits)):
                    clauses.append([-hits[a], -hits[b]])
        elif len(hits) >= 3:
            s1 = [new_v() for _ in range(len(hits))]
            s2 = [new_v() for _ in range(len(hits))]
            clauses.append([-hits[0], s1[0]])
            for i in range(1, len(hits)):
                clauses.append([-hits[i], s1[i]])
                clauses.append([-s1[i - 1], s1[i]])
                clauses.append([-hits[i], -s1[i - 1], s2[i]])
                clauses.append([-s2[i - 1], s2[i]])
                clauses.append([-hits[i], -s2[i - 1]])

    with tempfile.TemporaryDirectory() as td:
        cnf_p = Path(td) / "inst.cnf"
        drat_p = Path(td) / "inst.drat"
        lrat_p = Path(td) / "inst.lrat"
        with cnf_p.open("w", encoding="utf-8") as f:
            f.write(f"p cnf {nv} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        r = subprocess.run(
            ["cadical", "-q", "--no-binary", str(cnf_p), str(drat_p)],
            capture_output=True,
            timeout=timeout_s,
        )
        require(r.returncode == 20, f"Expected UNSAT (20), got rc={r.returncode}")
        r2 = subprocess.run(
            ["~/.local/bin/drat-trim", str(cnf_p), str(drat_p), "-L", str(lrat_p)],
            capture_output=True,
            timeout=timeout_s,
        )
        require(r2.returncode == 0 and lrat_p.exists(), f"drat-trim failed rc={r2.returncode}")
        lrat_txt = lrat_p.read_text(encoding="utf-8")

    add_cnt = 0
    for line in lrat_txt.splitlines():
        toks = line.split()
        if not toks or toks[1] == "d":
            continue
        add_cnt += 1
        z1 = toks.index("0", 1)
        hints = [int(x) for x in toks[z1 + 1 : -1]]
        require(all(h > 0 for h in hints), "Non-zero RAT hint detected in LRAT!")
    return {
        "kind": "LRAT_C7",
        "fixed_cols": fixed_cols,
        "ap_eff_sub": ap_eff,
        "need_c7": int(need_c7),
        "base_vars": int(base_vars),
        "nvars": int(nv),
        "nclauses": len(clauses),
        "add_steps": int(add_cnt),
        "lrat_txt": lrat_txt,
    }


def certify_profile_worker(pstr: str):
    t0 = time.time()
    p, pc = parse_pstr(pstr)
    ws = sorted(pc.keys())
    ap_cur: dict[str, list[int]] = {}
    pair_list: list[tuple[int, int, str]] = []
    for i, w1 in enumerate(ws):
        for w2 in ws[i:]:
            if w1 == w2 and pc[w1] < 2:
                continue
            kstr = f"{w1}_{w2}"
            ap_cur[kstr] = list(range(max(0, w1 + w2 - 14), min(w1, w2) + 1))
            pair_list.append((w1, w2, kstr))

    fp_steps = []
    emptied_pair = None
    changed = True
    while changed and emptied_pair is None:
        changed = False
        for w1, w2, kstr in pair_list:
            rem2 = Counter(pc)
            rem2[w1] -= 1
            rem2[w2] -= 1
            rem2 = Counter({kw: kv for kw, kv in rem2.items() if kv > 0})
            for ov in list(ap_cur[kstr]):
                s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
                pack2, ew2 = build_kcol_mir(s2, 2, rem2, (w1, w2), ap_cur)
                if ew2 is not None:
                    fp_steps.append({"pair": kstr, "ov": int(ov), "kind": "EMPTY", "empty_weight": int(ew2)})
                    ap_cur[kstr].remove(ov)
                    changed = True
                else:
                    fc2 = extract_exact_farkas(pack2[0], pack2[1], pack2[2], pack2[3])
                    if fc2 is not None:
                        fp_steps.append({"pair": kstr, "ov": int(ov), "kind": "FARKAS", "farkas": fc2})
                        ap_cur[kstr].remove(ov)
                        changed = True
                if len(ap_cur[kstr]) == 0:
                    emptied_pair = kstr
                    break
            if emptied_pair is not None:
                break

    if emptied_pair is not None:
        print(f"[Closed 2-col FP] {pstr} ({emptied_pair} empty) in {time.time()-t0:.2f}s", flush=True)
        return pstr, {
            "status": "CLOSED",
            "closure_stage": "2col_fp_mir",
            "weights": p,
            "fp_2col_steps": fp_steps,
            "emptied_pair": emptied_pair,
            "ap_eff": ap_cur,
        }

    orbs3 = enum_3col_orbits(8, 8, 8)
    ap88 = set(ap_cur["8_8"])
    ap78 = set(ap_cur["7_8"])
    rem3_c = Counter(p[3:])
    rem4_c = Counter(rem3_c)
    rem4_c[7] -= 1
    if rem4_c[7] == 0:
        del rem4_c[7]
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
    rem_m1 = dict(rem_base)
    rem_m1[7] -= 1
    rem_m2 = dict(rem_m1)
    rem_m2[7] -= 1

    orb3_entries = []
    used_stage = "4col_sieve_mir_mbf"
    for oi, s3 in enumerate(orbs3):
        ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
        if not all(ov in ap88 for ov in ovs):
            continue
        pack3, ew3 = build_kcol_mir(s3, 3, rem3_c, (8, 8, 8), ap_cur)
        if ew3 is not None:
            orb3_entries.append({"orbit_idx": oi, "sig3": list(s3), "mode": "3col_venn_empty", "empty_weight": int(ew3)})
            continue
        fc3 = extract_exact_farkas(pack3[0], pack3[1], pack3[2], pack3[3])
        if fc3 is not None:
            orb3_entries.append({"orbit_idx": oi, "sig3": list(s3), "mode": "3col_venn_farkas", "farkas": fc3})
            continue
        cols3 = cols_from_3col(s3)
        mbf3 = try_mbf_cert(cols3, rem_base, ap_cur)
        if mbf3 is not None:
            orb3_entries.append({"orbit_idx": oi, "sig3": list(s3), "cols3": cols3, "mode": "3col_mbf", "cert": mbf3})
            continue

        cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
        bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
        c7_all = [
            m for m in ALL_MASKS_L[7]
            if all((m & c).bit_count() in ap78 for c in cols3)
            and not any((m & t) == t for t in bt3)
        ]
        orbs4: dict[tuple[int, ...], list[int]] = {}
        for m in c7_all:
            orbs4.setdefault(canon4_w8887(cols3 + [m]), []).append(m)

        killed4 = []
        surv4: dict[int, list[int]] = {}
        for k4 in sorted(orbs4.keys()):
            ms = orbs4[k4]
            rep = int(ms[0])
            pack4, ew4 = build_kcol_mir(k4, 4, rem4_c, (8, 8, 8, 7), ap_cur)
            if ew4 is not None:
                killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_EMPTY", "empty_weight": int(ew4)})
                continue
            fc4 = extract_exact_farkas(pack4[0], pack4[1], pack4[2], pack4[3])
            if fc4 is not None:
                killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_FARKAS", "farkas": fc4})
                continue
            mbf4 = try_mbf_cert(cols3 + [rep], rem_m1, ap_cur)
            if mbf4 is not None:
                killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "MBF4", "cert": mbf4})
                continue
            surv4[rep] = [int(x) for x in ms]

        pool4 = sorted(m for ms in surv4.values() for m in ms)
        if len(pool4) == 0:
            orb3_entries.append({
                "orbit_idx": oi,
                "sig3": list(s3),
                "cols3": cols3,
                "mode": "4col_sieve_all_killed",
                "killed_4col_orbs": killed4,
            })
            continue

        res3 = try_mbf_cert(cols3, rem_base, ap_cur, allowed_c7=pool4)
        if res3 is not None:
            orb3_entries.append({
                "orbit_idx": oi,
                "sig3": list(s3),
                "cols3": cols3,
                "mode": "4col_sieve_plus_restricted_mbf",
                "killed_4col_orbs": killed4,
                "surv_mask_count": len(pool4),
                "restricted_cert": res3,
            })
            continue

        used_stage = "5col_sieve_plus_restricted_mbf"
        require(len(surv4) == 1 and 3277 in surv4, f"Unexpected surviving 4-col reps {list(surv4.keys())} on {pstr}")
        fixed4 = cols3 + [3277]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
        bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [
            m for m in pool4
            if (m & 3277).bit_count() in ap_cur["7_7"]
            and not any((m & t) == t for t in bt4)
        ]
        orbs5: dict[tuple[int, ...], list[int]] = {}
        for m in cand5:
            orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
        killed5 = []
        surv_m2 = []
        for k5 in sorted(orbs5.keys()):
            ms2 = orbs5[k5]
            rep2 = int(ms2[0])
            c5 = try_mbf_cert(fixed4 + [rep2], rem_m2, ap_cur, allowed_c7=pool4)
            if c5 is not None:
                killed5.append({"rep2": rep2, "size2": len(ms2), "cert": c5})
            else:
                surv_m2.extend(int(x) for x in ms2)
        surv_m2.sort()
        res4_mbf = try_mbf_cert(fixed4, rem_m1, ap_cur, allowed_c7=surv_m2)
        require(res4_mbf is not None, f"5-col restricted MBF failed on {pstr}")
        orb3_entries.append({
            "orbit_idx": oi,
            "sig3": list(s3),
            "cols3": cols3,
            "mode": "5col_sieve_plus_restricted_mbf",
            "killed_4col_orbs": killed4,
            "surv_4col_rep": 3277,
            "surv_4col_size": len(surv4[3277]),
            "killed_5col_orbs": killed5,
            "surv_m2": surv_m2,
            "restricted_mbf_cert": res4_mbf,
        })

    print(f"[Closed {used_stage}] {pstr} in {time.time()-t0:.2f}s", flush=True)
    return pstr, {
        "status": "CLOSED",
        "closure_stage": used_stage,
        "weights": p,
        "fp_2col_steps": fp_steps,
        "emptied_pair": None,
        "ap_eff": ap_cur,
        "orb3_entries": orb3_entries,
    }


def main() -> None:
    t0 = time.time()
    raw_self = Path(__file__).read_bytes()
    require(36 not in raw_self, "ASCII-36 byte found in generator")
    require(
        not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(raw_self.decode("utf-8")))),
        "ast.Assert found in generator",
    )

    # 1. Generate Pure-RUP LRAT (RAT = 0, derived_empty = True) certificate for the
    #    Fano ORB3[16] T5461 k_max = 8 barrier (no 9-clique in T5461; WLOG anchor 5461
    #    under Z_2^7 twin-flip transitivity -> no 8-clique in N(5461) under ap77 <= 5).
    fano_lrat = solve_c7_pure_rup_lrat(
        [16320, 15420, 13107, 5461],
        8,
        {"7_8": [4], "7_7": [1, 2, 3, 4, 5]},
        T5461_L,
        timeout_s=20,
    )
    print(
        f"[Pure-RUP LRAT] Fano ORB3[16] T5461 k_max=8 barrier certified "
        f"(base_vars={fano_lrat['base_vars']}, add_steps={fano_lrat['add_steps']}, RAT=0)",
        flush=True,
    )

    all_targets = CLOSED8_N8EQ3 + RECONCILED2_D79_N8EQ4
    with Pool(min(10, len(all_targets))) as pool:
        res_map = dict(pool.map(certify_profile_worker, all_targets))

    profiles_n8eq3 = {pstr: res_map[pstr] for pstr in CLOSED8_N8EQ3}
    reconciled_n8eq4 = {pstr: res_map[pstr] for pstr in RECONCILED2_D79_N8EQ4}
    prev_sha = hashlib.sha256(PREV_BUNDLE.read_bytes()).hexdigest() if PREV_BUNDLE.exists() else ""

    bundle = {
        "schema": "alplab.konu4.zar14x20_w134_n8eq3_batch8.20261212.v1",
        "R": R_ROWS,
        "C": C_COLS,
        "W": W_TOTAL,
        "parent_finding": "BLG-OM-9EB3A866",
        "prior_bundle_file": PREV_BUNDLE.name,
        "prior_bundle_sha256": prev_sha,
        "prior_closed_count": 1805,
        "newly_closed_n8eq3_count": len(CLOSED8_N8EQ3),
        "new_total_closed": 1805 + len(CLOSED8_N8EQ3),
        "reconciled_d79_n8eq4_count": len(RECONCILED2_D79_N8EQ4),
        "reconciled_total_closed": 1805 + len(CLOSED8_N8EQ3) + len(RECONCILED2_D79_N8EQ4),
        "total_kst_profiles": 1857,
        "remaining_open_strict_from_1805": 52 - len(CLOSED8_N8EQ3),
        "remaining_open_reconciled_total": 1857 - (1805 + len(CLOSED8_N8EQ3) + len(RECONCILED2_D79_N8EQ4)),
        "remaining_open_reconciled_breakdown": {
            "n8_ge_4": 0,
            "n8_eq_3": len(REMAINING8_OPEN_N8EQ3),
            "n8_eq_2": 13,
            "n8_eq_1": 11,
            "cmax_7_n8_eq_0": 10,
        },
        "remaining_open_n8eq3_profiles": REMAINING8_OPEN_N8EQ3,
        "fano_t5461_kmax8_pure_rup_lrat": fano_lrat,
        "elapsed_s": round(time.time() - t0, 3),
        "profiles": profiles_n8eq3,
        "reconciled_d79_n8eq4_profiles": reconciled_n8eq4,
    }
    raw_json = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    require(36 not in raw_json, "ASCII-36 byte found in generated JSON")
    xz_bytes = lzma.compress(raw_json, preset=6)
    OUT_BUNDLE.write_bytes(xz_bytes)
    sha = hashlib.sha256(xz_bytes).hexdigest()
    print(
        f"SUCCESS: Wrote {OUT_BUNDLE} ({len(xz_bytes):,} B xz, {len(raw_json):,} B json, sha256={sha}) "
        f"closing 8/16 open n_8=3 profiles -> 1813/1857 strict (1815/1857 reconciled) in {time.time()-t0:.2f}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()
