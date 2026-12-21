#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact pure-integer Farkas certificates for remaining c_max = 7 (n_7 <= 16)
profiles of Zarankiewicz z(14, 20; 3, 3) at w = 134 via:

  1. 2-column Pair-Degree-24 Venn-MIR fixed-point overlap narrowing;
  2. 3-column Pair-Degree-24 Venn-MIR overlap narrowing (eliminating ov(7,7) = 5);
  3. Canonical-cached Lazy Support-Driven k=3 -> k=4 Pair-Degree-24 Venn-MIR sieve
     closing all 3-column base-triple orbits with pure-integer Farkas certificates.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: ZAR14X20-W134-CMAX7-REM4-N7LE16-COI0-20261222
"""
from __future__ import annotations

import base64
import hashlib
import itertools
import json
import lzma
import math
import multiprocessing as mp
import os
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

R_ROWS = 14
C_COLS = 20
W_TOTAL = 134
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


def enum_3col_orbits(c1: int, c2: int, c3: int, ap: dict[str, list[int]]) -> list[tuple[int, ...]]:
    orbits = []
    k12 = f"{min(c1, c2)}_{max(c1, c2)}"
    k13 = f"{min(c1, c3)}_{max(c1, c3)}"
    k23 = f"{min(c2, c3)}_{max(c2, c3)}"
    ap12 = set(ap.get(k12, range(15)))
    ap13 = set(ap.get(k13, range(15)))
    ap23 = set(ap.get(k23, range(15)))
    for s7 in range(3):
        for s6 in range(0, min(c1, c2) - s7 + 1):
            if s6 + s7 not in ap12:
                continue
            for s5 in range(0, min(c1, c3) - s7 + 1):
                if s5 + s7 not in ap13:
                    continue
                s4 = c1 - s7 - s6 - s5
                if s4 < 0:
                    continue
                for s3 in range(0, min(c2, c3) - s7 + 1):
                    if s3 + s7 not in ap23:
                        continue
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


def apply_col_perm(cs: tuple[int, ...], s_vec: tuple[int, ...], perm: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    k = len(cs)
    cs_out = tuple(cs[perm[p]] for p in range(k))
    s_out = [0] * (1 << k)
    for b, cnt in enumerate(s_vec):
        if cnt == 0:
            continue
        nb = 0
        for p in range(k):
            bit = (b >> (k - 1 - perm[p])) & 1
            nb = (nb << 1) | bit
        s_out[nb] = cnt
    return cs_out, tuple(s_out)


def canonical_kcol_with_perm(
    cs: tuple[int, ...], s_vec: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
    k = len(cs)
    order = sorted(range(k), key=lambda i: (-cs[i], i))
    cs_sorted = tuple(cs[i] for i in order)
    groups = []
    i = 0
    while i < k:
        j = i
        while j < k and cs_sorted[j] == cs_sorted[i]:
            j += 1
        groups.append(list(range(i, j)))
        i = j
    group_perms = [list(itertools.permutations(g)) for g in groups]
    best_s = None
    best_perm = None
    for prod in itertools.product(*group_perms):
        p_flat = tuple(order[idx] for grp in prod for idx in grp)
        _, cand_s = apply_col_perm(cs, s_vec, p_flat)
        if best_s is None or cand_s > best_s:
            best_s = cand_s
            best_perm = p_flat
    require(best_s is not None and best_perm is not None, "Canonicalization failed")
    return cs_sorted, best_s, best_perm


def lift_s_vec(s_vec: tuple[int, ...], nz: list[int], vec: tuple[int, ...]) -> tuple[int, ...]:
    k = int(math.log2(len(s_vec)))
    out = [0] * (1 << (k + 1))
    for idx, b in enumerate(nz):
        v = vec[idx]
        c = s_vec[b]
        out[(b << 1) | 0] = c - v
        out[(b << 1) | 1] = v
    return tuple(out)


def build_kcol_pair24_mir(
    s_vec: tuple[int, ...],
    rem_c: Counter,
    cs: tuple[int, ...],
    ap: dict[str, list[int]],
):
    k = len(cs)
    nz = [b for b in range(1 << k) if s_vec[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    require(len(ws) > 0, "Empty remaining weights")
    mw = max(ws)
    pairs = list(itertools.combinations(range(k), 2))
    pm = [
        tuple(idx for idx, b in enumerate(nz) if ((b >> (k - 1 - i)) & 1) and ((b >> (k - 1 - j)) & 1))
        for i, j in pairs
    ]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (k - 1 - i)) & 1] for i in range(k)]
    caps = [s_vec[b] for b in nz]
    vbw: dict[int, list[tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0] * len(pairs)
    b2p: list[list[int]] = [[] for _ in range(knz)]
    for pi, p_idxs in enumerate(pm):
        for idx in p_idxs:
            b2p[idx].append(pi)
    suffix_caps = [0] * (knz + 1)
    for i in range(knz - 1, -1, -1):
        suffix_caps[i] = suffix_caps[i + 1] + caps[i]

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
                for bi in range(k):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs[bi]) if cw <= cs[bi] else (cs[bi], cw)
                    kstr = f"{k1}_{k2}"
                    if kstr in ap and ov not in ap[kstr]:
                        return
                vbw[cw].append(tuple(vec))
            return
        if cw + suffix_caps[idx] < ws[0]:
            return
        ub = min(caps[idx], mw - cw)
        for pi in b2p[idx]:
            rem_p = 2 - psums[pi]
            if rem_p < ub:
                ub = rem_p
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
            return None, w, nz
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
        cov = sum(1 for bi in range(k) if all(((b >> (k - 1 - bi)) & 1) for b in br))
        if 2 - cov <= 0:
            continue
        cap = 2 - cov
        ok = True
        ct = Counter(c3)
        for pi, cnt in ct.items():
            if caps[pi] < cnt:
                ok = False
                break
            cap *= COMB[caps[pi]][cnt]
        if not ok:
            continue
        pr = np.ones(nv, dtype=np.int64)
        for pi, cnt in ct.items():
            pr *= Cv[:, pi, cnt]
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
        used = sum(cs[bi] - 2 for bi in range(k) if all((nz[i] >> (k - 1 - bi)) & 1 for i, _ in act))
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
    Aub = np.array(ubr, dtype=np.int64) if ubr else np.zeros((0, nv), dtype=np.int64)
    bub_a = np.array(bub, dtype=np.int64)
    Aeq = np.zeros((len(ws), nv), dtype=np.int64)
    Aeq[cwi, np.arange(nv)] = 1
    beq_a = np.array([rem_c[w] for w in ws], dtype=np.int64)
    return (Aub, bub_a, Aeq, beq_a, ac, degs), None, nz


def solve_primal(Aub: np.ndarray, bub: np.ndarray, Aeq: np.ndarray, beq: np.ndarray, tl: float | None = None):
    nv = Aub.shape[1]
    opts = {"time_limit": tl} if tl is not None else None
    if Aub.size > 40000:
        return linprog(
            np.zeros(nv),
            A_ub=sp.csc_matrix(Aub.astype(float)),
            b_ub=bub.astype(float),
            A_eq=sp.csc_matrix(Aeq.astype(float)),
            b_eq=beq.astype(float),
            bounds=(0, None),
            method="highs",
            options=opts,
        )
    return linprog(
        np.zeros(nv),
        A_ub=Aub.astype(float),
        b_ub=bub.astype(float),
        A_eq=Aeq.astype(float),
        b_eq=beq.astype(float),
        bounds=(0, None),
        method="highs",
        options=opts,
    )


def extract_venn_farkas(
    A_ub: np.ndarray, b_ub: np.ndarray, A_eq: np.ndarray, b_eq: np.ndarray, skip_primal: bool = False
) -> dict | None:
    m_ub, n_var = A_ub.shape
    m_eq = A_eq.shape[0]
    if not skip_primal:
        rp = solve_primal(A_ub, b_ub, A_eq, b_eq)
        if rp.status != 2:
            return None
    for i in range(m_ub):
        if int(b_ub[i]) < 0 and int(np.min(A_ub[i])) >= 0:
            return {"y_ub_nz": [[i, 1]], "y_eq": [0] * m_eq, "rhs": int(b_ub[i])}
    c_d = np.concatenate([b_ub.astype(float), b_eq.astype(float)])
    if A_ub.size > 40000:
        A_d = sp.hstack([-sp.csc_matrix(A_ub.T.astype(float)), -sp.csc_matrix(A_eq.T.astype(float))], format="csc")
    else:
        A_d = np.hstack([-A_ub.T.astype(float), -A_eq.T.astype(float)])
    bds_d = [(0.0, 1.0)] * m_ub + [(-1.0, 1.0)] * m_eq
    rd = None
    for eps in (1e-6, 1e-8, 0.0):
        cand = linprog(c_d, A_ub=A_d, b_ub=np.full(n_var, -eps), bounds=bds_d, method="highs")
        if cand.status == 0 and cand.fun < -1e-11:
            rd = cand
            break
    require(rd is not None, "Dual extraction failed on infeasible Venn-MIR LP")
    y_raw = rd.x
    for max_den in (1000, 100000, 10000000):
        fracs = [
            Fraction(0)
            if (i < m_ub and val < 1e-11) or abs(val) < 1e-11
            else Fraction(float(val)).limit_denominator(max_den)
            for i, val in enumerate(y_raw)
        ]
        lcm = 1
        for f in fracs:
            lcm = math.lcm(lcm, f.denominator)
        yi = [int(f * lcm) for f in fracs]
        yu = [max(0, v) for v in yi[:m_ub]]
        ye = yi[m_ub:]
        nz_u = [(i, v) for i, v in enumerate(yu) if v > 0]
        lhs = [
            sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq))
            + sum(v * int(A_ub[i, j]) for i, v in nz_u)
            for j in range(n_var)
        ]
        if any(x < 0 for x in lhs):
            for k in range(m_eq):
                cols_k = [j for j in range(n_var) if A_eq[k, j] == 1]
                mn = min((lhs[j] for j in cols_k), default=0)
                if mn < 0:
                    ye[k] += -mn
            lhs = [
                sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq))
                + sum(v * int(A_ub[i, j]) for i, v in nz_u)
                for j in range(n_var)
            ]
        rhs = sum(v * int(b_ub[i]) for i, v in nz_u) + sum(ye[k] * int(b_eq[k]) for k in range(m_eq))
        if rhs < 0 and all(x >= 0 for x in lhs):
            nz_vals = [v for _, v in nz_u] + [abs(v) for v in ye if v != 0]
            g_div = math.gcd(*nz_vals) if nz_vals else 1
            if g_div > 1:
                yu = [v // g_div for v in yu]
                ye = [v // g_div for v in ye]
                rhs //= g_div
            return {
                "y_ub_nz": [[i, v] for i, v in enumerate(yu) if v > 0],
                "y_eq": ye,
                "rhs": int(rhs),
            }
    raise RuntimeError("Failed to rationalize exact Venn-MIR Farkas vector")


def _certify_orb_worker(args):
    idx, s3, cs3, rem3_items, ap = args
    rem3 = Counter(dict(rem3_items))
    t0 = time.time()
    pk, ew, nz = build_kcol_pair24_mir(s3, rem3, cs3, ap)
    if ew is not None:
        return idx, s3, {"kind": "DIRECT_EMPTY", "empty_weight": int(ew)}, {}, time.time() - t0
    Aub, bub, Aeq, beq, ac, degs = pk
    fc_direct = extract_venn_farkas(Aub, bub, Aeq, beq)
    if fc_direct is not None:
        return idx, s3, {"kind": "DIRECT_FARKAS", "farkas": fc_direct}, {}, time.time() - t0

    nv = len(ac)
    active = np.ones(nv, dtype=bool)
    local_k4_status: dict[tuple, bool] = {}
    local_k4_certs: dict[tuple, dict] = {}
    forbidden_list: list[list] = []

    for rnd in range(1, 35):
        idx_map = np.flatnonzero(active)
        if len(idx_map) == 0:
            return idx, s3, {
                "kind": "LAZY_K3_K4_EMPTY",
                "forbidden_children": forbidden_list,
                "empty_weight": int(min(rem3.keys())),
            }, local_k4_certs, time.time() - t0
        rem_ws = sorted(rem3.keys())
        for wi, w in enumerate(rem_ws):
            if int(np.sum(Aeq[wi, idx_map])) == 0:
                return idx, s3, {
                    "kind": "LAZY_K3_K4_EMPTY",
                    "forbidden_children": forbidden_list,
                    "empty_weight": int(w),
                }, local_k4_certs, time.time() - t0

        res = solve_primal(Aub[:, idx_map], bub, Aeq[:, idx_map], beq, tl=5.0)
        if res.status == 2:
            fc_final = extract_venn_farkas(Aub[:, idx_map], bub, Aeq[:, idx_map], beq, skip_primal=True)
            require(fc_final is not None, f"Final k=3 Farkas failed on {s3}")
            return idx, s3, {
                "kind": "LAZY_K3_K4_FARKAS",
                "forbidden_children": forbidden_list,
                "farkas": fc_final,
            }, local_k4_certs, time.time() - t0
        require(res.status == 0, f"Unexpected LP status {res.status} on {s3}")
        supp = [int(idx_map[k]) for k, val in enumerate(res.x) if val > 1e-7]
        newly = 0
        for i in supp:
            w4, vec4 = degs[i], ac[i]
            s4 = lift_s_vec(s3, nz, vec4)
            cs4 = cs3 + (w4,)
            cs4_c, s4_c, perm = canonical_kcol_with_perm(cs4, s4)
            ck = (cs4_c, s4_c)
            if ck in local_k4_status:
                dead = local_k4_status[ck]
            else:
                rem4 = Counter(rem3)
                rem4[w4] -= 1
                rem4 = Counter({k: v for k, v in rem4.items() if v > 0})
                pk4, ew4, _ = build_kcol_pair24_mir(s4_c, rem4, cs4_c, ap)
                if ew4 is not None:
                    dead = True
                    local_k4_certs[ck] = {"kind": "EMPTY", "empty_weight": int(ew4)}
                else:
                    r4 = solve_primal(pk4[0], pk4[1], pk4[2], pk4[3], tl=1.5)
                    if r4.status == 2:
                        fc4 = extract_venn_farkas(pk4[0], pk4[1], pk4[2], pk4[3], skip_primal=True)
                        require(fc4 is not None, f"k=4 Farkas failed on {ck}")
                        dead = True
                        local_k4_certs[ck] = {"kind": "FARKAS", "farkas": fc4}
                    else:
                        dead = False
                local_k4_status[ck] = dead
            if dead:
                active[i] = False
                forbidden_list.append([int(i), list(cs4_c), list(s4_c), list(perm)])
                newly += 1
        require(newly > 0, f"Lazy sieve stalled on {s3} at round {rnd}")
    raise RuntimeError(f"Lazy sieve exceeded max rounds on {s3}")


def certify_profile(pstr: str, pc: dict[int, int], base_cs3: tuple[int, int, int], n_workers: int = 4) -> dict:
    t0 = time.time()
    ws = sorted(pc.keys())
    ap = {
        f"{w1}_{w2}": list(range(max(0, w1 + w2 - R_ROWS), min(w1, w2) + 1))
        for i, w1 in enumerate(ws)
        for w2 in ws[i:]
        if not (w1 == w2 and pc[w1] < 2)
    }

    stage1_steps = []
    changed = True
    while changed:
        changed = False
        for kstr in sorted(ap.keys()):
            w1, w2 = (int(x) for x in kstr.split("_"))
            rem2 = Counter(pc)
            rem2[w1] -= 1
            rem2[w2] -= 1
            rem2 = Counter({k: v for k, v in rem2.items() if v > 0})
            for ov in list(ap[kstr]):
                s2 = (R_ROWS - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
                pk2, ew2, _ = build_kcol_pair24_mir(s2, rem2, (w1, w2), ap)
                if ew2 is not None:
                    stage1_steps.append({"pair": kstr, "ov": int(ov), "kind": "EMPTY", "empty_weight": int(ew2)})
                    ap[kstr].remove(ov)
                    changed = True
                else:
                    fc2 = extract_venn_farkas(pk2[0], pk2[1], pk2[2], pk2[3])
                    if fc2 is not None:
                        stage1_steps.append({"pair": kstr, "ov": int(ov), "kind": "FARKAS", "farkas": fc2})
                        ap[kstr].remove(ov)
                        changed = True

    stage2_steps = []
    changed = True
    while changed:
        changed = False
        for kstr in sorted(ap.keys()):
            w1, w2 = (int(x) for x in kstr.split("_"))
            for ov in list(ap[kstr]):
                if ov < 5:
                    continue
                rem2 = Counter(pc)
                rem2[w1] -= 1
                rem2[w2] -= 1
                killed_pair = False
                for w3 in sorted(k for k, v in rem2.items() if v > 0):
                    rem3 = Counter(rem2)
                    rem3[w3] -= 1
                    rem3 = Counter({k: v for k, v in rem3.items() if v > 0})
                    orbs = [o for o in enum_3col_orbits(w1, w2, w3, ap) if o[6] + o[7] == ov]
                    orb_certs = []
                    all_dead = True
                    for o in orbs:
                        pk3, ew3, _ = build_kcol_pair24_mir(o, rem3, (w1, w2, w3), ap)
                        if ew3 is not None:
                            orb_certs.append({"s3": list(o), "kind": "EMPTY", "empty_weight": int(ew3)})
                        else:
                            fc3 = extract_venn_farkas(pk3[0], pk3[1], pk3[2], pk3[3])
                            if fc3 is None:
                                all_dead = False
                                break
                            orb_certs.append({"s3": list(o), "kind": "FARKAS", "farkas": fc3})
                    if all_dead:
                        stage2_steps.append({
                            "pair": kstr,
                            "ov": int(ov),
                            "w3": int(w3),
                            "orbits": orb_certs,
                        })
                        ap[kstr].remove(ov)
                        changed = True
                        killed_pair = True
                        break
                if killed_pair:
                    break

    rem3 = Counter(pc)
    for w in base_cs3:
        rem3[w] -= 1
    rem3 = Counter({k: v for k, v in rem3.items() if v > 0})
    orbs = enum_3col_orbits(base_cs3[0], base_cs3[1], base_cs3[2], ap)
    jobs = [(idx, o, base_cs3, list(rem3.items()), ap) for idx, o in enumerate(orbs)]

    results_by_idx: dict[int, tuple] = {}
    global_k4_map: dict[tuple, int] = {}
    global_k4_table: list[dict] = []

    with mp.Pool(n_workers) as pool:
        for idx, s3, orb_rec, local_k4_certs, dt in pool.imap_unordered(_certify_orb_worker, jobs):
            for ck, cert in local_k4_certs.items():
                if ck not in global_k4_map:
                    cid = len(global_k4_table)
                    global_k4_map[ck] = cid
                    global_k4_table.append({
                        "cs4": list(ck[0]),
                        "s4": list(ck[1]),
                        "kind": cert["kind"],
                        **({"empty_weight": cert["empty_weight"]} if cert["kind"] == "EMPTY" else {"farkas": cert["farkas"]}),
                    })
            if "forbidden_children" in orb_rec:
                compact_forb = []
                for var_idx, cs4_c, s4_c, perm in orb_rec["forbidden_children"]:
                    cid = global_k4_map[(tuple(cs4_c), tuple(s4_c))]
                    compact_forb.append([var_idx, cid, perm])
                orb_rec["forbidden_children"] = compact_forb
            results_by_idx[idx] = (s3, orb_rec)
            print(f"  [{pstr}] orb[{idx}/{len(orbs)}] {s3}: {orb_rec['kind']} (k4_table={len(global_k4_table)}, dt={dt:.1f}s)", flush=True)

    stage3_orbits = []
    for idx in range(len(orbs)):
        s3, orb_rec = results_by_idx[idx]
        stage3_orbits.append({"s3": list(s3), **orb_rec})

    return {
        "profile": pstr,
        "counts": {str(k): v for k, v in pc.items()},
        "stage1_k2_narrowing": stage1_steps,
        "stage2_k3_narrowing": stage2_steps,
        "ap_after_narrowing": ap,
        "base_cs3": list(base_cs3),
        "k4_canon_table": global_k4_table,
        "stage3_orbits": stage3_orbits,
    }


def main() -> None:
    targets_arg = sys.argv[1:] if len(sys.argv) > 1 else ["7:16,6:3,4:1"]
    default_out = Path(__file__).resolve().parent.parent / "data" / "zar14x20_w134_cmax7_rem4_n7le16_certs_20261222.json.xz.b64"
    out_path = Path(os.environ.get("OUT_PATH", str(default_out)))
    n_workers = int(os.environ.get("N_WORKERS", "4"))

    spec_map = {
        "7:16,6:3,4:1": ({7: 16, 6: 3, 4: 1}, (6, 6, 6)),
    }
    profiles_out = []
    for pstr in targets_arg:
        pc, base_cs3 = spec_map[pstr]
        profiles_out.append(certify_profile(pstr, pc, base_cs3, n_workers=n_workers))

    bundle = {
        "schema": "zar14x20_w134_cmax7_rem4_n7le16_lazy_venn_mir_farkas_v1",
        "package": "ZAR14X20-W134-CMAX7-REM4-N7LE16-COI0-20261222",
        "author": "Alp Albayrak (Istanbul, Turkiye; ORCID 0009-0008-9737-4477)",
        "R_ROWS": R_ROWS,
        "C_COLS": C_COLS,
        "W_TOTAL": W_TOTAL,
        "chain_b_before": 1827,
        "chain_b_after": 1827 + len(profiles_out),
        "chain_b_total": 1857,
        "profiles": profiles_out,
    }
    raw = json.dumps(bundle, separators=(",", ":"), sort_keys=True).encode("utf-8")
    comp = lzma.compress(raw, preset=6)
    b64 = base64.b64encode(comp).decode("ascii")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(b64 + "\n", encoding="utf-8")
    print(
        f"WROTE {out_path} | b64_bytes={out_path.stat().st_size} | json_bytes={len(raw)} | "
        f"json_sha256={hashlib.sha256(raw).hexdigest()}",
        flush=True,
    )


if __name__ == "__main__":
    main()
