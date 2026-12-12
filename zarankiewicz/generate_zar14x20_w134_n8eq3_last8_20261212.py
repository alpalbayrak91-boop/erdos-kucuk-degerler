#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact pure-integer Farkas (2-col fixed-point MIR, 3-col/4-col Venn MIR + MBF,
multi-wave 5-col/6-col equivariant MBF orbit sieves) and Pure-RUP LRAT (RAT = 0,
derived_empty = True) certificates closing 4 additional open n_8 = 3 profiles of
Zarankiewicz 14x20 at w = 134 (including 100% of n_8 = 3, n_7 >= 12), advancing
certified closure from 1,815 / 1,857 to 1,819 / 1,857 (97.95%).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-12 | Zero ast.Assert | Zero ASCII-36 bytes | Cost: 0.0000 USD.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import lzma
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

ZAR_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ZAR_DIR))
import generate_zar14x20_w134_n8eq3_20261212 as g
import generate_zar14x20_w134_n8le3_last8_20261211 as gl

OUT_BUNDLE = ZAR_DIR / "zar14x20_w134_n8eq3_last8_certs_20261212.json.xz"
PREV_BUNDLE = ZAR_DIR / "zar14x20_w134_n8eq3_certs_20261212.json.xz"
T5461_SET = set(g.T5461_L)

CLOSED4_N8EQ3 = [
    "8:3,7:12,6:2,5:2,4:1",
    "8:3,7:12,6:1,5:4",
    "8:3,7:11,6:4,5:1,4:1",
    "8:3,7:10,6:6,4:1",
]

REMAINING4_N8EQ3 = [
    "8:3,7:11,6:3,5:3",
    "8:3,7:10,6:5,5:2",
    "8:3,7:9,6:7,5:1",
    "8:3,7:8,6:9",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def canon6_32box(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(14)]
    cnt = [0] * 64
    for s in sigs:
        cnt[s] += 1
    return tuple(cnt)


def enum_t5461_clqs(fixed_cols: list[int], ap_eff: dict[str, list[int]], mode: str) -> dict[int, list[list[int]]]:
    cf0 = [sum(1 for c in fixed_cols if (c & t) == t) for t in g.TRIPLES_L]
    t1 = [g.TRIPLES_L[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [g.TRIPLES_L[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in g.T5461_L
        if all((m & c).bit_count() in ap_eff["7_7" if c.bit_count() == 7 else "7_8"] for c in fixed_cols)
        and not any((m & t) == t for t in t2)
    ]
    adj = {m: set() for m in valid_t}
    for i, m1 in enumerate(valid_t):
        for j in range(i + 1, len(valid_t)):
            m2 = valid_t[j]
            if (m1 & m2).bit_count() not in ap_eff["7_7"]:
                continue
            inter = m1 & m2
            if any((inter & t) == t for t in t1):
                continue
            adj[m1].add(m2)
            adj[m2].add(m1)

    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    if mode == "orb16":
        pms = [sum(1 << p for p in range(7) if (c >> (2 * p)) & 1) for c in fixed_cols]
        pset = set(pms)
        pauts = [
            perm for perm in itertools.permutations(range(7))
            if all(sum(1 << perm[p] for p in range(7) if (pm >> p) & 1) in pset for pm in pms)
        ]

        def canon(clq: list[int]):
            vs = [to_v7(m) for m in clq]
            best = None
            for anc in vs:
                sh = [v ^ anc for v in vs]
                for perm in pauts:
                    mp = tuple(sorted(sum((((v >> p) & 1) << perm[p]) for p in range(7)) for v in sh))
                    if best is None or mp < best:
                        best = mp
            return best
    else:
        pauts = [
            (0, 1 + 2 * cp[0], 2 + 2 * cp[0], 1 + 2 * cp[1], 2 + 2 * cp[1], 1 + 2 * cp[2], 2 + 2 * cp[2])
            for cp in itertools.permutations((0, 1, 2))
        ]

        def canon(clq: list[int]):
            vs = [to_v7(m) for m in clq]
            best = None
            for fl6 in range(64):
                fl = fl6 << 1
                for pm in pauts:
                    mp = tuple(sorted(sum(((((v ^ fl) >> p) & 1) << pm[p]) for p in range(7)) for v in vs))
                    if best is None or mp < best:
                        best = mp
            return best

    orbs: dict[int, list[list[int]]] = {0: [[]]}
    orb1: dict[tuple[int, ...], list[int]] = {}
    for m in valid_t:
        c = canon([m])
        if c not in orb1:
            orb1[c] = [m]
    orbs[1] = list(orb1.values())
    for k in range(2, 10):
        nxt: dict[tuple[int, ...], list[int]] = {}
        for clq in orbs[k - 1]:
            cands = set.intersection(*(adj[m] for m in clq))
            for m in sorted(cands):
                if any((a & b & m).bit_count() >= 3 for a, b in itertools.combinations(clq, 2)):
                    continue
                c = canon(clq + [m])
                if c not in nxt:
                    nxt[c] = clq + [m]
        orbs[k] = list(nxt.values())
    require(len(orbs[9]) == 0, "Expected zero T5461 9-cliques")
    return orbs


def stage1_worker(pstr: str):
    p, pc = g.parse_pstr(pstr)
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
    changed = True
    while changed:
        changed = False
        for w1, w2, kstr in pair_list:
            rem2 = Counter(pc)
            rem2[w1] -= 1
            rem2[w2] -= 1
            rem2 = Counter({kw: kv for kw, kv in rem2.items() if kv > 0})
            for ov in list(ap_cur[kstr]):
                s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
                pack2, ew2 = g.build_kcol_mir(s2, 2, rem2, (w1, w2), ap_cur)
                if ew2 is not None:
                    fp_steps.append({"pair": kstr, "ov": int(ov), "kind": "EMPTY", "empty_weight": int(ew2)})
                    ap_cur[kstr].remove(ov)
                    changed = True
                else:
                    fc2 = g.extract_exact_farkas(pack2[0], pack2[1], pack2[2], pack2[3])
                    if fc2 is not None:
                        fp_steps.append({"pair": kstr, "ov": int(ov), "kind": "FARKAS", "farkas": fc2})
                        ap_cur[kstr].remove(ov)
                        changed = True
    return pstr, p, pc, fp_steps, ap_cur


def stage3_orb3_worker(args):
    pstr, oi, s3, ap_cur, rem3_c, rem4_c, rem_base, rem_m1 = args
    pack3, ew3 = g.build_kcol_mir(s3, 3, rem3_c, (8, 8, 8), ap_cur)
    if ew3 is not None:
        return pstr, oi, {"orbit_idx": oi, "sig3": list(s3), "mode": "3col_venn_empty", "empty_weight": int(ew3)}, None
    fc3 = g.extract_exact_farkas(pack3[0], pack3[1], pack3[2], pack3[3])
    if fc3 is not None:
        return pstr, oi, {"orbit_idx": oi, "sig3": list(s3), "mode": "3col_venn_farkas", "farkas": fc3}, None
    cols3 = g.cols_from_3col(s3)
    mbf3 = g.try_mbf_cert(cols3, rem_base, ap_cur)
    if mbf3 is not None:
        return pstr, oi, {"orbit_idx": oi, "sig3": list(s3), "cols3": cols3, "mode": "3col_mbf", "cert": mbf3}, None

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in g.TRIPLES_L]
    bt3 = [g.TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_all = [
        m for m in g.ALL_MASKS_L[7]
        if all((m & c).bit_count() in ap_cur["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        orbs4.setdefault(g.canon4_w8887(cols3 + [m]), []).append(m)
    killed4 = []
    surv4: dict[int, list[int]] = {}
    for k4 in sorted(orbs4.keys()):
        ms = orbs4[k4]
        rep = int(ms[0])
        pack4, ew4 = g.build_kcol_mir(k4, 4, rem4_c, (8, 8, 8, 7), ap_cur)
        if ew4 is not None:
            killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_EMPTY", "empty_weight": int(ew4)})
            continue
        fc4 = g.extract_exact_farkas(pack4[0], pack4[1], pack4[2], pack4[3])
        if fc4 is not None:
            killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_FARKAS", "farkas": fc4})
            continue
        mbf4 = g.try_mbf_cert(cols3 + [rep], rem_m1, ap_cur)
        if mbf4 is not None:
            killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "MBF4", "cert": mbf4})
            continue
        surv4[rep] = [int(x) for x in ms]

    pool4 = sorted(m for ms in surv4.values() for m in ms)
    if len(pool4) == 0:
        return pstr, oi, {"orbit_idx": oi, "sig3": list(s3), "cols3": cols3, "mode": "4col_sieve_all_killed", "killed_4col_orbs": killed4}, None
    res3 = g.try_mbf_cert(cols3, rem_base, ap_cur, allowed_c7=pool4)
    if res3 is not None:
        return pstr, oi, {
            "orbit_idx": oi,
            "sig3": list(s3),
            "cols3": cols3,
            "mode": "4col_sieve_plus_restricted_mbf",
            "killed_4col_orbs": killed4,
            "surv_mask_count": len(pool4),
            "restricted_cert": res3,
        }, None
    return pstr, oi, None, {"sig3": list(s3), "cols3": cols3, "killed4": killed4, "surv4": surv4}


def kill_5col_rep_worker(args):
    key, cols3, rep4, size4, cur_pool, rem_m1, rem_m2, ap_cur = args
    fixed4 = list(cols3) + [rep4]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in g.TRIPLES_L]
    bt4 = [g.TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [m for m in cur_pool if (m & rep4).bit_count() in ap_cur["7_7"] and not any((m & t) == t for t in bt4)]
    orbs5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        orbs5.setdefault(g.canon5_s3(fixed4 + [m]), []).append(m)
    killed5 = []
    surv_m2 = []
    for k5 in sorted(orbs5.keys()):
        ms2 = orbs5[k5]
        rep2 = int(ms2[0])
        c5 = g.try_mbf_cert(fixed4 + [rep2], rem_m2, ap_cur, allowed_c7=cur_pool)
        if c5 is not None:
            killed5.append({"rep2": rep2, "size2": len(ms2), "cert": c5})
        else:
            surv_m2.extend(int(x) for x in ms2)
    surv_m2.sort()
    if len(surv_m2) < rem_m1[7]:
        return key, rep4, True, {
            "rep": int(rep4),
            "size": int(size4),
            "pool_size": len(cur_pool),
            "killed_5col_orbs": killed5,
            "surv_m2": surv_m2,
            "closure": {"kind": "CARD_LT", "need": rem_m1[7], "have": len(surv_m2)},
        }
    res4 = g.try_mbf_cert(fixed4, rem_m1, ap_cur, allowed_c7=surv_m2)
    if res4 is not None:
        return key, rep4, True, {
            "rep": int(rep4),
            "size": int(size4),
            "pool_size": len(cur_pool),
            "killed_5col_orbs": killed5,
            "surv_m2": surv_m2,
            "closure": {"kind": "RESTRICTED_MBF", "cert": res4},
        }
    return key, rep4, False, None


def kill_6col_rep_worker(args):
    pstr, fixed4, rep5, size5, cur_p5, rem_m2, rem_m3, ap_cur = args
    fixed5 = list(fixed4) + [rep5]
    cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in g.TRIPLES_L]
    bt5 = [g.TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
    cand6 = [m for m in cur_p5 if (m & rep5).bit_count() in ap_cur["7_7"] and not any((m & t) == t for t in bt5)]
    orbs6: dict[tuple[int, ...], list[int]] = {}
    for m in cand6:
        orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
    killed6 = []
    surv_m3 = []
    for k6 in sorted(orbs6.keys()):
        ms3 = orbs6[k6]
        rep3 = int(ms3[0])
        c6 = g.try_mbf_cert(fixed5 + [rep3], rem_m3, ap_cur, allowed_c7=cur_p5)
        if c6 is not None:
            killed6.append({"rep3": rep3, "size3": len(ms3), "cert": c6})
        else:
            surv_m3.extend(int(x) for x in ms3)
    surv_m3.sort()
    if len(surv_m3) < rem_m2[7]:
        cl = {"kind": "CARD_LT", "need": rem_m2[7], "have": len(surv_m3)}
    else:
        c_res = g.try_mbf_cert(fixed5, rem_m2, ap_cur, allowed_c7=surv_m3)
        require(c_res is not None, f"Expected 6-col RESTRICTED_MBF on {pstr} rep5={rep5}")
        cl = {"kind": "RESTRICTED_MBF", "cert": c_res}
    return pstr, rep5, {
        "rep2": int(rep5),
        "size2": int(size5),
        "pool_size": len(cur_p5),
        "killed_6col_orbs": killed6,
        "surv_m3": surv_m3,
        "closure": cl,
    }


def branch_worker(args):
    pstr, oi, k, idx, base_cols, K, core_non5461, rem_k, ap_cur = args
    fixed = list(base_cols) + list(K)
    c_mbf = g.try_mbf_cert(fixed, rem_k, ap_cur, allowed_c7=core_non5461)
    if c_mbf is not None:
        return pstr, oi, k, idx, K, {"kind": "MBF", "cert": c_mbf}
    if 7 in rem_k:
        cf_f = [sum(1 for col in fixed if (col & t) == t) for t in g.TRIPLES_L]
        bt_f = [g.TRIPLES_L[i] for i, v in enumerate(cf_f) if v >= 2]
        cand7 = [
            m for m in sorted(core_non5461)
            if not any((m & t) == t for t in bt_f)
            and all((m & col).bit_count() in ap_cur["7_7" if col.bit_count() == 7 else "7_8"] for col in fixed)
        ]
        rem_sub = dict(rem_k)
        rem_sub[7] -= 1
        if rem_sub[7] == 0:
            del rem_sub[7]
        killed_c7 = []
        surv2 = []
        for m in cand7:
            cm = g.try_mbf_cert(fixed + [m], rem_sub, ap_cur, allowed_c7=core_non5461)
            if cm is not None:
                killed_c7.append({"mask": int(m), "cert": cm})
            else:
                surv2.append(int(m))
        if len(surv2) < rem_k[7]:
            return pstr, oi, k, idx, K, {"kind": "SIEVE1_CARD_LT", "killed_c7": killed_c7, "surv_c7": surv2, "need": rem_k[7]}
        c2 = g.try_mbf_cert(fixed, rem_k, ap_cur, allowed_c7=surv2)
        if c2 is not None:
            return pstr, oi, k, idx, K, {"kind": "SIEVE1_RESTRICTED_MBF", "killed_c7": killed_c7, "surv_c7": surv2, "cert": c2}
        lrat = gl.solve_multiweight_lrat(fixed, rem_k, ap_cur, allowed_c7=surv2, timeout_s=60)
        return pstr, oi, k, idx, K, {"kind": "SIEVE1_LRAT_MULTI", "killed_c7": killed_c7, "surv_c7": surv2, "lrat": lrat}
    lrat = gl.solve_multiweight_lrat(fixed, rem_k, ap_cur, allowed_c7=[], timeout_s=60)
    return pstr, oi, k, idx, K, {"kind": "LRAT_MULTI", "lrat": lrat}


def main() -> None:
    t0 = time.time()
    raw_self = Path(__file__).read_bytes()
    require(36 not in raw_self, "ASCII-36 byte found in generator")
    require(
        not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(raw_self.decode("utf-8")))),
        "ast.Assert found in generator",
    )

    fano_orb16_lrat = g.solve_c7_pure_rup_lrat(
        [16320, 15420, 13107, 5461], 8, {"7_8": [2, 3, 4, 5], "7_7": [1, 2, 3, 4, 5]}, g.T5461_L, timeout_s=20
    )
    fano_orb3_lrat = g.solve_c7_pure_rup_lrat(
        [16320, 15420, 1020, 3277], 9, {"7_8": [2, 3, 4, 5], "7_7": [1, 2, 3, 4, 5]}, g.T5461_L, timeout_s=20
    )
    print(f"[LRAT barriers] orb16={fano_orb16_lrat['add_steps']} steps, orb3={fano_orb3_lrat['add_steps']} steps", flush=True)

    with Pool(4) as pool:
        s1_list = pool.map(stage1_worker, CLOSED4_N8EQ3)
    s1_map = {pstr: (p, pc, fp_steps, ap_cur) for pstr, p, pc, fp_steps, ap_cur in s1_list}

    orbs3 = g.enum_3col_orbits(8, 8, 8)
    s3_tasks = []
    for pstr in CLOSED4_N8EQ3:
        p, pc, _, ap_cur = s1_map[pstr]
        rem3_c = Counter(p[3:])
        rem4_c = Counter(rem3_c)
        rem4_c[7] -= 1
        rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
        rem_m1 = dict(rem_base)
        rem_m1[7] -= 1
        for oi, s3 in enumerate(orbs3):
            ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
            if all(ov in ap_cur["8_8"] for ov in ovs):
                s3_tasks.append((pstr, oi, s3, ap_cur, rem3_c, rem4_c, rem_base, rem_m1))

    orb3_closed: dict[str, list[dict]] = {pstr: [] for pstr in CLOSED4_N8EQ3}
    fano_open: dict[tuple[str, int], dict] = {}
    with Pool(12) as pool:
        for pstr, oi, closed_ent, open_ent in pool.map(stage3_orb3_worker, s3_tasks):
            if closed_ent is not None:
                orb3_closed[pstr].append(closed_ent)
            else:
                fano_open[(pstr, oi)] = open_ent
    print(f"[Stage 3] done in {time.time()-t0:.2f}s (open Fano cores: {sorted(fano_open.keys())})", flush=True)

    CORE16_SKIP = {"8:3,7:10,6:6,4:1": {12367, 1807, 3847}}
    seq5_orb16: dict[str, list[dict]] = {pstr: [] for pstr in CLOSED4_N8EQ3}
    for _wave in range(3):
        w_tasks = []
        for pstr in CLOSED4_N8EQ3:
            _, pc, _, ap_cur = s1_map[pstr]
            rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
            rem_m1 = dict(rem_base); rem_m1[7] -= 1
            rem_m2 = dict(rem_m1); rem_m2[7] -= 1
            st = fano_open[(pstr, 16)]
            s4 = st["surv4"]
            cur_pool = sorted(m for ms in s4.values() for m in ms)
            skip_set = CORE16_SKIP.get(pstr, set()) | {5461}
            for rep4 in sorted(r for r in s4 if r not in skip_set):
                w_tasks.append((pstr, st["cols3"], rep4, len(s4[rep4]), cur_pool, rem_m1, rem_m2, ap_cur))
        if not w_tasks:
            break
        killed_any = False
        with Pool(min(12, len(w_tasks))) as pool:
            for pstr, rep4, ok, rec in pool.map(kill_5col_rep_worker, w_tasks):
                if ok:
                    seq5_orb16[pstr].append(rec)
                    del fano_open[(pstr, 16)]["surv4"][rep4]
                    killed_any = True
        if not killed_any:
            break

    seq5_orb3_pre: dict[str, list[dict]] = {pstr: [] for pstr in CLOSED4_N8EQ3}
    pre3_tasks = []
    for pstr in ("8:3,7:12,6:2,5:2,4:1", "8:3,7:12,6:1,5:4"):
        _, pc, _, ap_cur = s1_map[pstr]
        rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
        rem_m1 = dict(rem_base); rem_m1[7] -= 1
        rem_m2 = dict(rem_m1); rem_m2[7] -= 1
        st = fano_open[(pstr, 3)]
        s4 = st["surv4"]
        cur_pool = sorted(m for ms in s4.values() for m in ms)
        pre3_tasks.append((pstr, st["cols3"], 1231, len(s4[1231]), cur_pool, rem_m1, rem_m2, ap_cur))
    with Pool(2) as pool:
        for pstr, rep4, ok, rec in pool.map(kill_5col_rep_worker, pre3_tasks):
            require(ok, f"Expected 1231 killed on {pstr}")
            seq5_orb3_pre[pstr].append(rec)
            del fano_open[(pstr, 3)]["surv4"][rep4]

    orb3_5col_data: dict[str, dict] = {}
    for pstr in CLOSED4_N8EQ3:
        _, pc, _, ap_cur = s1_map[pstr]
        rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
        rem_m1 = dict(rem_base); rem_m1[7] -= 1
        rem_m2 = dict(rem_m1); rem_m2[7] -= 1
        st = fano_open[(pstr, 3)]
        pool_for_3277 = sorted(m for ms in st["surv4"].values() for m in ms)
        fixed4 = list(st["cols3"]) + [3277]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in g.TRIPLES_L]
        bt4 = [g.TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [m for m in pool_for_3277 if (m & 3277).bit_count() in ap_cur["7_7"] and not any((m & t) == t for t in bt4)]
        orbs5: dict[tuple[int, ...], list[int]] = {}
        for m in cand5:
            orbs5.setdefault(g.canon5_s3(fixed4 + [m]), []).append(m)
        killed5 = []
        s5: dict[int, list[int]] = {}
        for k5 in sorted(orbs5.keys()):
            ms2 = orbs5[k5]
            rep2 = int(ms2[0])
            c5 = g.try_mbf_cert(fixed4 + [rep2], rem_m2, ap_cur, allowed_c7=pool_for_3277)
            if c5 is not None:
                killed5.append({"rep2": rep2, "size2": len(ms2), "cert": c5})
            else:
                s5[rep2] = [int(x) for x in ms2]
        orb3_5col_data[pstr] = {"pool_for_3277": pool_for_3277, "fixed4": fixed4, "killed5": killed5, "s5": s5}

    seq6_orb3: dict[str, list[dict]] = {pstr: [] for pstr in CLOSED4_N8EQ3}
    p11 = "8:3,7:11,6:4,5:1,4:1"
    _, pc11, _, ap11 = s1_map[p11]
    rb11 = {w: cnt for w, cnt in pc11.items() if w < 8}
    rm1_11 = dict(rb11); rm1_11[7] -= 1
    rm2_11 = dict(rm1_11); rm2_11[7] -= 1
    rm3_11 = dict(rm2_11); rm3_11[7] -= 1
    d11 = orb3_5col_data[p11]
    cur_p5_11 = sorted(m for ms in d11["s5"].values() for m in ms)
    t6_tasks = [
        (p11, d11["fixed4"], rep5, len(d11["s5"][rep5]), cur_p5_11, rm2_11, rm3_11, ap11)
        for rep5 in sorted(r for r in d11["s5"] if r not in T5461_SET and r != 3889)
    ]
    with Pool(min(12, len(t6_tasks))) as pool:
        for _, rep5, rec6 in pool.map(kill_6col_rep_worker, t6_tasks):
            seq6_orb3[p11].append(rec6)
            del d11["s5"][rep5]

    branch_tasks = []
    core_meta: dict[tuple[str, int], dict] = {}
    for pstr in CLOSED4_N8EQ3:
        _, pc, _, ap_cur = s1_map[pstr]
        rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
        rem_m1 = dict(rem_base); rem_m1[7] -= 1

        st16 = fano_open[(pstr, 16)]
        core16 = sorted(m for r, ms in st16["surv4"].items() if r != 5461 for m in ms)
        if len(core16) == 0:
            ub16 = {"kind": "CARD_CORE", "max_non5461": 0}
            max_n16 = 0
        else:
            lrat16 = g.solve_c7_pure_rup_lrat(st16["cols3"], 5, {"7_8": ap_cur["7_8"], "7_7": ap_cur["7_7"]}, core16, timeout_s=10)
            ub16 = {"kind": "LRAT_C7", "max_non5461": 4, "lrat": lrat16}
            max_n16 = 4
        k_min16 = max(0, pc[7] - max_n16)
        clqs16 = enum_t5461_clqs(st16["cols3"], ap_cur, "orb16")
        core_meta[(pstr, 16)] = {"core_non5461": core16, "ub_cert": ub16, "k_min": k_min16}
        for k in range(k_min16, min(8, pc[7]) + 1):
            rk = dict(rem_base); rk[7] -= k
            if rk[7] == 0:
                del rk[7]
            for idx, K in enumerate(clqs16[k]):
                branch_tasks.append((pstr, 16, k, idx, st16["cols3"], K, core16, rk, ap_cur))

        d3 = orb3_5col_data[pstr]
        core3 = sorted(m for r, ms in d3["s5"].items() if r not in T5461_SET for m in ms)
        need3 = pc[7] - 1
        max_n3 = min(need3, len(core3))
        ub3 = {"kind": "CARD_CORE", "max_non5461": max_n3}
        k_min3 = max(0, need3 - max_n3)
        clqs3 = enum_t5461_clqs(d3["fixed4"], ap_cur, "orb3")
        core_meta[(pstr, 3)] = {"core_non5461": core3, "ub_cert": ub3, "k_min": k_min3}
        for k in range(k_min3, min(8, need3) + 1):
            rk = dict(rem_m1); rk[7] -= k
            if rk[7] == 0:
                del rk[7]
            for idx, K in enumerate(clqs3[k]):
                branch_tasks.append((pstr, 3, k, idx, d3["fixed4"], K, core3, rk, ap_cur))

    print(f"[Dispatching {len(branch_tasks)} T5461 branches across 12 workers] t={time.time()-t0:.2f}s", flush=True)
    branch_map: dict[tuple[str, int], dict[str, list]] = {(pstr, oi): {} for pstr in CLOSED4_N8EQ3 for oi in (3, 16)}
    b_stats = Counter()
    with Pool(12) as pool:
        for pstr, oi, k, idx, K, cl_rec in pool.map(branch_worker, branch_tasks):
            branch_map[(pstr, oi)].setdefault(str(k), []).append({"idx": idx, "clq_t5461": K, "closure": cl_rec})
            b_stats[cl_rec["kind"]] += 1

    profiles_out = {}
    for pstr in CLOSED4_N8EQ3:
        p, pc, fp_steps, ap_cur = s1_map[pstr]
        entries = list(orb3_closed[pstr])
        st16 = fano_open[(pstr, 16)]
        cm16 = core_meta[(pstr, 16)]
        bm16 = branch_map[(pstr, 16)]
        for ks in bm16:
            bm16[ks].sort(key=lambda x: x["idx"])
        entries.append({
            "orbit_idx": 16,
            "sig3": st16["sig3"],
            "cols3": st16["cols3"],
            "mode": "fano_orb16_hybrid",
            "killed_4col_orbs": st16["killed4"],
            "seq_5col_eliminations": seq5_orb16[pstr],
            "core_non5461": cm16["core_non5461"],
            "non5461_ub": cm16["ub_cert"],
            "k_min_t5461": cm16["k_min"],
            "t5461_branches": bm16,
        })
        st3 = fano_open[(pstr, 3)]
        d3 = orb3_5col_data[pstr]
        cm3 = core_meta[(pstr, 3)]
        bm3 = branch_map[(pstr, 3)]
        for ks in bm3:
            bm3[ks].sort(key=lambda x: x["idx"])
        entries.append({
            "orbit_idx": 3,
            "sig3": st3["sig3"],
            "cols3": st3["cols3"],
            "mode": "fano_orb3_3277_hybrid",
            "killed_4col_orbs": st3["killed4"],
            "pre_5col_eliminations": seq5_orb3_pre[pstr],
            "wlog_fixed4_rep": 3277,
            "killed_5col_orbs": d3["killed5"],
            "seq_6col_eliminations": seq6_orb3[pstr],
            "core_non5461": cm3["core_non5461"],
            "non5461_ub": cm3["ub_cert"],
            "k_min_t5461": cm3["k_min"],
            "t5461_branches": bm3,
        })
        entries.sort(key=lambda x: x["orbit_idx"])
        profiles_out[pstr] = {
            "status": "CLOSED",
            "weights": p,
            "fp_2col_steps": fp_steps,
            "ap_eff": ap_cur,
            "orb3_entries": entries,
        }

    prev_sha = hashlib.sha256(PREV_BUNDLE.read_bytes()).hexdigest() if PREV_BUNDLE.exists() else ""
    bundle = {
        "schema": "alplab.konu4.zar14x20_w134_n8eq3_last8_wave2.20261212.v1",
        "R": 14,
        "C": 20,
        "W": 134,
        "prior_bundle_file": PREV_BUNDLE.name,
        "prior_bundle_sha256": prev_sha,
        "prior_closed_reconciled": 1815,
        "newly_closed_n8eq3_count": len(CLOSED4_N8EQ3),
        "new_total_closed_reconciled": 1815 + len(CLOSED4_N8EQ3),
        "total_kst_profiles": 1857,
        "remaining_open_n8eq3_profiles": REMAINING4_N8EQ3,
        "remaining_open_reconciled_total": 1857 - (1815 + len(CLOSED4_N8EQ3)),
        "fano_orb16_t5461_kmax8_pure_rup_lrat": fano_orb16_lrat,
        "fano_orb3_3277_t5461_kmax8_pure_rup_lrat": fano_orb3_lrat,
        "branch_stats": dict(sorted(b_stats.items())),
        "elapsed_s": round(time.time() - t0, 3),
        "profiles": profiles_out,
    }
    raw_json = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    require(36 not in raw_json, "ASCII-36 byte found in generated JSON")
    xz_bytes = lzma.compress(raw_json, preset=6)
    OUT_BUNDLE.write_bytes(xz_bytes)
    sha = hashlib.sha256(xz_bytes).hexdigest()
    print(
        f"SUCCESS: Wrote {OUT_BUNDLE} ({len(xz_bytes):,} B xz, {len(raw_json):,} B json, sha256={sha}) "
        f"closing 4/8 remaining n_8=3 profiles -> 1819/1857 (97.95%) in {time.time()-t0:.2f}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()
