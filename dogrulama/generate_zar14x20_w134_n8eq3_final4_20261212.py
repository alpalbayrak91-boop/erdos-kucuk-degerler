#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact pure-integer Farkas (2-col fixed-point MIR, 3-col lifted Venn-MIR
overlap domain narrowing, (8,8,8) ov in {2, 5} 4-col/joint-(8,8,8,7)x(8,8,8,6) orbit
closure, 28/30 non-Fano ORB3 elimination) and Pure-RUP LRAT (RAT = 0, derived_empty = True)
certificates on the final 4 open n_8 = 3 KST profiles of Zarankiewicz 14x20 at w = 134.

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
import numpy as np

ZAR_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ZAR_DIR))
import generate_zar14x20_w134_n8eq3_20261212 as g
import generate_zar14x20_w134_n8eq3_last8_20261212 as gw2

OUT_BUNDLE = ZAR_DIR / "zar14x20_w134_n8eq3_final4_certs_20261212.json.xz"
PREV_BUNDLE = ZAR_DIR / "zar14x20_w134_n8eq3_last8_certs_20261212.json.xz"

FINAL4_N8EQ3 = [
    "8:3,7:11,6:3,5:3",
    "8:3,7:10,6:5,5:2",
    "8:3,7:9,6:7,5:1",
    "8:3,7:8,6:9",
]

LIFTED_3COL_TARGETS: dict[str, list[tuple[str, int, int]]] = {
    "8:3,7:11,6:3,5:3": [("5_8", 0, 5), ("7_7", 1, 8)],
    "8:3,7:10,6:5,5:2": [("5_8", 0, 5), ("6_7", 0, 5), ("7_7", 1, 6), ("8_8", 2, 8)],
    "8:3,7:9,6:7,5:1": [("6_7", 0, 5), ("7_7", 1, 6), ("7_7", 5, 8), ("8_8", 2, 8)],
    "8:3,7:8,6:9": [("6_6", 5, 8), ("6_7", 5, 8), ("7_7", 1, 6)],
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def try_mbf_ext(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    allowed_c7: list[int] | None = None,
    allowed_c6: list[int] | None = None,
) -> dict | None:
    fc = np.array(fixed_cols, dtype=np.int32)
    cf = np.sum((fc[None, :] & g.TRIPLES[:, None]) == g.TRIPLES[:, None], axis=1)
    if np.any(cf >= 3):
        return {"kind": "K33"}
    bad_t = g.TRIPLES[cf >= 2]
    act_t_idx = np.where(cf <= 1)[0]
    act_t = g.TRIPLES[act_t_idx]
    act_cap = (2 - cf[act_t_idx]).astype(np.int64)
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    inc_blocks, w_counts, ubs_list = [], [], []
    for w in rem_w:
        if w == 7 and allowed_c7 is not None:
            ms = np.array(sorted(allowed_c7), dtype=np.int32)
        elif w == 6 and allowed_c6 is not None:
            ms = np.array(sorted(allowed_c6), dtype=np.int32)
        else:
            ms = g.ALL_MASKS[w]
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
    fcert = g.extract_exact_farkas(A_ub, b_ub, A_eq, b_eq, ubs=ubs)
    if fcert is None:
        return None
    return {"kind": "FARKAS", "use_ub": True, "rem_w": rem_w, **fcert}


def expand_s2_to_s3(s2: tuple[int, int, int, int], w1: int, w2: int, w3: int, ap: dict[str, list[int]]) -> list[tuple[int, ...]]:
    k13 = f"{min(w1, w3)}_{max(w1, w3)}"
    k23 = f"{min(w2, w3)}_{max(w2, w3)}"
    ap13 = set(ap.get(k13, range(15)))
    ap23 = set(ap.get(k23, range(15)))
    out: list[tuple[int, ...]] = []
    for a0 in range(min(s2[0], w3) + 1):
        for a1 in range(min(s2[1], w3 - a0) + 1):
            for a2 in range(min(s2[2], w3 - a0 - a1) + 1):
                a3 = w3 - a0 - a1 - a2
                if a3 < 0 or a3 > min(2, s2[3]):
                    continue
                if (a2 + a3) not in ap13 or (a1 + a3) not in ap23:
                    continue
                out.append((s2[0] - a0, a0, s2[1] - a1, a1, s2[2] - a2, a2, s2[3] - a3, a3))
    return out


def close_single_orb3(
    oi: int,
    s3: tuple[int, ...],
    ap_cur: dict[str, list[int]],
    rem3_c: Counter,
    rem_base: dict[int, int],
    allow_joint_c6: bool = True,
) -> dict | None:
    pack3, ew3 = g.build_kcol_mir(s3, 3, rem3_c, (8, 8, 8), ap_cur)
    if ew3 is not None:
        return {"orbit_idx": oi, "sig3": list(s3), "mode": "3col_venn_empty", "empty_weight": int(ew3)}
    fc3 = g.extract_exact_farkas(pack3[0], pack3[1], pack3[2], pack3[3])
    if fc3 is not None:
        return {"orbit_idx": oi, "sig3": list(s3), "mode": "3col_venn_farkas", "farkas": fc3}
    cols3 = g.cols_from_3col(s3)
    mbf3 = try_mbf_ext(cols3, rem_base, ap_cur)
    if mbf3 is not None:
        return {"orbit_idx": oi, "sig3": list(s3), "cols3": cols3, "mode": "3col_mbf", "cert": mbf3}

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in g.TRIPLES_L]
    bt3 = [g.TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    rem4_7 = Counter(rem3_c)
    rem4_7[7] -= 1
    rem_m1_7 = dict(rem_base)
    rem_m1_7[7] -= 1
    c7_all = [
        m for m in g.ALL_MASKS_L[7]
        if all((m & c).bit_count() in ap_cur["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4_7: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        orbs4_7.setdefault(g.canon4_w8887(cols3 + [m]), []).append(m)
    killed4_7 = []
    surv4_7: dict[int, list[int]] = {}
    for k4 in sorted(orbs4_7.keys()):
        ms = orbs4_7[k4]
        rep = int(ms[0])
        p4, ew4 = g.build_kcol_mir(k4, 4, rem4_7, (8, 8, 8, 7), ap_cur)
        if ew4 is not None:
            killed4_7.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_EMPTY", "empty_weight": int(ew4)})
            continue
        fc4 = g.extract_exact_farkas(p4[0], p4[1], p4[2], p4[3])
        if fc4 is not None:
            killed4_7.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_FARKAS", "farkas": fc4})
            continue
        mbf4 = try_mbf_ext(cols3 + [rep], rem_m1_7, ap_cur)
        if mbf4 is not None:
            killed4_7.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "MBF4", "cert": mbf4})
            continue
        surv4_7[rep] = [int(x) for x in ms]
    pool_c7 = sorted(m for ms in surv4_7.values() for m in ms)
    if len(pool_c7) < rem_base[7]:
        return {
            "orbit_idx": oi,
            "sig3": list(s3),
            "cols3": cols3,
            "mode": "4col7_card_lt",
            "killed_4col7_orbs": killed4_7,
            "surv_c7_count": len(pool_c7),
            "need_c7": rem_base[7],
        }
    res7 = try_mbf_ext(cols3, rem_base, ap_cur, allowed_c7=pool_c7)
    if res7 is not None:
        return {
            "orbit_idx": oi,
            "sig3": list(s3),
            "cols3": cols3,
            "mode": "4col7_restricted_mbf",
            "killed_4col7_orbs": killed4_7,
            "surv_c7_count": len(pool_c7),
            "restricted_cert": res7,
        }
    if not allow_joint_c6:
        return None

    rem4_6 = Counter(rem3_c)
    rem4_6[6] -= 1
    rem_m1_6 = dict(rem_base)
    rem_m1_6[6] -= 1
    if rem_m1_6[6] == 0:
        del rem_m1_6[6]
    c6_all = [
        m for m in g.ALL_MASKS_L[6]
        if all((m & c).bit_count() in ap_cur["6_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4_6: dict[tuple[int, ...], list[int]] = {}
    for m in c6_all:
        orbs4_6.setdefault(g.canon4_w8887(cols3 + [m]), []).append(m)
    killed4_6 = []
    surv4_6: dict[int, list[int]] = {}
    for k4_6 in sorted(orbs4_6.keys()):
        ms6 = orbs4_6[k4_6]
        rep6 = int(ms6[0])
        mbf6 = try_mbf_ext(cols3 + [rep6], rem_m1_6, ap_cur, allowed_c7=pool_c7)
        if mbf6 is not None:
            killed4_6.append({"sig4": list(k4_6), "rep": rep6, "size": len(ms6), "kind": "MBF4_C6", "cert": mbf6})
            continue
        p4_6, ew4_6 = g.build_kcol_mir(k4_6, 4, rem4_6, (8, 8, 8, 6), ap_cur)
        if ew4_6 is not None:
            killed4_6.append({"sig4": list(k4_6), "rep": rep6, "size": len(ms6), "kind": "VENN4_C6_EMPTY", "empty_weight": int(ew4_6)})
            continue
        fc4_6 = g.extract_exact_farkas(p4_6[0], p4_6[1], p4_6[2], p4_6[3])
        if fc4_6 is not None:
            killed4_6.append({"sig4": list(k4_6), "rep": rep6, "size": len(ms6), "kind": "VENN4_C6_FARKAS", "farkas": fc4_6})
            continue
        surv4_6[rep6] = [int(x) for x in ms6]
    pool_c6 = sorted(m for ms in surv4_6.values() for m in ms)
    if len(pool_c6) < rem_base[6]:
        return {
            "orbit_idx": oi,
            "sig3": list(s3),
            "cols3": cols3,
            "mode": "joint4_c6_card_lt",
            "killed_4col7_orbs": killed4_7,
            "surv_c7_count": len(pool_c7),
            "killed_4col6_orbs": killed4_6,
            "surv_c6_count": len(pool_c6),
            "need_c6": rem_base[6],
        }
    res_joint = try_mbf_ext(cols3, rem_base, ap_cur, allowed_c7=pool_c7, allowed_c6=pool_c6)
    if res_joint is not None:
        return {
            "orbit_idx": oi,
            "sig3": list(s3),
            "cols3": cols3,
            "mode": "joint4_7and6_restricted_mbf",
            "killed_4col7_orbs": killed4_7,
            "surv_c7_count": len(pool_c7),
            "killed_4col6_orbs": killed4_6,
            "surv_c6_count": len(pool_c6),
            "restricted_cert": res_joint,
        }
    return None


def process_profile_worker(pstr: str) -> tuple[str, dict]:
    _, p, pc, fp_steps, ap_cur = gw2.stage1_worker(pstr)
    ap_after_2col = {k: list(v) for k, v in sorted(ap_cur.items())}
    orbs3 = g.enum_3col_orbits(8, 8, 8)
    rem3_c = Counter(p[3:])
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}

    ov88_5_certs = []
    if 5 in ap_cur["8_8"]:
        for oi, s3 in enumerate(orbs3):
            ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
            if 5 in ovs and all(ov in ap_cur["8_8"] for ov in ovs):
                c_ent = close_single_orb3(oi, s3, ap_cur, rem3_c, rem_base, allow_joint_c6=True)
                require(c_ent is not None, f"Failed to close ov=5 ORB3[{oi}] on {pstr}")
                ov88_5_certs.append(c_ent)
        ap_cur["8_8"].remove(5)

    lifted_steps = []
    ws = sorted(pc.keys())
    pair_list = [(w1, w2, f"{w1}_{w2}") for i, w1 in enumerate(ws) for w2 in ws[i:] if not (w1 == w2 and pc[w1] < 2)]

    def drain_2col_fp() -> None:
        changed = True
        while changed:
            changed = False
            for w1, w2, kstr in pair_list:
                rem2 = Counter(pc); rem2[w1] -= 1; rem2[w2] -= 1
                rem2 = Counter({kw: kv for kw, kv in rem2.items() if kv > 0})
                for ov in list(ap_cur[kstr]):
                    s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
                    pk2, ew2 = g.build_kcol_mir(s2, 2, rem2, (w1, w2), ap_cur)
                    if ew2 is not None:
                        lifted_steps.append({"step_kind": "2COL_EMPTY", "pair": kstr, "ov": int(ov), "empty_weight": int(ew2)})
                        ap_cur[kstr].remove(ov); changed = True
                    else:
                        fc2 = g.extract_exact_farkas(pk2[0], pk2[1], pk2[2], pk2[3])
                        if fc2 is not None:
                            lifted_steps.append({"step_kind": "2COL_FARKAS", "pair": kstr, "ov": int(ov), "farkas": fc2})
                            ap_cur[kstr].remove(ov); changed = True

    drain_2col_fp()
    for kstr, ov, w3 in LIFTED_3COL_TARGETS[pstr]:
        if ov not in ap_cur[kstr]:
            continue
        w1, w2 = (int(x) for x in kstr.split("_"))
        rem3 = Counter(pc); rem3[w1] -= 1; rem3[w2] -= 1; rem3[w3] -= 1
        rem3_nz = Counter({kw: kv for kw, kv in rem3.items() if kv > 0})
        s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
        exts = expand_s2_to_s3(s2, w1, w2, w3, ap_cur)
        s3_certs = []
        for s3_ext in exts:
            pk3, ew3 = g.build_kcol_mir(s3_ext, 3, rem3_nz, (w1, w2, w3), ap_cur)
            if ew3 is not None:
                s3_certs.append({"s3": list(s3_ext), "kind": "EMPTY", "empty_weight": int(ew3)})
            else:
                fc3 = g.extract_exact_farkas(pk3[0], pk3[1], pk3[2], pk3[3])
                require(fc3 is not None, f"3-col lift failed on {pstr} ({kstr}, ov={ov}, w3={w3})")
                s3_certs.append({"s3": list(s3_ext), "kind": "FARKAS", "farkas": fc3})
        lifted_steps.append({"step_kind": "3COL_LIFT", "pair": kstr, "ov": int(ov), "w3": int(w3), "s3_certs": s3_certs})
        ap_cur[kstr].remove(ov)
        drain_2col_fp()

    ov88_2_certs = []
    if 2 in ap_cur["8_8"]:
        for oi, s3 in enumerate(orbs3):
            ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
            if 2 in ovs and all(ov in ap_cur["8_8"] for ov in ovs):
                c_ent = close_single_orb3(oi, s3, ap_cur, rem3_c, rem_base, allow_joint_c6=False)
                require(c_ent is not None, f"Failed to close ov=2 ORB3[{oi}] on {pstr}")
                ov88_2_certs.append(c_ent)
        ap_cur["8_8"].remove(2)
        drain_2col_fp()

    require(ap_cur["8_8"] == [3, 4] and 1 not in ap_cur["7_7"], f"Unexpected ap_eff_tight on {pstr}: {ap_cur}")

    orb3_closed = []
    open_orb3 = []
    for oi, s3 in enumerate(orbs3):
        ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
        if not all(ov in ap_cur["8_8"] for ov in ovs):
            continue
        if oi in (3, 16):
            open_orb3.append(oi)
            continue
        c_ent = close_single_orb3(oi, s3, ap_cur, rem3_c, rem_base, allow_joint_c6=False)
        if c_ent is not None:
            orb3_closed.append(c_ent)
        else:
            open_orb3.append(oi)

    return pstr, {
        "status": "FRONTIER_NARROWED_DUAL_FANO_CORE" if open_orb3 == [3, 16] else "FRONTIER_NARROWED_PARTIAL_ORB3",
        "weights": p,
        "fp_2col_steps": fp_steps,
        "ap_after_2col": ap_after_2col,
        "ov88_5_closure": ov88_5_certs,
        "lifted_3col_fp_steps": lifted_steps,
        "ov88_2_closure": ov88_2_certs,
        "ap_eff_tight": {k: list(v) for k, v in sorted(ap_cur.items())},
        "closed_orb3_entries": orb3_closed,
        "remaining_open_orb3_indices": open_orb3,
    }


def main() -> None:
    t0 = time.time()
    raw_self = Path(__file__).read_bytes()
    require(36 not in raw_self, "ASCII-36 byte found in generator")
    require(
        not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(raw_self.decode("utf-8")))),
        "ast.Assert found in generator",
    )

    cols16 = [16320, 15420, 13107]
    cf16 = [sum(1 for c in cols16 if (c & t) == t) for t in g.TRIPLES_L]
    bt16 = [g.TRIPLES_L[i] for i, v in enumerate(cf16) if v >= 2]
    c7_orb16 = [
        m for m in g.ALL_MASKS_L[7]
        if all((m & c).bit_count() in (2, 3, 4) for c in cols16) and not any((m & t) == t for t in bt16)
    ]
    orbs4_16: dict[tuple[int, ...], list[int]] = {}
    for m in c7_orb16:
        orbs4_16.setdefault(g.canon4_w8887(cols16 + [m]), []).append(m)
    by_rep16 = {int(ms[0]): sorted(int(x) for x in ms) for ms in orbs4_16.values()}
    core6_12367 = by_rep16[12367]
    core32_p2 = sorted(m for r in (4303, 12367, 1807, 3847) for m in by_rep16[r])
    require(len(core6_12367) == 6 and len(core32_p2) == 32, "Unexpected ORB3[16] core sizes")

    lrat_orb16_tight77 = g.solve_c7_pure_rup_lrat(
        [16320, 15420, 13107, 5461], 8, {"7_8": [2, 3, 4], "7_7": [2, 3, 4]}, g.T5461_L, timeout_s=15
    )
    lrat_orb3_tight77 = g.solve_c7_pure_rup_lrat(
        [16320, 15420, 1020, 3277], 9, {"7_8": [2, 3, 4, 5], "7_7": [2, 3, 4]}, g.T5461_L, timeout_s=15
    )
    lrat_core6_max1 = g.solve_c7_pure_rup_lrat(
        cols16, 2, {"7_8": [2, 3, 4], "7_7": [2, 3, 4]}, core6_12367, timeout_s=15
    )
    lrat_core32_max4 = g.solve_c7_pure_rup_lrat(
        cols16, 5, {"7_8": [2, 3, 4], "7_7": [2, 3, 4]}, core32_p2, timeout_s=15
    )

    with Pool(4) as pool:
        prof_list = pool.map(process_profile_worker, FINAL4_N8EQ3)
    profiles_out = {pstr: rec for pstr, rec in prof_list}

    prev_sha = hashlib.sha256(PREV_BUNDLE.read_bytes()).hexdigest() if PREV_BUNDLE.exists() else ""
    bundle = {
        "schema": "alplab.konu4.zar14x20_w134_n8eq3_final4_lifted_sieve.20261212.v1",
        "R": 14,
        "C": 20,
        "W": 134,
        "prior_bundle_file": PREV_BUNDLE.name,
        "prior_bundle_sha256": prev_sha,
        "prior_closed_reconciled": 1819,
        "newly_closed_full_profiles": 0,
        "new_total_closed_reconciled": 1819,
        "total_kst_profiles": 1857,
        "remaining_open_n8eq3_profiles": FINAL4_N8EQ3,
        "fano_orb16_tight77_t5461_kmax8_pure_rup_lrat": lrat_orb16_tight77,
        "fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat": lrat_orb3_tight77,
        "fano_orb16_core6_12367_max1_pure_rup_lrat": lrat_core6_max1,
        "fano_orb16_core32_p2_max4_pure_rup_lrat": lrat_core32_max4,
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
        f"in {time.time()-t0:.2f}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()
