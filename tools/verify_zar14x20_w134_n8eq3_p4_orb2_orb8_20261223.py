#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Fast Stdlib-Only Exact-Integer Certificate Verifier for Zarankiewicz
z(14, 20; 3, 3) w = 134 n_8 = 3 Remaining-6 Frontier:
  - P4 = 8:3,7:8,6:9 ORB3[8]: Complete 5-col MBF closure (17 -> 9 -> 0).
  - P4 = 8:3,7:8,6:9 ORB3[2]: Complete 5-col + 6-col MBF closure (11 -> 7 -> 4 -> 0).
  - P3 = 8:3,7:9,6:7,5:1 ORB3[16]: Verified 4-col + Wave-1 5-col MBF reduction
    (32 -> 19 -> 8 surviving 4-col orbits, pool 1,516 -> 472).
  - P3 & P4 ORB3[3]: Verified Type-B (1231-orbit) exact Farkas localization
    (forcing 3277 WLOG) + Wave-1/2 6-col MBF reductions (P3: 13 -> 8; P4: 13 -> 10).
  - Reduces open n_8 = 3 (profile, ORB3) pairs across {P1..P4} from 6 to 4:
    P3: ORB3[3, 16]; P4: ORB3[3, 16].

Properties:
  - 100% Python 3 standard library (zero external dependencies)
  - 100% arbitrary-precision integer arithmetic (zero floats)
  - Zero ast.Assert nodes (python3 -O safe via require())
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time as time_mod
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verify_zar14x20_w134_n8eq3_p3_p4_20261222 as base_v

DEFAULT_BUNDLE = (
    REPO_ROOT
    / "data"
    / "zar14x20_w134_n8eq3_p4_orb2_orb8_and_frontier_certs_20261223.json.xz.b64"
)
EXPECTED_XZ_SHA256 = "1e92a560d77a9d2bad6a76339b126feede57b7c225b73f6c8259fc7e68fb3c46"
P4_REM_M3 = {7: 5, 6: 9}


def _profile_params(prof: str) -> tuple[dict[str, list[int]], dict[int, int], dict[int, int], dict[int, int], dict[int, int]]:
    if prof == "P3":
        return base_v.P3_AP, {7: 9, 6: 7, 5: 1}, base_v.P3_REM_M1, base_v.P3_REM_M2, base_v.P3_REM_M3
    if prof == "P4":
        return base_v.P4_AP, {7: 8, 6: 9}, base_v.P4_REM_M1, base_v.P4_REM_M2, P4_REM_M3
    raise base_v.VerificationError(f"Unknown profile: {prof}")


def verify_4col_5col_6col_section(sec: dict[str, Any], require_closed: bool) -> dict[str, Any]:
    prof = sec["profile"]
    oi = int(sec["orb3_idx"])
    ap, _, rem1, rem2, rem3 = _profile_params(prof)
    orbs3 = base_v.enum_3col_orbits(8, 8, 8)
    cols3 = base_v.cols_from_3col(orbs3[oi])
    base_v.require(sec["cols3"] == cols3, f"{prof} ORB3[{oi}] cols3 mismatch")

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in base_v.TRIPLES]
    bt3 = [base_v.TRIPLES[i] for i, val in enumerate(cf3) if val >= 2]
    c7_all = [
        m
        for m in base_v.ALL_MASKS[7]
        if all((m & c).bit_count() in ap["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    o4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        o4.setdefault(base_v.canon4_w8887(cols3 + [m]), []).append(m)
    for ms in o4.values():
        ms.sort()

    stats = {"farkas": 0, "trivial": 0}
    by_k4 = {tuple(k["sig4"]): k for k in sec["killed_4col_orbs"]}
    surv4: dict[int, list[int]] = {}
    for k4 in sorted(o4.keys()):
        ms = o4[k4]
        rep = ms[0]
        if k4 in by_k4:
            krec = by_k4[k4]
            base_v.require(krec["rep"] == rep and krec["size"] == len(ms), f"{prof} ORB3[{oi}] Stage-0 mismatch rep={rep}")
            base_v.check_farkas_exact_bitset(cols3 + [rep], rem1, ap, krec["cert"], stats)
        else:
            surv4[rep] = list(ms)

    all_waves = list(sec.get("waves", [])) + list(sec.get("waves_6col", []))
    for wrec in all_waves:
        kind = wrec["kind"]
        pool = sorted(m for ms in surv4.values() for m in ms)
        pool_bs = base_v.masks_to_bs(7, pool)
        kills = wrec["kills"]
        if kind == "4col_self_tighten":
            for r4_s, krec in kills.items():
                r4 = int(r4_s)
                base_v.require(r4 in surv4 and len(surv4[r4]) == krec["orb_size"], f"4col tighten mismatch r4={r4}")
                base_v.check_farkas_exact_bitset(cols3 + [r4], rem1, ap, krec["cert"], stats, allowed_c7_bs=pool_bs)
            for r4_s in kills:
                del surv4[int(r4_s)]
        elif kind in ("5col_kills", "6col_kills"):
            for r4_s, brec in kills.items():
                r4 = int(r4_s)
                base_v.require(r4 in surv4 and len(surv4[r4]) == brec["orb_size"], f"5col/6col r4 mismatch r4={r4}")
                fixed4 = cols3 + [r4]
                cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in base_v.TRIPLES]
                bt4 = [base_v.TRIPLES[i] for i, val in enumerate(cf4) if val >= 2]
                cand5 = [
                    m
                    for m in pool
                    if (m & r4).bit_count() in ap["7_7"] and not any((m & t) == t for t in bt4)
                ]
                o5: dict[tuple[int, ...], list[int]] = {}
                for m in cand5:
                    o5.setdefault(base_v.canon5_s3(fixed4 + [m]), []).append(m)
                sub5_k = brec.get("sub5_kills", {})
                sub5_6k = brec.get("sub5_6col_kills", {})
                surv5_m: list[int] = []
                for _, ms5 in sorted(o5.items()):
                    ms5.sort()
                    r5 = ms5[0]
                    r5_s = str(r5)
                    if r5_s in sub5_k:
                        sk = sub5_k[r5_s]
                        base_v.require(sk["orb_size"] == len(ms5), f"sub5 orb_size mismatch r5={r5}")
                        base_v.check_farkas_exact_bitset(fixed4 + [r5], rem2, ap, sk["cert"], stats, allowed_c7_bs=pool_bs)
                    elif r5_s in sub5_6k:
                        sk6 = sub5_6k[r5_s]
                        base_v.require(sk6["orb_size"] == len(ms5), f"sub5_6col orb_size mismatch r5={r5}")
                        fixed5 = fixed4 + [r5]
                        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in base_v.TRIPLES]
                        bt5 = [base_v.TRIPLES[i] for i, val in enumerate(cf5) if val >= 2]
                        cand6 = [
                            m
                            for m in pool
                            if (m & r4).bit_count() in ap["7_7"]
                            and (m & r5).bit_count() in ap["7_7"]
                            and not any((m & t) == t for t in bt5)
                        ]
                        o6: dict[tuple[int, ...], list[int]] = {}
                        for m in cand6:
                            o6.setdefault(base_v.canon6_32box(fixed5 + [m]), []).append(m)
                        surv6_m: list[int] = []
                        for _, ms6 in sorted(o6.items()):
                            ms6.sort()
                            r6 = ms6[0]
                            r6_s = str(r6)
                            if r6_s in sk6["sub6_kills"]:
                                s6 = sk6["sub6_kills"][r6_s]
                                base_v.require(s6["orb_size"] == len(ms6), f"sub6 orb_size mismatch r6={r6}")
                                base_v.check_farkas_exact_bitset(fixed5 + [r6], rem3, ap, s6["cert"], stats, allowed_c7_bs=pool_bs)
                            else:
                                surv6_m.extend(ms6)
                        surv6_m.sort()
                        base_v.require(len(surv6_m) == sk6["surv6_count"], f"surv6_count mismatch r5={r5}")
                        base_v.check_farkas_exact_bitset(fixed5, rem2, ap, sk6["final_cert"], stats, allowed_c7_bs=base_v.masks_to_bs(7, surv6_m))
                    else:
                        surv5_m.extend(ms5)
                surv5_m.sort()
                base_v.require(len(surv5_m) == brec["surv5_count"], f"surv5_count mismatch r4={r4}")
                base_v.check_farkas_exact_bitset(fixed4, rem1, ap, brec["final_cert"], stats, allowed_c7_bs=base_v.masks_to_bs(7, surv5_m))
            for r4_s in kills:
                del surv4[int(r4_s)]
        else:
            raise base_v.VerificationError(f"Unknown wave kind: {kind}")

    if require_closed:
        base_v.require(len(surv4) == 0, f"{prof} ORB3[{oi}] expected CLOSED, rem={sorted(surv4.keys())}")
    else:
        base_v.require(sorted(surv4.keys()) == sec["remaining_4col_reps"], f"{prof} ORB3[{oi}] rem mismatch")
    return {
        "profile": prof,
        "orb3_idx": oi,
        "status": "CLOSED" if not surv4 else "OPEN",
        "remaining_4col_count": len(surv4),
        "remaining_pool": sum(len(ms) for ms in surv4.values()),
        "farkas": stats["farkas"],
        "trivial": stats["trivial"],
    }


def verify_orb3_3_section(sec: dict[str, Any]) -> dict[str, Any]:
    prof = sec["profile"]
    ap, rem0, rem1, rem2, rem3 = _profile_params(prof)
    orbs3 = base_v.enum_3col_orbits(8, 8, 8)
    cols3 = base_v.cols_from_3col(orbs3[3])
    base_v.require(sec["cols3"] == cols3 and sec["fixed_4th_col"] == 3277, f"{prof} ORB3[3] header mismatch")
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in base_v.TRIPLES]
    bt3 = [base_v.TRIPLES[i] for i, val in enumerate(cf3) if val >= 2]
    c7_3 = [
        m
        for m in base_v.ALL_MASKS[7]
        if all((m & c).bit_count() in ap["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    o4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_3:
        o4.setdefault(base_v.canon4_w8887(cols3 + [m]), []).append(m)
    for ms in o4.values():
        ms.sort()
    base_v.require(len(o4) == 2, f"{prof} ORB3[3] expected 2 4-col orbits")
    orb1231 = [ms for ms in o4.values() if ms[0] == 1231][0]

    stats = {"farkas": 0, "trivial": 0}
    base_v.check_farkas_exact_bitset(
        cols3, rem0, ap, sec["type_b_1231_kill_cert"], stats, allowed_c7_bs=base_v.masks_to_bs(7, orb1231)
    )

    fixed4 = cols3 + [3277]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in base_v.TRIPLES]
    bt4 = [base_v.TRIPLES[i] for i, val in enumerate(cf4) if val >= 2]
    cand5_init = [
        m
        for m in c7_3
        if (m & 3277).bit_count() in ap["7_7"] and not any((m & t) == t for t in bt4)
    ]
    o5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5_init:
        o5.setdefault(base_v.canon5_s3(fixed4 + [m]), []).append(m)
    surv5: dict[int, list[int]] = {ms[0]: sorted(ms) for ms in o5.values()}

    for wrec in sec["waves"]:
        pool5 = sorted(m for ms in surv5.values() for m in ms)
        pool5_bs = base_v.masks_to_bs(7, pool5)
        kind = wrec["kind"]
        base_v.require(kind == "6col_kills", f"Unexpected ORB3[3] wave kind: {kind}")
        for r5_s, krec in wrec["kills"].items():
            r5 = int(r5_s)
            base_v.require(r5 in surv5 and len(surv5[r5]) == krec["orb_size"], f"ORB3[3] r5 mismatch r5={r5}")
            fixed5 = fixed4 + [r5]
            cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in base_v.TRIPLES]
            bt5 = [base_v.TRIPLES[i] for i, val in enumerate(cf5) if val >= 2]
            cand6 = [
                m
                for m in pool5
                if (m & r5).bit_count() in ap["7_7"] and not any((m & t) == t for t in bt5)
            ]
            o6: dict[tuple[int, ...], list[int]] = {}
            for m in cand6:
                o6.setdefault(base_v.canon6_32box(fixed5 + [m]), []).append(m)
            surv6_m: list[int] = []
            for _, ms6 in sorted(o6.items()):
                ms6.sort()
                r6 = ms6[0]
                r6_s = str(r6)
                if r6_s in krec["sub6_kills"]:
                    s6 = krec["sub6_kills"][r6_s]
                    base_v.require(s6["orb_size"] == len(ms6), f"ORB3[3] sub6 mismatch r6={r6}")
                    base_v.check_farkas_exact_bitset(fixed5 + [r6], rem3, ap, s6["cert"], stats, allowed_c7_bs=pool5_bs)
                else:
                    surv6_m.extend(ms6)
            surv6_m.sort()
            base_v.require(len(surv6_m) == krec["surv6_count"], f"ORB3[3] surv6 mismatch r5={r5}")
            base_v.check_farkas_exact_bitset(fixed5, rem2, ap, krec["final_cert"], stats, allowed_c7_bs=base_v.masks_to_bs(7, surv6_m))
        for r5_s in wrec["kills"]:
            del surv5[int(r5_s)]

    base_v.require(sorted(surv5.keys()) == sec["remaining_5col_reps"], f"{prof} ORB3[3] rem5 mismatch")
    return {
        "profile": prof,
        "orb3_idx": 3,
        "type_b_1231_killed": True,
        "remaining_5col_count": len(surv5),
        "remaining_pool": sum(len(ms) for ms in surv5.values()),
        "farkas": stats["farkas"],
        "trivial": stats["trivial"],
    }


def verify_all(bundle_path: Path = DEFAULT_BUNDLE, check_hash: bool = True) -> dict[str, Any]:
    t0 = time_mod.perf_counter()
    obj, xz_bytes, xz_sha = base_v.load_xz_or_b64_bundle(bundle_path)
    if check_hash:
        base_v.require(xz_sha == EXPECTED_XZ_SHA256, f"Bundle SHA-256 mismatch: {xz_sha}")
    r_p4_o8 = verify_4col_5col_6col_section(obj["p4_orb8_closure"], require_closed=True)
    r_p4_o2 = verify_4col_5col_6col_section(obj["p4_orb2_closure"], require_closed=True)
    r_p3_o16 = verify_4col_5col_6col_section(obj["p3_orb16_reduction"], require_closed=False)
    r_p4_o16 = verify_4col_5col_6col_section(obj["p4_orb16_reduction"], require_closed=False)
    r_p3_o3 = verify_orb3_3_section(obj["p3_orb3_localization_and_6col"])
    r_p4_o3 = verify_orb3_3_section(obj["p4_orb3_localization_and_6col"])
    total_farkas = sum(r["farkas"] for r in (r_p4_o8, r_p4_o2, r_p3_o16, r_p4_o16, r_p3_o3, r_p4_o3))
    total_trivial = sum(r["trivial"] for r in (r_p4_o8, r_p4_o2, r_p3_o16, r_p4_o16, r_p3_o3, r_p4_o3))
    return {
        "status": "VERIFIED_OK",
        "xz_bytes": xz_bytes,
        "xz_sha256": xz_sha,
        "p4_orb8": r_p4_o8,
        "p4_orb2": r_p4_o2,
        "p3_orb16": r_p3_o16,
        "p4_orb16": r_p4_o16,
        "p3_orb3": r_p3_o3,
        "p4_orb3": r_p4_o3,
        "total_farkas": total_farkas,
        "total_trivial": total_trivial,
        "total_certificates_verified": total_farkas + total_trivial,
        "n8eq3_remaining_open_pairs_count": 4,
        "n8eq3_remaining_open_pairs": {
            "8:3,7:9,6:7,5:1": [3, 16],
            "8:3,7:8,6:9": [3, 16],
        },
        "elapsed_s": round(time_mod.perf_counter() - t0, 3),
    }


if __name__ == "__main__":
    out = verify_all()
    print(json.dumps(out, indent=2))
