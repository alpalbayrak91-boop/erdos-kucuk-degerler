#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert)
exact-integer verifier for Zarankiewicz z(14,20;3,3) w=134 P4 = (8:3,7:8,6:9)
under tight77 (PR #91) and 4445+3277-peel (PR #92):
  1. P4 ORB3[16] + 477: COMPLETE CLOSURE (15/15 canonical 5-col orbits,
     171 exact integer Farkas certs: 7 Wave-1 5-col + 164 Wave-2 6-col),
     reducing P4 ORB3[16] strictly to T5461 U core32 (160 masks).
  2. P4 ORB3[16] T5461 U core32: verifies core32 max_clique <= 4 and
     63/77 canonical T5461 k-cliques (k=4: 60/66, k=5: 3/6) via 63 exact
     integer Farkas certs; 14/77 cliques remain OPEN in Farkas.
  3. P4 ORB3[3] + 3277 + 12629: COMPLETE CLOSURE of 12629 (sz=48) via
     88 exact integer Farkas certs (64 6-col MBF + 24 iter1 6-col -> rem=0),
     peeling 3277 from 404 -> 356 masks (4/13 closed, 9/13 OPEN).

Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import base64
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_zar14x20_w134_n8eq3_p3_closure_20261221 as v3  # noqa: E402
import verify_zar14x20_w134_n8eq3_p3_p4_20261222 as bv  # noqa: E402

EXPECTED_PR92_XZ_SHA256 = "015263e2f36be57016c9444d014807908e86dee4a83fbe86d978547f2331da87"
P4_AP_TIGHT77: dict[str, list[int]] = {
    "6_6": [0, 1, 2, 3, 4],
    "6_7": [0, 1, 2, 3, 4],
    "6_8": [1, 2, 3, 4, 5],
    "7_7": [2, 3, 4],
    "7_8": [2, 3, 4, 5],
    "8_8": [3, 4],
}


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def load_xz_or_b64(path: Path) -> bytes:
    if path.name.endswith(".b64"):
        return base64.b64decode(path.read_text(encoding="ascii"))
    return path.read_bytes()


def verify_bundle_dict(d: dict[str, Any]) -> dict[str, Any]:
    t0 = time.monotonic_ns()
    require(d.get("schema_version") == "zar14x20_w134_n8eq3_p4_477_t5461_12629_v1", "Bad schema_version")
    require(d.get("upstream_pr92_xz_sha256") == EXPECTED_PR92_XZ_SHA256, "Upstream PR92 SHA-256 mismatch")
    require(d.get("p4_ap_tight77") == P4_AP_TIGHT77, "P4_AP_TIGHT77 mismatch")
    stats: Counter = Counter()

    # --- Section 1: P4 ORB3[16] + 477 COMPLETE CLOSURE ---
    s477 = d["p4_orb16_477_closure"]
    cols16 = [16320, 15420, 13107]
    require(s477["profile"] == "8:3,7:8,6:9" and s477["orb3_idx"] == 16 and s477["cols3"] == cols16 and s477["r4"] == 477, "477 header mismatch")
    up6 = [477, 508, 892, 4303, 5461, 12367]
    require(s477["upstream_6_reps"] == up6, "477 upstream_6_reps mismatch")
    cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in bv.TRIPLES]
    bt3 = [bv.TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_all = [
        m
        for m in bv.ALL_MASKS[7]
        if all((m & c).bit_count() in P4_AP_TIGHT77["7_8"] for c in cols16)
        and not any((m & t) == t for t in bt3)
    ]
    o4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        o4.setdefault(bv.canon4_w8887(cols16 + [m]), []).append(m)
    surv4 = {min(ms): sorted(ms) for ms in o4.values() if min(ms) in set(up6)}
    require(len(surv4) == 6, "477 6-orbit reconstruction failed")
    pool184 = sorted(m for ms in surv4.values() for m in ms)
    require(len(pool184) == 184, f"477 pool184={len(pool184)} != 184")

    fixed4 = cols16 + [477]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in bv.TRIPLES]
    bt4 = [bv.TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m
        for m in pool184
        if m != 477 and (m & 477).bit_count() in P4_AP_TIGHT77["7_7"] and not any((m & t) == t for t in bt4)
    ]
    require(len(cand5) == 142, f"477 cand5={len(cand5)} != 142")
    o5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        o5.setdefault(bv.canon5_s3(fixed4 + [m]), []).append(m)
    orb5_map = {min(ms): sorted(ms) for ms in o5.values()}
    require(len(orb5_map) == 15, f"477 orbs5={len(orb5_map)} != 15")

    w1 = s477["wave1_5col_kills"]
    pool184_bs = bv.masks_to_bs(7, pool184)
    for r5_s, cert in sorted(w1.items(), key=lambda kv: int(kv[0])):
        r5 = int(r5_s)
        require(r5 in orb5_map, f"477 w1 unknown rep {r5}")
        bv.check_farkas_exact_bitset(fixed4 + [r5], {7: 6, 6: 9}, P4_AP_TIGHT77, cert, stats, allowed_c7_bs=pool184_bs)
        stats["w1_477_farkas"] += 1
    surv5 = {r: ms for r, ms in orb5_map.items() if str(r) not in w1}
    require(len(surv5) == 8, f"477 surv5={len(surv5)} != 8")

    for step in s477["wave2_6col_peel_steps"]:
        r5 = int(step["r5"])
        require(r5 in surv5, f"477 w2 unknown rep {r5}")
        cur_pool = sorted(m for ms in surv5.values() for m in ms)
        fixed5 = fixed4 + [r5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in bv.TRIPLES]
        bt5 = [bv.TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        fset = set(fixed5)
        cand6 = [
            m
            for m in cur_pool
            if m not in fset
            and not any((m & t) == t for t in bt5)
            and all(
                (m & c).bit_count() in (P4_AP_TIGHT77["7_8"] if c.bit_count() == 8 else P4_AP_TIGHT77["7_7"])
                for c in fixed5
            )
        ]
        o6: dict[tuple[int, ...], list[int]] = {}
        for m in cand6:
            o6.setdefault(bv.canon6_32box(fixed5 + [m]), []).append(m)
        items6 = sorted((min(ms), sorted(ms)) for ms in o6.values())
        cur_pool_bs = bv.masks_to_bs(7, cur_pool)
        c6_certs = step["c6_certs"]
        require(set(c6_certs.keys()) == {str(r6) for r6, _ in items6}, f"477 w2 r5={r5} incomplete c6_certs")
        for r6, _ in items6:
            bv.check_farkas_exact_bitset(fixed5 + [r6], {7: 5, 6: 9}, P4_AP_TIGHT77, c6_certs[str(r6)], stats, allowed_c7_bs=cur_pool_bs)
            stats["w2_477_c6_farkas"] += 1
        del surv5[r5]
        stats["w2_477_orbs_closed"] += 1
    require(len(surv5) == 0, f"477 not fully closed: {sorted(surv5.keys())}")

    # --- Section 2: P4 ORB3[16] T5461 U core32 Farkas (63/77 closed, 14/77 open) ---
    st54 = d["p4_orb16_t5461_core32_farkas"]
    require(st54["core32_reps"] == [508, 892, 4303, 12367], "core32_reps mismatch")
    core32 = sorted(m for r in [508, 892, 4303, 12367] for m in surv4[r])
    require(len(core32) == 32, "core32 != 32")
    v3.verify_core32_max_clique_4(cols16, core32)
    core32_bs = bv.masks_to_bs(7, core32)
    orbs_t54, _ = v3.enum_t5461_clqs(cols16, "orb16")
    for k in [8, 7, 6, 5, 4]:
        k_s = str(k)
        rem = {6: 9} if k == 8 else {7: 8 - k, 6: 9}
        allowed = None if k == 8 else core32_bs
        cert_map = {tuple(rec["clq"]): rec["cert"] for rec in st54["farkas_by_k"][k_s]}
        open_set = {tuple(clq) for clq in st54["open_clqs_by_k"][k_s]}
        require(not (set(cert_map.keys()) & open_set), f"T5461 k={k} overlap closed/open")
        expected = {tuple(clq) for clq in orbs_t54[k]}
        require((set(cert_map.keys()) | open_set) == expected, f"T5461 k={k} partition mismatch")
        for clq_t, cert in cert_map.items():
            bv.check_farkas_exact_bitset(cols16 + list(clq_t), rem, P4_AP_TIGHT77, cert, stats, allowed_c7_bs=allowed)
            stats["t5461_farkas"] += 1
        stats["t5461_open"] += len(open_set)
    require(stats["t5461_farkas"] == 63 and stats["t5461_open"] == 14, "T5461 63/14 count mismatch")

    # --- Section 3: P4 ORB3[3] + 3277 + 12629 COMPLETE CLOSURE ---
    s12 = d["p4_orb3_3277_12629_closure"]
    require(s12["r4"] == 3277 and s12["r5"] == 12629 and s12["orbit_size"] == 48, "12629 header mismatch")
    require(s12["upstream_closed_reps"] == [4887, 12375, 12630], "12629 upstream_closed_reps mismatch")
    orbs3 = bv.enum_3col_orbits(8, 8, 8)
    cols3 = bv.cols_from_3col(orbs3[3])
    fixed4_3 = cols3 + [3277]
    cf3_3 = [sum(1 for c in cols3 if (c & t) == t) for t in bv.TRIPLES]
    bt3_3 = [bv.TRIPLES[i] for i, v in enumerate(cf3_3) if v >= 2]
    c7_3 = [
        m
        for m in bv.ALL_MASKS[7]
        if all((m & c).bit_count() in P4_AP_TIGHT77["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3_3)
    ]
    cf4_3 = [sum(1 for c in fixed4_3 if (c & t) == t) for t in bv.TRIPLES]
    bt4_3 = [bv.TRIPLES[i] for i, v in enumerate(cf4_3) if v >= 2]
    cand5_3 = [
        m
        for m in c7_3
        if (m & 3277).bit_count() in P4_AP_TIGHT77["7_7"] and not any((m & t) == t for t in bt4_3)
    ]
    o5_3: dict[tuple[int, ...], list[int]] = {}
    for m in cand5_3:
        o5_3.setdefault(bv.canon5_s3(fixed4_3 + [m]), []).append(m)
    for r in (4887, 12375, 12630):
        del o5_3[bv.canon5_s3(fixed4_3 + [r])]
    pool404 = sorted(m for ms in o5_3.values() for m in ms)
    require(len(o5_3) == 10 and len(pool404) == 404, "3277 pool404 reconstruction failed")
    okey_12629 = bv.canon5_s3(fixed4_3 + [12629])
    require(okey_12629 in o5_3 and len(o5_3[okey_12629]) == 48, "12629 orbit check failed")

    fixed5_12 = fixed4_3 + [12629]
    cf5_12 = [sum(1 for c in fixed5_12 if (c & t) == t) for t in bv.TRIPLES]
    bt5_12 = [bv.TRIPLES[i] for i, v in enumerate(cf5_12) if v >= 2]
    fset_12 = set(fixed5_12)
    cand6_12 = [
        m
        for m in pool404
        if m not in fset_12
        and not any((m & t) == t for t in bt5_12)
        and all(
            (m & c).bit_count() in (P4_AP_TIGHT77["7_8"] if c.bit_count() == 8 else P4_AP_TIGHT77["7_7"])
            for c in fixed5_12
        )
    ]
    o6_12: dict[tuple[int, ...], list[int]] = {}
    for m in cand6_12:
        o6_12.setdefault(bv.canon6_32box(fixed5_12 + [m]), []).append(m)
    pool404_bs = bv.masks_to_bs(7, pool404)
    c6_map_12 = {int(k): v for k, v in s12["c6_certs"].items()}
    surv6_12: list[int] = []
    used_c6 = 0
    for ms in o6_12.values():
        hits = [x for x in ms if x in c6_map_12]
        if hits:
            r6 = hits[0]
            bv.check_farkas_exact_bitset(fixed5_12 + [r6], {7: 5, 6: 9}, P4_AP_TIGHT77, c6_map_12[r6], stats, allowed_c7_bs=pool404_bs)
            stats["c6_12629_farkas"] += 1
            used_c6 += 1
        else:
            surv6_12.extend(ms)
    require(used_c6 == len(c6_map_12) == 64, f"12629 c6_certs count={used_c6}")
    surv6_12.sort()
    require(len(surv6_12) == 24, f"12629 surv6={len(surv6_12)} != 24")

    surv6_12_bs = bv.masks_to_bs(7, surv6_12)
    it1 = {int(k): v for k, v in s12["iter1_kills"].items()}
    require(set(it1.keys()) == set(surv6_12), "12629 iter1_kills must cover all 24 surviving masks")
    for m in surv6_12:
        bv.check_farkas_exact_bitset(fixed5_12 + [m], {7: 5, 6: 9}, P4_AP_TIGHT77, it1[m], stats, allowed_c7_bs=surv6_12_bs)
        stats["iter1_12629_farkas"] += 1

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        "status": "ZAR14X20_W134_N8EQ3_P4_477_T5461_12629_VERIFIED_OK",
        "elapsed_ms": elapsed_ms,
        "p4_orb16_477": "CLOSED_15_OF_15",
        "p4_orb16_t5461_core32": "PARTIAL_63_OF_77_FARKAS_14_OPEN",
        "p4_orb3_3277_12629": "CLOSED_4_OF_13_ORBITS_356_MASKS_OPEN",
        "stats": dict(sorted(stats.items())),
    }


def verify_bundle_bytes(xz_bytes: bytes) -> dict[str, Any]:
    raw = lzma.decompress(xz_bytes)
    d = json.loads(raw.decode("utf-8"))
    res = verify_bundle_dict(d)
    res["xz_sha256"] = hashlib.sha256(xz_bytes).hexdigest()
    res["json_sha256"] = hashlib.sha256(raw).hexdigest()
    return res


def main() -> int:
    default_path = HERE.parent / "data" / "zar14x20_w134_n8eq3_p4_477_t5461_12629_certs_20261225.json.xz.b64"
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    res = verify_bundle_bytes(load_xz_or_b64(path))
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
