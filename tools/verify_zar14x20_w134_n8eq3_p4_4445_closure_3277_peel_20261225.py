#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert)
exact-integer verifier for Zarankiewicz z(14,20;3,3) w=134 P4 = (8:3,7:8,6:9)
under tight77 (P4_AP['7_7']=[2,3,4], upstream PR #91):
  1. P4 ORB3[16] + 4445: COMPLETE CLOSURE (84/84 canonical 5-col orbits,
     222/222 masks) via Wave 1 (52 5-col Farkas) + Wave 2 (23 orbits via
     737 6-col Farkas + 2 5-col Farkas + 21 trivial <6) + Wave 3 (exhaustive
     7-clique enumeration of remaining 9 orbits / 29 masks -> 36/36 11-col
     Farkas refutations; 0 open sub-cases).
  2. P4 ORB3[3] + 3277: PARTIAL PEELING (3/13 canonical 5-col orbits closed:
     4887, 12375, 12630 via 200 6-col Farkas + 3 5-col Farkas, peeling 144
     masks 548 -> 404; 10/13 orbits / 404 masks remain OPEN).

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

import verify_zar14x20_w134_n8eq3_p3_p4_20261222 as bv  # noqa: E402

EXPECTED_TIGHT77_XZ_SHA256 = "07f5080f5a7aff3a52f087012ad55d32bd8a5e243a134d1db66b467fc03eb4c"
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


def cov_t_mask(m: int) -> int:
    bits = 0
    for i, t in enumerate(bv.TRIPLES):
        if (m & t) == t:
            bits |= 1 << i
    return bits


def enum_valid_7cliques(fixed4: list[int], pool: list[int]) -> list[list[int]]:
    n = len(pool)
    g1_0 = 0
    g2_0 = 0
    for c in fixed4:
        ct = cov_t_mask(c)
        g2_0 |= g1_0 & ct
        g1_0 |= ct
    covs = [cov_t_mask(m) for m in pool]
    adj = [0] * n
    for i in range(n):
        mi = pool[i]
        for j in range(i + 1, n):
            if (mi & pool[j]).bit_count() in (2, 3, 4):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    cliques: list[list[int]] = []

    def bt(chosen: list[int], cands: int, g1: int, g2: int) -> None:
        k = len(chosen)
        if k == 7:
            cliques.append([pool[i] for i in chosen])
            return
        need = 7 - k
        if cands.bit_count() < need:
            return
        rem = cands
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            cands ^= lsb
            cv = covs[v]
            if cv & g2:
                continue
            nc = cands & adj[v]
            if nc.bit_count() >= need - 1:
                bt(chosen + [v], nc, g1 | cv, g2 | (g1 & cv))

    bt([], (1 << n) - 1, g1_0, g2_0)
    return cliques


def verify_6col_mbf_step(
    fixed5: list[int],
    cur_pool: list[int],
    c6_certs: dict[str, Any],
    fc5: Any,
    stats: Counter,
) -> None:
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
    orbs6: dict[tuple[int, ...], list[int]] = {}
    for m in cand6:
        orbs6.setdefault(bv.canon6_32box(fixed5 + [m]), []).append(m)
    items6 = sorted((min(ms), sorted(ms)) for ms in orbs6.values())
    cur_pool_bs = bv.masks_to_bs(7, cur_pool)
    surv6: list[int] = []
    for r6, ms6 in items6:
        rk = str(r6)
        if rk in c6_certs:
            bv.check_farkas_exact_bitset(fixed5 + [r6], {7: 5, 6: 9}, P4_AP_TIGHT77, c6_certs[rk], stats, allowed_c7_bs=cur_pool_bs)
            stats["c6_farkas"] += 1
        else:
            surv6.extend(ms6)
    require(set(c6_certs.keys()).issubset({str(r6) for r6, _ in items6}), "Unexpected extra c6_certs keys")
    surv6.sort()
    if fc5 == "TRIV":
        require(len(surv6) < 6, f"TRIV claimed with surv6={len(surv6)} >= 6")
        stats["fc5_triv"] += 1
    else:
        require(isinstance(fc5, dict), "fc5 must be dict or TRIV")
        surv6_bs = bv.masks_to_bs(7, surv6)
        bv.check_farkas_exact_bitset(fixed5, {7: 6, 6: 9}, P4_AP_TIGHT77, fc5, stats, allowed_c7_bs=surv6_bs)
        stats["fc5_farkas"] += 1


def verify_bundle_dict(d: dict[str, Any]) -> dict[str, Any]:
    t0 = time.monotonic_ns()
    require(d.get("schema_version") == "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_v1", "Bad schema_version")
    require(d.get("upstream_tight77_xz_sha256") == EXPECTED_TIGHT77_XZ_SHA256, "Upstream tight77 SHA-256 mismatch")
    require(d.get("p4_ap_tight77") == P4_AP_TIGHT77, "P4_AP_TIGHT77 mismatch")
    stats: Counter = Counter()

    # --- Section 1: P4 ORB3[16] + 4445 COMPLETE CLOSURE ---
    s4 = d["p4_orb16_4445_closure"]
    cols16 = [16320, 15420, 13107]
    require(s4["profile"] == "8:3,7:8,6:9" and s4["orb3_idx"] == 16 and s4["cols3"] == cols16 and s4["r4"] == 4445, "4445 header mismatch")
    up7 = [477, 508, 892, 4303, 4445, 5461, 12367]
    require(s4["upstream_7_reps"] == up7, "4445 upstream_7_reps mismatch")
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
    surv4 = {min(ms): sorted(ms) for ms in o4.values() if min(ms) in set(up7)}
    require(len(surv4) == 7, "4445 7-orbit reconstruction failed")
    pool7_7 = sorted(m for ms in surv4.values() for m in ms)
    require(len(pool7_7) == 376, "4445 pool7_7 != 376")

    fixed4 = cols16 + [4445]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in bv.TRIPLES]
    bt4 = [bv.TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m
        for m in pool7_7
        if m != 4445 and (m & 4445).bit_count() in P4_AP_TIGHT77["7_7"] and not any((m & t) == t for t in bt4)
    ]
    require(len(cand5) == 222, f"4445 cand5={len(cand5)} != 222")
    orbs5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        orbs5.setdefault(bv.canon5_s3(fixed4 + [m]), []).append(m)
    orb5_map = {min(ms): sorted(ms) for ms in orbs5.values()}
    require(len(orb5_map) == 84, f"4445 orbs5={len(orb5_map)} != 84")

    # Wave 1: 5-col Farkas
    w1 = s4["wave1_5col_kills"]
    pool7_7_bs = bv.masks_to_bs(7, pool7_7)
    for r5_s, cert in sorted(w1.items(), key=lambda kv: int(kv[0])):
        r5 = int(r5_s)
        require(r5 in orb5_map, f"4445 w1 unknown rep {r5}")
        bv.check_farkas_exact_bitset(fixed4 + [r5], {7: 6, 6: 9}, P4_AP_TIGHT77, cert, stats, allowed_c7_bs=pool7_7_bs)
        stats["w1_4445_farkas"] += 1
    surv5_orbs = {r: ms for r, ms in orb5_map.items() if str(r) not in w1}
    require(len(surv5_orbs) == 32, f"4445 surv5_orbs={len(surv5_orbs)} != 32")

    # Wave 2: 6-col MBF on surviving 32-orbit pool
    cur_pool_w2 = sorted(m for ms in surv5_orbs.values() for m in ms)
    w2 = s4["wave2_6col_mbf_kills"]
    for r5_s, rec in sorted(w2.items(), key=lambda kv: int(kv[0])):
        r5 = int(r5_s)
        require(r5 in surv5_orbs, f"4445 w2 unknown rep {r5}")
        verify_6col_mbf_step(fixed4 + [r5], cur_pool_w2, rec["c6_certs"], rec["fc5"], stats)
        stats["w2_4445_orbs_closed"] += 1
    surv_w2 = {r: ms for r, ms in surv5_orbs.items() if str(r) not in w2}
    require(sorted(surv_w2.keys()) == s4["wave3_pool9_reps"], "4445 wave3_pool9_reps mismatch")
    pool9 = sorted(m for ms in surv_w2.values() for m in ms)
    require(len(surv_w2) == 9 and len(pool9) == 29, f"4445 pool9 mismatch: {len(surv_w2)}/{len(pool9)}")

    # Wave 3: Exhaustive 7-clique enumeration on pool9 + 11-col Farkas
    cliques7 = enum_valid_7cliques(fixed4, pool9)
    w3_recs = s4["wave3_7clique_11col_kills"]
    require(len(cliques7) == 36 and len(w3_recs) == 36, f"4445 cliques7={len(cliques7)} w3={len(w3_recs)}")
    cert_by_cl = {tuple(rec["clique"]): rec["cert"] for rec in w3_recs}
    require(len(cert_by_cl) == 36, "4445 duplicate clique certs")
    for cl in cliques7:
        key = tuple(cl)
        require(key in cert_by_cl, f"4445 missing 7-clique cert for {cl}")
        bv.check_farkas_exact_bitset(fixed4 + cl, {6: 9}, P4_AP_TIGHT77, cert_by_cl[key], stats)
        stats["w3_4445_11col_farkas"] += 1

    # --- Section 2: P4 ORB3[3] + 3277 PARTIAL PEELING (3/13 closed, 10/13 open) ---
    s3 = d["p4_orb3_3277_peel"]
    require(s3["profile"] == "8:3,7:8,6:9" and s3["orb3_idx"] == 3 and s3["r4"] == 3277, "3277 header mismatch")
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
    alive_orbs_3: dict[tuple[int, ...], list[int]] = {k: sorted(ms) for k, ms in o5_3.items()}
    require(len(alive_orbs_3) == 13 and sum(len(ms) for ms in alive_orbs_3.values()) == 548, "3277 initial 13-orbit/548-mask check failed")

    for step in s3["peel_steps"]:
        r5 = int(step["r5"])
        okey = bv.canon5_s3(fixed4_3 + [r5])
        require(okey in alive_orbs_3 and r5 in alive_orbs_3[okey] and len(alive_orbs_3[okey]) == int(step["orbit_size"]), f"3277 peel step rep/size mismatch for {r5}")
        cur_pool_3 = sorted(m for ms in alive_orbs_3.values() for m in ms)
        verify_6col_mbf_step(fixed4_3 + [r5], cur_pool_3, step["c6_certs"], step["fc5"], stats)
        del alive_orbs_3[okey]
        stats["peel_3277_orbs_closed"] += 1

    rem_keys_claimed: set[tuple[int, ...]] = set()
    for rec in s3["remaining_open_orbs"]:
        r5 = int(rec["r5"])
        okey = bv.canon5_s3(fixed4_3 + [r5])
        require(okey in alive_orbs_3 and r5 in alive_orbs_3[okey] and len(alive_orbs_3[okey]) == int(rec["orbit_size"]), f"3277 remaining orb mismatch for {r5}")
        rem_keys_claimed.add(okey)
    require(rem_keys_claimed == set(alive_orbs_3.keys()), "3277 remaining_open_orbs set mismatch")
    require(len(alive_orbs_3) == 10 and sum(len(ms) for ms in alive_orbs_3.values()) == 404, "3277 remaining 10-orbit/404-mask check failed")

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        "status": "ZAR14X20_W134_N8EQ3_P4_4445_CLOSED_3277_PEEL_VERIFIED_OK",
        "elapsed_ms": elapsed_ms,
        "p4_orb16_4445": "CLOSED_84_OF_84_CONDITIONAL_ON_TIGHT77",
        "p4_orb3_3277": "PARTIAL_3_OF_13_CLOSED_10_OPEN_404_MASKS",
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
    default_path = HERE.parent / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    res = verify_bundle_bytes(load_xz_or_b64(path))
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
