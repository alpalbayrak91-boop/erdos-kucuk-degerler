#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert, zero byte-36)
exact-integer verifier for Zarankiewicz z(14,20;3,3) w=134 P4 = (8:3,7:8,6:9)
complete ov(7,7)=5 elimination across both remaining open n_8=3 orbits:
  - P4 ORB3[16]: 11 -> 7 4-col orbit reduction (628 -> 376 masks) + 8/8 ov(7,7)==5
    exact integer Farkas refutations.
  - P4 ORB3[3] + 3277: 0 reps with ov(m, 3277)==5 + 55/55 ov(7,7)==5 exact integer
    Farkas refutations.

Author: Alp Albayrak (Istanbul, Turkiye)
Package: FLEX-202612220317-0458F9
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
import verify_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221 as v3  # noqa: E402

EXPECTED_PR74_XZ_SHA256 = "1e92a560d77a9d2bad6a76339b126feede57b7c225b73f6c8259fc7e68fb3c46"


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
    require(d.get("schema_version") == "zar14x20_w134_n8eq3_p4_tight77_v1", "Bad schema_version")
    require(d.get("upstream_pr74_xz_sha256") == EXPECTED_PR74_XZ_SHA256, "Upstream PR74 SHA-256 mismatch")

    stats: Counter = Counter()

    # --- 1. P4 ORB3[16] ---
    s16 = d["p4_orb16_tight77"]
    cols16 = [16320, 15420, 13107]
    require(s16["profile"] == "8:3,7:8,6:9" and s16["orb3_idx"] == 16 and s16["cols3"] == cols16, "P4 ORB16 header mismatch")
    cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in bv.TRIPLES]
    bt3 = [bv.TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_all = [
        m
        for m in bv.ALL_MASKS[7]
        if all((m & c).bit_count() in v3.P4_AP["7_8"] for c in cols16)
        and not any((m & t) == t for t in bt3)
    ]
    o4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        o4.setdefault(bv.canon4_w8887(cols16 + [m]), []).append(m)
    up11 = [247, 477, 501, 508, 892, 1367, 1397, 4303, 4445, 5461, 12367]
    require(sorted(int(x) for x in s16["upstream_11_reps"]) == up11, "P4 ORB16 upstream_11_reps mismatch")
    surv4 = {min(ms): sorted(ms) for ms in o4.values() if min(ms) in set(up11)}
    require(len(surv4) == 11, "P4 ORB16 orbit reconstruction failed")
    pool7_11 = sorted(m for ms in surv4.values() for m in ms)
    require(len(pool7_11) == 628, "P4 ORB16 pool7_11 != 628")

    pool6 = v3.verify_c6_pool_sieve_stdlib(
        cols16, pool7_11, {7: 8, 6: 8}, v3.P4_AP, s16["c6_4col_sieve_kills"], s16["pool6_surv_count"], stats
    )
    require(len(pool6) == s16["pool6_surv_count"], "P4 ORB16 pool6 count mismatch")

    jk = s16["joint_iter5_kills"]
    require(sorted(int(k) for k in jk.keys()) == [247, 501, 1367, 1397], "Unexpected joint_iter5_kills keys")
    for r4_s, krec in sorted(jk.items(), key=lambda kv: int(kv[0])):
        r4 = int(r4_s)
        v3.verify_iter_5col_joint_stdlib(
            cols16, r4, surv4[r4], pool7_11, pool6, {7: 7, 6: 9}, {7: 6, 6: 9}, v3.P4_AP, krec, stats
        )
        del surv4[r4]
    require(sorted(surv4.keys()) == [477, 508, 892, 4303, 4445, 5461, 12367], "P4 ORB16 remaining_7_reps mismatch")
    require(sorted(surv4.keys()) == s16["remaining_7_reps"], "P4 ORB16 remaining_7_reps field mismatch")
    pool7_7 = sorted(m for ms in surv4.values() for m in ms)
    require(len(pool7_7) == 376 and s16["remaining_pool7_count"] == 376, "P4 ORB16 pool7_7 != 376")

    # Reconstruct ALL valid ov(7,7)==5 5-col orbits on pool7_7
    ov5_16_orbs: dict[tuple[int, ...], list[tuple[int, int]]] = {}
    for i in range(len(pool7_7)):
        m1 = pool7_7[i]
        for j in range(i + 1, len(pool7_7)):
            m2 = pool7_7[j]
            if (m1 & m2).bit_count() == 5:
                inter = m1 & m2
                if any((inter & t) == t and cf3[ti] >= 1 for ti, t in enumerate(bv.TRIPLES)):
                    continue
                k5 = bv.canon5_s3(cols16 + [m1, m2])
                ov5_16_orbs.setdefault(k5, []).append((m1, m2))
    by_sig5 = {tuple(x["sig5"]): x for x in s16["ov5_5col_kills"]}
    require(len(by_sig5) == len(ov5_16_orbs) == 8, f"P4 ORB16 ov5 orbit count mismatch: {len(by_sig5)} vs {len(ov5_16_orbs)}")
    for k5, prs in sorted(ov5_16_orbs.items()):
        require(k5 in by_sig5, f"Missing P4 ORB16 ov5 orbit {k5}")
        krec = by_sig5[k5]
        rep_pr = list(min(prs))
        require(krec["pair"] == rep_pr and krec["orb_size"] == len(prs), f"P4 ORB16 ov5 metadata mismatch {rep_pr}")
        v3.verify_mbf_cert_stdlib(
            cols16 + rep_pr, {7: 6, 6: 9}, v3.P4_AP, krec["cert"], {7: pool7_7, 6: pool6}, stats
        )

    # --- 2. P4 ORB3[3] + 3277 ---
    s3 = d["p4_orb3_tight77"]
    cols3 = [16320, 15420, 1020]
    fixed4 = cols3 + [3277]
    require(s3["profile"] == "8:3,7:8,6:9" and s3["orb3_idx"] == 3 and s3["cols3"] == cols3 and s3["fixed_4th_col"] == 3277, "P4 ORB3 header mismatch")
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in bv.TRIPLES]
    bt4 = [bv.TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m
        for m in bv.ALL_MASKS[7]
        if all((m & c).bit_count() in v3.P4_AP["7_8"] for c in cols3)
        and (m & 3277).bit_count() in v3.P4_AP["7_7"]
        and not any((m & t) == t for t in bt4)
    ]
    o5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        o5.setdefault(bv.canon5_s3(fixed4 + [m]), []).append(m)
    up10 = [1367, 4439, 4879, 5461, 5462, 12629, 13063, 13069, 13070, 13077]
    require(sorted(int(x) for x in s3["upstream_10_reps"]) == up10, "P4 ORB3 upstream_10_reps mismatch")
    surv5 = {ms[0]: sorted(ms) for ms in o5.values() if ms[0] in set(up10)}
    require(len(surv5) == 10, "P4 ORB3 orbit reconstruction failed")
    pool7_o3 = sorted(m for ms in surv5.values() for m in ms)
    require(len(pool7_o3) == 404 and s3["upstream_pool7_count"] == 404, "P4 ORB3 pool7 != 404")
    require(all((m & 3277).bit_count() != 5 for m in pool7_o3), "Unexpected ov(m, 3277)==5")

    ov5_o3_orbs: dict[tuple[int, ...], list[tuple[int, int]]] = {}
    for i in range(len(pool7_o3)):
        m1 = pool7_o3[i]
        for j in range(i + 1, len(pool7_o3)):
            m2 = pool7_o3[j]
            if (m1 & m2).bit_count() == 5:
                inter = m1 & m2
                if any((inter & t) == t and cf4[ti] >= 1 for ti, t in enumerate(bv.TRIPLES)):
                    continue
                k6 = bv.canon6_32box(fixed4 + [m1, m2])
                ov5_o3_orbs.setdefault(k6, []).append((m1, m2))
    by_sig6 = {tuple(x["sig6"]): x for x in s3["ov5_6col_kills"]}
    require(len(by_sig6) == len(ov5_o3_orbs) == 55, f"P4 ORB3 ov5 orbit count mismatch: {len(by_sig6)} vs {len(ov5_o3_orbs)}")
    for k6, prs in sorted(ov5_o3_orbs.items()):
        require(k6 in by_sig6, f"Missing P4 ORB3 ov5 orbit {k6}")
        krec = by_sig6[k6]
        rep_pr = list(min(prs))
        require(krec["pair"] == rep_pr and krec["orb_size"] == len(prs), f"P4 ORB3 ov5 metadata mismatch {rep_pr}")
        v3.verify_mbf_cert_stdlib(
            fixed4 + rep_pr, {7: 5, 6: 9}, v3.P4_AP, krec["cert"], {7: pool7_o3}, stats
        )

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        "status": "ZAR14X20_W134_N8EQ3_P4_TIGHT77_VERIFIED_OK",
        "p4_orb16_orbits_before": 11,
        "p4_orb16_orbits_after": 7,
        "p4_orb16_pool_before": 628,
        "p4_orb16_pool_after": 376,
        "p4_orb16_ov5_killed": 8,
        "p4_orb3_ov5_killed": 55,
        "total_ov5_killed": 63,
        "total_farkas_certs_verified": int(stats["mbf_farkas"]),
        "total_trivial_certs_verified": int(stats["mbf_trivial_pool_lt"]),
        "elapsed_ms": int(elapsed_ms),
    }


def verify_bundle_bytes(xz_bytes: bytes) -> dict[str, Any]:
    d = json.loads(lzma.decompress(xz_bytes).decode("utf-8"))
    res = verify_bundle_dict(d)
    res["bundle_xz_bytes"] = len(xz_bytes)
    res["bundle_sha256"] = hashlib.sha256(xz_bytes).hexdigest()
    return res


def main() -> int:
    if len(sys.argv) > 1:
        bp = Path(sys.argv[1])
    else:
        cand_b64 = HERE.parent / "data" / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64"
        bp = cand_b64 if cand_b64.is_file() else (HERE / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64")
    res = verify_bundle_bytes(load_xz_or_b64(bp))
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
