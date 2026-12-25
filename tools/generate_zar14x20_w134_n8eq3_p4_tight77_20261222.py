#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact-integer Farkas certificate bundle eliminating ov(7,7)=5 across
both remaining open n_8=3 orbits of P4 = (8:3,7:8,6:9) in Zarankiewicz
z(14,20;3,3) at w=134:
  1. P4 ORB3[16]: eliminates 4 additional 4-col orbits (247, 501, 1367, 1397)
     via weight-6 pool sieve + joint c_7 x c_6 5-col self-tightening
     (11 -> 7 surviving 4-col orbits, pool 628 -> 376),
     then proves all 8/8 valid ov(7,7)==5 5-col orbits Farkas-infeasible.
  2. P4 ORB3[3] + 3277: verifies 0 surviving reps have ov(r, 3277)==5,
     and proves all 55/55 valid ov(7,7)==5 6-col orbits Farkas-infeasible.

Tightens P4_AP['7_7'] from [2,3,4,5] to [2,3,4] across the entire remaining
n_8=3 frontier, unlocking both Pure-RUP LRAT T5461 barriers on P4.
Author: Alp Albayrak (Istanbul, Turkiye)
Package: FLEX-202612220317-0458F9
"""
from __future__ import annotations

import base64
import hashlib
import json
import lzma
from multiprocessing import Pool
import os
from pathlib import Path
import sys
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

HERE = Path(__file__).resolve().parent
REPO_CANDIDATES = [
    HERE.parent,
    Path("/tmp/mul_ekd_p3_wt"),
]
for cand in REPO_CANDIDATES:
    if (cand / "tools" / "verify_zar14x20_w134_n8eq3_p3_p4_20261222.py").is_file():
        if str(cand / "tools") not in sys.path:
            sys.path.insert(0, str(cand / "tools"))
        REPO_ROOT = cand
        break
else:
    raise RuntimeError("Could not locate erdos-kucuk-degerler tools directory")

import verify_zar14x20_w134_n8eq3_p3_p4_20261222 as bv  # noqa: E402
import generate_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221 as g  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def main() -> None:
    t0 = time.time()
    pr74_path = (
        REPO_ROOT
        / "data"
        / "zar14x20_w134_n8eq3_p4_orb2_orb8_and_frontier_certs_20261223.json.xz.b64"
    )
    pr74_xz = base64.b64decode(pr74_path.read_text(encoding="ascii"))
    pr74_sha = hashlib.sha256(pr74_xz).hexdigest()
    pr74 = json.loads(lzma.decompress(pr74_xz).decode("utf-8"))

    pool_mp = Pool(4)
    try:
        # --- 1. P4 ORB3[16]: 11 -> 7 reduction + 8/8 ov(7,7)==5 elimination ---
        cols16 = [16320, 15420, 13107]
        cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in bv.TRIPLES]
        bt3 = [bv.TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
        c7_all = [
            m
            for m in bv.ALL_MASKS[7]
            if all((m & c).bit_count() in g.P4_AP["7_8"] for c in cols16)
            and not any((m & t) == t for t in bt3)
        ]
        o4 = {}
        for m in c7_all:
            o4.setdefault(bv.canon4_w8887(cols16 + [m]), []).append(m)
        rem11_reps = sorted(int(x) for x in pr74["p4_orb16_reduction"]["remaining_4col_reps"])
        surv4 = {min(ms): sorted(ms) for ms in o4.values() if min(ms) in set(rem11_reps)}
        require(len(surv4) == 11, f"Expected 11 P4 ORB16 orbits, got {len(surv4)}")
        pool7_11 = sorted(m for ms in surv4.values() for m in ms)
        require(len(pool7_11) == 628, f"Expected 628 masks, got {len(pool7_11)}")

        # Weight-6 pool sieve on cols16 with pool7_11
        direct_kills = {}
        killed6, pool6 = g.build_c6_pool_sieve(pool_mp, cols16, pool7_11, {7: 8, 6: 8}, g.P4_AP)
        print(f"[P4 ORB16] c6 sieve killed={len(killed6)}, pool6={len(pool6)} ({time.time()-t0:.1f}s)", flush=True)

        # Joint c7 x c6 iterated 5-col kills on [247, 501, 1367, 1397]
        joint_kills = {}
        for r4 in (247, 501, 1367, 1397):
            rec = g.iter_5col_joint_close(
                pool_mp, cols16, r4, surv4[r4], pool7_11, pool6, {7: 7, 6: 9}, {7: 6, 6: 9}, g.P4_AP, max_it=6
            )
            require(rec is not None, f"Expected P4 ORB16 r4={r4} to die")
            joint_kills[str(r4)] = rec
        for r4 in (247, 501, 1367, 1397):
            del surv4[r4]
        pool7_7 = sorted(m for ms in surv4.values() for m in ms)
        require(sorted(surv4.keys()) == [477, 508, 892, 4303, 4445, 5461, 12367], f"Unexpected surv4 {sorted(surv4.keys())}")
        require(len(pool7_7) == 376, f"Expected 376 masks, got {len(pool7_7)}")
        print(f"[P4 ORB16] reduced 11->7 orbits (628->376 masks) ({time.time()-t0:.1f}s)", flush=True)

        # ov(7,7)==5 5-col orbit elimination on pool7_7
        ov5_16_orbs = {}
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
        ov5_16_items = sorted(ov5_16_orbs.items(), key=lambda kv: min(kv[1]))
        res_ov5_16 = pool_mp.map(
            g.extract_mbf_farkas_job,
            [(cols16 + list(min(prs)), {7: 6, 6: 9}, g.P4_AP, {7: pool7_7, 6: pool6}) for _, prs in ov5_16_items],
        )
        ov5_16_kills = []
        for (k5, prs), cert in zip(ov5_16_items, res_ov5_16):
            require(cert is not None, f"Surviving P4 ORB16 ov5 orbit {min(prs)}")
            ov5_16_kills.append({
                "sig5": list(k5),
                "pair": list(min(prs)),
                "orb_size": len(prs),
                "cert": cert,
            })
        print(f"[P4 ORB16] ov(7,7)==5 eliminated: {len(ov5_16_kills)}/{len(ov5_16_items)} ({time.time()-t0:.1f}s)", flush=True)

        # --- 2. P4 ORB3[3] + 3277: 55/55 ov(7,7)==5 elimination ---
        cols3 = [16320, 15420, 1020]
        fixed4 = cols3 + [3277]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in bv.TRIPLES]
        bt4 = [bv.TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [
            m
            for m in bv.ALL_MASKS[7]
            if all((m & c).bit_count() in g.P4_AP["7_8"] for c in cols3)
            and (m & 3277).bit_count() in g.P4_AP["7_7"]
            and not any((m & t) == t for t in bt4)
        ]
        o5 = {}
        for m in cand5:
            o5.setdefault(bv.canon5_s3(fixed4 + [m]), []).append(m)
        rem10_reps = sorted(int(x) for x in pr74["p4_orb3_localization_and_6col"]["remaining_5col_reps"])
        surv5 = {ms[0]: sorted(ms) for ms in o5.values() if ms[0] in set(rem10_reps)}
        require(len(surv5) == 10, f"Expected 10 P4 ORB3[3] orbits, got {len(surv5)}")
        pool7_o3 = sorted(m for ms in surv5.values() for m in ms)
        require(len(pool7_o3) == 404, f"Expected 404 masks, got {len(pool7_o3)}")
        require(all((m & 3277).bit_count() != 5 for m in pool7_o3), "Found ov(m, 3277)==5")

        ov5_o3_orbs = {}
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
        ov5_o3_items = sorted(ov5_o3_orbs.items(), key=lambda kv: min(kv[1]))
        res_ov5_o3 = pool_mp.map(
            g.extract_mbf_farkas_job,
            [(fixed4 + list(min(prs)), {7: 5, 6: 9}, g.P4_AP, {7: pool7_o3}) for _, prs in ov5_o3_items],
        )
        ov5_o3_kills = []
        for (k6, prs), cert in zip(ov5_o3_items, res_ov5_o3):
            require(cert is not None, f"Surviving P4 ORB3[3] ov5 orbit {min(prs)}")
            ov5_o3_kills.append({
                "sig6": list(k6),
                "pair": list(min(prs)),
                "orb_size": len(prs),
                "cert": cert,
            })
        print(f"[P4 ORB3[3]] ov(7,7)==5 eliminated: {len(ov5_o3_kills)}/{len(ov5_o3_items)} ({time.time()-t0:.1f}s)", flush=True)
    finally:
        pool_mp.close()
        pool_mp.join()

    bundle = {
        "schema_version": "zar14x20_w134_n8eq3_p4_tight77_v1",
        "author": "Alp Albayrak (Istanbul, Turkiye)",
        "package_code": "FLEX-202612220317-0458F9",
        "upstream_pr74_xz_sha256": pr74_sha,
        "p4_orb16_tight77": {
            "profile": "8:3,7:8,6:9",
            "orb3_idx": 16,
            "cols3": cols16,
            "upstream_11_reps": rem11_reps,
            "direct_4col_kills": direct_kills,
            "c6_4col_sieve_kills": killed6,
            "pool6_surv_count": len(pool6),
            "joint_iter5_kills": joint_kills,
            "remaining_7_reps": sorted(surv4.keys()),
            "remaining_pool7_count": len(pool7_7),
            "ov5_5col_kills": ov5_16_kills,
        },
        "p4_orb3_tight77": {
            "profile": "8:3,7:8,6:9",
            "orb3_idx": 3,
            "cols3": cols3,
            "fixed_4th_col": 3277,
            "upstream_10_reps": rem10_reps,
            "upstream_pool7_count": len(pool7_o3),
            "ov5_6col_kills": ov5_o3_kills,
        },
        "elapsed_s": round(time.time() - t0, 3),
    }
    raw_json = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    xz_bytes = lzma.compress(raw_json, preset=9)
    b64_txt = base64.b64encode(xz_bytes).decode("ascii")
    out_xz = HERE / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz"
    out_b64 = HERE / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64"
    out_xz.write_bytes(xz_bytes)
    out_b64.write_text(b64_txt + "\n", encoding="ascii")
    sha = hashlib.sha256(xz_bytes).hexdigest()
    print(f"P4_TIGHT77_BUNDLE_READY | raw={len(raw_json)} B | xz={len(xz_bytes)} B | sha256={sha} | elapsed={time.time()-t0:.2f}s", flush=True)

if __name__ == "__main__":
    main()
