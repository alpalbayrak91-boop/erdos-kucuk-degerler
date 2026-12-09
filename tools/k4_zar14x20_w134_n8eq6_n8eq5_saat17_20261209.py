#!/usr/bin/env python3
"""Zarankiewicz 14x20 w = 134 Saat 17 Frontier Closer & Verifier (2026-12-09).

Task: TAKIP-ZAR14X20-W134-N8EQ6-N8EQ5 (z(14, 20; 3, 3) <= 133 frontier).
Independently verifies brand-new c_max = 8 profile closures on 14x20 w = 134
using 100% exact integer arithmetic (Venn MIR-Farkas + Mask-Box Farkas) and
step-by-step unit-propagation Pure-RUP LRAT replay (RAT = 0, derived_empty = True):
  - Group 1 (n_8 = 6): closes 8:6,7:3,6:10,5:1 via Stage-2 Venn MIR-Farkas
    (ap[(8,8)] = {4}) + Non-Hadamard Orbits 1..5 Pure-RUP LRAT + Hadamard ORB0
    (19 GL(3,2) 5461-pair orbits + 17 Stab(ORB0+7363) pair orbits, |Stab|=384),
    closing 11/12 of all n_8 = 6 profiles (only 8:6,7:2,6:12 remains).
  - Group 2 (n_8 = 5, direct 4/4 s5_orbits MBF): independently enumerates all 4
    canonical S_14-orbits of 5 weight-8 columns with pairwise overlap 4 and no
    K_{3,3}, and verifies 4/4 exact integer Mask-Box Farkas refutations.
  - Group 3 (n_8 = 5, s5_orb1..3 MBF + s5_orb0 Aut(s5_orb0) weight-7 orbit MBF):
    verifies exact twin-pair + flip automorphism coverage of s5_orb0.

Zero assert statements (python3 -O safe). Zero ASCII-36 bytes. Cost: 0.0000 USD.
"""

from __future__ import annotations

import base64
from collections import Counter
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import sys
import time
import zlib
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import tools.k4_zar14x20_w134_saat17_closer_20261208 as s17  # noqa: E402
import tools.k4_zar14x20_w134_upper133_audit as aud  # noqa: E402
import tools.zar14x20_w134_n8eq6_nonhadamard_lrat_20261208 as nh6  # noqa: E402
import tools.zar14x20_w134_slice_lrat_20261208 as sl7  # noqa: E402
import tools.zar14x20_w134_upper133_frontier_20261208 as fr  # noqa: E402


BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_n8eq6_n8eq5_saat17_bundle_20261209.json.xz"
AUDIT_BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_upper133_bundle_20261208.json"
ORB0 = [255, 3855, 4080, 13107, 13260, 15420]
ORB0_SET = set(ORB0)
TRIPLES_14 = tuple(
    (1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3)
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def apply_perm(m: int, rp: tuple[int, ...]) -> int:
    return sum((1 << nr) for nr, r in enumerate(rp) if (m >> r) & 1)


def is_5461_orbit(m: int) -> bool:
    return m.bit_count() == 7 and all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))


def enumerate_s5_orbits_from_scratch() -> list[list[int]]:
    c0, c1 = 255, 3855

    def canon_cols(cols: list[int]) -> tuple[int, ...]:
        k = len(cols)
        sigs = [sum(((cols[j] >> r) & 1) << j for j in range(k)) for r in range(14)]
        best = None
        for perm in itertools.permutations(range(k)):
            ms = tuple(
                sorted(
                    sum((((s >> j) & 1) << perm[j]) for j in range(k)) for s in sigs
                )
            )
            if best is None or ms < best:
                best = ms
        return best  # type: ignore[return-value]

    def ok_add(cols: list[int], m: int) -> bool:
        if m.bit_count() != 8:
            return False
        for c in cols:
            if (c & m).bit_count() != 4:
                return False
        for a, b in itertools.combinations(cols, 2):
            if (a & b & m).bit_count() > 2:
                return False
        return True

    c2_seeds = [
        4080,
        (1 << 0) | (1 << 4) | (1 << 5) | (1 << 6) | (1 << 8) | (1 << 9) | (1 << 10) | (1 << 12),
        (1 << 0) | (1 << 1) | (1 << 4) | (1 << 5) | (1 << 8) | (1 << 9) | (1 << 12) | (1 << 13),
    ]
    seen4: dict[tuple[int, ...], list[int]] = {}
    for c2 in c2_seeds:
        base3 = [c0, c1, c2]
        for m in range(1 << 14):
            if ok_add(base3, m):
                k4 = canon_cols(base3 + [m])
                if k4 not in seen4:
                    seen4[k4] = base3 + [m]
    seen5: dict[tuple[int, ...], list[int]] = {}
    for base4 in seen4.values():
        for m in range(1 << 14):
            if ok_add(base4, m):
                k5 = canon_cols(base4 + [m])
                if k5 not in seen5:
                    seen5[k5] = base4 + [m]
    return [seen5[k] for k in sorted(seen5.keys())]


def compute_gl32_and_stab7363() -> tuple[list[tuple[int, ...]], list[tuple[int, ...]]]:
    gl32_perms = []
    for p7 in itertools.permutations(range(7)):
        rp = tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))
        if {apply_perm(m, rp) for m in ORB0} == ORB0_SET:
            gl32_perms.append(rp)
    require(len(gl32_perms) == 24, f"Expected |Stab_GL32(ORB0)| = 24, got {len(gl32_perms)}")

    pairs_7363 = [(7363 >> (2 * t)) & 3 for t in range(7)]
    stab7363 = []
    for rp0 in gl32_perms:
        m0 = apply_perm(7363, rp0)
        p0 = [(m0 >> (2 * t)) & 3 for t in range(7)]
        ok = True
        free_pairs = []
        fixed_flips = 0
        for t in range(7):
            if pairs_7363[t] in (0, 3):
                if p0[t] != pairs_7363[t]:
                    ok = False
                    break
                free_pairs.append(t)
            else:
                if p0[t] not in (1, 2):
                    ok = False
                    break
                if p0[t] != pairs_7363[t]:
                    fixed_flips |= 1 << t
        if not ok:
            continue
        for sub in range(1 << len(free_pairs)):
            flips = fixed_flips
            for i, t in enumerate(free_pairs):
                if (sub >> i) & 1:
                    flips |= 1 << t
            rp_list = list(rp0)
            for t in range(7):
                if (flips >> t) & 1:
                    rp_list[2 * t], rp_list[2 * t + 1] = rp_list[2 * t + 1], rp_list[2 * t]
            rp = tuple(rp_list)
            require(apply_perm(7363, rp) == 7363, "Stab7363 perm failed to fix 7363")
            stab7363.append(rp)
    require(len(stab7363) == 384, f"Expected |Stab(ORB0+7363)| = 384, got {len(stab7363)}")
    return gl32_perms, stab7363


def verify_branch_lrat(pk: str, p: dict[int, int], ap_f: dict[tuple[int, int], set[int]], br: dict[str, Any]) -> int:
    fcols = br["fixed_cols"]
    fdegs = [fc.bit_count() for fc in fcols]
    tail = dict(p)
    for dg in fdegs:
        tail[dg] -= 1
        if tail[dg] == 0:
            del tail[dg]
    f_pairs = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
    f_tri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
    sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
    keep, ubs = [], []
    for m in range(1 << 14):
        d = m.bit_count()
        if d not in tail:
            continue
        if any((m & fc).bit_count() not in ap_f[(min(d, dq), max(d, dq))] for fc, dq in zip(fcols, fdegs)):
            continue
        if any((m & fp).bit_count() > 2 for fp in f_pairs):
            continue
        if any((m & tr) == tr for tr in sat_tris):
            continue
        ub = 1 if (tail[d] == 1 or d not in ap_f[(d, d)]) else 2
        keep.append(m)
        ubs.append(ub)
    require(len(keep) == int(br["n_keep"]), f"n_keep mismatch on {pk} {br['label']}")
    cnf, _ = s17.cl.build_residual_mask_cnf(tail, fcols, ap_f, keep, ubs, f_tri)
    cb = cnf.to_dimacs().encode("utf-8")
    require(hashlib.sha256(cb).hexdigest() == br["dimacs_sha256"], f"DIMACS SHA-256 mismatch on {pk} {br['label']}")
    lb = br["lrat_txt"].encode("utf-8")
    require(hashlib.sha256(lb).hexdigest() == br["lrat_sha256"], f"LRAT SHA-256 mismatch on {pk} {br['label']}")
    rep = aud.verify_pure_rup_lrat(cb, lb)
    require(
        rep["rat_steps"] == 0 and rep["derived_empty"] and rep["add_steps"] == int(br["add_steps"]),
        f"Pure-RUP LRAT replay mismatch on {pk} {br['label']}",
    )
    return int(rep["add_steps"])


def verify_all_20261209() -> dict[str, Any]:
    t0 = time.time()
    self_path = Path(__file__).resolve()
    self_bytes = self_path.read_bytes()
    require(36 not in self_bytes, "ASCII-36 forbidden in verifier source")
    self_sha256 = hashlib.sha256(self_bytes).hexdigest()

    bundle_xz_bytes = BUNDLE_PATH.read_bytes()
    bundle_xz_sha256 = hashlib.sha256(bundle_xz_bytes).hexdigest()
    raw_bundle_bytes = lzma.decompress(bundle_xz_bytes)
    require(36 not in raw_bundle_bytes, "ASCII-36 forbidden in bundle")
    raw_bundle_sha256 = hashlib.sha256(raw_bundle_bytes).hexdigest()
    bundle = json.loads(raw_bundle_bytes.decode("utf-8"))

    # 1. Independently verify s6_orbits and s5_orbits from scratch
    s6_orbits = nh6.run_s6_slicer()["s6_orbits"]
    require(len(s6_orbits) == 6 and s6_orbits[0] == ORB0, "s6_orbits mismatch")
    s5_orbits = enumerate_s5_orbits_from_scratch()
    require(len(s5_orbits) == 4 and s5_orbits == bundle["s5_orbits"], "s5_orbits mismatch")
    gl32_perms, stab7363 = compute_gl32_and_stab7363()

    tot_venn = 0
    tot_mbf = 0
    tot_lrat = 0
    tot_rup_steps = 0

    # 2. Verify Group 1 (n_8 = 6: 8:6,7:3,6:10,5:1)
    n8eq6_closed = sorted(bundle["n8eq6_closed"].keys())
    require(n8eq6_closed == ["8:6,7:3,6:10,5:1"], f"Unexpected n8eq6_closed: {n8eq6_closed}")
    for pk in n8eq6_closed:
        rec = bundle["n8eq6_closed"][pk]
        n_vc, ap = s17.verify_venn_record_stdlib(pk, rec["venn"])
        tot_venn += n_vc
        require(ap is not None and ap[(8, 8)] == {4}, f"Expected ap[(8,8)]={{4}} on {pk}")
        p = fr.parse_pk(pk)
        ap_f = dict(ap)
        for d in p:
            if (d, d) not in ap_f:
                ap_f[(d, d)] = set(range(d + 1))

        # Recompute expected exhaustive branch set (5 NH + 19 5461-pair + 17 7363-pair = 41)
        expected_fcols: dict[str, list[int]] = {}
        for oi in range(1, 6):
            expected_fcols[f"nh_orb{oi}"] = list(s6_orbits[oi])

        fcols0 = list(ORB0) + [5461]
        f_pairs0 = [fcols0[a] & fcols0[b] for a, b in itertools.combinations(range(7), 2)]
        f_tri0 = [sum(1 for fc in fcols0 if (fc & tr) == tr) for tr in TRIPLES_14]
        sat_tris0 = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri0[ti] == 2)
        keep7_0 = [
            m for m in range(1 << 14)
            if is_5461_orbit(m) and m != 5461
            and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in ORB0)
            and (m & 5461).bit_count() in ap_f[(7, 7)]
            and all((m & fp).bit_count() <= 2 for fp in f_pairs0)
            and not any((m & tr) == tr for tr in sat_tris0)
        ]
        orbs_5461 = sorted({
            min(tuple(sorted((apply_perm(a, rp), apply_perm(b, rp)))) for rp in gl32_perms)
            for a, b in itertools.combinations(keep7_0, 2)
            if (a & b).bit_count() in ap_f[(7, 7)] and all((a & b & fc).bit_count() <= 2 for fc in fcols0)
        })
        require(len(orbs_5461) == 19, f"Expected 19 5461-pair orbits, got {len(orbs_5461)}")
        for idx, (a, b) in enumerate(orbs_5461):
            expected_fcols[f"had5461_pair{idx}"] = fcols0 + [a, b]

        fcols7 = list(ORB0) + [7363]
        f_pairs7 = [fcols7[a] & fcols7[b] for a, b in itertools.combinations(range(7), 2)]
        f_tri7 = [sum(1 for fc in fcols7 if (fc & tr) == tr) for tr in TRIPLES_14]
        sat_tris7 = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri7[ti] == 2)
        keep7_7 = [
            m for m in range(1 << 14)
            if m.bit_count() == 7 and m != 7363
            and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in ORB0)
            and (m & 7363).bit_count() in ap_f[(7, 7)]
            and all((m & fp).bit_count() <= 2 for fp in f_pairs7)
            and not any((m & tr) == tr for tr in sat_tris7)
        ]
        orbs_7363 = sorted({
            min(tuple(sorted((apply_perm(a, rp), apply_perm(b, rp)))) for rp in stab7363)
            for a, b in itertools.combinations(keep7_7, 2)
            if (a & b).bit_count() in ap_f[(7, 7)] and all((a & b & fc).bit_count() <= 2 for fc in fcols7)
        })
        require(len(orbs_7363) == 17, f"Expected 17 7363-pair orbits, got {len(orbs_7363)}")
        for idx, (a, b) in enumerate(orbs_7363):
            expected_fcols[f"had7363_pair{idx}"] = fcols7 + [a, b]

        seen_labels = set()
        for br in rec["branches"]:
            lbl = br["label"]
            require(lbl in expected_fcols and br["fixed_cols"] == expected_fcols[lbl], f"Branch mismatch: {lbl}")
            seen_labels.add(lbl)
            if br["kind"] == "mbf":
                s17.verify_general_mbf_node(p, ap_f, br["fixed_cols"], br["mbf"])
                tot_mbf += 1
            elif br["kind"] == "pure_rup_lrat":
                tot_rup_steps += verify_branch_lrat(pk, p, ap_f, br)
                tot_lrat += 1
            else:
                raise RuntimeError(f"Unknown branch kind: {br['kind']}")
        require(seen_labels == set(expected_fcols.keys()), "Incomplete branch coverage on n8=6")

    # 3. Verify Group 2 (n_8 = 5 direct 4/4 s5_orbits MBF)
    n8eq5_mbf_closed = sorted(bundle["n8eq5_mbf_closed"].keys())
    for pk in n8eq5_mbf_closed:
        rec = bundle["n8eq5_mbf_closed"][pk]
        n_vc, ap = s17.verify_venn_record_stdlib(pk, rec["venn"])
        tot_venn += n_vc
        require(ap is not None and ap[(8, 8)] == {4}, f"Expected ap[(8,8)]={{4}} on {pk}")
        p = fr.parse_pk(pk)
        ap_f = dict(ap)
        for d in p:
            if (d, d) not in ap_f:
                ap_f[(d, d)] = set(range(d + 1))
        require(len(rec["s5_mbfs"]) == 4, f"Expected 4 s5_mbfs on {pk}")
        for orb, mbf_node in zip(s5_orbits, rec["s5_mbfs"]):
            s17.verify_general_mbf_node(p, ap_f, orb, mbf_node)
            tot_mbf += 1

    # 4. Verify Group 3 (n_8 = 5 s5_orb1..3 MBF + s5_orb0 Aut(s5_orb0) w7-orbit MBF)
    s5_orb0 = s5_orbits[0]
    s5_set = set(s5_orb0)
    s5_p7_perms = [
        tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))
        for p7 in itertools.permutations(range(7))
        if {apply_perm(m, tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))) for m in s5_orb0} == s5_set
    ]
    require(len(s5_p7_perms) > 0, "Empty twin-pair Aut(s5_orb0)")
    for m in s5_orb0:
        require(all(((m >> (2 * t)) & 3) in (0, 3) for t in range(7)), "s5_orb0 not twin-pair uniform")

    def canon_mask_s5orb0(m: int) -> int:
        best = None
        for rp in s5_p7_perms:
            m1 = apply_perm(m, rp)
            m2 = 0
            for t in range(7):
                v = (m1 >> (2 * t)) & 3
                if v == 2:
                    v = 1
                m2 |= v << (2 * t)
            if best is None or m2 < best:
                best = m2
        return best  # type: ignore[return-value]

    n8eq5_split_closed = sorted(bundle["n8eq5_orb0_split_closed"].keys())
    for pk in n8eq5_split_closed:
        rec = bundle["n8eq5_orb0_split_closed"][pk]
        n_vc, ap = s17.verify_venn_record_stdlib(pk, rec["venn"])
        tot_venn += n_vc
        require(ap is not None and ap[(8, 8)] == {4}, f"Expected ap[(8,8)]={{4}} on {pk}")
        p = fr.parse_pk(pk)
        ap_f = dict(ap)
        for d in p:
            if (d, d) not in ap_f:
                ap_f[(d, d)] = set(range(d + 1))
        for oi in (1, 2, 3):
            s17.verify_general_mbf_node(p, ap_f, s5_orbits[oi], rec["s5_123_mbfs"][str(oi)])
            tot_mbf += 1
        f_pairs = [s5_orb0[a] & s5_orb0[b] for a, b in itertools.combinations(range(5), 2)]
        f_tri = [sum(1 for fc in s5_orb0 if (fc & tr) == tr) for tr in TRIPLES_14]
        sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
        keep7 = [
            m for m in range(1 << 14)
            if m.bit_count() == 7
            and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in s5_orb0)
            and all((m & fp).bit_count() <= 2 for fp in f_pairs)
            and not any((m & tr) == tr for tr in sat_tris)
        ]
        w7_orbs = sorted({canon_mask_s5orb0(m) for m in keep7})
        expected_w7 = {f"s5orb0_w7_{m7}": list(s5_orb0) + [m7] for m7 in w7_orbs}
        seen_w7 = set()
        for br in rec["s5_orb0_w7_branches"]:
            lbl = br["label"]
            require(lbl in expected_w7 and br["fixed_cols"] == expected_w7[lbl], f"w7 branch mismatch: {lbl}")
            seen_w7.add(lbl)
            s17.verify_general_mbf_node(p, ap_f, br["fixed_cols"], br["mbf"])
            tot_mbf += 1
        require(seen_w7 == set(expected_w7.keys()), f"Incomplete w7 orbit coverage on {pk}")

    # 5. Recompute exact global 14x20 w = 134 KST accounting
    ab = json.loads(AUDIT_BUNDLE_PATH.read_text(encoding="utf-8"))
    raw_aud = json.loads(zlib.decompress(base64.b64decode(ab["zlib_b64"])).decode("utf-8"))
    open_aud_lp = {aud.fmt_profile(tuple(prof)) for prof in raw_aud["farkas_14x20_w134"]["open"]}
    lrat_aud_closed3 = {
        aud.fmt_profile((9,) + (7,) * 13 + (6,) * 5 + (4,)),
        aud.fmt_profile((9, 8, 8) + (7,) * 7 + (6,) * 10),
        aud.fmt_profile((9, 8) + (7,) * 10 + (6,) * 7 + (5,)),
    }
    open_109 = open_aud_lp - lrat_aud_closed3
    open_102 = open_109 - set(sl7.N8_EQ7_PROFILES)
    saat17_20261208_21 = set(s17.CMAX9_NEW5) | set(s17.CMAX8_N8EQ6_NEW10) | set(s17.CMAX8_AUDIT_GAP6)
    open_81 = open_102 - saat17_20261208_21
    require(len(open_81) == 81, f"Expected 81 open before 2026-12-09, got {len(open_81)}")

    newly_closed = set(n8eq6_closed) | set(n8eq5_mbf_closed) | set(n8eq5_split_closed)
    require(newly_closed.issubset(open_81), "Newly closed profiles not a subset of open_81")
    final_open = sorted(
        open_81 - newly_closed,
        key=lambda pk: tuple(int(a) for kv in pk.split(",") for a in kv.split(":")),
        reverse=True,
    )
    cmax_counts = Counter(max(fr.parse_pk(pk).keys()) for pk in final_open)
    c8_by_n8 = Counter(fr.parse_pk(pk)[8] for pk in final_open if 8 in fr.parse_pk(pk))

    report = {
        "task_id": "TAKIP-ZAR14X20-W134-N8EQ6-N8EQ5",
        "date": "2026-12-09",
        "status": "PASS_SAAT17_20261209_N8EQ6_AND_N8EQ5_CLOSER",
        "elapsed_s": round(time.time() - t0, 3),
        "verifier": {"path": str(self_path), "bytes": len(self_bytes), "sha256": self_sha256},
        "bundle": {
            "path": str(BUNDLE_PATH),
            "xz_bytes": len(bundle_xz_bytes),
            "xz_sha256": bundle_xz_sha256,
            "uncompressed_bytes": len(raw_bundle_bytes),
            "uncompressed_sha256": raw_bundle_sha256,
        },
        "symmetry_groups": {
            "s6_orbits_count": len(s6_orbits),
            "s5_orbits_count": len(s5_orbits),
            "stab_gl32_orb0_order": len(gl32_perms),
            "stab_orb0_7363_order": len(stab7363),
            "aut_s5_orb0_twin_perms": len(s5_p7_perms),
            "aut_s5_orb0_total_order": len(s5_p7_perms) * 128,
        },
        "kst_14x20_w134_accounting": {
            "total_kst_profiles": 1857,
            "certified_closed_before_20261209": 1776,
            "open_before_20261209": 81,
            "newly_closed_20261209_total": len(newly_closed),
            "newly_closed_n8eq6": len(n8eq6_closed),
            "newly_closed_n8eq5_direct_mbf": len(n8eq5_mbf_closed),
            "newly_closed_n8eq5_orb0_split_mbf": len(n8eq5_split_closed),
            "total_certified_closed": 1776 + len(newly_closed),
            "certified_closed_pct": round(100.0 * (1776 + len(newly_closed)) / 1857, 2),
            "remaining_open_total": len(final_open),
            "remaining_open_by_cmax": {"9": 0, "8": cmax_counts[8], "7": cmax_counts[7]},
            "remaining_cmax8_by_n8": {str(k): c8_by_n8[k] for k in sorted(c8_by_n8.keys(), reverse=True)},
        },
        "closed_profiles_20261209": {
            "n8eq6_closed": n8eq6_closed,
            "n8eq5_direct_mbf_closed": n8eq5_mbf_closed,
            "n8eq5_orb0_split_mbf_closed": n8eq5_split_closed,
        },
        "certificate_metrics_20261209": {
            "venn_mir_farkas_certs_verified": tot_venn,
            "mask_box_farkas_certs_verified": tot_mbf,
            "pure_rup_lrat_proofs_verified": tot_lrat,
            "pure_rup_add_steps_verified": tot_rup_steps,
            "rat_steps": 0,
        },
        "cost_usd": "0.0000 USD",
        "chr36_count": 0,
    }
    txt = json.dumps(report, indent=2)
    require(chr(36) not in txt, "ASCII-36 forbidden in JSON report")
    return report


def main() -> int:
    rep = verify_all_20261209()
    print(json.dumps(rep, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
