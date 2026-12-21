#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency pure-integer verifier (python3 -O safe) for Subset-Pair-MIR
Farkas certificates on the remaining 3 c_max = 7 profiles of Zarankiewicz
z(14, 20; 3, 3) at w = 134:
  - 7:14,6:6     : complete Stage 2 ov(6,6) = 5 elimination (9/9 orbits, k=3->4)
  - 7:15,6:4,5:1 : complete Stage 2 ov(5,7) = 5 (9/9) & ov(6,7) = 5 (18/18) +
                   6/17 direct k=3 Subset-Pair-MIR ov(7,7) = 5 closures
  - 7:16,6:2,5:2 : complete Stage 2 ov(7,7) = 5 (17/17) + boundary-breaking
                   k=3->4 Subset-Pair-MIR closures of stalling orb[7] and orb[8]

Uses ONLY Python 3 standard library (zero numpy/scipy, zero ast.Assert).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: ZAR14X20-W134-CMAX7-REM3-FINAL-20261223
"""
from __future__ import annotations

import base64
import hashlib
import itertools
import json
import lzma
import math
import sys
import time
from collections import Counter
from pathlib import Path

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
    ap12 = set(ap.get(f"{min(c1, c2)}_{max(c1, c2)}", range(15)))
    ap13 = set(ap.get(f"{min(c1, c3)}_{max(c1, c3)}", range(15)))
    ap23 = set(ap.get(f"{min(c2, c3)}_{max(c2, c3)}", range(15)))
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


def apply_col_perm(
    cs: tuple[int, ...], s_vec: tuple[int, ...], perm: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    k = len(cs)
    require(len(perm) == k and sorted(perm) == list(range(k)), f"Invalid permutation {perm}")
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


def lift_s_vec(s_vec: tuple[int, ...], nz: list[int], vec: tuple[int, ...]) -> tuple[int, ...]:
    k = int(math.log2(len(s_vec)))
    out = [0] * (1 << (k + 1))
    for idx, b in enumerate(nz):
        v = vec[idx]
        c = s_vec[b]
        require(0 <= v <= c, f"Invalid lifted entry {v} > {c}")
        out[(b << 1) | 0] = c - v
        out[(b << 1) | 1] = v
    return tuple(out)


def build_kcol_subset_mir_stdlib(
    s_vec: tuple[int, ...],
    rem_c: Counter,
    cs: tuple[int, ...],
    ap: dict[str, list[int]],
    subset_mir: bool,
):
    k = len(cs)
    require(len(s_vec) == (1 << k) and sum(s_vec) == R_ROWS, f"Invalid s_vec {s_vec}")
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

    ac: list[tuple[int, ...]] = []
    cwi: list[int] = []
    degs: list[int] = []
    for wi, w in enumerate(ws):
        for a in vbw[w]:
            ac.append(a)
            cwi.append(wi)
            degs.append(w)
    nv = len(ac)
    deg_m2 = [max(0, d - 2) for d in degs]

    cv1 = [[a[p] for a in ac] for p in range(knz)]
    cv2 = [[a[p] * (a[p] - 1) // 2 for a in ac] for p in range(knz)]
    cv3 = [[a[p] * (a[p] - 1) * (a[p] - 2) // 6 for a in ac] for p in range(knz)]
    cv_by_cnt = {1: cv1, 2: cv2, 3: cv3}

    ubr: list[list[int]] = []
    bub: list[int] = []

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
        items = list(ct.items())
        if len(items) == 1:
            pi, cnt = items[0]
            pr = cv_by_cnt[cnt][pi]
        elif len(items) == 2:
            (p1, c1_), (p2, c2_) = items
            l1, l2 = cv_by_cnt[c1_][p1], cv_by_cnt[c2_][p2]
            pr = [l1[j] * l2[j] for j in range(nv)]
        else:
            (p1, c1_), (p2, c2_), (p3, c3_) = items
            l1, l2, l3 = cv_by_cnt[c1_][p1], cv_by_cnt[c2_][p2], cv_by_cnt[c3_][p3]
            pr = [l1[j] * l2[j] * l3[j] for j in range(nv)]
        if any(pr):
            ubr.append(pr)
            bub.append(cap)

    pacts = []
    for ia in range(knz):
        if caps[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, knz):
            pacts.append(((ia, 1), (ib, 1)))

    sorted_subsets: list[tuple[int, ...]] = []
    sub_sums: dict[tuple[int, ...], list[int]] = {}
    if subset_mir:
        base_set: set[tuple[int, ...]] = {(ic,) for ic in range(knz)}
        for bi in range(k):
            s_in = tuple(ic for ic in range(knz) if (nz[ic] >> (k - 1 - bi)) & 1)
            s_out = tuple(ic for ic in range(knz) if not ((nz[ic] >> (k - 1 - bi)) & 1))
            if s_in:
                base_set.add(s_in)
            if s_out:
                base_set.add(s_out)
        sorted_subsets = sorted(base_set)
        for S_ in sorted_subsets:
            if len(S_) == 1:
                sub_sums[S_] = cv1[S_[0]]
            else:
                sub_sums[S_] = [sum(ac[j][ic] for ic in S_) for j in range(nv)]

    for act in pacts:
        npairs = COMB[caps[act[0][0]]][2] if len(act) == 1 else caps[act[0][0]] * caps[act[1][0]]
        used = sum(cs[bi] - 2 for bi in range(k) if all((nz[i] >> (k - 1 - bi)) & 1 for i, _ in act))
        scap = 24 - used
        if len(act) == 1:
            wcol = cv2[act[0][0]]
        else:
            l1, l2 = cv1[act[0][0]], cv1[act[1][0]]
            wcol = [l1[j] * l2[j] for j in range(nv)]
        row_pb = [wcol[j] * deg_m2[j] for j in range(nv)]
        if any(row_pb) or scap < 0:
            ubr.append(row_pb)
            bub.append(npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    mir_dm = [mir_int(um, al, dm) for dm in deg_m2]
                    row_pm = [wcol[j] * mir_dm[j] for j in range(nv)]
                    if any(row_pm):
                        ubr.append(row_pm)
                        bub.append(npairs * (scap // um) * (um - al))
        if subset_mir:
            cell_cov = [
                sum(
                    1
                    for bi in range(k)
                    if all(
                        ((b >> (k - 1 - bi)) & 1)
                        for b in (
                            [nz[act[0][0]], nz[act[0][0]], nz[ic]]
                            if len(act) == 1
                            else [nz[act[0][0]], nz[act[1][0]], nz[ic]]
                        )
                    )
                )
                for ic in range(knz)
            ]
            for S_ in sorted_subsets:
                B = 0
                sub_r = 0
                for ic in S_:
                    rem_rows = caps[ic]
                    for i_act, cnt_act in act:
                        if ic == i_act:
                            rem_rows -= cnt_act
                            sub_r += cnt_act
                    if rem_rows > 0:
                        B += rem_rows * max(0, 2 - cell_cov[ic])
                if B < 2 or B > 12:
                    continue
                s_arr = sub_sums[S_]
                v_arr = [max(0, x - sub_r) for x in s_arr] if sub_r else s_arr
                vmax = max(v_arr) if v_arr else 0
                for um in (2, 3, 4):
                    al = B % um
                    if al != 0 and B >= um and vmax > al:
                        row_pm = [wcol[j] * mir_int(um, al, v_arr[j]) for j in range(nv)]
                        if any(row_pm):
                            ubr.append(row_pm)
                            bub.append(npairs * (B // um) * (um - al))

    beq = [rem_c[w] for w in ws]
    return (ubr, bub, cwi, beq, ac, degs, ws), None, nz


def verify_farkas_exact(
    ubr: list[list[int]],
    bub: list[int],
    cwi: list[int],
    beq: list[int],
    active_idxs: list[int],
    farkas: dict,
    ctx: str,
) -> None:
    y_ub_nz = farkas["y_ub_nz"]
    y_eq = farkas["y_eq"]
    rhs_claim = int(farkas["rhs"])
    require(len(y_eq) == len(beq), f"{ctx}: y_eq length mismatch")
    m_ub = len(ubr)
    rhs = 0
    for i_row, mult in y_ub_nz:
        require(0 <= i_row < m_ub, f"{ctx}: row index {i_row} out of range {m_ub}")
        require(isinstance(mult, int) and mult > 0, f"{ctx}: non-positive y_ub multiplier {mult}")
        rhs += mult * bub[i_row]
    for k, mult in enumerate(y_eq):
        require(isinstance(mult, int), f"{ctx}: non-int y_eq")
        rhs += mult * beq[k]
    require(rhs == rhs_claim and rhs < 0, f"{ctx}: invalid Farkas RHS {rhs} (claimed {rhs_claim})")
    for j in active_idxs:
        val = y_eq[cwi[j]]
        for i_row, mult in y_ub_nz:
            val += mult * ubr[i_row][j]
        require(val >= 0, f"{ctx}: negative Farkas LHS {val} at var {j}")


def verify_orbit_record(
    rec: dict,
    cs3: tuple[int, int, int],
    rem3: Counter,
    ap: dict[str, list[int]],
    verified_k4: set[tuple[tuple[int, ...], tuple[int, ...]]],
    ctx: str,
) -> int:
    s3 = tuple(rec["s3"])
    sub_flag = bool(rec.get("subset_mir", False))
    pk, ew, nz = build_kcol_subset_mir_stdlib(s3, rem3, cs3, ap, subset_mir=sub_flag)
    kind = rec["kind"]
    if kind == "DIRECT_EMPTY":
        require(ew == rec["empty_weight"], f"{ctx}: DIRECT_EMPTY mismatch")
        return 0
    require(ew is None and pk is not None, f"{ctx}: unexpected empty LP")
    ubr, bub, cwi, beq, ac, degs, ws = pk
    if kind == "DIRECT_FARKAS":
        verify_farkas_exact(ubr, bub, cwi, beq, list(range(len(ac))), rec["farkas"], ctx)
        return 0
    require(kind in ("LAZY_K3_K4_FARKAS", "LAZY_K3_K4_EMPTY"), f"{ctx}: unknown kind {kind}")
    forb_set: set[int] = set()
    forb_list = rec["forbidden_children"]
    for entry in forb_list:
        i_var, cs4_c_l, s4_c_l, perm_l = entry
        require(0 <= i_var < len(ac), f"{ctx}: forbidden var {i_var} out of range")
        w4, vec4 = degs[i_var], ac[i_var]
        s4 = lift_s_vec(s3, nz, vec4)
        cs4_mapped, s4_mapped = apply_col_perm(cs3 + (w4,), s4, tuple(perm_l))
        ck = (tuple(cs4_c_l), tuple(s4_c_l))
        require((cs4_mapped, s4_mapped) == ck, f"{ctx}: permutation witness mismatch at var {i_var}")
        require(ck in verified_k4, f"{ctx}: unverified k=4 child {ck}")
        forb_set.add(i_var)
    active_idxs = [j for j in range(len(ac)) if j not in forb_set]
    if kind == "LAZY_K3_K4_EMPTY":
        ew_claim = rec["empty_weight"]
        wi = ws.index(ew_claim)
        require(all(cwi[j] != wi for j in active_idxs), f"{ctx}: LAZY_K3_K4_EMPTY not empty for w={ew_claim}")
    else:
        verify_farkas_exact(ubr, bub, cwi, beq, active_idxs, rec["farkas"], ctx)
    return len(forb_list)


def verify_k4_cert_list(
    k4_certs: list[dict],
    pc: dict[int, int],
    ap: dict[str, list[int]],
    ctx: str,
) -> set[tuple[tuple[int, ...], tuple[int, ...]]]:
    verified: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    for entry in k4_certs:
        cs4 = tuple(entry["cs4"])
        s4 = tuple(entry["s4"])
        cert = entry["cert"]
        rem4 = Counter(pc)
        for w in cs4:
            rem4[w] -= 1
            require(rem4[w] >= 0, f"{ctx}: invalid cs4 {cs4}")
        rem4 = Counter({k: v for k, v in rem4.items() if v > 0})
        sub_flag = bool(cert.get("subset_mir", False))
        pk4, ew4, _ = build_kcol_subset_mir_stdlib(s4, rem4, cs4, ap, subset_mir=sub_flag)
        if cert["kind"] == "EMPTY":
            require(ew4 == cert["empty_weight"], f"{ctx}: k4 EMPTY mismatch on {cs4}")
        else:
            require(cert["kind"] == "FARKAS" and pk4 is not None, f"{ctx}: k4 FARKAS missing LP")
            ubr, bub, cwi, beq, ac, _degs, _ws = pk4
            verify_farkas_exact(ubr, bub, cwi, beq, list(range(len(ac))), cert["farkas"], f"{ctx} k4 {cs4}")
        verified.add((cs4, s4))
    return verified


def verify_bundle(bundle: dict) -> dict:
    require(bundle.get("schema") == "zar14x20_w134_cmax7_rem3_subset_mir_v1", "Unexpected schema")
    require(bundle.get("problem") == {"R": R_ROWS, "C": C_COLS, "w": W_TOTAL, "s": 3, "t": 3}, "Problem mismatch")
    total_st1 = 0
    total_st2_elims = 0
    total_st2_orbits = 0
    total_partial_orbits = 0
    total_unique_k4 = 0
    total_forb_refs = 0
    profile_summaries = []

    for prof in bundle["profiles"]:
        pstr = prof["profile"]
        pc = {int(k): int(v) for k, v in prof["counts"].items()}
        require(sum(pc.values()) == C_COLS, f"{pstr}: column count != 20")
        require(sum(w * c for w, c in pc.items()) == W_TOTAL, f"{pstr}: total weight != 134")
        ws = sorted(pc.keys())
        ap = {
            f"{w1}_{w2}": list(range(max(0, w1 + w2 - R_ROWS), min(w1, w2) + 1))
            for i, w1 in enumerate(ws)
            for w2 in ws[i:]
            if not (w1 == w2 and pc[w1] < 2)
        }
        # Stage 1: k=2 narrowing
        for step in prof["stage1_k2_narrowing"]:
            pair = step["pair"]
            ov = int(step["ov"])
            require(ov in ap[pair], f"{pstr}: Stage 1 ov={ov} not in {ap[pair]}")
            w1, w2 = (int(x) for x in pair.split("_"))
            rem2 = Counter(pc)
            rem2[w1] -= 1
            rem2[w2] -= 1
            rem2 = Counter({k: v for k, v in rem2.items() if v > 0})
            s2 = (R_ROWS - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
            pk2, ew2, _ = build_kcol_subset_mir_stdlib(s2, rem2, (w1, w2), ap, subset_mir=bool(step.get("subset_mir", False)))
            if step["kind"] == "EMPTY":
                require(ew2 == step["empty_weight"], f"{pstr}: Stage 1 EMPTY mismatch")
            else:
                require(step["kind"] == "FARKAS" and pk2 is not None, f"{pstr}: Stage 1 FARKAS missing LP")
                ubr, bub, cwi, beq, ac, _degs, _ws = pk2
                verify_farkas_exact(ubr, bub, cwi, beq, list(range(len(ac))), step["farkas"], f"{pstr} st1 {pair}={ov}")
            ap[pair].remove(ov)
            total_st1 += 1

        # Stage 2: complete pair-overlap eliminations
        elims_done = []
        for elim in prof["stage2_complete_eliminations"]:
            pair = elim["pair"]
            ov = int(elim["ov"])
            w3 = int(elim["w3"])
            w1, w2 = (int(x) for x in pair.split("_"))
            cs3 = tuple(elim["cs3"])
            require(cs3 == (w1, w2, w3), f"{pstr}: Stage 2 cs3 mismatch")
            rem3 = Counter(pc)
            rem3[w1] -= 1
            rem3[w2] -= 1
            rem3[w3] -= 1
            rem3 = Counter({k: v for k, v in rem3.items() if v > 0})
            expected_orbs = [s for s in enum_3col_orbits(w1, w2, w3, ap) if s[6] + s[7] == ov]
            got_orbs = [tuple(r["s3"]) for r in elim["orbits"]]
            require(set(got_orbs) == set(expected_orbs) and len(got_orbs) == len(expected_orbs),
                    f"{pstr}: Stage 2 orbit coverage mismatch for {pair}={ov} ({len(got_orbs)} vs {len(expected_orbs)})")
            vk4 = verify_k4_cert_list(elim.get("k4_certs", []), pc, ap, f"{pstr} st2 {pair}={ov}")
            total_unique_k4 += len(vk4)
            for rec in elim["orbits"]:
                total_forb_refs += verify_orbit_record(rec, cs3, rem3, ap, vk4, f"{pstr} st2 {pair}={ov} {rec['s3']}")
                total_st2_orbits += 1
            ap[pair].remove(ov)
            total_st2_elims += 1
            elims_done.append(f"{pair}={ov}({len(got_orbs)})")

        require(ap == prof["ap_after_stage2"], f"{pstr}: ap_after_stage2 mismatch")

        # Partial boundary-breaking orbits (verified under ap_after_stage2)
        vk4_part = verify_k4_cert_list(prof.get("partial_k4_certs", []), pc, ap, f"{pstr} partial")
        total_unique_k4 += len(vk4_part)
        for rec in prof.get("certified_partial_orbits", []):
            cs3 = tuple(rec["cs3"])
            rem3 = Counter(pc)
            for w in cs3:
                rem3[w] -= 1
            rem3 = Counter({k: v for k, v in rem3.items() if v > 0})
            total_forb_refs += verify_orbit_record(rec, cs3, rem3, ap, vk4_part, f"{pstr} {rec['label']}")
            total_partial_orbits += 1

        profile_summaries.append({
            "profile": pstr,
            "stage2_eliminations": elims_done,
            "partial_orbits_verified": len(prof.get("certified_partial_orbits", [])),
            "ap_after_stage2": ap,
        })

    return {
        "status": "VERIFIED_OK",
        "profiles_verified": len(bundle["profiles"]),
        "stage1_k2_steps": total_st1,
        "stage2_complete_eliminations": total_st2_elims,
        "stage2_orbits_verified": total_st2_orbits,
        "partial_orbits_verified": total_partial_orbits,
        "unique_k4_certs": total_unique_k4,
        "forbidden_child_refs": total_forb_refs,
        "profile_summaries": profile_summaries,
    }


def main() -> None:
    t0 = time.time()
    default_path = Path(__file__).resolve().parent.parent / "data" / "zar14x20_w134_cmax7_rem3_subset_mir_certs_20261223.json.xz.b64"
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    raw_text = cert_path.read_text(encoding="utf-8")
    raw_json = lzma.decompress(base64.b64decode(raw_text.strip()))
    bundle = json.loads(raw_json.decode("utf-8"))
    summary = verify_bundle(bundle)
    summary["elapsed_s"] = round(time.time() - t0, 3)
    summary["file"] = str(cert_path)
    summary["file_bytes"] = len(raw_text.encode("utf-8"))
    summary["file_sha256"] = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    summary["json_bytes"] = len(raw_json)
    summary["json_sha256"] = hashlib.sha256(raw_json).hexdigest()
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
