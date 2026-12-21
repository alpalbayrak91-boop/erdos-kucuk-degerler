#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency Python 3 standard-library pure-integer verifier for
Zarankiewicz z(14, 20; 3, 3) at w = 134, c_max = 7, n_7 = 16 (profile 7:16,6:3,4:1)
via Lifted Lazy Support-Driven k=3 -> k=4 Pair-Degree-24 Venn-MIR Farkas Certificates.

Runs under `python3 -O`. Zero external dependencies, zero ast.Assert, zero ASCII-36.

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
    require(len(perm) == k and sorted(perm) == list(range(k)), "Invalid column permutation")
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
    k = len(s_vec).bit_length() - 1
    require(len(s_vec) == (1 << k), "Invalid s_vec length")
    out = [0] * (1 << (k + 1))
    for idx, b in enumerate(nz):
        v = vec[idx]
        c = s_vec[b]
        require(0 <= v <= c, "Invalid lift entry")
        out[(b << 1) | 0] = c - v
        out[(b << 1) | 1] = v
    return tuple(out)


def build_kcol_pair24_mir_stdlib(
    s_vec: tuple[int, ...],
    rem_c: Counter,
    cs: tuple[int, ...],
    ap: dict[str, list[int]],
):
    k = len(cs)
    require(len(s_vec) == (1 << k) and sum(s_vec) == R_ROWS, "Invalid s_vec")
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

    c1_t = ac
    c2_t = [tuple(v * (v - 1) // 2 for v in a) for a in ac]
    c3_t = [tuple(v * (v - 1) * (v - 2) // 6 for v in a) for a in ac]

    ub_rows: list[list[int]] = []
    b_ub: list[int] = []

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
            p0, k0 = items[0]
            tbl = c3_t if k0 == 3 else (c2_t if k0 == 2 else c1_t)
            row = [tbl[j][p0] for j in range(nv)]
        elif len(items) == 2:
            (p0, k0), (p1, k1) = items
            t0 = c2_t if k0 == 2 else c1_t
            t1 = c2_t if k1 == 2 else c1_t
            row = [t0[j][p0] * t1[j][p1] for j in range(nv)]
        else:
            p0, p1, p2 = items[0][0], items[1][0], items[2][0]
            row = [c1_t[j][p0] * c1_t[j][p1] * c1_t[j][p2] for j in range(nv)]
        if any(row):
            ub_rows.append(row)
            b_ub.append(cap)

    pacts = []
    for ia in range(knz):
        if caps[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, knz):
            pacts.append(((ia, 1), (ib, 1)))

    for act in pacts:
        if len(act) == 1:
            ia = act[0][0]
            npairs = COMB[caps[ia]][2]
            wcol = [c2_t[j][ia] for j in range(nv)]
        else:
            ia, ib = act[0][0], act[1][0]
            npairs = caps[ia] * caps[ib]
            wcol = [c1_t[j][ia] * c1_t[j][ib] for j in range(nv)]
        used = sum(cs[bi] - 2 for bi in range(k) if all((nz[i] >> (k - 1 - bi)) & 1 for i, _ in act))
        scap = 24 - used
        row_pb = [wcol[j] * deg_m2[j] for j in range(nv)]
        if any(row_pb) or scap < 0:
            ub_rows.append(row_pb)
            b_ub.append(npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    mir_dm = [mir_int(um, al, dm) for dm in deg_m2]
                    row_pm = [wcol[j] * mir_dm[j] for j in range(nv)]
                    if any(row_pm):
                        ub_rows.append(row_pm)
                        b_ub.append(npairs * (scap // um) * (um - al))

    b_eq = [rem_c[w] for w in ws]
    return (ub_rows, b_ub, cwi, b_eq, ac, degs, ws), None, nz


def verify_farkas_stdlib(
    ub_rows: list[list[int]],
    b_ub: list[int],
    cwi: list[int],
    b_eq: list[int],
    farkas: dict,
    active_indices: list[int] | None = None,
) -> None:
    y_ub_nz = farkas["y_ub_nz"]
    y_eq = farkas["y_eq"]
    claimed_rhs = int(farkas["rhs"])
    m_ub = len(ub_rows)
    m_eq = len(b_eq)
    require(len(y_eq) == m_eq, "y_eq length mismatch")

    rhs = 0
    seen_rows = set()
    nz_pairs = []
    for pair in y_ub_nz:
        require(len(pair) == 2, "Invalid y_ub_nz entry")
        ri, val = int(pair[0]), int(pair[1])
        require(0 <= ri < m_ub, f"Row index out of range: {ri}")
        require(val > 0, f"Non-positive Farkas multiplier: {val}")
        require(ri not in seen_rows, f"Duplicate row index: {ri}")
        seen_rows.add(ri)
        nz_pairs.append((ri, val))
        rhs += val * b_ub[ri]

    for k in range(m_eq):
        rhs += int(y_eq[k]) * b_eq[k]

    require(rhs == claimed_rhs, f"Farkas RHS mismatch: computed {rhs} != claimed {claimed_rhs}")
    require(rhs < 0, f"Farkas RHS not strictly negative: {rhs}")

    cols = active_indices if active_indices is not None else range(len(cwi))
    for j in cols:
        lhs_j = int(y_eq[cwi[j]])
        for ri, val in nz_pairs:
            lhs_j += val * ub_rows[ri][j]
        require(lhs_j >= 0, f"Farkas LHS negative at variable {j}: {lhs_j}")


def verify_bundle(bundle: dict) -> dict:
    require(
        bundle.get("schema") == "zar14x20_w134_cmax7_rem4_n7le16_lazy_venn_mir_farkas_v1",
        "Unexpected bundle schema",
    )
    require(bundle.get("R_ROWS") == R_ROWS and bundle.get("C_COLS") == C_COLS and bundle.get("W_TOTAL") == W_TOTAL, "Dimension mismatch")

    stats = {
        "profiles_closed": 0,
        "stage1_k2_steps": 0,
        "stage2_k3_steps": 0,
        "stage2_k3_orbits": 0,
        "stage3_direct_orbits": 0,
        "stage3_lazy_orbits": 0,
        "unique_k4_certs": 0,
        "forbidden_child_refs": 0,
    }

    for prec in bundle["profiles"]:
        pstr = prec["profile"]
        pc = {int(k): int(v) for k, v in prec["counts"].items()}
        require(sum(pc.values()) == C_COLS, f"Column count != 20 for {pstr}")
        require(sum(w * c for w, c in pc.items()) == W_TOTAL, f"Total weight != 134 for {pstr}")
        require(max(pc.keys()) <= 7, f"c_max > 7 for {pstr}")

        ws = sorted(pc.keys())
        ap = {
            f"{w1}_{w2}": list(range(max(0, w1 + w2 - R_ROWS), min(w1, w2) + 1))
            for i, w1 in enumerate(ws)
            for w2 in ws[i:]
            if not (w1 == w2 and pc[w1] < 2)
        }

        for step in prec["stage1_k2_narrowing"]:
            kstr = step["pair"]
            ov = int(step["ov"])
            require(kstr in ap and ov in ap[kstr], f"Invalid Stage 1 step {kstr} ov={ov}")
            w1, w2 = (int(x) for x in kstr.split("_"))
            rem2 = Counter(pc)
            rem2[w1] -= 1
            rem2[w2] -= 1
            rem2 = Counter({k: v for k, v in rem2.items() if v > 0})
            s2 = (R_ROWS - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
            pk2, ew2, _ = build_kcol_pair24_mir_stdlib(s2, rem2, (w1, w2), ap)
            if step["kind"] == "EMPTY":
                require(ew2 == int(step["empty_weight"]), f"Stage 1 EMPTY mismatch on {kstr} ov={ov}")
            else:
                require(step["kind"] == "FARKAS" and pk2 is not None, f"Stage 1 FARKAS mismatch on {kstr} ov={ov}")
                verify_farkas_stdlib(pk2[0], pk2[1], pk2[2], pk2[3], step["farkas"])
            ap[kstr].remove(ov)
            stats["stage1_k2_steps"] += 1

        for step in prec["stage2_k3_narrowing"]:
            kstr = step["pair"]
            ov = int(step["ov"])
            w3 = int(step["w3"])
            require(kstr in ap and ov in ap[kstr], f"Invalid Stage 2 step {kstr} ov={ov}")
            w1, w2 = (int(x) for x in kstr.split("_"))
            rem3 = Counter(pc)
            rem3[w1] -= 1
            rem3[w2] -= 1
            require(rem3[w3] >= 1, f"Insufficient w3={w3} for Stage 2")
            rem3[w3] -= 1
            rem3 = Counter({k: v for k, v in rem3.items() if v > 0})
            expected_orbs = [o for o in enum_3col_orbits(w1, w2, w3, ap) if o[6] + o[7] == ov]
            got_orbs = [tuple(int(x) for x in rec["s3"]) for rec in step["orbits"]]
            require(got_orbs == expected_orbs, f"Stage 2 orbit coverage mismatch on {kstr} ov={ov}")
            for rec in step["orbits"]:
                o = tuple(int(x) for x in rec["s3"])
                pk3, ew3, _ = build_kcol_pair24_mir_stdlib(o, rem3, (w1, w2, w3), ap)
                if rec["kind"] == "EMPTY":
                    require(ew3 == int(rec["empty_weight"]), f"Stage 2 EMPTY mismatch on {o}")
                else:
                    require(rec["kind"] == "FARKAS" and pk3 is not None, f"Stage 2 FARKAS mismatch on {o}")
                    verify_farkas_stdlib(pk3[0], pk3[1], pk3[2], pk3[3], rec["farkas"])
                stats["stage2_k3_orbits"] += 1
            ap[kstr].remove(ov)
            stats["stage2_k3_steps"] += 1

        require(ap == prec["ap_after_narrowing"], f"Narrowed ap mismatch for {pstr}")

        k4_table = prec["k4_canon_table"]
        k4_verified: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        for cid, k4rec in enumerate(k4_table):
            cs4 = tuple(int(x) for x in k4rec["cs4"])
            s4 = tuple(int(x) for x in k4rec["s4"])
            rem4 = Counter(pc)
            for w in cs4:
                require(rem4[w] >= 1, f"k4_table[{cid}] invalid weights {cs4}")
                rem4[w] -= 1
            rem4 = Counter({k: v for k, v in rem4.items() if v > 0})
            pk4, ew4, _ = build_kcol_pair24_mir_stdlib(s4, rem4, cs4, ap)
            if k4rec["kind"] == "EMPTY":
                require(ew4 == int(k4rec["empty_weight"]), f"k4_table[{cid}] EMPTY mismatch")
            else:
                require(k4rec["kind"] == "FARKAS" and pk4 is not None, f"k4_table[{cid}] FARKAS mismatch")
                verify_farkas_stdlib(pk4[0], pk4[1], pk4[2], pk4[3], k4rec["farkas"])
            k4_verified.append((cs4, s4))
            stats["unique_k4_certs"] += 1

        base_cs3 = tuple(int(x) for x in prec["base_cs3"])
        rem3 = Counter(pc)
        for w in base_cs3:
            require(rem3[w] >= 1, f"Invalid base_cs3 {base_cs3}")
            rem3[w] -= 1
        rem3 = Counter({k: v for k, v in rem3.items() if v > 0})
        expected_base_orbs = enum_3col_orbits(base_cs3[0], base_cs3[1], base_cs3[2], ap)
        got_base_orbs = [tuple(int(x) for x in rec["s3"]) for rec in prec["stage3_orbits"]]
        require(got_base_orbs == expected_base_orbs, f"Stage 3 orbit coverage mismatch for {pstr}")

        for rec in prec["stage3_orbits"]:
            s3 = tuple(int(x) for x in rec["s3"])
            pk3, ew3, nz3 = build_kcol_pair24_mir_stdlib(s3, rem3, base_cs3, ap)
            kind = rec["kind"]
            if kind == "DIRECT_EMPTY":
                require(ew3 == int(rec["empty_weight"]), f"Stage 3 DIRECT_EMPTY mismatch on {s3}")
                stats["stage3_direct_orbits"] += 1
            elif kind == "DIRECT_FARKAS":
                require(pk3 is not None, f"Stage 3 DIRECT_FARKAS unexpectedly empty on {s3}")
                verify_farkas_stdlib(pk3[0], pk3[1], pk3[2], pk3[3], rec["farkas"])
                stats["stage3_direct_orbits"] += 1
            elif kind in ("LAZY_K3_K4_FARKAS", "LAZY_K3_K4_EMPTY"):
                require(pk3 is not None, f"Stage 3 LAZY unexpectedly empty on {s3}")
                ub_rows, b_ub, cwi, b_eq, ac, degs, rem_ws = pk3
                nv = len(ac)
                forbidden_set = set()
                for entry in rec["forbidden_children"]:
                    require(len(entry) == 3, "Invalid forbidden_children entry")
                    var_idx, cid, perm_raw = int(entry[0]), int(entry[1]), tuple(int(x) for x in entry[2])
                    require(0 <= var_idx < nv, f"var_idx out of range: {var_idx}")
                    require(0 <= cid < len(k4_verified), f"cid out of range: {cid}")
                    w4 = degs[var_idx]
                    s4 = lift_s_vec(s3, nz3, ac[var_idx])
                    cs4_mapped, s4_mapped = apply_col_perm(base_cs3 + (w4,), s4, perm_raw)
                    require(
                        (cs4_mapped, s4_mapped) == k4_verified[cid],
                        f"Permutation witness mismatch for var {var_idx} -> cid {cid}",
                    )
                    forbidden_set.add(var_idx)
                    stats["forbidden_child_refs"] += 1
                active_indices = [j for j in range(nv) if j not in forbidden_set]
                if kind == "LAZY_K3_K4_EMPTY":
                    ew_claimed = int(rec["empty_weight"])
                    require(ew_claimed in rem_ws, f"Invalid empty_weight {ew_claimed}")
                    wi_claimed = rem_ws.index(ew_claimed)
                    require(
                        all(cwi[j] != wi_claimed for j in active_indices),
                        f"LAZY_K3_K4_EMPTY weight {ew_claimed} still has active vars",
                    )
                else:
                    verify_farkas_stdlib(ub_rows, b_ub, cwi, b_eq, rec["farkas"], active_indices=active_indices)
                stats["stage3_lazy_orbits"] += 1
            else:
                raise RuntimeError(f"Unknown Stage 3 kind: {kind}")

        stats["profiles_closed"] += 1

    return stats


def verify_file(cert_path: Path) -> dict:
    t0 = time.time()
    raw_b64 = cert_path.read_text(encoding="utf-8").strip()
    comp = base64.b64decode(raw_b64)
    raw_json = lzma.decompress(comp)
    bundle = json.loads(raw_json.decode("utf-8"))
    stats = verify_bundle(bundle)
    return {
        "status": "VERIFIED_OK",
        "file": str(cert_path),
        "file_bytes": cert_path.stat().st_size,
        "file_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
        "json_bytes": len(raw_json),
        "json_sha256": hashlib.sha256(raw_json).hexdigest(),
        "chain_b_before": bundle["chain_b_before"],
        "chain_b_after": bundle["chain_b_after"],
        "chain_b_total": bundle["chain_b_total"],
        "elapsed_s": round(time.time() - t0, 3),
        **stats,
    }


def main() -> None:
    default_path = Path(__file__).resolve().parent.parent / "data" / "zar14x20_w134_cmax7_rem4_n7le16_certs_20261222.json.xz.b64"
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    summary = verify_file(cert_path)
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
