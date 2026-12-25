#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert)
Pure-RUP LRAT replay verifier for Zarankiewicz z(14,20;3,3) w=134
P4 = (8:3,7:8,6:9) ORB3[16] T5461 U core32 unified 8-clique bundle:
- k=6: k6_clq0..2 (3/3)
- k=5: k5_clq2 (1/3; k5_clq0..1 remain OPEN timeout)
- k=4: k4_clq0..3 (4/6; k4_clq4..5 remain OPEN unpackaged)

Advances T5461 repo-closure from 65/77 to 73/77 (4/77 remaining open).
Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import argparse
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


def cov_triples_mask(m: int) -> int:
    bits = 0
    for i, t in enumerate(bv.TRIPLES):
        if (m & t) == t:
            bits |= 1 << i
    return bits


def add_at_least(vars_list: list[int], k_min: int, nv: int, clauses: list[tuple[int, ...]]) -> int:
    n = len(vars_list)
    if k_min <= 0:
        return nv
    if n < k_min:
        clauses.append(())
        return nv
    s = [[0] * (k_min + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, min(i, k_min) + 1):
            nv += 1
            s[i][j] = nv
    for i in range(1, n + 1):
        xi = vars_list[i - 1]
        if i == 1:
            clauses.append((-s[1][1], xi))
        else:
            clauses.append((-s[i][1], xi, s[i - 1][1]))
        for j in range(2, min(i, k_min) + 1):
            if i == j:
                clauses.append((-s[i][j], xi))
                clauses.append((-s[i][j], s[i - 1][j - 1]))
            else:
                clauses.append((-s[i][j], s[i - 1][j], xi))
                clauses.append((-s[i][j], s[i - 1][j], s[i - 1][j - 1]))
    clauses.append((s[n][k_min],))
    return nv


def add_at_most_2_exact(vars_list: list[int], nv: int, clauses: list[tuple[int, ...]]) -> int:
    n = len(vars_list)
    if n <= 2:
        return nv
    if n <= 5:
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    clauses.append((-vars_list[i], -vars_list[j], -vars_list[k]))
        return nv
    r1 = [0] * (n + 1)
    r2 = [0] * (n + 1)
    for i in range(1, n):
        nv += 1
        r1[i] = nv
        nv += 1
        r2[i] = nv
    clauses.append((-vars_list[0], r1[1]))
    for i in range(2, n):
        xi = vars_list[i - 1]
        clauses.append((-xi, r1[i]))
        clauses.append((-r1[i - 1], r1[i]))
        clauses.append((-xi, -r1[i - 1], r2[i]))
        clauses.append((-r2[i - 1], r2[i]))
        if i >= 3:
            clauses.append((-xi, -r2[i - 1]))
    clauses.append((-vars_list[n - 1], -r2[n - 1]))
    return nv


def build_p4_t5461_cnf(cols16: list[int], clq: list[int], core32: list[int]) -> tuple[list[tuple[int, ...]], int]:
    k = len(clq)
    need7 = 8 - k
    base = cols16 + clq
    g1 = 0
    g2 = 0
    for c in base:
        ct = cov_triples_mask(c)
        g2 |= g1 & ct
        g1 |= ct
    c7_compat = [] if need7 == 0 else [
        m
        for m in core32
        if (cov_triples_mask(m) & g2) == 0
        and all((m & c).bit_count() in (P4_AP_TIGHT77["7_8"] if c.bit_count() == 8 else P4_AP_TIGHT77["7_7"]) for c in base)
    ]
    c6_compat = [
        m
        for m in bv.ALL_MASKS[6]
        if (cov_triples_mask(m) & g2) == 0
        and all((m & c).bit_count() in (P4_AP_TIGHT77["6_8"] if c.bit_count() == 8 else P4_AP_TIGHT77["6_7"]) for c in base)
    ]
    all_m = [(7, m, cov_triples_mask(m)) for m in c7_compat] + [(6, m, cov_triples_mask(m)) for m in c6_compat]
    m7 = len(c7_compat)
    tot = len(all_m)
    clauses: list[tuple[int, ...]] = []
    for i in range(tot):
        wi, mi, ci = all_m[i]
        for j in range(i + 1, tot):
            wj, mj, cj = all_m[j]
            ov = (mi & mj).bit_count()
            key = f"{min(wi, wj)}_{max(wi, wj)}"
            if ov not in P4_AP_TIGHT77[key] or (ci & cj & g1) != 0:
                clauses.append((-(i + 1), -(j + 1)))
    nv = tot
    for ti, t in enumerate(bv.TRIPLES):
        if (g1 >> ti) & 1:
            continue
        hit = [i + 1 for i, (_, m, _) in enumerate(all_m) if (m & t) == t]
        if len(hit) >= 3:
            nv = add_at_most_2_exact(hit, nv, clauses)
    nv = add_at_least(list(range(1, m7 + 1)), need7, nv, clauses)
    nv = add_at_least(list(range(m7 + 1, tot + 1)), 9, nv, clauses)
    return clauses, nv


def replay_pure_rup_lrat(clauses: list[tuple[int, ...]], nv: int, lrat_bytes: bytes, expected_add_steps: int, stats: Counter) -> None:
    db: dict[int, tuple[int, ...]] = {i + 1: cl for i, cl in enumerate(clauses)}
    stamp = [0] * (2 * nv + 3)
    off = nv + 1
    step_tag = 0
    derived_empty = False
    add_steps = 0
    for line in lrat_bytes.splitlines():
        toks = line.split()
        if not toks:
            continue
        if toks[1] == b"d":
            for tok in toks[2:]:
                cid = int(tok)
                if cid == 0:
                    break
                db.pop(cid, None)
            continue
        cid = int(toks[0])
        z1 = toks.index(b"0", 1)
        new_cl = tuple(int(x) for x in toks[1:z1])
        step_tag += 1
        conflict = False
        for lit in new_cl:
            if stamp[off + lit] == step_tag:
                conflict = True
                break
            stamp[off - lit] = step_tag
        for h_tok in toks[z1 + 1 : -1]:
            hid = int(h_tok)
            require(hid > 0, f"Non-Pure-RUP (RAT) negative hint {hid} at step {cid}")
            if conflict:
                continue
            hcl = db.get(hid)
            require(hcl is not None, f"Missing hint clause {hid} at step {cid}")
            undef_lit = 0
            sat = False
            for lit in hcl:
                if stamp[off + lit] == step_tag:
                    sat = True
                    break
                if stamp[off - lit] != step_tag:
                    require(undef_lit == 0, f"Non-unit hint {hid} at step {cid}")
                    undef_lit = lit
            if sat:
                continue
            if undef_lit == 0:
                conflict = True
            else:
                stamp[off + undef_lit] = step_tag
        require(conflict, f"No RUP conflict derived at step {cid}")
        db[cid] = new_cl
        add_steps += 1
        if len(new_cl) == 0:
            derived_empty = True
            break
    require(derived_empty, "LRAT proof did not derive empty clause")
    require(add_steps == expected_add_steps, f"LRAT add_steps mismatch: {add_steps} != {expected_add_steps}")
    stats["pure_rup_lrat_proofs"] += 1
    stats["pure_rup_lrat_steps"] += add_steps


def verify_manifest(manifest_path: Path, replay: bool = True) -> dict[str, Any]:
    t0 = time.monotonic_ns()
    d = json.loads(manifest_path.read_text(encoding="utf-8"))
    require(d.get("schema_version") == "zar14x20_w134_n8eq3_p4_t5461_k6_k5c2_k4_0to3_lrat_v1", "Bad schema_version")
    data_dir = manifest_path.parent
    pr94_path = data_dir / "zar14x20_w134_n8eq3_p4_t5461_k8_k7_lrat_20261225.json.xz.b64"
    require(pr94_path.exists(), "Upstream PR94 bundle missing")
    pr94_xz = load_xz_or_b64(pr94_path)
    pr94_xz_sha = hashlib.sha256(pr94_xz).hexdigest()
    require(d.get("upstream_pr94_xz_sha256") == pr94_xz_sha, "Upstream PR94 SHA-256 mismatch")
    pr94_doc = json.loads(lzma.decompress(pr94_xz).decode("utf-8"))
    require(d.get("p4_ap_tight77") == P4_AP_TIGHT77, "P4_AP_TIGHT77 mismatch")
    cols16 = [16320, 15420, 13107]
    require(d.get("profile") == "8:3,7:8,6:9" and d.get("orb3_idx") == 16 and d.get("cols3") == cols16, "Header mismatch")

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
    surv4 = {min(ms): sorted(ms) for ms in o4.values() if min(ms) in {508, 892, 4303, 12367}}
    core32 = sorted(m for ms in surv4.values() for m in ms)
    require(len(core32) == 32, "core32 != 32")
    v3.verify_core32_max_clique_4(cols16, core32)
    orbs_t54, pauts = v3.enum_t5461_clqs(cols16, "orb16")
    require(len(pauts) > 0, "Empty pauts")

    proofs = d["proofs"]
    require(len(proofs) == 8, "Expected 8 proofs (k=6:3, k=5:1, k=4:4)")
    stats: Counter = Counter()
    for rec in proofs:
        k = int(rec["k"])
        oidx = int(rec["open_idx_in_k"])
        clq = [int(x) for x in rec["clq"]]
        expected_clq = pr94_doc["remaining_open_clqs_by_k"][str(k)][oidx]
        require(clq == expected_clq, f"Clique mismatch for k={k} open_idx={oidx}")
        require(tuple(clq) in {tuple(c) for c in orbs_t54[k]}, f"Clique not in canonical T5461 orbits for k={k}")
        pfile = data_dir / rec["file"]
        require(pfile.exists(), f"Missing LRAT file {pfile.name}")
        xz_bytes = load_xz_or_b64(pfile)
        require(hashlib.sha256(xz_bytes).hexdigest() == rec["xz_sha256"], f"xz_sha256 mismatch for {pfile.name}")
        if replay:
            lrat_bytes = lzma.decompress(xz_bytes)
            require(hashlib.sha256(lrat_bytes).hexdigest() == rec["lrat_sha256"], f"lrat_sha256 mismatch for {pfile.name}")
            clauses, nv = build_p4_t5461_cnf(cols16, clq, core32)
            replay_pure_rup_lrat(clauses, nv, lrat_bytes, int(rec["add_steps"]), stats)
        else:
            stats["checked_xz_files"] += 1
            stats["declared_steps"] += int(rec["add_steps"])

    rem = d["remaining_open_clqs_by_k"]
    require(rem["5"] == pr94_doc["remaining_open_clqs_by_k"]["5"][:2], "Remaining k=5 open mismatch")
    require(rem["4"] == pr94_doc["remaining_open_clqs_by_k"]["4"][4:], "Remaining k=4 open mismatch")
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        "status": "ZAR14X20_W134_N8EQ3_P4_T5461_8CLQ_UNIFIED_LRAT_VERIFIED_OK",
        "replay": replay,
        "elapsed_ms": elapsed_ms,
        "t5461_repo_closure": "73/77",
        "t5461_remaining_open": {"k5": 2, "k4": 2, "total": 4},
        "stats": dict(sorted(stats.items())),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify unified 8-clique T5461 Pure-RUP LRAT bundle")
    ap.add_argument("manifest", nargs="?", default=str(HERE.parent / "data" / "zar14x20_w134_n8eq3_p4_t5461_k6_k5c2_k4_0to3_lrat_20261225.json"))
    ap.add_argument("--check-headers-only", action="store_true", help="Check xz SHA-256 and canonical bijection without full replay")
    args = ap.parse_args()
    res = verify_manifest(Path(args.manifest), replay=not args.check_headers_only)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
