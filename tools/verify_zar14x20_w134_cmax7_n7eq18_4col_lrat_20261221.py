#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent zero-dependency (100% Python 3 standard library, zero float, zero ast.Assert,
zero ASCII-36) exact verifier for:
  zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json (or .json.xz / .json.xz.b85 / .json.xz.b64)

Reconstructs and checks from scratch under `python3 -O`:
  1. All 1,857 KST profiles of 14x20 at w = 134 and exact 11-profile c_max = 7 partition
     (7:19,1:1 closed in upper133 + 10 open c_max = 7 profiles: 3 n_7=18 + 3 n_7=17 + 4 n_7<=16).
  2. Exact pure-integer 2-col MBF Farkas narrowing (7,7) in {2,3,4} (15 Farkas certs) and
     FLEX-202612120344-AAB9A6 3-col baseline (20/60 killed, 40/60 remaining: 10 + 15 + 15).
  3. All 20/20 valid (7,7,7) 3-col orbit closures at need_c7 = 15 (hence 40/40 remaining
     (profile, ORB3) pairs):
     - Explicit S_14 group-action witness construction (pi in G_k fixing fixed_cols setwise
       at k = 3 and pointwise at k >= 4, with pi(m) == rep) for EVERY orbit element in EVERY
       sieve round and EVERY sequential orbit-peeling step.
     - Pure-integer Farkas verification (rhs < 0, zero floats) and Pure-RUP LRAT unit-prop
       replay (RAT = 0, all hints > 0, derived_empty = True).
  4. Elementary Pair-Degree-24 Venn-MIR (sum (|c_j| - 2) <= 24, zero external Z19 table)
     exact-integer Farkas closure of all 3 n_7 = 17 profiles (7:17,6:2,3:1,
     7:17,6:1,5:1,4:1, 7:17,5:3).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: ZAR14X20-W134-CMAX7-N7EQ18-4COL-LRAT-20261219
"""
from __future__ import annotations

import ast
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

TRIPLES = [
    (1 << a) | (1 << b) | (1 << c)
    for a, b, c in itertools.combinations(range(R_ROWS), 3)
]
ALL_T_MASK = (1 << len(TRIPLES)) - 1
_ROW_HAS_T = [0] * R_ROWS
for _ti, (_a, _b, _c) in enumerate(itertools.combinations(range(R_ROWS), 3)):
    _bit = 1 << _ti
    _ROW_HAS_T[_a] |= _bit
    _ROW_HAS_T[_b] |= _bit
    _ROW_HAS_T[_c] |= _bit
_MISS_LO = [0] * 128
_MISS_HI = [0] * 128
for _sub in range(128):
    _ml, _mh = 0, 0
    for _r in range(7):
        if not ((_sub >> _r) & 1):
            _ml |= _ROW_HAS_T[_r]
            _mh |= _ROW_HAS_T[_r + 7]
    _MISS_LO[_sub] = _ml
    _MISS_HI[_sub] = _mh
COV_T_C7 = {
    m: ALL_T_MASK ^ (_MISS_LO[m & 0x7F] | _MISS_HI[m >> 7])
    for m in (sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), 7))
}


def cov_triples_mask(m: int) -> int:
    return ALL_T_MASK ^ (_MISS_LO[m & 0x7F] | _MISS_HI[m >> 7])


def fixed_triple_layers(fixed_cols: list[int]) -> tuple[int, int, int]:
    ge1, ge2, ge3 = 0, 0, 0
    for c in fixed_cols:
        ct = ALL_T_MASK ^ (_MISS_LO[c & 0x7F] | _MISS_HI[c >> 7])
        ge3 |= ge2 & ct
        ge2 |= ge1 & ct
        ge1 |= ct
    return ge1, ge2, ge3


ALL_MASKS = {
    w: [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w)]
    for w in range(1, 9)
}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

EXPECTED_N7EQ18 = [
    ("7:18,6:1,2:1", {7: 18, 6: 1, 2: 1}, 10),
    ("7:18,5:1,3:1", {7: 18, 5: 1, 3: 1}, 15),
    ("7:18,4:2", {7: 18, 4: 2}, 15),
]

EXPECTED_N7EQ17 = [
    ("7:17,6:2,3:1", {7: 17, 6: 2, 3: 1}),
    ("7:17,6:1,5:1,4:1", {7: 17, 6: 1, 5: 1, 4: 1}),
    ("7:17,5:3", {7: 17, 5: 3}),
]

EXPECTED_REM4_CMAX7 = [
    "7:16,6:3,4:1",
    "7:16,6:2,5:2",
    "7:15,6:4,5:1",
    "7:14,6:6",
]


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def check_self_hygiene() -> None:
    raw = Path(__file__).read_bytes()
    require(36 not in raw, "ASCII-36 byte found in verifier")
    tree = ast.parse(raw.decode("utf-8"))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "ast.Assert found in verifier")
    stdlib = sys.stdlib_module_names
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                require(al.name.split(".")[0] in stdlib, f"Non-stdlib import {al.name}")
        elif isinstance(node, ast.ImportFrom):
            require(node.level == 0 and node.module is not None, "Relative import forbidden")
            require(node.module.split(".")[0] in stdlib, f"Non-stdlib import {node.module}")


def apply_row_perm(pi: list[int], mask: int) -> int:
    out = 0
    for r in range(R_ROWS):
        if (mask >> r) & 1:
            out |= 1 << pi[r]
    return out


def find_explicit_gk_witness(fixed_cols: list[int], m: int, rep: int) -> list[int] | None:
    k = len(fixed_cols)
    if k == 3:
        ov_m = ((m & fixed_cols[0]).bit_count(), (m & fixed_cols[1]).bit_count(), (m & fixed_cols[2]).bit_count())
        ov_r = ((rep & fixed_cols[0]).bit_count(), (rep & fixed_cols[1]).bit_count(), (rep & fixed_cols[2]).bit_count())
        if sorted(ov_m) != sorted(ov_r):
            return None
        sigs = [sum(((fixed_cols[j] >> r) & 1) << (2 - j) for j in range(3)) for r in range(R_ROWS)]
        for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
            if (ov_m[perm[0]], ov_m[perm[1]], ov_m[perm[2]]) != ov_r:
                continue
            src_1 = [[] for _ in range(8)]
            src_0 = [[] for _ in range(8)]
            dst_1 = [[] for _ in range(8)]
            dst_0 = [[] for _ in range(8)]
            for r in range(R_ROWS):
                sb = sigs[r]
                b0 = (sb >> (2 - perm[0])) & 1
                b1 = (sb >> (2 - perm[1])) & 1
                b2 = (sb >> (2 - perm[2])) & 1
                tb = (b0 << 2) | (b1 << 1) | b2
                if (m >> r) & 1:
                    src_1[tb].append(r)
                else:
                    src_0[tb].append(r)
                if (rep >> r) & 1:
                    dst_1[sb].append(r)
                else:
                    dst_0[sb].append(r)
            if all(len(src_1[b]) == len(dst_1[b]) and len(src_0[b]) == len(dst_0[b]) for b in range(8)):
                pi = [-1] * R_ROWS
                for b in range(8):
                    for r_s, r_d in zip(src_1[b], dst_1[b]):
                        pi[r_s] = r_d
                    for r_s, r_d in zip(src_0[b], dst_0[b]):
                        pi[r_s] = r_d
                if sorted(pi) == list(range(R_ROWS)):
                    mapped_cols = sorted(apply_row_perm(pi, c) for c in fixed_cols)
                    if mapped_cols == sorted(fixed_cols) and apply_row_perm(pi, m) == rep:
                        return pi
        return None
    else:
        for c in fixed_cols:
            if (m & c).bit_count() != (rep & c).bit_count():
                return None
        sigs = [sum(((fixed_cols[j] >> r) & 1) << j for j in range(k)) for r in range(R_ROWS)]
        boxes = set(sigs)
        src_1 = {b: [] for b in boxes}
        src_0 = {b: [] for b in boxes}
        dst_1 = {b: [] for b in boxes}
        dst_0 = {b: [] for b in boxes}
        for r in range(R_ROWS):
            b = sigs[r]
            if (m >> r) & 1:
                src_1[b].append(r)
            else:
                src_0[b].append(r)
            if (rep >> r) & 1:
                dst_1[b].append(r)
            else:
                dst_0[b].append(r)
        if not all(len(src_1[b]) == len(dst_1[b]) and len(src_0[b]) == len(dst_0[b]) for b in boxes):
            return None
        pi = [-1] * R_ROWS
        for b in boxes:
            for r_s, r_d in zip(src_1[b], dst_1[b]):
                pi[r_s] = r_d
            for r_s, r_d in zip(src_0[b], dst_0[b]):
                pi[r_s] = r_d
        if sorted(pi) == list(range(R_ROWS)):
            if all(apply_row_perm(pi, c) == c for c in fixed_cols) and apply_row_perm(pi, m) == rep:
                return pi
        return None


def compute_verified_gk_orbit(fixed_cols: list[int], pool: list[int], rep: int, stats: Counter) -> list[int]:
    require(rep in pool, f"Orbit representative {rep} not in current pool")
    orb = []
    for m in pool:
        pi = find_explicit_gk_witness(fixed_cols, m, rep)
        if pi is not None:
            stats["s14_witnesses_verified"] += 1
            orb.append(m)
    return orb


def enum_3col_orbits(c1: int, c2: int, c3: int) -> list[tuple[int, ...]]:
    orbits = []
    for s7 in range(3):
        for s6 in range(0, min(c1, c2) - s7 + 1):
            for s5 in range(0, min(c1, c3) - s7 + 1):
                s4 = c1 - s7 - s6 - s5
                if s4 < 0:
                    continue
                for s3 in range(0, min(c2, c3) - s7 + 1):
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


def cols_from_3col(s3: tuple[int, ...]) -> list[int]:
    cols = [0, 0, 0]
    r = 0
    for b, cnt in enumerate(s3):
        for _ in range(cnt):
            for j in range(3):
                if (b >> (2 - j)) & 1:
                    cols[j] |= 1 << r
            r += 1
    require(r == R_ROWS, "Bad 3-col signature row count")
    return cols


def filter_compat_c7(fixed_cols: list[int], pool: list[int]) -> list[int]:
    _, ge2, ge3 = fixed_triple_layers(fixed_cols)
    if ge3 != 0:
        return []
    fset = set(fixed_cols)
    out = []
    for m in pool:
        if m in fset:
            continue
        good = True
        for c in fixed_cols:
            ov = (m & c).bit_count()
            if ov < 2 or ov > 4:
                good = False
                break
        if not good:
            continue
        if (COV_T_C7[m] & ge2) != 0:
            continue
        out.append(m)
    return out


def check_mbf_farkas_exact(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]] | None,
    cert: dict,
    stats: Counter,
    allowed_c7: list[int] | None = None,
) -> None:
    ge1, ge2, ge3 = fixed_triple_layers(fixed_cols)
    if ge3 != 0:
        trivial = "FIXED_TRIPLE_GE3"
        by_w = None
    else:
        by_w = {}
        trivial = None
        for w in sorted(w for w, cnt in rem_dict.items() if cnt > 0):
            pool = allowed_c7 if (w == 7 and allowed_c7 is not None) else ALL_MASKS[w]
            ok = []
            c_rules = []
            if ap_eff is not None:
                for c in fixed_cols:
                    wc = c.bit_count()
                    k1, k2 = (w, wc) if w <= wc else (wc, w)
                    key = f"{k1}_{k2}"
                    if key in ap_eff:
                        c_rules.append((c, set(ap_eff[key])))
            if w == 7:
                for m in pool:
                    good = True
                    for c, allowed_set in c_rules:
                        if (m & c).bit_count() not in allowed_set:
                            good = False
                            break
                    if not good:
                        continue
                    if (COV_T_C7[m] & ge2) != 0:
                        continue
                    ok.append(m)
            else:
                for m in pool:
                    good = True
                    for c, allowed_set in c_rules:
                        if (m & c).bit_count() not in allowed_set:
                            good = False
                            break
                    if not good:
                        continue
                    if (cov_triples_mask(m) & ge2) != 0:
                        continue
                    ok.append(m)
            if len(ok) < rem_dict[w]:
                trivial = f"POOL_LT_W{w}"
                break
            by_w[w] = ok

    kind = cert.get("kind")
    if kind == "TRIVIAL":
        require(trivial == cert.get("reason"), f"Trivial mismatch: got {trivial}, expected {cert.get('reason')}")
        stats["mbf_trivial"] += 1
        return
    require(kind == "FARKAS", f"Unknown MBF cert kind: {kind}")
    require(trivial is None, f"Cert is FARKAS but instance is trivially {trivial}")

    val_masks: dict[int, int] = {}
    seen_t = set()
    rhs = 0
    for tidx, val in cert["y_ub"]:
        require(type(tidx) is int and type(val) is int and val > 0, "Invalid y_ub entry")
        require(0 <= tidx < len(TRIPLES) and tidx not in seen_t, "Duplicate or out-of-range triple index")
        cfi = ((ge1 >> tidx) & 1) + ((ge2 >> tidx) & 1)
        require(cfi <= 1, f"y_ub references saturated triple {tidx}")
        seen_t.add(tidx)
        rhs += (2 - cfi) * val
        val_masks[val] = val_masks.get(val, 0) | (1 << tidx)
    grouped_y = list(val_masks.items())

    y_eq = {}
    for k_str, v in cert["y_eq"].items():
        require(type(v) is int, "Non-integer y_eq entry")
        y_eq[int(k_str)] = v

    for w, cnt in rem_dict.items():
        if cnt > 0:
            require(w in y_eq, f"Missing y_eq for weight {w}")
            rhs += cnt * y_eq[w]

    for w, ms in by_w.items():
        ub = 1 if (ap_eff is not None and f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        yw = y_eq[w]
        if w == 7:
            for m in ms:
                ct = COV_T_C7[m]
                rc = yw
                for val, umask in grouped_y:
                    rc += val * (ct & umask).bit_count()
                if rc < 0:
                    rhs += ub * (-rc)
        else:
            for m in ms:
                ct = cov_triples_mask(m)
                rc = yw
                for val, umask in grouped_y:
                    rc += val * (ct & umask).bit_count()
                if rc < 0:
                    rhs += ub * (-rc)

    require(rhs < 0, f"MBF Farkas certificate failed: rhs = {rhs} >= 0")
    stats["mbf_farkas"] += 1


def replay_pure_rup_lrat(clauses: list[tuple[int, ...]], nv: int, cert: dict, stats: Counter) -> None:
    db: dict[int, tuple[int, ...]] = {i + 1: cl for i, cl in enumerate(clauses)}
    stamp = [0] * (2 * nv + 3)
    off = nv + 1
    step_tag = 0
    derived_empty = False
    add_steps = 0
    for line in cert["lrat_txt"].splitlines():
        toks = line.split()
        if not toks:
            continue
        if toks[1] == "d":
            for tok in toks[2:]:
                cid = int(tok)
                if cid == 0:
                    break
                db.pop(cid, None)
            continue
        cid = int(toks[0])
        z1 = toks.index("0", 1)
        new_cl = tuple(int(x) for x in toks[1:z1])
        step_tag += 1
        conflict = False
        for lit in new_cl:
            if stamp[off + lit] == step_tag:
                conflict = True
                break
            stamp[off - lit] = step_tag
        for h_str in toks[z1 + 1 : -1]:
            hid = int(h_str)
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
    require(add_steps == int(cert["add_steps"]), "LRAT add_steps mismatch")
    stats["pure_rup_lrat_proofs"] += 1
    stats["pure_rup_lrat_steps"] += add_steps


def verify_c7_lrat_exact(fixed_cols: list[int], need_c7: int, pool: list[int], cert: dict, stats: Counter) -> None:
    require(cert.get("kind") == "LRAT_C7" and int(cert["need_c7"]) == need_c7, "LRAT_C7 header mismatch")
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    cands = []
    nv = 0
    for m in sorted(pool):
        if m in fixed_cols:
            continue
        if not all((m & c).bit_count() in (2, 3, 4) for c in fixed_cols):
            continue
        if any((m & t) == t for t in bad_t):
            continue
        nv += 1
        cands.append((m, nv))
    base_vars = nv
    clauses: list[tuple[int, ...]] = []

    def new_v() -> int:
        nonlocal nv
        nv += 1
        return nv

    lits = [v for _, v in cands]
    n = len(lits)
    if need_c7 > n:
        clauses.append(())
    else:
        s = [[new_v() for _ in range(need_c7)] for _ in range(n)]
        clauses.append((lits[0], -s[0][0]))
        for j in range(1, need_c7):
            clauses.append((-s[0][j],))
        for i in range(1, n):
            clauses.append((lits[i], s[i - 1][0], -s[i][0]))
            for j in range(1, need_c7):
                clauses.append((s[i - 1][j], lits[i], -s[i][j]))
                clauses.append((s[i - 1][j], s[i - 1][j - 1], -s[i][j]))
        clauses.append((s[n - 1][need_c7 - 1],))

    for i in range(n):
        m1, u1 = cands[i]
        for j in range(i + 1, n):
            m2, u2 = cands[j]
            if (m1 & m2).bit_count() not in (2, 3, 4):
                clauses.append((-u1, -u2))

    for ti, t in enumerate(TRIPLES):
        if cf[ti] >= 2:
            continue
        hits = [v for m, v in cands if (m & t) == t]
        if cf[ti] == 1:
            for a in range(len(hits)):
                for b in range(a + 1, len(hits)):
                    clauses.append((-hits[a], -hits[b]))
        elif len(hits) >= 3:
            s1 = [new_v() for _ in range(len(hits))]
            s2 = [new_v() for _ in range(len(hits))]
            clauses.append((-hits[0], s1[0]))
            for i in range(1, len(hits)):
                clauses.append((-hits[i], s1[i]))
                clauses.append((-s1[i - 1], s1[i]))
                clauses.append((-hits[i], -s1[i - 1], s2[i]))
                clauses.append((-s2[i - 1], s2[i]))
                clauses.append((-hits[i], -s2[i - 1]))

    require(
        base_vars == int(cert["base_vars"]) and nv == int(cert["nvars"]) and len(clauses) == int(cert["nclauses"]),
        "LRAT_C7 CNF dimension mismatch",
    )
    replay_pure_rup_lrat(clauses, nv, cert, stats)


def verify_c7_node(fixed_cols: list[int], pool: list[int], need_c7: int, node: dict, stats: Counter) -> None:
    ap7 = {"7_7": [2, 3, 4]}
    cur_pool = sorted(pool)
    require(int(node["need_c7"]) == need_c7 and int(node["pool_in"]) == len(cur_pool), "Node header mismatch")

    for rd in node["sieve_rounds"]:
        require(int(rd["pool_in"]) == len(cur_pool), "Sieve pool_in mismatch")
        removed = set()
        for kl in rd["kills"]:
            rep = int(kl["rep"])
            require(rep not in removed, f"Duplicate/overlapping sieve orbit rep {rep}")
            orb = compute_verified_gk_orbit(fixed_cols, cur_pool, rep, stats)
            require(len(orb) == int(kl["orb_size"]), f"Sieve orb_size mismatch at rep={rep}")
            require(removed.isdisjoint(orb), "Overlapping sieve G_k-orbits")
            p_sub = filter_compat_c7(fixed_cols + [rep], cur_pool)
            check_mbf_farkas_exact(fixed_cols + [rep], {7: need_c7 - 1}, ap7, kl["cert"], stats, allowed_c7=p_sub)
            removed.update(orb)
        cur_pool = [m for m in cur_pool if m not in removed]
        require(len(cur_pool) == int(rd["pool_out"]), "Sieve pool_out mismatch")

    cl = node["closure"]
    kind = cl.get("kind")
    if kind in ("FARKAS", "TRIVIAL"):
        check_mbf_farkas_exact(fixed_cols, {7: need_c7}, ap7, cl, stats, allowed_c7=cur_pool)
    elif kind == "LRAT_C7":
        verify_c7_lrat_exact(fixed_cols, need_c7, cur_pool, cl, stats)
    elif kind == "ORBIT_PEEL":
        rem_pool = list(cur_pool)
        for st in cl["steps"]:
            require(len(rem_pool) == int(st["rem_pool_before"]), "Peel rem_pool_before mismatch")
            rep = int(st["rep"])
            orb = compute_verified_gk_orbit(fixed_cols, rem_pool, rep, stats)
            require(len(orb) == int(st["orb_size"]), f"Peel orb_size mismatch at rep={rep}")
            p_child = filter_compat_c7(fixed_cols + [rep], rem_pool)
            require(len(p_child) == int(st["child_pool_in"]), "Peel child_pool_in mismatch")
            verify_c7_node(fixed_cols + [rep], p_child, need_c7 - 1, st["child"], stats)
            orb_set = set(orb)
            rem_pool = [m for m in rem_pool if m not in orb_set]
            stats["orbit_peel_steps"] += 1
        require(len(rem_pool) == int(cl["rem_pool_after"]), "Peel rem_pool_after mismatch")
        check_mbf_farkas_exact(fixed_cols, {7: need_c7}, ap7, cl["tail_cert"], stats, allowed_c7=rem_pool)
    else:
        fail(f"Unknown node closure kind: {kind}")


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


def build_2col_pair24_mir_stdlib(s2: tuple[int, int, int, int], rem_c: Counter, cs2: tuple[int, int], ap: dict[str, list[int]]):
    nz = [b for b in range(4) if s2[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm = [tuple(idx for idx, b in enumerate(nz) if ((b >> 1) & 1) and (b & 1))]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (1 - i)) & 1] for i in range(2)]
    caps = [s2[b] for b in nz]
    vbw: dict[int, list[tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0]
    b2p = [[] for _ in range(knz)]
    for idx in pm[0]:
        b2p[idx].append(0)

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
                for bi in range(2):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs2[bi]) if cw <= cs2[bi] else (cs2[bi], cw)
                    kstr = f"{k1}_{k2}"
                    if kstr in ap and ov not in ap[kstr]:
                        return
                vbw[cw].append(tuple(vec))
            return
        if cw + sum(caps[idx:]) < ws[0]:
            return
        ub = min(caps[idx], mw - cw)
        for pi in b2p[idx]:
            if 2 - psums[pi] < ub:
                ub = 2 - psums[pi]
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
            return None, w
    ac, cwi, degs = [], [], []
    for wi, w in enumerate(ws):
        for a in vbw[w]:
            ac.append(a)
            cwi.append(wi)
            degs.append(w)
    nv = len(ac)
    deg_m2 = [max(0, d - 2) for d in degs]
    ubr, bub = [], []
    for c3 in itertools.combinations_with_replacement(range(knz), 3):
        br = [nz[i] for i in c3]
        cov = sum(1 for bi in range(2) if all(((b >> (1 - bi)) & 1) for b in br))
        if 2 - cov <= 0:
            continue
        cap = 2 - cov
        ok = True
        ct = Counter(c3)
        for pi, k in ct.items():
            if caps[pi] < k:
                ok = False
                break
            cap *= COMB[caps[pi]][k]
        if not ok:
            continue
        ct_items = list(ct.items())
        pr = []
        has_nz = False
        for j in range(nv):
            aj = ac[j]
            val = 1
            for pi, k in ct_items:
                val *= COMB[aj[pi]][k]
                if val == 0:
                    break
            if val:
                has_nz = True
            pr.append(val)
        if has_nz:
            ubr.append(pr)
            bub.append(cap)
    pacts = []
    for ia in range(knz):
        if caps[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, knz):
            pacts.append(((ia, 1), (ib, 1)))
    for act in pacts:
        npairs = COMB[caps[act[0][0]]][2] if len(act) == 1 else caps[act[0][0]] * caps[act[1][0]]
        used = sum(cs2[bi] - 2 for bi in range(2) if all((nz[i] >> (1 - bi)) & 1 for i, _ in act))
        scap = 24 - used
        if len(act) == 1:
            ia0 = act[0][0]
            wcol = [COMB[aj[ia0]][2] for aj in ac]
        else:
            ia0, ib0 = act[0][0], act[1][0]
            wcol = [aj[ia0] * aj[ib0] for aj in ac]
        row_pb = [wcol[j] * deg_m2[j] for j in range(nv)]
        if any(row_pb) or scap < 0:
            ubr.append(row_pb)
            bub.append(npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    row_pm = [wcol[j] * mir_int(um, al, deg_m2[j]) for j in range(nv)]
                    if any(row_pm):
                        ubr.append(row_pm)
                        bub.append(npairs * (scap // um) * (um - al))
    beq = [rem_c[w] for w in ws]
    return (nv, cwi, ubr, bub, beq), None


def verify_venn_farkas_stdlib(pack, cert: dict, stats: Counter) -> None:
    nv, cwi, ubr, bub, beq = pack
    m_ub = len(bub)
    m_eq = len(beq)
    y_eq = cert["y_eq"]
    require(len(y_eq) == m_eq and all(type(v) is int for v in y_eq), "Invalid Venn y_eq")
    ub_pairs = []
    for pair in cert["y_ub_nz"]:
        require(len(pair) == 2 and type(pair[0]) is int and type(pair[1]) is int, "Invalid Venn y_ub pair")
        i, v = pair[0], pair[1]
        require(0 <= i < m_ub and v > 0, "Out-of-range or non-positive Venn y_ub")
        ub_pairs.append((i, v))
    rhs = sum(v * bub[i] for i, v in ub_pairs) + sum(y_eq[k] * beq[k] for k in range(m_eq))
    require(rhs < 0 and rhs == cert["rhs"], f"Venn Farkas RHS mismatch: {rhs}")
    lhs = [y_eq[cwi[j]] for j in range(nv)]
    for i, v in ub_pairs:
        row = ubr[i]
        for j in range(nv):
            if row[j]:
                lhs[j] += v * row[j]
    require(all(x >= 0 for x in lhs), "Negative dual column in Venn Farkas")
    stats["pair24_mir_farkas"] += 1


def verify_kst_global_partition() -> None:
    comb3 = [math.comb(n, 3) for n in range(15)]
    kst = []

    def dfs(rem_c: int, rem_w: int, max_v: int, cur_t: int, cur: list[int]) -> None:
        if cur_t > 728:
            return
        if rem_c == 0:
            if rem_w == 0:
                kst.append(tuple(cur))
            return
        if rem_c * max_v < rem_w:
            return
        q, r = divmod(rem_w, rem_c)
        if cur_t + r * comb3[q + 1] + (rem_c - r) * comb3[q] > 728:
            return
        lo = (rem_w + rem_c - 1) // rem_c
        for v in range(min(max_v, rem_w), lo - 1, -1):
            dfs(rem_c - 1, rem_w - v, v, cur_t + comb3[v], cur + [v])

    dfs(20, 134, 14, 0, [])
    require(len(kst) == 1857, f"Expected 1,857 KST profiles, got {len(kst)}")
    fmt = lambda p: ",".join(f"{w}:{Counter(p)[w]}" for w in sorted(Counter(p), reverse=True))
    cmax7_all = sorted(fmt(p) for p in kst if max(p) == 7)
    expected_11 = sorted(
        ["7:19,1:1"]
        + [p for p, _, _ in EXPECTED_N7EQ18]
        + [p for p, _ in EXPECTED_N7EQ17]
        + EXPECTED_REM4_CMAX7
    )
    require(cmax7_all == expected_11, f"c_max=7 KST partition mismatch: {cmax7_all}")


def load_raw_json(cert_path: Path) -> tuple[bytes, bytes, str]:
    file_bytes = cert_path.read_bytes()
    file_sha = hashlib.sha256(file_bytes).hexdigest()
    name = cert_path.name
    if name.endswith(".b85") or name.endswith(".b64"):
        require(36 not in file_bytes, "ASCII-36 byte found in encoded certificate file")
        xz_bytes = base64.b64decode(file_bytes) if name.endswith(".b64") else base64.b85decode(file_bytes.strip())
        raw = lzma.decompress(xz_bytes)
    elif name.endswith(".xz"):
        raw = lzma.decompress(file_bytes)
    else:
        raw = file_bytes
    require(36 not in raw, "ASCII-36 byte found in certificate JSON")
    return file_bytes, raw, file_sha


def verify_bundle(cert_path: Path) -> dict:
    t0 = time.time()
    check_self_hygiene()
    verify_kst_global_partition()
    file_bytes, raw, file_sha = load_raw_json(cert_path)
    raw_sha = hashlib.sha256(raw).hexdigest()
    bundle = json.loads(raw.decode("utf-8"))

    require(
        bundle["schema_version"] == "zar14x20_w134_cmax7_n7eq18_4col_lrat_and_n7eq17_pair24_v1",
        "Unexpected schema_version",
    )
    stats = Counter()

    valid_orbs777 = []
    for s3 in enum_3col_orbits(7, 7, 7):
        cols = cols_from_3col(s3)
        if all((cols[i] & cols[j]).bit_count() in (2, 3, 4) for i in range(3) for j in range(i + 1, 3)):
            valid_orbs777.append((list(s3), cols))
    require(len(valid_orbs777) == 20, "Expected 20 valid (7,7,7) orbits")

    # 1. Verify n_7 = 18 2-col narrowing & FLEX-202612120344-AAB9A6 3-col baseline (20 killed, 40 remaining)
    base_recs = bundle["n7eq18_baseline_and_remaining40"]
    require(len(base_recs) == 3, "Expected 3 n_7=18 baseline records")
    rem40_pairs = []
    for rec, (pstr, pc, exp_rem) in zip(base_recs, EXPECTED_N7EQ18):
        require(rec["profile"] == pstr, f"Profile mismatch: {rec['profile']} != {pstr}")
        rem2 = dict(pc)
        rem2[7] -= 2
        surv_ov = []
        for ov in range(8):
            c1 = (1 << 7) - 1
            c2 = ((1 << ov) - 1) | (((1 << (7 - ov)) - 1) << 7)
            if str(ov) in rec["ov77_kills"]:
                okrec = rec["ov77_kills"][str(ov)]
                require(okrec["cols2"] == [c1, c2], "cols2 mismatch")
                check_mbf_farkas_exact([c1, c2], rem2, None, okrec["cert"], stats)
            else:
                surv_ov.append(ov)
        require(surv_ov == [2, 3, 4] and rec["ov77_surv"] == [2, 3, 4], "Expected ov77_surv == [2,3,4]")

        rem3 = dict(pc)
        rem3[7] -= 3
        surv3 = []
        for idx, (s3, cols3) in enumerate(valid_orbs777):
            if str(idx) in rec["flex_aab9a6_orb777_kills"]:
                krec = rec["flex_aab9a6_orb777_kills"][str(idx)]
                require(krec["s3"] == s3 and krec["cols3"] == cols3, "3-col baseline s3/cols3 mismatch")
                check_mbf_farkas_exact(cols3, rem3, {"7_7": [2, 3, 4]}, krec["cert"], stats)
            else:
                surv3.append(idx)
                rem40_pairs.append((pstr, idx))
        require(surv3 == rec["flex_aab9a6_orb777_surv"] and len(surv3) == exp_rem, f"Expected {exp_rem} survivors on {pstr}")
    require(len(rem40_pairs) == 40, f"Expected 40 remaining (profile, ORB3) pairs, got {len(rem40_pairs)}")

    # 2. Verify all 20/20 universal (7,7,7) 3-col orbit closures at need_c7 = 15
    orb_recs = bundle["universal_orb777_ov234_closures"]
    require(len(orb_recs) == 20, "Expected 20 universal orb777 closure records")
    for idx, ((s3, cols3), orec) in enumerate(zip(valid_orbs777, orb_recs)):
        require(int(orec["orb3_idx"]) == idx and orec["s3"] == s3 and orec["cols3"] == cols3, f"orb777[{idx}] header mismatch")
        init_pool = filter_compat_c7(cols3, ALL_MASKS[7])
        require(len(init_pool) == int(orec["init_c7_pool"]), f"orb777[{idx}] init_c7_pool mismatch")
        verify_c7_node(cols3, init_pool, 15, orec["tree"], stats)

    # 3. Verify all 3/3 n_7 = 17 elementary Pair-Degree-24 Venn-MIR closures
    n17_recs = bundle["n7eq17_elementary_pair24_mir_closures"]
    require(len(n17_recs) == 3, "Expected 3 n_7=17 closure records")
    for rec, (pstr, pc) in zip(n17_recs, EXPECTED_N7EQ17):
        require(rec["profile"] == pstr, f"n_7=17 profile mismatch: {rec['profile']}")
        ws = sorted(pc.keys())
        ap = {
            f"{w1}_{w2}": list(range(max(0, w1 + w2 - 14), min(w1, w2) + 1))
            for i, w1 in enumerate(ws)
            for w2 in ws[i:]
            if not (w1 == w2 and pc[w1] < 2)
        }
        for st in rec["steps"]:
            kstr = st["pair"]
            ov = int(st["ov"])
            require(ov in ap[kstr], f"Invalid ov={ov} in {kstr} on {pstr}")
            w1, w2 = (int(x) for x in kstr.split("_"))
            rem2 = Counter(pc)
            rem2[w1] -= 1
            rem2[w2] -= 1
            rem2 = Counter({k: v for k, v in rem2.items() if v > 0})
            s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
            pk2, ew2 = build_2col_pair24_mir_stdlib(s2, rem2, (w1, w2), ap)
            if st["kind"] == "EMPTY":
                require(ew2 is not None and ew2 == int(st["empty_weight"]), "Pair24 EMPTY mismatch")
                stats["pair24_mir_empty"] += 1
            else:
                require(st["kind"] == "FARKAS" and ew2 is None, "Pair24 FARKAS mismatch")
                verify_venn_farkas_stdlib(pk2, st["farkas"], stats)
            ap[kstr].remove(ov)
        ep = rec["emptied_pair"]
        require(ep in ap and len(ap[ep]) == 0, f"Expected emptied_pair {ep} to be empty on {pstr}")

    return {
        "status": "VERIFIED_OK",
        "python_optimize": bool(sys.flags.optimize),
        "file_bytes": len(file_bytes),
        "file_sha256": file_sha,
        "json_bytes": len(raw),
        "json_sha256": raw_sha,
        "n7eq18_remaining_pairs_closed": len(rem40_pairs),
        "universal_orb777_closed": 20,
        "n7eq17_pair24_closed": 3,
        "chain_b_before": 1821,
        "chain_b_after_n7eq18": 1824,
        "chain_b_after_n7eq17": 1827,
        "stats": dict(sorted(stats.items())),
        "elapsed_s": round(time.time() - t0, 3),
    }


def main() -> None:
    default_dir = Path(__file__).resolve().parent
    candidates = [
        default_dir / "zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json.xz.b64",
        default_dir / "../data/zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json.xz.b64",
        default_dir / "zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json",
    ]
    if len(sys.argv) > 1:
        cert_path = Path(sys.argv[1])
    else:
        cert_path = next((p for p in candidates if p.exists()), candidates[-1])
    res = verify_bundle(cert_path)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
