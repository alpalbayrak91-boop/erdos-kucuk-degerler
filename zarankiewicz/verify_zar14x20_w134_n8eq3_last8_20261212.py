#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 standard library only) independent verifier
for zar14x20_w134_n8eq3_last8_certs_20261212.json.xz.

Reconstructs every 2-col fixed-point MIR, 3-col/4-col Venn MIR + MBF, multi-wave
5-col/6-col equivariant MBF orbit sieve, group invariance on ORB3[16] (768 auts)
and ORB3[3] + 3277 (384 auts), and every Pure-RUP LRAT (RAT = 0, derived_empty = True)
proof from scratch under python3 -O.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-12 | Zero ast.Assert | Zero ASCII-36 bytes | Cost: 0.0000 USD.
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import lzma
import math
import sys
import time
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve()
ZAR_DIR = HERE.parent
BUNDLE_PATH = ZAR_DIR / "zar14x20_w134_n8eq3_last8_certs_20261212.json.xz"
GEN_PATH = ZAR_DIR / "generate_zar14x20_w134_n8eq3_last8_20261212.py"
LEAN_PATH = ZAR_DIR / "Zar14x20W134UnconditionalN8Le2Soundness20261212.lean"
PREV_BATCH8_PATH = ZAR_DIR / "zar14x20_w134_n8eq3_certs_20261212.json.xz"
PREV_LAST8_N8EQ4_PATH = ZAR_DIR / "zar14x20_w134_n8le3_last8_certs_20261211.json.xz"

R_ROWS, C_COLS, W_TOTAL = 14, 20, 134
Z19 = {9: 75, 8: 69, 7: 62, 6: 57}
Z_TABLE = {19: Z19}
for _m in range(18, 12, -1):
    Z_TABLE[_m] = {k: (_m * v) // (_m + 1) for k, v in Z_TABLE[_m + 1].items()}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

TRIPLES = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))
ALL_MASKS = {
    w: tuple(sum(1 << r for r in c) for c in itertools.combinations(range(14), w))
    for w in range(1, 9)
}
T5461 = tuple(m for m in ALL_MASKS[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7)))
T5461_SET = set(T5461)

EXPECTED_CLOSED4 = [
    "8:3,7:12,6:2,5:2,4:1",
    "8:3,7:12,6:1,5:4",
    "8:3,7:11,6:4,5:1,4:1",
    "8:3,7:10,6:6,4:1",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_hygiene_and_stdlib() -> None:
    self_raw = HERE.read_bytes()
    require(36 not in self_raw, f"ASCII-36 byte found in {HERE.name}")
    tree = ast.parse(self_raw.decode("utf-8"))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), f"ast.Assert found in {HERE.name}")
    stdlib_names = sys.stdlib_module_names
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                require(root in stdlib_names, f"Non-stdlib import {root} in {HERE.name}")
        elif isinstance(node, ast.ImportFrom):
            require(node.level == 0 and node.module is not None, "Relative import forbidden")
            root = node.module.split(".")[0]
            require(root in stdlib_names, f"Non-stdlib from-import {root} in {HERE.name}")
    for p in (GEN_PATH, LEAN_PATH):
        require(p.exists(), f"Required deliverable file missing: {p}")
        raw = p.read_bytes()
        require(36 not in raw, f"ASCII-36 byte found in {p.name}")
        if p.suffix == ".py":
            gtree = ast.parse(raw.decode("utf-8"))
            require(not any(isinstance(n, ast.Assert) for n in ast.walk(gtree)), f"ast.Assert found in {p.name}")


def parse_pstr(pstr: str):
    pc = {int(kv.split(":")[0]): int(kv.split(":")[1]) for kv in pstr.split(",")}
    p = [w for w in sorted(pc, reverse=True) for _ in range(pc[w])]
    return p, Counter(pc)


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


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
                    cols[j] |= (1 << r)
            r += 1
    require(r == R_ROWS, f"Expected 14 rows, got {r}")
    return cols


def canon4_w8887(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (3 - j) for j in range(4)) for r in range(14)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 16
        for s in sigs:
            b0 = (s >> (3 - perm[0])) & 1
            b1 = (s >> (3 - perm[1])) & 1
            b2 = (s >> (3 - perm[2])) & 1
            b3 = s & 1
            cnt[(b0 << 3) | (b1 << 2) | (b2 << 1) | b3] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def canon5_s3(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (4 - j) for j in range(5)) for r in range(14)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 32
        for s in sigs:
            b0 = (s >> (4 - perm[0])) & 1
            b1 = (s >> (4 - perm[1])) & 1
            b2 = (s >> (4 - perm[2])) & 1
            cnt[(b0 << 4) | (b1 << 3) | (b2 << 2) | (s & 3)] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def canon6_32box(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(14)]
    cnt = [0] * 64
    for s in sigs:
        cnt[s] += 1
    return tuple(cnt)


def build_kcol_mir_stdlib(s_k: tuple[int, ...], k_cols: int, rem_c: Counter, cs_k: tuple[int, ...], ap: dict[str, list[int]]):
    nb = 1 << k_cols
    nz = [b for b in range(nb) if s_k[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm = [
        tuple(idx for idx, b in enumerate(nz) if ((b >> (k_cols - 1 - i)) & 1) and ((b >> (k_cols - 1 - j)) & 1))
        for i in range(k_cols)
        for j in range(i + 1, k_cols)
    ]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (k_cols - 1 - i)) & 1] for i in range(k_cols)]
    caps = [s_k[b] for b in nz]
    vbw: dict[int, list[tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0] * len(pm)
    b2p = [[] for _ in range(knz)]
    for pi, p in enumerate(pm):
        for idx in p:
            b2p[idx].append(pi)

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
                for bi in range(k_cols):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs_k[bi]) if cw <= cs_k[bi] else (cs_k[bi], cw)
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
        cov = sum(1 for bi in range(k_cols) if all(((b >> (k_cols - 1 - bi)) & 1) for b in br))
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
        used = sum(cs_k[bi] - 2 for bi in range(k_cols) if all((nz[i] >> (k_cols - 1 - bi)) & 1 for i, _ in act))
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
    for bi in range(k_cols):
        ci = cs_k[bi]
        if ci in Z19:
            ovs = [
                sum(s_k[b] for b in nz if ((b >> (k_cols - 1 - bi)) & 1) and ((b >> (k_cols - 1 - bj)) & 1))
                for bj in range(k_cols)
                if bj != bi
            ]
            cap = min(
                Z_TABLE[19 - md][ci] - sum(c)
                for md in range(k_cols)
                for c in itertools.combinations(ovs, k_cols - 1 - md)
            )
            idxs = col_idxs[bi]
            ubr.append([sum(aj[i] for i in idxs) for aj in ac] if idxs else [0] * nv)
            bub.append(cap)
    beq = [rem_c[w] for w in ws]
    return (nv, cwi, ubr, bub, beq), None


def verify_venn_farkas_stdlib(pack, cert: dict) -> None:
    nv, cwi, ubr, bub, beq = pack
    m_ub = len(bub)
    m_eq = len(beq)
    y_ub_sp = cert.get("y_ub_nz", cert.get("y_ub", []))
    y_eq = [int(v) for v in cert["y_eq"]]
    require(len(y_eq) == m_eq, "Venn Farkas y_eq length mismatch")
    ub_pairs = []
    for pair in y_ub_sp:
        require(isinstance(pair, (list, tuple)) and len(pair) == 2, "Invalid y_ub pair")
        i, v = int(pair[0]), int(pair[1])
        require(0 <= i < m_ub and v >= 0, "Invalid Venn Farkas y_ub index or sign")
        if v > 0:
            ub_pairs.append((i, v))
    rhs = sum(v * bub[i] for i, v in ub_pairs) + sum(y_eq[k] * beq[k] for k in range(m_eq))
    require(rhs < 0 and rhs == int(cert["rhs"]), f"Venn Farkas RHS invalid: {rhs}")
    lhs = [y_eq[cwi[j]] for j in range(nv)]
    for i, v in ub_pairs:
        row = ubr[i]
        for j in range(nv):
            if row[j]:
                lhs[j] += v * row[j]
    require(all(x >= 0 for x in lhs), "Venn Farkas dual column sum negative")


def verify_mbf_cert_stdlib(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict,
    allowed_c7: list[int] | None = None,
) -> None:
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    if cert["kind"] == "K33":
        require(any(v >= 3 for v in cf), "Invalid K33 certificate")
        return
    require(all(v <= 2 for v in cf), "Unexpected K33 in non-K33 cert")
    bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    act_t = [TRIPLES[i] for i, v in enumerate(cf) if v <= 1]
    act_cap = [2 - v for v in cf if v <= 1]

    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    cands_by_w: dict[int, list[int]] = {}
    for w in rem_w:
        pool = tuple(sorted(allowed_c7)) if (w == 7 and allowed_c7 is not None) else ALL_MASKS[w]
        lst = []
        for m in pool:
            ok = True
            for c in fixed_cols:
                wc = c.bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                if (m & c).bit_count() not in ap_eff.get(f"{k1}_{k2}", range(min(w, wc) + 1)):
                    ok = False
                    break
            if not ok or any((m & t) == t for t in bad_t):
                continue
            lst.append(m)
        cands_by_w[w] = lst

    if cert["kind"] == "EMPTY":
        ew = int(cert["empty_weight"])
        require(ew in cands_by_w and len(cands_by_w[ew]) == 0, f"Invalid EMPTY MBF cert for w={ew}")
        return

    require(cert["kind"] == "FARKAS", f"Unknown MBF cert kind {cert['kind']}")
    require(cert["rem_w"] == rem_w, "MBF rem_w mismatch")
    use_ub = bool(cert.get("use_ub", False))
    vars_w, vars_m, vars_ub = [], [], []
    for w in rem_w:
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        for m in cands_by_w[w]:
            vars_w.append(w)
            vars_m.append(m)
            vars_ub.append(ub)
    n_var = len(vars_m)
    b_ub = list(act_cap)
    b_eq = [rem_dict[w] for w in rem_w]
    y_ub_entries = cert.get("y_ub_nz", cert.get("y_ub", []))
    y_eq = [int(v) for v in cert["y_eq"]]
    y_u_entries = cert.get("y_u", [])
    require(len(y_eq) == len(rem_w), "MBF y_eq length mismatch")
    if not use_ub:
        require(len(y_u_entries) == 0, "y_u present when use_ub=False")
    rhs = 0
    active_ub_triples = []
    for idx_raw, val_raw in y_ub_entries:
        idx, val = int(idx_raw), int(val_raw)
        require(val >= 0 and 0 <= idx < len(b_ub), "MBF y_ub out of bounds or negative")
        if val > 0:
            rhs += val * b_ub[idx]
            active_ub_triples.append((act_t[idx], val))
    for val, beq in zip(y_eq, b_eq):
        rhs += val * beq
    w_to_yeq = {w: y_eq[i] for i, w in enumerate(rem_w)}
    lhs = [w_to_yeq[w] for w in vars_w]
    for idx_raw, val_raw in y_u_entries:
        idx, val = int(idx_raw), int(val_raw)
        require(val >= 0 and 0 <= idx < n_var, "MBF y_u out of bounds or negative")
        if val > 0:
            rhs += val * vars_ub[idx]
            lhs[idx] += val
    require(rhs < 0 and rhs == int(cert["rhs"]), f"MBF Farkas RHS invalid: {rhs}")
    for t, val in active_ub_triples:
        for j, m in enumerate(vars_m):
            if (m & t) == t:
                lhs[j] += val
    require(all(x >= 0 for x in lhs), "MBF Farkas dual column negative")


def replay_pure_rup_lrat(clauses: list[tuple[int, ...]], nv: int, cert: dict) -> int:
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
            require(hid > 0, f"Non-Pure-RUP (RAT) negative hint {hid} at cid={cid}")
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
                    if undef_lit != 0:
                        raise RuntimeError(f"Non-unit hint {hid} at step {cid}")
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
    return add_steps


def verify_c7_pure_rup_lrat_stdlib(
    fixed_cols: list[int],
    need_c7: int,
    ap_eff: dict[str, list[int]],
    allowed_c7: tuple[int, ...] | list[int],
    cert: dict,
) -> int:
    require(cert["kind"] == "LRAT_C7" and int(cert["need_c7"]) == need_c7, "LRAT_C7 header mismatch")
    require(7 not in ap_eff.get("7_7", []), "Expected distinct weight-7 columns")
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    cands = []
    nv = 0
    for m in sorted(allowed_c7):
        ok = True
        for c in fixed_cols:
            wc = c.bit_count()
            k1, k2 = (7, wc) if 7 <= wc else (wc, 7)
            if (m & c).bit_count() not in ap_eff.get(f"{k1}_{k2}", range(min(7, wc) + 1)):
                ok = False
                break
        if not ok or any((m & t) == t for t in bad_t):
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
            if (m1 & m2).bit_count() not in ap_eff["7_7"]:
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
    return replay_pure_rup_lrat(clauses, nv, cert)


def verify_multiweight_lrat_stdlib(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict,
    allowed_c7: list[int] | None = None,
) -> int:
    require(cert["kind"] == "LRAT_MULTI", f"Expected LRAT_MULTI, got {cert.get('kind')}")
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    rem_w = sorted((w for w, cnt in rem_dict.items() if cnt > 0), reverse=True)
    all_c = []
    nv = 0
    vars_by_w: dict[int, list[int]] = {}
    for w in rem_w:
        pool = tuple(sorted(allowed_c7)) if (w == 7 and allowed_c7 is not None) else ALL_MASKS[w]
        cands = []
        for m in pool:
            ok = True
            for c in fixed_cols:
                wc = c.bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                if (m & c).bit_count() not in ap_eff.get(f"{k1}_{k2}", range(min(w, wc) + 1)):
                    ok = False
                    break
            if not ok or any((m & t) == t for t in bad_t):
                continue
            nv += 1
            cands.append((m, nv))
            all_c.append((w, m, nv))
        vars_by_w[w] = [v for _, v in cands]
    base_vars = nv
    clauses: list[tuple[int, ...]] = []

    def new_v() -> int:
        nonlocal nv
        nv += 1
        return nv

    for w in rem_w:
        lits = vars_by_w[w]
        kk = rem_dict[w]
        n = len(lits)
        if kk <= 0:
            continue
        if kk > n:
            clauses.append(())
            continue
        s = [[new_v() for _ in range(kk)] for _ in range(n)]
        clauses.append((lits[0], -s[0][0]))
        for j in range(1, kk):
            clauses.append((-s[0][j],))
        for i in range(1, n):
            clauses.append((lits[i], s[i - 1][0], -s[i][0]))
            for j in range(1, kk):
                clauses.append((s[i - 1][j], lits[i], -s[i][j]))
                clauses.append((s[i - 1][j], s[i - 1][j - 1], -s[i][j]))
        clauses.append((s[n - 1][kk - 1],))
    for i in range(len(all_c)):
        w1, m1, u1 = all_c[i]
        for j in range(i + 1, len(all_c)):
            w2, m2, u2 = all_c[j]
            k1, k2 = (w1, w2) if w1 <= w2 else (w2, w1)
            if (m1 & m2).bit_count() not in ap_eff.get(f"{k1}_{k2}", range(min(w1, w2) + 1)):
                clauses.append((-u1, -u2))
    for ti, t in enumerate(TRIPLES):
        if cf[ti] >= 2:
            continue
        hits = [v for _w, m, v in all_c if (m & t) == t]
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
        "LRAT_MULTI CNF size mismatch",
    )
    return replay_pure_rup_lrat(clauses, nv, cert)


def enum_t5461_clqs_and_verify_invariance(
    fixed_cols: list[int],
    ap_eff: dict[str, list[int]],
    mode: str,
    core_set: set[int],
) -> tuple[dict[int, list[list[int]]], int]:
    cf0 = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    t1 = [TRIPLES[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461
        if all((m & c).bit_count() in ap_eff["7_7" if c.bit_count() == 7 else "7_8"] for c in fixed_cols)
        and not any((m & t) == t for t in t2)
    ]
    adj = {m: set() for m in valid_t}
    for i, m1 in enumerate(valid_t):
        for j in range(i + 1, len(valid_t)):
            m2 = valid_t[j]
            if (m1 & m2).bit_count() not in ap_eff["7_7"]:
                continue
            inter = m1 & m2
            if any((inter & t) == t for t in t1):
                continue
            adj[m1].add(m2)
            adj[m2].add(m1)

    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    checked_auts = 0
    if mode == "orb16":
        pms = [sum(1 << p for p in range(7) if (c >> (2 * p)) & 1) for c in fixed_cols]
        pset = set(pms)
        pauts = [
            perm for perm in itertools.permutations(range(7))
            if all(sum(1 << perm[p] for p in range(7) if (pm >> p) & 1) in pset for pm in pms)
        ]
        require(len(pauts) == 6, "Expected 6 Fano pair automorphisms on ORB3[16]")
        fset = set(fixed_cols)
        for perm in pauts:
            for flip in range(128):
                rmap = [0] * 14
                for p in range(7):
                    fb = (flip >> p) & 1
                    rmap[2 * p] = 2 * perm[p] + fb
                    rmap[2 * p + 1] = 2 * perm[p] + (1 ^ fb)

                def apply_m(m: int) -> int:
                    res = 0
                    for r in range(14):
                        if (m >> r) & 1:
                            res |= (1 << rmap[r])
                    return res

                require({apply_m(c) for c in fixed_cols} == fset, "ORB3[16] aut failed")
                require({apply_m(m) for m in core_set} == core_set, "core_non5461 not Aut(ORB3[16])-invariant")
                checked_auts += 1

        def canon(clq: list[int]):
            vs = [to_v7(m) for m in clq]
            best = None
            for anc in vs:
                sh = [v ^ anc for v in vs]
                for perm in pauts:
                    mp = tuple(sorted(sum((((v >> p) & 1) << perm[p]) for p in range(7)) for v in sh))
                    if best is None or mp < best:
                        best = mp
            return best
    else:
        pauts = [
            (0, 1 + 2 * cp[0], 2 + 2 * cp[0], 1 + 2 * cp[1], 2 + 2 * cp[1], 1 + 2 * cp[2], 2 + 2 * cp[2])
            for cp in itertools.permutations((0, 1, 2))
        ]
        f3_set = set(fixed_cols[:3])
        for perm in pauts:
            for fl6 in range(64):
                flip = fl6 << 1
                rmap = [0] * 14
                for p in range(7):
                    fb = (flip >> p) & 1
                    rmap[2 * p] = 2 * perm[p] + fb
                    rmap[2 * p + 1] = 2 * perm[p] + (1 ^ fb)

                def apply_m(m: int) -> int:
                    res = 0
                    for r in range(14):
                        if (m >> r) & 1:
                            res |= (1 << rmap[r])
                    return res

                require({apply_m(c) for c in fixed_cols[:3]} == f3_set and apply_m(fixed_cols[3]) == 3277, "ORB3[3]+3277 aut failed")
                require({apply_m(m) for m in core_set} == core_set, "core_non5461 not Stab(ORB3[3],3277)-invariant")
                checked_auts += 1

        def canon(clq: list[int]):
            vs = [to_v7(m) for m in clq]
            best = None
            for fl6 in range(64):
                fl = fl6 << 1
                for pm in pauts:
                    mp = tuple(sorted(sum(((((v ^ fl) >> p) & 1) << pm[p]) for p in range(7)) for v in vs))
                    if best is None or mp < best:
                        best = mp
            return best

    orbs: dict[int, list[list[int]]] = {0: [[]]}
    orb1: dict[tuple[int, ...], list[int]] = {}
    for m in valid_t:
        c = canon([m])
        if c not in orb1:
            orb1[c] = [m]
    orbs[1] = list(orb1.values())
    for k in range(2, 10):
        nxt: dict[tuple[int, ...], list[int]] = {}
        for clq in orbs[k - 1]:
            cands = set.intersection(*(adj[m] for m in clq))
            for m in sorted(cands):
                if any((a & b & m).bit_count() >= 3 for a, b in itertools.combinations(clq, 2)):
                    continue
                c = canon(clq + [m])
                if c not in nxt:
                    nxt[c] = clq + [m]
        orbs[k] = list(nxt.values())
    require(len(orbs[9]) == 0, "Expected zero T5461 9-cliques")
    return orbs, checked_auts


_GLOBAL_RECS: dict = {}


def verify_branches_helper(
    base_cols: list[int],
    rem_start: dict[int, int],
    need: int,
    core_non5461: list[int],
    ub_rec: dict,
    k_min_got: int,
    t_branches: dict,
    clqs: dict[int, list[list[int]]],
    ap_cur: dict[str, list[int]],
    stats: Counter,
) -> tuple[int, int]:
    lrat_proofs = 0
    lrat_steps = 0
    max_n = int(ub_rec["max_non5461"])
    if ub_rec["kind"] == "CARD_CORE":
        require(len(core_non5461) <= max_n or need <= max_n, "CARD_CORE bound invalid")
    elif ub_rec["kind"] == "LRAT_C7":
        st = verify_c7_pure_rup_lrat_stdlib(
            base_cols, max_n + 1, {"7_8": ap_cur["7_8"], "7_7": ap_cur["7_7"]}, core_non5461, ub_rec["lrat"]
        )
        lrat_proofs += 1
        lrat_steps += st
        stats["non5461_ub_lrat"] += 1
    else:
        raise RuntimeError(f"Unknown non5461_ub kind {ub_rec['kind']}")

    k_min = max(0, need - max_n)
    require(k_min_got == k_min, f"k_min mismatch: got {k_min_got}, expected {k_min}")
    for k in range(k_min, min(8, need) + 1):
        exp_clqs = clqs[k]
        got_list = t_branches[str(k)]
        require(len(got_list) == len(exp_clqs), f"Branch count mismatch at k={k}")
        rem_k = dict(rem_start)
        rem_k[7] -= k
        if rem_k[7] == 0:
            del rem_k[7]
        for idx, b_rec in enumerate(got_list):
            require(int(b_rec["idx"]) == idx and list(b_rec["clq_t5461"]) == exp_clqs[idx], "Clique mismatch")
            fixed = list(base_cols) + list(exp_clqs[idx])
            bcl = b_rec["closure"]
            bk = bcl["kind"]
            if bk == "MBF":
                verify_mbf_cert_stdlib(fixed, rem_k, ap_cur, bcl["cert"], allowed_c7=core_non5461)
                stats["t5461_branch_mbf"] += 1
            elif bk in ("SIEVE1_CARD_LT", "SIEVE1_RESTRICTED_MBF", "SIEVE1_LRAT_MULTI"):
                cf_f = [sum(1 for col in fixed if (col & t) == t) for t in TRIPLES]
                bt_f = [TRIPLES[i] for i, v in enumerate(cf_f) if v >= 2]
                cand7 = [
                    m for m in core_non5461
                    if not any((m & t) == t for t in bt_f)
                    and all((m & col).bit_count() in ap_cur["7_7" if col.bit_count() == 7 else "7_8"] for col in fixed)
                ]
                rem_sub = dict(rem_k)
                rem_sub[7] -= 1
                if rem_sub[7] == 0:
                    del rem_sub[7]
                killed_map = {int(x["mask"]): x["cert"] for x in bcl["killed_c7"]}
                for kmask, kcert in killed_map.items():
                    require(kmask in cand7, "Killed c7 mask not in cand7")
                    verify_mbf_cert_stdlib(fixed + [kmask], rem_sub, ap_cur, kcert, allowed_c7=core_non5461)
                    stats["t5461_sieve1_mbf"] += 1
                surv2 = [m for m in cand7 if m not in killed_map]
                require(surv2 == list(bcl["surv_c7"]), "SIEVE1 surv_c7 mismatch")
                if bk == "SIEVE1_CARD_LT":
                    require(len(surv2) < rem_k[7], "SIEVE1_CARD_LT invalid")
                    stats["t5461_sieve1_card_lt"] += 1
                elif bk == "SIEVE1_RESTRICTED_MBF":
                    verify_mbf_cert_stdlib(fixed, rem_k, ap_cur, bcl["cert"], allowed_c7=surv2)
                    stats["t5461_sieve1_restricted_mbf"] += 1
                else:
                    st = verify_multiweight_lrat_stdlib(fixed, rem_k, ap_cur, bcl["lrat"], allowed_c7=surv2)
                    lrat_proofs += 1
                    lrat_steps += st
                    stats["t5461_sieve1_lrat_multi"] += 1
            elif bk == "LRAT_MULTI":
                st = verify_multiweight_lrat_stdlib(fixed, rem_k, ap_cur, bcl["lrat"], allowed_c7=[])
                lrat_proofs += 1
                lrat_steps += st
                stats["t5461_lrat_multi"] += 1
            else:
                raise RuntimeError(f"Unknown branch closure kind {bk}")
    return lrat_proofs, lrat_steps


def verify_one_profile_worker(pstr: str):
    rec = _GLOBAL_RECS[pstr]
    stats = Counter()
    lrat_proofs = 0
    lrat_steps = 0
    p, pc = parse_pstr(pstr)
    require(len(p) == 20 and sum(p) == 134 and pc[8] == 3, f"Invalid profile {pstr}")
    require(sum(math.comb(w, 3) for w in p) <= 728, f"KST triple bound violated on {pstr}")

    ws = sorted(pc.keys())
    ap_cur = {
        f"{w1}_{w2}": list(range(max(0, w1 + w2 - 14), min(w1, w2) + 1))
        for i, w1 in enumerate(ws)
        for w2 in ws[i:]
        if not (w1 == w2 and pc[w1] < 2)
    }
    for st in rec["fp_2col_steps"]:
        kstr = st["pair"]
        ov = int(st["ov"])
        w1, w2 = (int(x) for x in kstr.split("_"))
        require(ov in ap_cur[kstr], f"Invalid ov={ov} in {kstr}")
        rem2 = Counter(pc); rem2[w1] -= 1; rem2[w2] -= 1
        rem2 = Counter({kw: kv for kw, kv in rem2.items() if kv > 0})
        s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
        pack2, ew2 = build_kcol_mir_stdlib(s2, 2, rem2, (w1, w2), ap_cur)
        if st["kind"] == "EMPTY":
            require(ew2 is not None and int(ew2) == int(st["empty_weight"]), "2-col EMPTY mismatch")
            stats["2col_mir_empty"] += 1
        else:
            require(st["kind"] == "FARKAS" and ew2 is None, "2-col FARKAS mismatch")
            verify_venn_farkas_stdlib(pack2, st["farkas"])
            stats["2col_mir_farkas"] += 1
        ap_cur[kstr].remove(ov)
    require(ap_cur == rec["ap_eff"], f"ap_eff mismatch on {pstr}")

    orbs3 = enum_3col_orbits(8, 8, 8)
    rem3_c = Counter(p[3:])
    rem4_c = Counter(rem3_c); rem4_c[7] -= 1
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
    rem_m1 = dict(rem_base); rem_m1[7] -= 1
    rem_m2 = dict(rem_m1); rem_m2[7] -= 1
    rem_m3 = dict(rem_m2); rem_m3[7] -= 1

    by_oi = {int(e["orbit_idx"]): e for e in rec["orb3_entries"]}
    for oi, s3 in enumerate(orbs3):
        ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
        if not all(ov in ap_cur["8_8"] for ov in ovs):
            continue
        require(oi in by_oi, f"Missing ORB3[{oi}] on {pstr}")
        ent = by_oi[oi]
        require(tuple(ent["sig3"]) == s3, "ORB3 sig mismatch")
        mode = ent["mode"]
        pack3, ew3 = build_kcol_mir_stdlib(s3, 3, rem3_c, (8, 8, 8), ap_cur)
        if mode == "3col_venn_empty":
            require(ew3 is not None and int(ew3) == int(ent["empty_weight"]), "3-col EMPTY mismatch")
            stats["3col_mir_empty"] += 1
            continue
        if mode == "3col_venn_farkas":
            require(ew3 is None, "3-col unexpectedly EMPTY")
            verify_venn_farkas_stdlib(pack3, ent["farkas"])
            stats["3col_mir_farkas"] += 1
            continue
        cols3 = cols_from_3col(s3)
        require(list(ent["cols3"]) == cols3, "cols3 mismatch")
        if mode == "3col_mbf":
            verify_mbf_cert_stdlib(cols3, rem_base, ap_cur, ent["cert"])
            stats["3col_mbf_farkas"] += 1
            continue

        cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
        bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
        c7_all = [
            m for m in ALL_MASKS[7]
            if all((m & c).bit_count() in ap_cur["7_8"] for c in cols3)
            and not any((m & t) == t for t in bt3)
        ]
        orbs4: dict[tuple[int, ...], list[int]] = {}
        for m in c7_all:
            orbs4.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
        killed4_map = {tuple(x["sig4"]): x for x in ent["killed_4col_orbs"]}
        surv4: dict[int, list[int]] = {}
        for k4 in sorted(orbs4.keys()):
            ms = orbs4[k4]
            rep = ms[0]
            if k4 in killed4_map:
                kx = killed4_map[k4]
                require(int(kx["rep"]) == rep and int(kx["size"]) == len(ms), "4-col rep/size mismatch")
                kk = kx["kind"]
                if kk == "VENN4_EMPTY":
                    _, ew4 = build_kcol_mir_stdlib(k4, 4, rem4_c, (8, 8, 8, 7), ap_cur)
                    require(ew4 is not None and int(ew4) == int(kx["empty_weight"]), "4-col EMPTY mismatch")
                    stats["4col_mir_empty"] += 1
                elif kk == "VENN4_FARKAS":
                    pack4, ew4 = build_kcol_mir_stdlib(k4, 4, rem4_c, (8, 8, 8, 7), ap_cur)
                    require(ew4 is None, "4-col unexpectedly EMPTY")
                    verify_venn_farkas_stdlib(pack4, kx["farkas"])
                    stats["4col_mir_farkas"] += 1
                elif kk == "MBF4":
                    verify_mbf_cert_stdlib(cols3 + [rep], rem_m1, ap_cur, kx["cert"])
                    stats["4col_sieve_mbf_farkas"] += 1
                else:
                    raise RuntimeError(f"Unknown 4-col kill kind {kk}")
            else:
                surv4[rep] = list(ms)

        pool4 = sorted(m for ms in surv4.values() for m in ms)
        if mode == "4col_sieve_all_killed":
            require(len(pool4) == 0, "Expected 0 surviving 4-col masks")
            continue
        if mode == "4col_sieve_plus_restricted_mbf":
            require(len(pool4) == int(ent["surv_mask_count"]), "surv_mask_count mismatch")
            verify_mbf_cert_stdlib(cols3, rem_base, ap_cur, ent["restricted_cert"], allowed_c7=pool4)
            stats["3col_restricted_mbf_farkas"] += 1
            continue

        if mode == "fano_orb16_hybrid":
            require(oi == 16 and cols3 == [16320, 15420, 13107], "Expected ORB3[16]")
            cur_pool = sorted(m for ms in surv4.values() for m in ms)
            pending_del: list[int] = []
            for seq_rec in ent["seq_5col_eliminations"]:
                if int(seq_rec["pool_size"]) != len(cur_pool):
                    for dr in pending_del:
                        del surv4[dr]
                    pending_del = []
                    cur_pool = sorted(m for ms in surv4.values() for m in ms)
                require(int(seq_rec["pool_size"]) == len(cur_pool), "5-col wave pool_size mismatch")
                rep4 = int(seq_rec["rep"])
                require(rep4 in surv4 and rep4 not in pending_del and len(surv4[rep4]) == int(seq_rec["size"]), "5-col rep4 mismatch")
                fixed4 = cols3 + [rep4]
                cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
                bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
                cand5 = [m for m in cur_pool if (m & rep4).bit_count() in ap_cur["7_7"] and not any((m & t) == t for t in bt4)]
                orbs5: dict[tuple[int, ...], list[int]] = {}
                for m in cand5:
                    orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
                k5_map = {int(x["rep2"]): x for x in seq_rec["killed_5col_orbs"]}
                surv_m2 = []
                for k5 in sorted(orbs5.keys()):
                    ms2 = orbs5[k5]
                    r2 = ms2[0]
                    if r2 in k5_map:
                        require(int(k5_map[r2]["size2"]) == len(ms2), "5-col sub-orbit size mismatch")
                        verify_mbf_cert_stdlib(fixed4 + [r2], rem_m2, ap_cur, k5_map[r2]["cert"], allowed_c7=cur_pool)
                        stats["5col_sieve_mbf_farkas"] += 1
                    else:
                        surv_m2.extend(ms2)
                surv_m2.sort()
                require(surv_m2 == list(seq_rec["surv_m2"]), "5-col surv_m2 mismatch")
                cl5 = seq_rec["closure"]
                if cl5["kind"] == "CARD_LT":
                    require(len(surv_m2) < rem_m1[7], "5-col CARD_LT invalid")
                    stats["5col_card_lt"] += 1
                elif cl5["kind"] == "RESTRICTED_MBF":
                    verify_mbf_cert_stdlib(fixed4, rem_m1, ap_cur, cl5["cert"], allowed_c7=surv_m2)
                    stats["5col_restricted_mbf_farkas"] += 1
                else:
                    raise RuntimeError(f"Unknown 5-col closure {cl5['kind']}")
                pending_del.append(rep4)
            for dr in pending_del:
                del surv4[dr]
            core16 = sorted(m for r, ms in surv4.items() if r != 5461 for m in ms)
            require(core16 == list(ent["core_non5461"]), "core16 mismatch")
            clqs16, auts16 = enum_t5461_clqs_and_verify_invariance(cols3, ap_cur, "orb16", set(core16))
            stats["automorphism_checks"] += auts16
            lp, ls = verify_branches_helper(
                cols3, rem_base, pc[7], core16, ent["non5461_ub"], int(ent["k_min_t5461"]), ent["t5461_branches"], clqs16, ap_cur, stats
            )
            lrat_proofs += lp
            lrat_steps += ls
            continue

        require(mode == "fano_orb3_3277_hybrid" and oi == 3 and cols3 == [16320, 15420, 1020], "Expected ORB3[3]")
        require(set(surv4.keys()) <= {1231, 3277} and 3277 in surv4, "Expected surv4 subset of {1231, 3277}")
        for seq_rec in ent["pre_5col_eliminations"]:
            cur_pool = sorted(m for ms in surv4.values() for m in ms)
            require(int(seq_rec["pool_size"]) == len(cur_pool), "ORB3[3] pre_5col pool_size mismatch")
            rep4 = int(seq_rec["rep"])
            require(rep4 == 1231 and rep4 in surv4, "Expected rep4=1231 in pre_5col")
            fixed4_a = cols3 + [1231]
            cf4a = [sum(1 for c in fixed4_a if (c & t) == t) for t in TRIPLES]
            bt4a = [TRIPLES[i] for i, v in enumerate(cf4a) if v >= 2]
            cand5a = [m for m in cur_pool if (m & 1231).bit_count() in ap_cur["7_7"] and not any((m & t) == t for t in bt4a)]
            orbs5a: dict[tuple[int, ...], list[int]] = {}
            for m in cand5a:
                orbs5a.setdefault(canon5_s3(fixed4_a + [m]), []).append(m)
            k5a_map = {int(x["rep2"]): x for x in seq_rec["killed_5col_orbs"]}
            surv_m2a = []
            for k5 in sorted(orbs5a.keys()):
                ms2 = orbs5a[k5]
                r2 = ms2[0]
                if r2 in k5a_map:
                    require(int(k5a_map[r2]["size2"]) == len(ms2), "ORB3[3] 1231 5-col size mismatch")
                    verify_mbf_cert_stdlib(fixed4_a + [r2], rem_m2, ap_cur, k5a_map[r2]["cert"], allowed_c7=cur_pool)
                    stats["5col_sieve_mbf_farkas"] += 1
                else:
                    surv_m2a.extend(ms2)
            surv_m2a.sort()
            require(surv_m2a == list(seq_rec["surv_m2"]), "ORB3[3] 1231 surv_m2 mismatch")
            verify_mbf_cert_stdlib(fixed4_a, rem_m1, ap_cur, seq_rec["closure"]["cert"], allowed_c7=surv_m2a)
            stats["5col_restricted_mbf_farkas"] += 1
            del surv4[1231]

        require(int(ent["wlog_fixed4_rep"]) == 3277 and pc[7] >= 5, "Invalid WLOG 3277 fixing")
        pool_3277 = sorted(m for ms in surv4.values() for m in ms)
        fixed4 = cols3 + [3277]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
        bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [m for m in pool_3277 if (m & 3277).bit_count() in ap_cur["7_7"] and not any((m & t) == t for t in bt4)]
        orbs5: dict[tuple[int, ...], list[int]] = {}
        for m in cand5:
            orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
        k5_map = {int(x["rep2"]): x for x in ent["killed_5col_orbs"]}
        s5: dict[int, list[int]] = {}
        for k5 in sorted(orbs5.keys()):
            ms2 = orbs5[k5]
            r2 = ms2[0]
            if r2 in k5_map:
                require(int(k5_map[r2]["size2"]) == len(ms2), "ORB3[3]+3277 5-col size mismatch")
                verify_mbf_cert_stdlib(fixed4 + [r2], rem_m2, ap_cur, k5_map[r2]["cert"], allowed_c7=pool_3277)
                stats["5col_sieve_mbf_farkas"] += 1
            else:
                s5[r2] = list(ms2)

        cur_p5 = sorted(m for ms in s5.values() for m in ms)
        pending6: list[int] = []
        for seq6 in ent["seq_6col_eliminations"]:
            if int(seq6["pool_size"]) != len(cur_p5):
                for dr in pending6:
                    del s5[dr]
                pending6 = []
                cur_p5 = sorted(m for ms in s5.values() for m in ms)
            require(int(seq6["pool_size"]) == len(cur_p5), "6-col pool_size mismatch")
            rep5 = int(seq6["rep2"])
            require(rep5 in s5 and rep5 not in pending6 and len(s5[rep5]) == int(seq6["size2"]), "6-col rep5 mismatch")
            fixed5 = fixed4 + [rep5]
            cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
            bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
            cand6 = [m for m in cur_p5 if (m & rep5).bit_count() in ap_cur["7_7"] and not any((m & t) == t for t in bt5)]
            orbs6: dict[tuple[int, ...], list[int]] = {}
            for m in cand6:
                orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
            k6_map = {int(x["rep3"]): x for x in seq6["killed_6col_orbs"]}
            surv_m3 = []
            for k6 in sorted(orbs6.keys()):
                ms3 = orbs6[k6]
                r3 = ms3[0]
                if r3 in k6_map:
                    require(int(k6_map[r3]["size3"]) == len(ms3), "6-col sub-orbit size mismatch")
                    verify_mbf_cert_stdlib(fixed5 + [r3], rem_m3, ap_cur, k6_map[r3]["cert"], allowed_c7=cur_p5)
                    stats["6col_sieve_mbf_farkas"] += 1
                else:
                    surv_m3.extend(ms3)
            surv_m3.sort()
            require(surv_m3 == list(seq6["surv_m3"]), "6-col surv_m3 mismatch")
            cl6 = seq6["closure"]
            if cl6["kind"] == "CARD_LT":
                require(len(surv_m3) < rem_m2[7], "6-col CARD_LT invalid")
                stats["6col_card_lt"] += 1
            elif cl6["kind"] == "RESTRICTED_MBF":
                verify_mbf_cert_stdlib(fixed5, rem_m2, ap_cur, cl6["cert"], allowed_c7=surv_m3)
                stats["6col_restricted_mbf_farkas"] += 1
            else:
                raise RuntimeError(f"Unknown 6-col closure {cl6['kind']}")
            pending6.append(rep5)
        for dr in pending6:
            del s5[dr]

        core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
        require(core3 == list(ent["core_non5461"]), "core3 mismatch")
        clqs3, auts3 = enum_t5461_clqs_and_verify_invariance(fixed4, ap_cur, "orb3_3277", set(core3))
        stats["automorphism_checks"] += auts3
        lp, ls = verify_branches_helper(
            fixed4, rem_m1, pc[7] - 1, core3, ent["non5461_ub"], int(ent["k_min_t5461"]), ent["t5461_branches"], clqs3, ap_cur, stats
        )
        lrat_proofs += lp
        lrat_steps += ls

    return dict(stats), lrat_proofs, lrat_steps


def verify_global_accounting(closed4_keys: set[str]) -> dict:
    comb3 = [math.comb(n, 3) for n in range(15)]
    kst_profs = []

    def dfs(rem_c: int, rem_w: int, max_v: int, cur_t: int, cur: list[int]) -> None:
        if cur_t > 728:
            return
        if rem_c == 0:
            if rem_w == 0:
                kst_profs.append(tuple(cur))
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
    require(len(kst_profs) == 1857, f"Expected 1,857 KST profiles, got {len(kst_profs)}")
    fmt = lambda p: ",".join(f"{w}:{Counter(p)[w]}" for w in sorted(Counter(p), reverse=True))
    all_kst = {fmt(p) for p in kst_profs}
    require(closed4_keys <= all_kst, "Non-KST profile key detected")

    for p_prev in (PREV_BATCH8_PATH, PREV_LAST8_N8EQ4_PATH):
        require(p_prev.exists(), f"Missing prior bundle {p_prev}")
        pd = json.loads(lzma.decompress(p_prev.read_bytes()).decode("utf-8"))
        pkeys = set(pd["profiles"].keys()) | set(pd.get("reconciled_d79_n8eq4_profiles", {}).keys())
        require(len(pkeys & closed4_keys) == 0, f"Overlap with {p_prev.name}")
    return {"kst_total": len(kst_profs), "newly_closed_n8eq3": len(closed4_keys)}


def main() -> None:
    t0 = time.time()
    check_hygiene_and_stdlib()
    require(BUNDLE_PATH.exists(), f"Bundle missing: {BUNDLE_PATH}")
    xz_bytes = BUNDLE_PATH.read_bytes()
    bundle_sha = hashlib.sha256(xz_bytes).hexdigest()
    raw_json = lzma.decompress(xz_bytes)
    require(36 not in raw_json, "ASCII-36 byte found inside decompressed certificate JSON")
    d = json.loads(raw_json.decode("utf-8"))

    require(d["schema"] == "alplab.konu4.zar14x20_w134_n8eq3_last8_wave2.20261212.v1", "Unexpected schema")
    require(d["R"] == 14 and d["C"] == 20 and d["W"] == 134, "Bad dimensions")
    profiles = d["profiles"]
    require(sorted(profiles.keys()) == sorted(EXPECTED_CLOSED4), "Profile keys mismatch")
    acct = verify_global_accounting(set(profiles.keys()))

    s16 = verify_c7_pure_rup_lrat_stdlib(
        [16320, 15420, 13107, 5461], 8, {"7_8": [2, 3, 4, 5], "7_7": [1, 2, 3, 4, 5]}, T5461, d["fano_orb16_t5461_kmax8_pure_rup_lrat"]
    )
    s3 = verify_c7_pure_rup_lrat_stdlib(
        [16320, 15420, 1020, 3277], 9, {"7_8": [2, 3, 4, 5], "7_7": [1, 2, 3, 4, 5]}, T5461, d["fano_orb3_3277_t5461_kmax8_pure_rup_lrat"]
    )

    global _GLOBAL_RECS
    _GLOBAL_RECS = profiles
    stats = Counter()
    total_lrat_proofs = 2
    total_lrat_steps = s16 + s3
    with Pool(4) as pool:
        for st, lp, ls in pool.map(verify_one_profile_worker, EXPECTED_CLOSED4):
            stats.update(st)
            total_lrat_proofs += lp
            total_lrat_steps += ls

    total_farkas = sum(v for k, v in stats.items() if k.endswith("_farkas") or k.endswith("_mbf"))
    print(
        json.dumps(
            {
                "status": "ALL_4_N8EQ3_WAVE2_PROFILES_VERIFIED_OK",
                "python_optimize_flag": bool(sys.flags.optimize),
                "zero_ast_assert": True,
                "zero_ascii36_bytes": True,
                "stdlib_only": True,
                "bundle": str(BUNDLE_PATH),
                "bundle_bytes": len(xz_bytes),
                "bundle_json_bytes": len(raw_json),
                "bundle_sha256": bundle_sha,
                "accounting": acct,
                "prior_closed_reconciled": 1815,
                "newly_closed_n8eq3": 4,
                "new_total_closed_reconciled": 1819,
                "total_kst_profiles": 1857,
                "remaining_open_n8eq3": 4,
                "remaining_open_reconciled": 38,
                "total_integer_farkas_certs_verified": total_farkas,
                "total_pure_rup_lrat_proofs_verified": total_lrat_proofs,
                "total_pure_rup_lrat_add_steps": total_lrat_steps,
                "RAT": 0,
                "derived_empty": True,
                "stats": dict(sorted(stats.items())),
                "elapsed_s": round(time.time() - t0, 3),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
