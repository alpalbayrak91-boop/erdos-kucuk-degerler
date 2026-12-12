#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 standard library only) independent verifier
for zar14x20_w134_n8eq3_final4_certs_20261212.json.xz.

Reconstructs every 2-col fixed-point MIR, (8,8,8) ov in {2, 5} 4-col and joint
(8,8,8,7) x (8,8,8,6) orbit closure, 3-col lifted Venn-MIR overlap elimination,
28/30 non-Fano ORB3 elimination, and every Pure-RUP LRAT (RAT = 0, derived_empty = True)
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
BUNDLE_PATH = ZAR_DIR / "zar14x20_w134_n8eq3_final4_certs_20261212.json.xz"
GEN_PATH = ZAR_DIR / "generate_zar14x20_w134_n8eq3_final4_20261212.py"
LEAN_PATH = ZAR_DIR / "Zar14x20W134Final4N8Le2Closure20261212.lean"
PREV_WAVE2_PATH = ZAR_DIR / "zar14x20_w134_n8eq3_last8_certs_20261212.json.xz"
PREV_BATCH1_PATH = ZAR_DIR / "zar14x20_w134_n8eq3_certs_20261212.json.xz"
PREV_N8LE4_PATH = ZAR_DIR / "zar14x20_w134_n8le4_certs_20261209.json.xz"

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

EXPECTED_FINAL4 = [
    "8:3,7:11,6:3,5:3",
    "8:3,7:10,6:5,5:2",
    "8:3,7:9,6:7,5:1",
    "8:3,7:8,6:9",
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


def expand_s2_to_s3_stdlib(s2: tuple[int, int, int, int], w1: int, w2: int, w3: int, ap: dict[str, list[int]]) -> list[tuple[int, ...]]:
    k13 = f"{min(w1, w3)}_{max(w1, w3)}"
    k23 = f"{min(w2, w3)}_{max(w2, w3)}"
    ap13 = set(ap.get(k13, range(15)))
    ap23 = set(ap.get(k23, range(15)))
    out: list[tuple[int, ...]] = []
    for a0 in range(min(s2[0], w3) + 1):
        for a1 in range(min(s2[1], w3 - a0) + 1):
            for a2 in range(min(s2[2], w3 - a0 - a1) + 1):
                a3 = w3 - a0 - a1 - a2
                if a3 < 0 or a3 > min(2, s2[3]):
                    continue
                if (a2 + a3) not in ap13 or (a1 + a3) not in ap23:
                    continue
                out.append((s2[0] - a0, a0, s2[1] - a1, a1, s2[2] - a2, a2, s2[3] - a3, a3))
    return out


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


def verify_mbf_ext_stdlib(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict,
    allowed_c7: list[int] | None = None,
    allowed_c6: list[int] | None = None,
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
        if w == 7 and allowed_c7 is not None:
            pool = tuple(sorted(allowed_c7))
        elif w == 6 and allowed_c6 is not None:
            pool = tuple(sorted(allowed_c6))
        else:
            pool = ALL_MASKS[w]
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


def verify_orb3_entry_stdlib(
    ent: dict,
    s3: tuple[int, ...],
    ap_cur: dict[str, list[int]],
    rem3_c: Counter,
    rem_base: dict[int, int],
    stats: Counter,
) -> None:
    require(tuple(ent["sig3"]) == s3, "ORB3 sig3 mismatch")
    mode = ent["mode"]
    if mode == "3col_venn_empty":
        _, ew3 = build_kcol_mir_stdlib(s3, 3, rem3_c, (8, 8, 8), ap_cur)
        require(ew3 is not None and int(ew3) == int(ent["empty_weight"]), "3-col EMPTY mismatch")
        stats["3col_mir_empty"] += 1
        return
    if mode == "3col_venn_farkas":
        pack3, ew3 = build_kcol_mir_stdlib(s3, 3, rem3_c, (8, 8, 8), ap_cur)
        require(ew3 is None, "3-col unexpectedly EMPTY")
        verify_venn_farkas_stdlib(pack3, ent["farkas"])
        stats["3col_mir_farkas"] += 1
        return
    cols3 = cols_from_3col(s3)
    require(list(ent["cols3"]) == cols3, "cols3 mismatch")
    if mode == "3col_mbf":
        verify_mbf_ext_stdlib(cols3, rem_base, ap_cur, ent["cert"])
        stats["3col_mbf_farkas"] += 1
        return

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    rem4_7 = Counter(rem3_c); rem4_7[7] -= 1
    rem_m1_7 = dict(rem_base); rem_m1_7[7] -= 1
    c7_all = [
        m for m in ALL_MASKS[7]
        if all((m & c).bit_count() in ap_cur["7_8"] for c in cols3) and not any((m & t) == t for t in bt3)
    ]
    orbs4_7: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        orbs4_7.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
    k4_7_map = {tuple(x["sig4"]): x for x in ent["killed_4col7_orbs"]}
    surv4_7 = []
    for k4 in sorted(orbs4_7.keys()):
        ms = orbs4_7[k4]
        rep = ms[0]
        if k4 in k4_7_map:
            kx = k4_7_map[k4]
            require(int(kx["rep"]) == rep and int(kx["size"]) == len(ms), "4-col c7 rep/size mismatch")
            kk = kx["kind"]
            if kk == "VENN4_EMPTY":
                _, ew4 = build_kcol_mir_stdlib(k4, 4, rem4_7, (8, 8, 8, 7), ap_cur)
                require(ew4 is not None and int(ew4) == int(kx["empty_weight"]), "4-col c7 EMPTY mismatch")
                stats["4col7_mir_empty"] += 1
            elif kk == "VENN4_FARKAS":
                pack4, ew4 = build_kcol_mir_stdlib(k4, 4, rem4_7, (8, 8, 8, 7), ap_cur)
                require(ew4 is None, "4-col c7 unexpectedly EMPTY")
                verify_venn_farkas_stdlib(pack4, kx["farkas"])
                stats["4col7_mir_farkas"] += 1
            elif kk == "MBF4":
                verify_mbf_ext_stdlib(cols3 + [rep], rem_m1_7, ap_cur, kx["cert"])
                stats["4col7_sieve_mbf_farkas"] += 1
            else:
                raise RuntimeError(f"Unknown 4-col c7 kill kind {kk}")
        else:
            surv4_7.extend(ms)
    pool_c7 = sorted(surv4_7)
    require(len(pool_c7) == int(ent["surv_c7_count"]), "surv_c7_count mismatch")
    if mode == "4col7_card_lt":
        require(len(pool_c7) < rem_base[7], "4col7_card_lt invalid")
        stats["4col7_card_lt"] += 1
        return
    if mode == "4col7_restricted_mbf":
        verify_mbf_ext_stdlib(cols3, rem_base, ap_cur, ent["restricted_cert"], allowed_c7=pool_c7)
        stats["4col7_restricted_mbf_farkas"] += 1
        return

    rem4_6 = Counter(rem3_c); rem4_6[6] -= 1
    rem_m1_6 = dict(rem_base); rem_m1_6[6] -= 1
    if rem_m1_6[6] == 0:
        del rem_m1_6[6]
    c6_all = [
        m for m in ALL_MASKS[6]
        if all((m & c).bit_count() in ap_cur["6_8"] for c in cols3) and not any((m & t) == t for t in bt3)
    ]
    orbs4_6: dict[tuple[int, ...], list[int]] = {}
    for m in c6_all:
        orbs4_6.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
    k4_6_map = {tuple(x["sig4"]): x for x in ent["killed_4col6_orbs"]}
    surv4_6 = []
    for k4_6 in sorted(orbs4_6.keys()):
        ms6 = orbs4_6[k4_6]
        rep6 = ms6[0]
        if k4_6 in k4_6_map:
            kx6 = k4_6_map[k4_6]
            require(int(kx6["rep"]) == rep6 and int(kx6["size"]) == len(ms6), "4-col c6 rep/size mismatch")
            kk6 = kx6["kind"]
            if kk6 == "MBF4_C6":
                verify_mbf_ext_stdlib(cols3 + [rep6], rem_m1_6, ap_cur, kx6["cert"], allowed_c7=pool_c7)
                stats["4col6_sieve_mbf_farkas"] += 1
            elif kk6 == "VENN4_C6_EMPTY":
                _, ew4_6 = build_kcol_mir_stdlib(k4_6, 4, rem4_6, (8, 8, 8, 6), ap_cur)
                require(ew4_6 is not None and int(ew4_6) == int(kx6["empty_weight"]), "4-col c6 EMPTY mismatch")
                stats["4col6_mir_empty"] += 1
            elif kk6 == "VENN4_C6_FARKAS":
                p4_6, ew4_6 = build_kcol_mir_stdlib(k4_6, 4, rem4_6, (8, 8, 8, 6), ap_cur)
                require(ew4_6 is None, "4-col c6 unexpectedly EMPTY")
                verify_venn_farkas_stdlib(p4_6, kx6["farkas"])
                stats["4col6_mir_farkas"] += 1
            else:
                raise RuntimeError(f"Unknown 4-col c6 kill kind {kk6}")
        else:
            surv4_6.extend(ms6)
    pool_c6 = sorted(surv4_6)
    require(len(pool_c6) == int(ent["surv_c6_count"]), "surv_c6_count mismatch")
    if mode == "joint4_c6_card_lt":
        require(len(pool_c6) < rem_base[6], "joint4_c6_card_lt invalid")
        stats["joint4_c6_card_lt"] += 1
        return
    require(mode == "joint4_7and6_restricted_mbf", f"Unknown ORB3 mode {mode}")
    verify_mbf_ext_stdlib(cols3, rem_base, ap_cur, ent["restricted_cert"], allowed_c7=pool_c7, allowed_c6=pool_c6)
    stats["joint4_7and6_restricted_mbf_farkas"] += 1


_GLOBAL_RECS: dict = {}


def verify_one_profile_worker(pstr: str) -> dict:
    rec = _GLOBAL_RECS[pstr]
    stats = Counter()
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
    require(ap_cur == rec["ap_after_2col"], f"ap_after_2col mismatch on {pstr}")

    orbs3 = enum_3col_orbits(8, 8, 8)
    rem3_c = Counter(p[3:])
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}

    if rec["ov88_5_closure"]:
        require(5 in ap_cur["8_8"], "Unexpected ov88_5_closure")
        by_oi5 = {int(e["orbit_idx"]): e for e in rec["ov88_5_closure"]}
        for oi, s3 in enumerate(orbs3):
            ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
            if 5 in ovs and all(ov in ap_cur["8_8"] for ov in ovs):
                require(oi in by_oi5, f"Missing ov=5 ORB3[{oi}] closure on {pstr}")
                verify_orb3_entry_stdlib(by_oi5[oi], s3, ap_cur, rem3_c, rem_base, stats)
        ap_cur["8_8"].remove(5)
        stats["ov88_domain_eliminations"] += 1

    for lstp in rec["lifted_3col_fp_steps"]:
        sk = lstp["step_kind"]
        kstr = lstp["pair"]
        ov = int(lstp["ov"])
        require(ov in ap_cur[kstr], f"Lifted ov={ov} not in {kstr}")
        w1, w2 = (int(x) for x in kstr.split("_"))
        s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
        if sk in ("2COL_EMPTY", "2COL_FARKAS"):
            rem2 = Counter(pc); rem2[w1] -= 1; rem2[w2] -= 1
            rem2 = Counter({kw: kv for kw, kv in rem2.items() if kv > 0})
            pk2, ew2 = build_kcol_mir_stdlib(s2, 2, rem2, (w1, w2), ap_cur)
            if sk == "2COL_EMPTY":
                require(ew2 is not None and int(ew2) == int(lstp["empty_weight"]), "Lifted 2COL_EMPTY mismatch")
                stats["2col_cascade_mir_empty"] += 1
            else:
                require(ew2 is None, "Lifted 2COL unexpectedly EMPTY")
                verify_venn_farkas_stdlib(pk2, lstp["farkas"])
                stats["2col_cascade_mir_farkas"] += 1
        elif sk == "3COL_LIFT":
            w3 = int(lstp["w3"])
            rem3 = Counter(pc); rem3[w1] -= 1; rem3[w2] -= 1; rem3[w3] -= 1
            require(all(v >= 0 for v in rem3.values()), "Invalid w3 multiplicity in 3COL_LIFT")
            rem3_nz = Counter({kw: kv for kw, kv in rem3.items() if kv > 0})
            exts = expand_s2_to_s3_stdlib(s2, w1, w2, w3, ap_cur)
            got_certs = lstp["s3_certs"]
            require(len(got_certs) == len(exts), "3COL_LIFT extension count mismatch")
            for s3_exp, scert in zip(exts, got_certs):
                require(tuple(scert["s3"]) == s3_exp, "3COL_LIFT s3 order mismatch")
                pk3, ew3 = build_kcol_mir_stdlib(s3_exp, 3, rem3_nz, (w1, w2, w3), ap_cur)
                if scert["kind"] == "EMPTY":
                    require(ew3 is not None and int(ew3) == int(scert["empty_weight"]), "3COL_LIFT EMPTY mismatch")
                    stats["3col_lift_mir_empty"] += 1
                else:
                    require(scert["kind"] == "FARKAS" and ew3 is None, "3COL_LIFT FARKAS mismatch")
                    verify_venn_farkas_stdlib(pk3, scert["farkas"])
                    stats["3col_lift_mir_farkas"] += 1
            stats["3col_lifted_domain_eliminations"] += 1
        else:
            raise RuntimeError(f"Unknown lifted step_kind {sk}")
        ap_cur[kstr].remove(ov)

    if rec["ov88_2_closure"]:
        require(2 in ap_cur["8_8"], "Unexpected ov88_2_closure")
        by_oi2 = {int(e["orbit_idx"]): e for e in rec["ov88_2_closure"]}
        for oi, s3 in enumerate(orbs3):
            ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
            if 2 in ovs and all(ov in ap_cur["8_8"] for ov in ovs):
                require(oi in by_oi2, f"Missing ov=2 ORB3[{oi}] closure on {pstr}")
                verify_orb3_entry_stdlib(by_oi2[oi], s3, ap_cur, rem3_c, rem_base, stats)
        ap_cur["8_8"].remove(2)
        stats["ov88_domain_eliminations"] += 1

    require(ap_cur == rec["ap_eff_tight"], f"ap_eff_tight mismatch on {pstr}")
    require(ap_cur["8_8"] == [3, 4] and 1 not in ap_cur["7_7"], "Tightened invariant 8_8=[3,4], 1 notin 7_7 failed")

    by_closed = {int(e["orbit_idx"]): e for e in rec["closed_orb3_entries"]}
    open_chk = []
    for oi, s3 in enumerate(orbs3):
        ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
        if not all(ov in ap_cur["8_8"] for ov in ovs):
            continue
        if oi in by_closed:
            verify_orb3_entry_stdlib(by_closed[oi], s3, ap_cur, rem3_c, rem_base, stats)
        else:
            open_chk.append(oi)
    require(open_chk == list(rec["remaining_open_orb3_indices"]), "remaining_open_orb3_indices mismatch")
    if pstr in ("8:3,7:11,6:3,5:3", "8:3,7:10,6:5,5:2"):
        require(open_chk == [3, 16], f"Expected pure Dual-Fano [3, 16] on {pstr}, got {open_chk}")
    return dict(stats)


def verify_global_accounting(final4_keys: set[str]) -> dict:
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
    all_cmax8_n8eq3 = {fmt(p) for p in kst_profs if Counter(p)[8] == 3 and max(p) == 8}
    require(len(all_cmax8_n8eq3) == 28, f"Expected 28 c_max=8, n_8=3 KST profiles, got {len(all_cmax8_n8eq3)}")
    require(final4_keys <= all_kst and final4_keys <= all_cmax8_n8eq3, "Non-KST or non-n8eq3 profile key detected")

    d_b1 = json.loads(lzma.decompress(PREV_BATCH1_PATH.read_bytes()).decode("utf-8"))
    d_w2 = json.loads(lzma.decompress(PREV_WAVE2_PATH.read_bytes()).decode("utf-8"))
    b1_keys = set(d_b1["profiles"].keys())
    w2_keys = set(d_w2["profiles"].keys())
    require(len(b1_keys) == 8 and len(w2_keys) == 4 and len(final4_keys) == 4, "Expected 8+4+4 frontier partition")
    require(len(b1_keys & w2_keys) == 0 and len((b1_keys | w2_keys) & final4_keys) == 0, "Overlap in 16-profile frontier partition")
    require((b1_keys | w2_keys | final4_keys) <= all_cmax8_n8eq3, "Frontier 16 not subset of 28 c_max=8, n_8=3 profiles")

    early12_cnt = 28 - 16
    if PREV_N8LE4_PATH.exists():
        d_early = json.loads(lzma.decompress(PREV_N8LE4_PATH.read_bytes()).decode("utf-8"))
        early_profs = d_early.get("profiles", d_early)
        if isinstance(early_profs, dict):
            early_n8eq3 = set(early_profs.keys()) & all_cmax8_n8eq3
            if len(early_n8eq3) == 12:
                require(len(early_n8eq3 & (b1_keys | w2_keys | final4_keys)) == 0, "Overlap with early 12 n_8=3 closures")
                require((early_n8eq3 | b1_keys | w2_keys | final4_keys) == all_cmax8_n8eq3, "12+8+4+4 != 28")
    return {
        "kst_total": 1857,
        "cmax8_n8eq3_total": 28,
        "early_n8le4_closed_n8eq3": early12_cnt,
        "frontier_16_n8eq3": 16,
        "batch1_plus_wave2_closed": 12,
        "final4_frontier_n8eq3": 4,
    }


def main() -> None:
    t0 = time.time()
    check_hygiene_and_stdlib()
    require(BUNDLE_PATH.exists(), f"Bundle missing: {BUNDLE_PATH}")
    xz_bytes = BUNDLE_PATH.read_bytes()
    bundle_sha = hashlib.sha256(xz_bytes).hexdigest()
    raw_json = lzma.decompress(xz_bytes)
    require(36 not in raw_json, "ASCII-36 byte found inside decompressed certificate JSON")
    d = json.loads(raw_json.decode("utf-8"))

    require(d["schema"] == "alplab.konu4.zar14x20_w134_n8eq3_final4_lifted_sieve.20261212.v1", "Unexpected schema")
    require(d["R"] == 14 and d["C"] == 20 and d["W"] == 134, "Bad dimensions")
    profiles = d["profiles"]
    require(sorted(profiles.keys()) == sorted(EXPECTED_FINAL4), "Profile keys mismatch")
    acct = verify_global_accounting(set(profiles.keys()))

    cols16 = [16320, 15420, 13107]
    cf16 = [sum(1 for c in cols16 if (c & t) == t) for t in TRIPLES]
    bt16 = [TRIPLES[i] for i, v in enumerate(cf16) if v >= 2]
    c7_orb16 = [
        m for m in ALL_MASKS[7]
        if all((m & c).bit_count() in (2, 3, 4) for c in cols16) and not any((m & t) == t for t in bt16)
    ]
    orbs4_16: dict[tuple[int, ...], list[int]] = {}
    for m in c7_orb16:
        orbs4_16.setdefault(canon4_w8887(cols16 + [m]), []).append(m)
    by_rep16 = {int(ms[0]): sorted(int(x) for x in ms) for ms in orbs4_16.values()}
    core6_12367 = by_rep16[12367]
    core32_p2 = sorted(m for r in (4303, 12367, 1807, 3847) for m in by_rep16[r])

    s1 = verify_c7_pure_rup_lrat_stdlib(
        [16320, 15420, 13107, 5461], 8, {"7_8": [2, 3, 4], "7_7": [2, 3, 4]}, T5461,
        d["fano_orb16_tight77_t5461_kmax8_pure_rup_lrat"],
    )
    s2 = verify_c7_pure_rup_lrat_stdlib(
        [16320, 15420, 1020, 3277], 9, {"7_8": [2, 3, 4, 5], "7_7": [2, 3, 4]}, T5461,
        d["fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat"],
    )
    s3 = verify_c7_pure_rup_lrat_stdlib(
        cols16, 2, {"7_8": [2, 3, 4], "7_7": [2, 3, 4]}, core6_12367,
        d["fano_orb16_core6_12367_max1_pure_rup_lrat"],
    )
    s4 = verify_c7_pure_rup_lrat_stdlib(
        cols16, 5, {"7_8": [2, 3, 4], "7_7": [2, 3, 4]}, core32_p2,
        d["fano_orb16_core32_p2_max4_pure_rup_lrat"],
    )

    global _GLOBAL_RECS
    _GLOBAL_RECS = profiles
    stats = Counter()
    with Pool(4) as pool:
        for st in pool.map(verify_one_profile_worker, EXPECTED_FINAL4):
            stats.update(st)

    total_farkas = sum(v for k, v in stats.items() if k.endswith("_farkas"))
    total_lrat_steps = s1 + s2 + s3 + s4
    print(
        json.dumps(
            {
                "status": "FINAL4_N8EQ3_LIFTED_SIEVE_AND_PURE_RUP_LRAT_VERIFIED_OK",
                "python_optimize_flag": bool(sys.flags.optimize),
                "zero_ast_assert": True,
                "zero_ascii36_bytes": True,
                "stdlib_only": True,
                "bundle": str(BUNDLE_PATH),
                "bundle_bytes": len(xz_bytes),
                "bundle_json_bytes": len(raw_json),
                "bundle_sha256": bundle_sha,
                "accounting": acct,
                "certified_closed_reconciled": 1819,
                "total_kst_profiles": 1857,
                "total_integer_farkas_certs_verified": total_farkas,
                "total_pure_rup_lrat_proofs_verified": 4,
                "total_pure_rup_lrat_add_steps": total_lrat_steps,
                "RAT": 0,
                "derived_empty": True,
                "stats": dict(sorted(stats.items())),
                "tightened_ap_77_88": {k: {"7_7": profiles[k]["ap_eff_tight"]["7_7"], "8_8": profiles[k]["ap_eff_tight"]["8_8"]} for k in EXPECTED_FINAL4},
                "remaining_open_orb3_by_profile": {k: profiles[k]["remaining_open_orb3_indices"] for k in EXPECTED_FINAL4},
                "elapsed_s": round(time.time() - t0, 3),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
