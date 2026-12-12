#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 standard library only) independent verifier
for zar14x20_w134_n8eq3_certs_20261212.json.xz.

Verifies exact pure-integer Farkas (2-col iterative fixed-point Venn MIR,
3-col Venn MIR + MBF, 4-col S_3-orbit Venn MIR + MBF sieve, 5-col S_3-equivariant
MBF orbit sieve) and Pure-RUP LRAT (RAT = 0, derived_empty = True) certificates
closing 8 open n_8 = 3 profiles of Zarankiewicz 14x20 at w = 134 (plus 2
reconciled d79 n_8 = 4 profiles), advancing certified closure from 1,805 / 1,857
to 1,813 / 1,857 (97.63% strict; 1,815 / 1,857 = 97.74% reconciled).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-12 | Zero ast.Assert | Zero ASCII-36 bytes | Cost: 0.0000 USD.
"""
from __future__ import annotations

import ast
import base64
import zlib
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
BUNDLE_PATH = ZAR_DIR / "zar14x20_w134_n8eq3_certs_20261212.json.xz"
GEN_PATH = ZAR_DIR / "generate_zar14x20_w134_n8eq3_20261212.py"
LEAN_PATH = ZAR_DIR / "Zar14x20W134N8Eq3Soundness20261212.lean"
PREV_LAST8_PATH = ZAR_DIR / "zar14x20_w134_n8le3_last8_certs_20261211.json.xz"
PREV_TRUE13_PATH = ZAR_DIR / "zar14x20_w134_n8eq4_true13_certs_20261210.json.xz"
UPPER133_PATH = ZAR_DIR.parent / "data" / "k4_zar14x20_w134_upper133_bundle_20261208.json"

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

EXPECTED_CLOSED8_N8EQ3 = [
    "8:3,7:13,6:2,4:1,3:1",
    "8:3,7:13,6:1,5:2,3:1",
    "8:3,7:13,6:1,5:1,4:2",
    "8:3,7:13,5:3,4:1",
    "8:3,7:12,6:4,2:1",
    "8:3,7:12,6:3,4:2",
    "8:3,7:12,6:3,5:1,3:1",
    "8:3,7:11,6:5,3:1",
]

EXPECTED_RECONCILED2_N8EQ4 = [
    "8:4,7:11,6:2,5:1,4:2",
    "8:4,7:11,6:2,5:2,3:1",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_hygiene_and_stdlib() -> None:
    self_raw = HERE.read_bytes()
    require(36 not in self_raw, f"ASCII-36 byte found in {HERE.name}")
    tree = ast.parse(self_raw.decode("utf-8"))
    require(
        not any(isinstance(n, ast.Assert) for n in ast.walk(tree)),
        f"ast.Assert found in {HERE.name}",
    )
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
            require(
                not any(isinstance(n, ast.Assert) for n in ast.walk(gtree)),
                f"ast.Assert found in {p.name}",
            )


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
            ns = (b0 << 4) | (b1 << 3) | (b2 << 2) | (s & 3)
            cnt[ns] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def build_kcol_mir_stdlib(
    s_k: tuple[int, ...],
    k_cols: int,
    rem_c: Counter,
    cs_k: tuple[int, ...],
    ap: dict[str, list[int]],
):
    nb = 1 << k_cols
    nz = [b for b in range(nb) if s_k[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm = [
        tuple(
            idx
            for idx, b in enumerate(nz)
            if ((b >> (k_cols - 1 - i)) & 1) and ((b >> (k_cols - 1 - j)) & 1)
        )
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
    ubr: list[list[int]] = []
    bub: list[int] = []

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
        used = sum(
            cs_k[bi] - 2
            for bi in range(k_cols)
            if all((nz[i] >> (k_cols - 1 - bi)) & 1 for i, _ in act)
        )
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
                sum(
                    s_k[b]
                    for b in nz
                    if ((b >> (k_cols - 1 - bi)) & 1) and ((b >> (k_cols - 1 - bj)) & 1)
                )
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

    vars_w: list[int] = []
    vars_m: list[int] = []
    vars_ub: list[int] = []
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


def verify_c7_pure_rup_lrat_stdlib(
    fixed_cols: list[int],
    need_c7: int,
    ap_eff: dict[str, list[int]],
    allowed_c7: tuple[int, ...] | list[int],
    cert: dict,
) -> tuple[int, bool]:
    require(cert["kind"] == "LRAT_C7", f"Expected LRAT_C7, got {cert.get('kind')}")
    require(int(cert["need_c7"]) == need_c7, "LRAT_C7 need_c7 mismatch")
    require(7 not in ap_eff.get("7_7", []), "Expected 7 not in ap_eff['7_7']")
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
    require(add_steps == int(cert["add_steps"]), "LRAT add_steps count mismatch")
    return add_steps, derived_empty


def verify_fano_z2_7_transitivity() -> int:
    fano3 = [16320, 15420, 13107]
    orb_5461 = set()
    for flip in range(128):
        rmap = [0] * 14
        for p in range(7):
            fb = (flip >> p) & 1
            rmap[2 * p] = 2 * p + fb
            rmap[2 * p + 1] = 2 * p + (1 ^ fb)

        def apply_m(m: int) -> int:
            res = 0
            for r in range(14):
                if (m >> r) & 1:
                    res |= (1 << rmap[r])
            return res

        require([apply_m(c) for c in fano3] == fano3, "Z_2^7 flip failed to fix ORB3[16] pointwise")
        orb_5461.add(apply_m(5461))
    require(orb_5461 == set(T5461) and len(orb_5461) == 128, "Z_2^7 failed to act transitively on T5461")
    return len(orb_5461)


_GLOBAL_RECS: dict = {}


def verify_one_profile_worker(args):
    pstr, expected_n8 = args
    rec = _GLOBAL_RECS[pstr]
    stats = Counter()

    p, pc = parse_pstr(pstr)
    require(len(p) == 20 and sum(p) == 134 and pc[8] == expected_n8, f"Invalid profile {pstr}")
    require(sum(math.comb(w, 3) for w in p) <= 728, f"KST triple bound violated on {pstr}")

    ws = sorted(pc.keys())
    ap_cur: dict[str, list[int]] = {}
    for i, w1 in enumerate(ws):
        for w2 in ws[i:]:
            if w1 == w2 and pc[w1] < 2:
                continue
            ap_cur[f"{w1}_{w2}"] = list(range(max(0, w1 + w2 - 14), min(w1, w2) + 1))

    for st in rec["fp_2col_steps"]:
        kstr = st["pair"]
        ov = int(st["ov"])
        w1, w2 = (int(x) for x in kstr.split("_"))
        require(ov in ap_cur[kstr], f"Duplicate or invalid ov={ov} in {kstr} on {pstr}")
        rem2 = Counter(pc)
        rem2[w1] -= 1
        rem2[w2] -= 1
        rem2 = Counter({kw: kv for kw, kv in rem2.items() if kv > 0})
        s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
        pack2, ew2 = build_kcol_mir_stdlib(s2, 2, rem2, (w1, w2), ap_cur)
        if st["kind"] == "EMPTY":
            require(ew2 is not None and int(ew2) == int(st["empty_weight"]), "2-col EMPTY mismatch")
            stats["2col_mir_empty"] += 1
        else:
            require(st["kind"] == "FARKAS" and ew2 is None, "2-col FARKAS kind mismatch")
            verify_venn_farkas_stdlib(pack2, st["farkas"])
            stats["2col_mir_farkas"] += 1
        ap_cur[kstr].remove(ov)

    require(ap_cur == rec["ap_eff"], f"Replayed ap_eff mismatch on {pstr}")
    if rec["emptied_pair"] is not None:
        ep = rec["emptied_pair"]
        require(ep in ap_cur and len(ap_cur[ep]) == 0, f"Emptied pair {ep} not empty on {pstr}")
        stats["closed_2col_fp"] += 1
        return dict(stats)

    orbs3 = enum_3col_orbits(8, 8, 8)
    ap88 = set(ap_cur["8_8"])
    ap78 = set(ap_cur["7_8"])
    rem3_c = Counter(p[3:])
    rem4_c = Counter(rem3_c)
    rem4_c[7] -= 1
    if rem4_c[7] == 0:
        del rem4_c[7]
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
    rem_m1 = dict(rem_base)
    rem_m1[7] -= 1
    rem_m2 = dict(rem_m1)
    rem_m2[7] -= 1

    by_oi = {int(e["orbit_idx"]): e for e in rec["orb3_entries"]}
    for oi, s3 in enumerate(orbs3):
        ovs = (s3[6] + s3[7], s3[5] + s3[7], s3[3] + s3[7])
        if not all(ov in ap88 for ov in ovs):
            continue
        require(oi in by_oi, f"Missing ORB3[{oi}] entry on {pstr}")
        ent = by_oi[oi]
        require(tuple(ent["sig3"]) == s3, "ORB3 signature mismatch")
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
            if all((m & c).bit_count() in ap78 for c in cols3)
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
                require(int(kx["rep"]) == rep and int(kx["size"]) == len(ms), "4-col orbit rep/size mismatch")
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

        require(mode == "5col_sieve_plus_restricted_mbf", f"Unknown mode {mode}")
        rep4 = int(ent["surv_4col_rep"])
        require(list(surv4.keys()) == [rep4] and len(surv4[rep4]) == int(ent["surv_4col_size"]), "surv4 rep mismatch")
        require(oi == 3 and rep4 == 3277 and len(surv4[3277]) == 432, "Expected 432-mask Type-B orbit(3277) on ORB3[3]")
        fixed4 = cols3 + [3277]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
        bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [
            m for m in pool4
            if (m & 3277).bit_count() in ap_cur["7_7"]
            and not any((m & t) == t for t in bt4)
        ]
        orbs5: dict[tuple[int, ...], list[int]] = {}
        for m in cand5:
            orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
        killed5_map = {int(x["rep2"]): x for x in ent["killed_5col_orbs"]}
        surv_m2 = []
        for k5 in sorted(orbs5.keys()):
            ms2 = orbs5[k5]
            rep2 = ms2[0]
            if rep2 in killed5_map:
                require(int(killed5_map[rep2]["size2"]) == len(ms2), "5-col orbit size mismatch")
                verify_mbf_cert_stdlib(fixed4 + [rep2], rem_m2, ap_cur, killed5_map[rep2]["cert"], allowed_c7=pool4)
                stats["5col_sieve_mbf_farkas"] += 1
            else:
                surv_m2.extend(ms2)
        surv_m2.sort()
        require(surv_m2 == list(ent["surv_m2"]), "surv_m2 mismatch")
        verify_mbf_cert_stdlib(fixed4, rem_m1, ap_cur, ent["restricted_mbf_cert"], allowed_c7=surv_m2)
        stats["4col_restricted_mbf_farkas"] += 1

    return dict(stats)


def verify_global_accounting(closed8_keys: set[str], rec2_keys: set[str]) -> dict:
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

    def fmt(p):
        c = Counter(p)
        return ",".join(f"{w}:{c[w]}" for w in sorted(c, reverse=True))

    all_kst_strs = {fmt(p) for p in kst_profs}
    require(closed8_keys <= all_kst_strs and rec2_keys <= all_kst_strs, "Non-KST profile key detected")
    require(len(closed8_keys & rec2_keys) == 0, "Overlap between closed8 and rec2")

    for p_prev in (PREV_LAST8_PATH, PREV_TRUE13_PATH):
        if p_prev.exists():
            pd = json.loads(lzma.decompress(p_prev.read_bytes()).decode("utf-8"))
            pkeys = set(pd["profiles"].keys())
            require(len(pkeys & closed8_keys) == 0, f"Overlap with {p_prev.name}")
            require(len(pkeys & rec2_keys) == 0, f"Reconciled overlap with {p_prev.name}")

    if UPPER133_PATH.exists():
        up = json.loads(UPPER133_PATH.read_text(encoding="utf-8"))
        if "zlib_b64" in up:
            up = json.loads(zlib.decompress(base64.b64decode(up["zlib_b64"])).decode("utf-8"))
        up_inner = up.get("farkas_14x20_w134", up)
        raw_open = up_inner["open"] if "open" in up_inner else up_inner["open_profiles"]
        open109 = {(x if isinstance(x, str) else fmt(x["p"] if isinstance(x, dict) else x)) for x in raw_open}
        require(closed8_keys <= open109 and rec2_keys <= open109, "Closed profile was already closed in upper133_bundle!")

    return {
        "kst_total": len(kst_profs),
        "newly_closed_n8eq3": len(closed8_keys),
        "reconciled_d79_n8eq4": len(rec2_keys),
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

    require(
        d["schema"] == "alplab.konu4.zar14x20_w134_n8eq3_batch8.20261212.v1",
        f"Unexpected schema: {d.get('schema')}",
    )
    require(d["R"] == 14 and d["C"] == 20 and d["W"] == 134, "Bad R/C/W dimensions")
    profiles = d["profiles"]
    rec2 = d["reconciled_d79_n8eq4_profiles"]
    require(sorted(profiles.keys()) == sorted(EXPECTED_CLOSED8_N8EQ3), "Closed n_8=3 profile keys mismatch")
    require(sorted(rec2.keys()) == sorted(EXPECTED_RECONCILED2_N8EQ4), "Reconciled n_8=4 profile keys mismatch")
    acct = verify_global_accounting(set(profiles.keys()), set(rec2.keys()))

    # Verify Z_2^7 transitivity on T5461 and Pure-RUP LRAT (RAT=0, derived_empty=True)
    # for Fano ORB3[16] T5461 k_max = 8 barrier
    z2_7_cnt = verify_fano_z2_7_transitivity()
    fano_lrat = d["fano_t5461_kmax8_pure_rup_lrat"]
    require(
        list(fano_lrat["fixed_cols"]) == [16320, 15420, 13107, 5461],
        "Unexpected Fano LRAT fixed_cols",
    )
    lrat_steps, derived_empty = verify_c7_pure_rup_lrat_stdlib(
        [16320, 15420, 13107, 5461],
        8,
        {"7_8": [4], "7_7": [1, 2, 3, 4, 5]},
        T5461,
        fano_lrat,
    )

    global _GLOBAL_RECS
    _GLOBAL_RECS = {**profiles, **rec2}
    tasks = [(k, 3) for k in EXPECTED_CLOSED8_N8EQ3] + [(k, 4) for k in EXPECTED_RECONCILED2_N8EQ4]
    stats = Counter()
    with Pool(min(10, len(tasks))) as pool:
        for st in pool.map(verify_one_profile_worker, tasks):
            stats.update(st)
    stats["fano_z2_7_transitivity_checks"] = z2_7_cnt
    stats["pure_rup_lrat_fano_kmax8"] = 1

    total_farkas = (
        stats["2col_mir_farkas"]
        + stats["3col_mir_farkas"]
        + stats["3col_mbf_farkas"]
        + stats["4col_mir_farkas"]
        + stats["4col_sieve_mbf_farkas"]
        + stats["3col_restricted_mbf_farkas"]
        + stats["5col_sieve_mbf_farkas"]
        + stats["4col_restricted_mbf_farkas"]
    )

    print(
        json.dumps(
            {
                "status": "ALL_8_N8EQ3_PLUS_2_RECONCILED_VERIFIED_OK",
                "python_optimize_flag": bool(sys.flags.optimize),
                "zero_ast_assert": True,
                "zero_ascii36_bytes": True,
                "stdlib_only": True,
                "bundle": str(BUNDLE_PATH),
                "bundle_bytes": len(xz_bytes),
                "bundle_json_bytes": len(raw_json),
                "bundle_sha256": bundle_sha,
                "accounting": acct,
                "prior_closed": 1805,
                "newly_closed_n8eq3": 8,
                "new_total_closed_strict": 1813,
                "reconciled_d79_n8eq4": 2,
                "new_total_closed_reconciled": 1815,
                "total_kst_profiles": 1857,
                "remaining_open_strict": 44,
                "remaining_open_reconciled": 42,
                "remaining_open_n8eq3": 8,
                "total_integer_farkas_certs_verified": total_farkas,
                "total_pure_rup_lrat_proofs_verified": 1,
                "total_pure_rup_lrat_add_steps": lrat_steps,
                "RAT": 0,
                "derived_empty": derived_empty,
                "stats": dict(sorted(stats.items())),
                "elapsed_s": round(time.time() - t0, 3),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
