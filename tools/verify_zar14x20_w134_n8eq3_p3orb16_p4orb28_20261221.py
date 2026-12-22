#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 standard library, zero-float) independent verifier
for zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz.

Verifies from first principles under `python3 -O`:
  1. P4 = 8:3,7:8,6:9 on ORB3[8]:
     Stage 0 (4-col Venn-MIR + MBF4) + Wave 1 (5-col MBF) -> 0 surviving 4-col orbits.
  2. P4 = 8:3,7:8,6:9 on ORB3[2]:
     Stage 0 + Wave 1 (5-col MBF) + (8,8,8,6) MBF weight-6 pool sieve +
     2-wave joint c_7 x c_6 iterated 5-col self-tightening -> 0 surviving 4-col orbits.
  3. P3 = 8:3,7:9,6:7,5:1 on ORB3[16]:
     Stage 0 + Wave 1 (5-col MBF) + (8,8,8,6) MBF weight-6 pool sieve +
     joint c_7 x c_6 iterated 5-col self-tightening collapses non-T5461 weight-7 masks
     into core32_p2 (<= 32 masks). Independently verifies Aut(ORB3[16]) 14-row
     permutation transitivity on valid T5461 masks + both embedded Pure-RUP LRAT proofs
     (RAT = 0, derived_empty = True) establishing |T5461| <= 8 and |core32_p2| <= 4,
     forcing k_T5461 in {5, 6, 7, 8}, and verifies all 11 canonical T5461 branches
     via Stab-equivariant pair/singleton orbit MBF + clique Farkas + 12-column weight-6
     1-step MBF Farkas sieve.

Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import ast
import base64
from collections import Counter
import hashlib
import itertools
import json
import lzma
import math
from pathlib import Path
import sys
import time

R_ROWS = 14
C_COLS = 20
W_TOTAL = 134
Z19 = {9: 75, 8: 69, 7: 62, 6: 57}
Z_TABLE = {19: Z19}
for _m in range(18, 12, -1):
    Z_TABLE[_m] = {k: (_m * v) // (_m + 1) for k, v in Z_TABLE[_m + 1].items()}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

TRIPLES = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(R_ROWS), 3))
ALL_MASKS = {
    w: tuple(sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w))
    for w in range(1, 9)
}
T5461 = tuple(m for m in ALL_MASKS[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7)))
T5461_SET = frozenset(T5461)

P3_STR = "8:3,7:9,6:7,5:1"
P3_AP = {
    "5_5": [0, 1, 2, 3, 4],
    "5_6": [0, 1, 2, 3, 4],
    "5_7": [0, 1, 2, 3, 4],
    "5_8": [0, 1, 2, 3, 4],
    "6_6": [0, 1, 2, 3, 4],
    "6_7": [1, 2, 3, 4],
    "6_8": [1, 2, 3, 4],
    "7_7": [2, 3, 4],
    "7_8": [2, 3, 4, 5],
    "8_8": [3, 4],
}

P4_STR = "8:3,7:8,6:9"
P4_AP = {
    "6_6": [0, 1, 2, 3, 4],
    "6_7": [0, 1, 2, 3, 4],
    "6_8": [1, 2, 3, 4, 5],
    "7_7": [2, 3, 4, 5],
    "7_8": [2, 3, 4, 5],
    "8_8": [3, 4],
}


class VerificationError(RuntimeError):
    """Raised whenever any structural, cryptographic, Farkas, or LRAT check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def check_self_hygiene() -> dict:
    here = Path(__file__).resolve()
    raw = here.read_bytes()
    require(36 not in raw, f"Unexpected byte 36 in {here.name}")
    tree = ast.parse(raw.decode("utf-8"))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), f"Assert node found in {here.name}")
    require(
        not any(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in ast.walk(tree)),
        f"Float literal found in {here.name}",
    )
    stdlib_names = sys.stdlib_module_names
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                require(root in stdlib_names, f"Non-stdlib import {root}")
        elif isinstance(node, ast.ImportFrom):
            require(node.level == 0 and node.module is not None, "Relative import forbidden")
            root = node.module.split(".")[0]
            require(root in stdlib_names, f"Non-stdlib from-import {root}")
    return {
        "verifier_file": here.name,
        "verifier_bytes": len(raw),
        "verifier_sha256": hashlib.sha256(raw).hexdigest(),
        "python_optimize_flag": bool(sys.flags.optimize),
    }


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
                    cols[j] |= 1 << r
            r += 1
    require(r == R_ROWS, f"Expected 14 rows, got {r}")
    return cols


def canon4_w8887(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (3 - j) for j in range(4)) for r in range(R_ROWS)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 16
        for s in sigs:
            b0 = (s >> (3 - perm[0])) & 1
            b1 = (s >> (3 - perm[1])) & 1
            b2 = (s >> (3 - perm[2])) & 1
            cnt[(b0 << 3) | (b1 << 2) | (b2 << 1) | (s & 1)] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def canon5_s3(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (4 - j) for j in range(5)) for r in range(R_ROWS)]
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


def build_venn4_mir_stdlib(s4: tuple[int, ...], rem_c: Counter, cs_4: tuple[int, ...], ap: dict[str, list[int]]):
    nz = [b for b in range(16) if s4[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm = [
        tuple(idx for idx, b in enumerate(nz) if ((b >> (3 - i)) & 1) and ((b >> (3 - j)) & 1))
        for i in range(4)
        for j in range(i + 1, 4)
    ]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (3 - i)) & 1] for i in range(4)]
    caps = [s4[b] for b in nz]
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
                for bi in range(4):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs_4[bi]) if cw <= cs_4[bi] else (cs_4[bi], cw)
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
        cov = sum(1 for bi in range(4) if all(((b >> (3 - bi)) & 1) for b in br))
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
        used = sum(cs_4[bi] - 2 for bi in range(4) if all((nz[i] >> (3 - bi)) & 1 for i, _ in act))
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
    for bi in range(4):
        ci = cs_4[bi]
        if ci in Z19:
            ovs = [
                sum(s4[b] for b in nz if ((b >> (3 - bi)) & 1) and ((b >> (3 - bj)) & 1))
                for bj in range(4)
                if bj != bi
            ]
            cap = min(
                Z_TABLE[19 - md][ci] - sum(c)
                for md in range(4)
                for c in itertools.combinations(ovs, 3 - md)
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
    y_ub_sp = cert.get("y_ub_nz", [])
    y_eq = [int(v) for v in cert["y_eq"]]
    require(len(y_eq) == m_eq, "Venn4 Farkas y_eq length mismatch")
    ub_pairs = []
    for pair in y_ub_sp:
        require(isinstance(pair, (list, tuple)) and len(pair) == 2, "Invalid Venn4 y_ub pair")
        i, v = int(pair[0]), int(pair[1])
        require(0 <= i < m_ub and v > 0, "Invalid Venn4 y_ub index or non-positive weight")
        ub_pairs.append((i, v))
    rhs = sum(v * bub[i] for i, v in ub_pairs) + sum(y_eq[k] * beq[k] for k in range(m_eq))
    require(rhs < 0 and rhs == int(cert["rhs"]), f"Venn4 Farkas RHS invalid: {rhs}")
    lhs = [y_eq[cwi[j]] for j in range(nv)]
    for i, v in ub_pairs:
        row = ubr[i]
        for j in range(nv):
            if row[j]:
                lhs[j] += v * row[j]
    require(all(x >= 0 for x in lhs), "Venn4 Farkas dual column sum negative")


def verify_mbf_cert_stdlib(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict,
    allowed: dict[int, list[int]] | None,
    stats: Counter,
) -> None:
    require(isinstance(cert, dict) and "kind" in cert, "Malformed MBF certificate")
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    kind = cert["kind"]
    if kind == "TRIVIAL":
        reason = str(cert.get("reason", ""))
        if reason == "FIXED_TRIPLE_GE3":
            require(any(v >= 3 for v in cf), "FIXED_TRIPLE_GE3 claimed without triple >= 3")
            stats["mbf_trivial_fixed_k33"] += 1
            return
        require(reason.startswith("POOL_LT_W"), f"Unknown TRIVIAL reason {reason}")
        w_chk = int(reason.split("POOL_LT_W")[1])
        require(w_chk in rem_dict and rem_dict[w_chk] > 0, f"Invalid POOL_LT_W weight {w_chk}")
        require(all(v <= 2 for v in cf), "Unexpected K33 before POOL_LT_W")
        bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
        src = tuple(sorted(allowed[w_chk])) if (allowed and w_chk in allowed and allowed[w_chk] is not None) else ALL_MASKS[w_chk]
        cnt_ok = 0
        for m in src:
            if any((m & t) == t for t in bad_t):
                continue
            ok = True
            for c in fixed_cols:
                wc = c.bit_count()
                k1, k2 = (w_chk, wc) if w_chk <= wc else (wc, w_chk)
                key = f"{k1}_{k2}"
                if key in ap_eff and (m & c).bit_count() not in ap_eff[key]:
                    ok = False
                    break
            if ok:
                cnt_ok += 1
        require(cnt_ok < rem_dict[w_chk], f"POOL_LT_W{w_chk} invalid: {cnt_ok} >= {rem_dict[w_chk]}")
        stats["mbf_trivial_pool_lt"] += 1
        return

    require(kind == "FARKAS", f"Unknown MBF certificate kind {kind}")
    require(all(v <= 2 for v in cf), "Fixed columns violate K_{3,3}-freeness in FARKAS cert")
    bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    by_w: dict[int, list[int]] = {}
    for w in rem_w:
        src = tuple(sorted(allowed[w])) if (allowed and w in allowed and allowed[w] is not None) else ALL_MASKS[w]
        ok_list = []
        for m in src:
            if any((m & t) == t for t in bad_t):
                continue
            ok = True
            for c in fixed_cols:
                wc = c.bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                key = f"{k1}_{k2}"
                if key in ap_eff and (m & c).bit_count() not in ap_eff[key]:
                    ok = False
                    break
            if ok:
                ok_list.append(m)
        by_w[w] = ok_list

    y_eq_raw = cert["y_eq"]
    require(isinstance(y_eq_raw, dict), "y_eq must be a dict")
    require(set(y_eq_raw.keys()) == {str(w) for w in rem_w}, "y_eq keys mismatch rem_w")
    y_eq = {w: int(y_eq_raw[str(w)]) for w in rem_w}

    y_ub_list = cert["y_ub"]
    require(isinstance(y_ub_list, list), "y_ub must be a list")
    active_triples: list[tuple[int, int]] = []
    seen_ti = set()
    rhs = 0
    for item in y_ub_list:
        require(isinstance(item, (list, tuple)) and len(item) == 2, "Invalid y_ub entry")
        ti, val = int(item[0]), int(item[1])
        require(0 <= ti < len(TRIPLES) and val > 0 and ti not in seen_ti, f"Invalid y_ub triple/val {(ti, val)}")
        require(cf[ti] <= 1, f"y_ub references already-saturated triple {ti} with cf={cf[ti]}")
        seen_ti.add(ti)
        rhs += (2 - cf[ti]) * val
        active_triples.append((TRIPLES[ti], val))

    for w in rem_w:
        rhs += rem_dict[w] * y_eq[w]

    for w in rem_w:
        ub_w = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        yw = y_eq[w]
        for m in by_w[w]:
            rc = yw
            for t_mask, val in active_triples:
                if (m & t_mask) == t_mask:
                    rc += val
            if rc < 0:
                rhs += ub_w * (-rc)

    require(rhs < 0, f"Bounded-variable MBF Farkas RHS is not negative: {rhs}")
    stats["mbf_farkas"] += 1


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


def verify_stage0_stdlib(
    cols3: list[int],
    rem_base: dict[int, int],
    ap_eff: dict[str, list[int]],
    killed_list: list[dict],
    stats: Counter,
) -> dict[int, list[int]]:
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_all = [
        m for m in ALL_MASKS[7]
        if all((m & c).bit_count() in ap_eff["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        orbs4.setdefault(canon4_w8887(cols3 + [m]), []).append(m)

    rem3_c = Counter([w for w, cnt in rem_base.items() for _ in range(cnt)])
    rem4_7 = Counter(rem3_c)
    rem4_7[7] -= 1
    rem_m1 = dict(rem_base)
    rem_m1[7] -= 1

    killed_map = {tuple(int(x) for x in ent["sig4"]): ent for ent in killed_list}
    require(len(killed_map) == len(killed_list), "Duplicate sig4 in killed_4col_orbs")
    for k_sig in killed_map:
        require(k_sig in orbs4, f"Unknown sig4 {k_sig} in killed_4col_orbs")

    surv4: dict[int, list[int]] = {}
    for k4 in sorted(orbs4.keys()):
        ms = sorted(int(x) for x in orbs4[k4])
        rep = ms[0]
        if k4 in killed_map:
            ent = killed_map[k4]
            require(int(ent["rep"]) == rep and int(ent["size"]) == len(ms), f"Stage0 rep/size mismatch on r4={rep}")
            kk = ent["kind"]
            if kk == "VENN4_EMPTY":
                _, ew4 = build_venn4_mir_stdlib(k4, rem4_7, (8, 8, 8, 7), ap_eff)
                require(ew4 is not None and int(ew4) == int(ent["empty_weight"]), "VENN4_EMPTY mismatch")
                stats["stage0_venn4_empty"] += 1
            elif kk == "VENN4_FARKAS":
                pack4, ew4 = build_venn4_mir_stdlib(k4, rem4_7, (8, 8, 8, 7), ap_eff)
                require(ew4 is None, "VENN4_FARKAS unexpectedly empty")
                verify_venn_farkas_stdlib(pack4, ent["farkas"])
                stats["stage0_venn4_farkas"] += 1
            elif kk == "MBF4":
                verify_mbf_cert_stdlib(cols3 + [rep], rem_m1, ap_eff, ent["cert"], None, stats)
                stats["stage0_mbf4"] += 1
            else:
                raise VerificationError(f"Unknown Stage0 kill kind {kk}")
        else:
            surv4[rep] = ms
    return surv4


def verify_single_wave_5col_stdlib(
    cols3: list[int],
    r4: int,
    ms4: list[int],
    cur_pool7: list[int],
    rem_m1: dict[int, int],
    rem_m2: dict[int, int],
    ap_eff: dict[str, list[int]],
    rec: dict,
    stats: Counter,
) -> None:
    require(int(rec["orb_size"]) == len(ms4), f"orb_size mismatch on r4={r4}")
    fixed4 = cols3 + [r4]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
    bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [m for m in cur_pool7 if (m & r4).bit_count() in ap_eff["7_7"] and not any((m & t) == t for t in bt4)]
    orbs5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    sub5_kills = rec["sub5_kills"]
    rep_to_ms5 = {int(ms5[0]): sorted(int(x) for x in ms5) for ms5 in orbs5.values()}
    for k_str in sub5_kills:
        require(int(k_str) in rep_to_ms5, f"Unknown 5-col rep {k_str} on r4={r4}")
    surv5: list[int] = []
    for r5, ms5 in sorted(rep_to_ms5.items()):
        if str(r5) in sub5_kills:
            sk = sub5_kills[str(r5)]
            require(int(sk["orb_size"]) == len(ms5), f"5-col orb_size mismatch r4={r4} r5={r5}")
            verify_mbf_cert_stdlib(fixed4 + [r5], rem_m2, ap_eff, sk["cert"], {7: cur_pool7}, stats)
        else:
            surv5.extend(ms5)
    surv5.sort()
    require(len(surv5) == int(rec["surv5_count"]), f"surv5_count mismatch on r4={r4}")
    verify_mbf_cert_stdlib(fixed4, rem_m1, ap_eff, rec["final_cert"], {7: surv5}, stats)
    stats["wave1_4col_closed"] += 1


def verify_c6_pool_sieve_stdlib(
    cols3: list[int],
    cur_pool7: list[int],
    rem_m1_6: dict[int, int],
    ap_eff: dict[str, list[int]],
    killed6: dict,
    expected_surv6: int,
    stats: Counter,
) -> list[int]:
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c6_all = [
        m for m in ALL_MASKS[6]
        if all((m & c).bit_count() in ap_eff["6_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4_6: dict[tuple[int, ...], list[int]] = {}
    for m in c6_all:
        orbs4_6.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
    rep_to_ms6 = {int(ms6[0]): sorted(int(x) for x in ms6) for ms6 in orbs4_6.values()}
    for k_str in killed6:
        require(int(k_str) in rep_to_ms6, f"Unknown c6 4-col rep {k_str}")
    pool6: list[int] = []
    for r6, ms6 in sorted(rep_to_ms6.items()):
        if str(r6) in killed6:
            sk6 = killed6[str(r6)]
            require(int(sk6["orb_size"]) == len(ms6), f"c6 orb_size mismatch r6={r6}")
            verify_mbf_cert_stdlib(cols3 + [r6], rem_m1_6, ap_eff, sk6["cert"], {7: cur_pool7}, stats)
            stats["c6_4col_orbs_killed"] += 1
        else:
            pool6.extend(ms6)
    pool6.sort()
    require(len(pool6) == expected_surv6, f"pool6_surv_count mismatch: {len(pool6)} != {expected_surv6}")
    return pool6


def verify_iter_5col_joint_stdlib(
    cols3: list[int],
    r4: int,
    ms4: list[int],
    cur_pool7: list[int],
    pool6: list[int],
    rem_m1: dict[int, int],
    rem_m2: dict[int, int],
    ap_eff: dict[str, list[int]],
    rec: dict,
    stats: Counter,
) -> None:
    require(int(rec["orb_size"]) == len(ms4), f"Joint ST orb_size mismatch r4={r4}")
    fixed4 = cols3 + [r4]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
    bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    pool = sorted(
        m for m in cur_pool7
        if (m & r4).bit_count() in ap_eff["7_7"] and not any((m & t) == t for t in bt4)
    )
    for expected_it, rnd in enumerate(rec["rounds"]):
        require(int(rnd["iter"]) == expected_it, f"Round index mismatch on r4={r4}")
        require(int(rnd["pool_in"]) == len(pool), f"Round pool_in mismatch on r4={r4}")
        expected_dom = "SELF" if expected_it > 0 else "CUR_POOL7"
        require(rnd["sub_c7_domain"] == expected_dom, f"sub_c7_domain mismatch on r4={r4}")
        sub_c7_pool = pool if expected_it > 0 else cur_pool7

        orbs5: dict[tuple[int, ...], list[int]] = {}
        for m in pool:
            orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
        rep_to_ms5 = {int(ms5[0]): sorted(int(x) for x in ms5) for ms5 in orbs5.values()}
        kills_it = rnd["kills"]
        for k_str in kills_it:
            require(int(k_str) in rep_to_ms5, f"Unknown joint 5-col rep {k_str} on r4={r4}")
        nxt: list[int] = []
        for r5, ms5 in sorted(rep_to_ms5.items()):
            if str(r5) in kills_it:
                sk = kills_it[str(r5)]
                require(int(sk["orb_size"]) == len(ms5), f"Joint 5-col orb_size mismatch r4={r4} r5={r5}")
                verify_mbf_cert_stdlib(fixed4 + [r5], rem_m2, ap_eff, sk["cert"], {7: sub_c7_pool, 6: pool6}, stats)
            else:
                nxt.extend(ms5)
        nxt.sort()
        require(len(nxt) == int(rnd["pool_out"]), f"Round pool_out mismatch on r4={r4}")
        pool = nxt

    require(len(pool) == int(rec["final_pool_count"]), f"final_pool_count mismatch on r4={r4}")
    verify_mbf_cert_stdlib(fixed4, rem_m1, ap_eff, rec["final_cert"], {7: pool, 6: pool6}, stats)
    stats["joint_iter5_4col_closed"] += 1


def apply_perm(mask: int, pi: list[int]) -> int:
    out = 0
    for r in range(R_ROWS):
        if (mask >> r) & 1:
            out |= 1 << pi[r]
    return out


def enum_t5461_clqs_orb16_stdlib(cols16: list[int], ap_eff: dict[str, list[int]]):
    cf0 = [sum(1 for c in cols16 if (c & t) == t) for t in TRIPLES]
    t1 = [TRIPLES[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461
        if all((m & c).bit_count() in (2, 3, 4) for c in cols16)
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

    pms = [sum(1 << p for p in range(7) if (c >> (2 * p)) & 1) for c in cols16]
    pset = set(pms)
    pauts = [
        perm for perm in itertools.permutations(range(7))
        if all(sum(1 << perm[p] for p in range(7) if (pm >> p) & 1) in pset for pm in pms)
    ]

    cols16_set = set(cols16)
    aut14_perms: list[list[int]] = []
    for perm in pauts:
        for fl in range(128):
            pi = [0] * R_ROWS
            for p in range(7):
                q = perm[p]
                if (fl >> p) & 1:
                    pi[2 * p] = 2 * q + 1
                    pi[2 * p + 1] = 2 * q
                else:
                    pi[2 * p] = 2 * q
                    pi[2 * p + 1] = 2 * q + 1
            require(sorted(pi) == list(range(R_ROWS)), "Invalid 14-row permutation in Aut(ORB3[16])")
            require({apply_perm(c, pi) for c in cols16} == cols16_set, "Aut(ORB3[16]) failed to preserve cols16")
            aut14_perms.append(pi)

    require(len(valid_t) == 128 and 5461 in valid_t, f"Expected 128 valid T5461 masks containing 5461, got {len(valid_t)}")
    orbit_of_5461 = {apply_perm(5461, pi) for pi in aut14_perms}
    require(orbit_of_5461 == set(valid_t), "Aut(ORB3[16]) is not transitive on valid T5461 masks")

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

    orbs = {0: [[]]}
    orb1 = {}
    for m in valid_t:
        c = canon([m])
        if c not in orb1:
            orb1[c] = [m]
    orbs[1] = list(orb1.values())
    require(len(orbs[1]) == 1, "Expected single T5461 1-clique orbit")
    for k in range(2, 9):
        nxt = {}
        for clq in orbs[k - 1]:
            cands = set.intersection(*(adj[m] for m in clq))
            for m in sorted(cands):
                if any((a & b & m).bit_count() >= 3 for a, b in itertools.combinations(clq, 2)):
                    continue
                c = canon(clq + [m])
                if c not in nxt:
                    nxt[c] = clq + [m]
        orbs[k] = list(nxt.values())
    return orbs, pauts


def get_orb16_k_stabilizer_stdlib(cols16: list[int], pauts16, K: list[int]) -> list[list[int]]:
    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    cols16_set = set(cols16)
    k_set = set(K)
    vs = [to_v7(m) for m in K]
    vset = set(vs)
    v0 = vs[0]
    stab, seen = [], set()
    for perm in pauts16:
        inv = [0] * 7
        for p in range(7):
            inv[perm[p]] = p
        for tgt in vs:
            tgt_inv = sum((((tgt >> q) & 1) << inv[q]) for q in range(7))
            fl = v0 ^ tgt_inv
            if all(sum(((((v ^ fl) >> p) & 1) << perm[p]) for p in range(7)) in vset for v in vs):
                pi = [0] * R_ROWS
                for p in range(7):
                    q = perm[p]
                    if (fl >> p) & 1:
                        pi[2 * p] = 2 * q + 1
                        pi[2 * p + 1] = 2 * q
                    else:
                        pi[2 * p] = 2 * q
                        pi[2 * p + 1] = 2 * q + 1
                tpi = tuple(pi)
                if tpi not in seen:
                    require(sorted(pi) == list(range(R_ROWS)), "Stabilizer element not a bijection")
                    require({apply_perm(c, pi) for c in cols16} == cols16_set, "Stabilizer failed to preserve cols16")
                    require({apply_perm(c, pi) for c in K} == k_set, "Stabilizer failed to preserve K")
                    seen.add(tpi)
                    stab.append(pi)
    require(len(stab) >= 1, "Empty stabilizer")
    return stab


def verify_fixed12_mbf6_sieve_stdlib(
    fixed12: list[int],
    ap_eff: dict[str, list[int]],
    closure: dict,
    stats: Counter,
) -> None:
    require(len(fixed12) == 12, f"Expected 12 fixed columns, got {len(fixed12)}")
    mode = closure["mode"]
    if mode == "DIRECT_MBF":
        verify_mbf_cert_stdlib(fixed12, {6: 7, 5: 1}, ap_eff, closure["cert"], {7: []}, stats)
        stats["fixed12_direct_mbf"] += 1
        return
    require(mode == "MBF6_1STEP_SIEVE", f"Unknown fixed12 closure mode {mode}")
    cf = [sum(1 for c in fixed12 if (c & t) == t) for t in TRIPLES]
    bt = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    c6 = [
        m for m in ALL_MASKS[6]
        if all((m & c).bit_count() in ap_eff["6_8" if c.bit_count() == 8 else "6_7"] for c in fixed12)
        and not any((m & t) == t for t in bt)
    ]
    c5 = [
        m for m in ALL_MASKS[5]
        if all((m & c).bit_count() in ap_eff["5_8" if c.bit_count() == 8 else "5_7"] for c in fixed12)
        and not any((m & t) == t for t in bt)
    ]
    require(len(c6) == int(closure["c6_in"]) and len(c5) == int(closure["c5_in"]), "fixed12 c6_in/c5_in mismatch")
    c6_kills = closure["c6_kills"]
    c6_set = set(c6)
    for k_str in c6_kills:
        require(int(k_str) in c6_set, f"Unknown c6 kill {k_str} in fixed12")
    surv6 = []
    for m6 in c6:
        if str(m6) in c6_kills:
            verify_mbf_cert_stdlib(fixed12 + [m6], {6: 6, 5: 1}, ap_eff, c6_kills[str(m6)], {6: c6, 5: c5}, stats)
        else:
            surv6.append(m6)
    require(len(surv6) == int(closure["surv6_count"]), "fixed12 surv6_count mismatch")
    verify_mbf_cert_stdlib(fixed12, {6: 7, 5: 1}, ap_eff, closure["final_cert"], {6: surv6, 5: c5}, stats)
    stats["fixed12_mbf6_1step_closed"] += 1


def verify_p4_orb8_stdlib(rec: dict, stats: Counter) -> None:
    orbs3 = enum_3col_orbits(8, 8, 8)
    s3 = orbs3[8]
    cols3 = cols_from_3col(s3)
    require(rec["profile"] == P4_STR and int(rec["orb3_idx"]) == 8, "P4_ORB8 header mismatch")
    require(tuple(rec["sig3"]) == s3 and list(rec["cols3"]) == cols3, "P4_ORB8 sig3/cols3 mismatch")
    rem_base = {7: 8, 6: 9}
    rem_m1 = {7: 7, 6: 9}
    rem_m2 = {7: 6, 6: 9}
    surv4 = verify_stage0_stdlib(cols3, rem_base, P4_AP, rec["killed_4col_orbs"], stats)
    cur_pool7 = sorted(m for ms in surv4.values() for m in ms)
    w1_kills = rec["wave1_5col_kills"]
    require(set(w1_kills.keys()) == {str(r4) for r4 in surv4}, "P4_ORB8 Wave1 keys do not cover all Stage0 survivors")
    for r4 in sorted(surv4.keys()):
        verify_single_wave_5col_stdlib(cols3, r4, surv4[r4], cur_pool7, rem_m1, rem_m2, P4_AP, w1_kills[str(r4)], stats)


def verify_p4_orb2_stdlib(rec: dict, stats: Counter) -> None:
    orbs3 = enum_3col_orbits(8, 8, 8)
    s3 = orbs3[2]
    cols3 = cols_from_3col(s3)
    require(rec["profile"] == P4_STR and int(rec["orb3_idx"]) == 2, "P4_ORB2 header mismatch")
    require(tuple(rec["sig3"]) == s3 and list(rec["cols3"]) == cols3, "P4_ORB2 sig3/cols3 mismatch")
    rem_base = {7: 8, 6: 9}
    rem_m1 = {7: 7, 6: 9}
    rem_m2 = {7: 6, 6: 9}
    surv4 = verify_stage0_stdlib(cols3, rem_base, P4_AP, rec["killed_4col_orbs"], stats)
    pool_w1 = sorted(m for ms in surv4.values() for m in ms)
    for r4_s, wrec in sorted(rec["wave1_5col_kills"].items()):
        r4 = int(r4_s)
        require(r4 in surv4, f"P4_ORB2 Wave1 unknown r4={r4}")
        verify_single_wave_5col_stdlib(cols3, r4, surv4[r4], pool_w1, rem_m1, rem_m2, P4_AP, wrec, stats)
    for r4_s in rec["wave1_5col_kills"]:
        del surv4[int(r4_s)]

    pool_after_w1 = sorted(m for ms in surv4.values() for m in ms)
    pool6 = verify_c6_pool_sieve_stdlib(
        cols3, pool_after_w1, {7: 8, 6: 8}, P4_AP,
        rec["c6_4col_sieve_kills"], int(rec["pool6_surv_count"]), stats,
    )
    for jwave in rec["joint_iter5_waves"]:
        cur_p7 = sorted(m for ms in surv4.values() for m in ms)
        rkills = jwave["killed"]
        require(len(rkills) > 0, "Empty joint_iter5_wave in P4_ORB2")
        for r4_s, jrec in sorted(rkills.items()):
            r4 = int(r4_s)
            require(r4 in surv4, f"P4_ORB2 joint ST unknown r4={r4}")
            verify_iter_5col_joint_stdlib(cols3, r4, surv4[r4], cur_p7, pool6, rem_m1, rem_m2, P4_AP, jrec, stats)
        for r4_s in rkills:
            del surv4[int(r4_s)]
    require(len(surv4) == 0, f"P4_ORB2 still has unclosed 4-col orbits: {sorted(surv4.keys())}")


def verify_p3_orb16_stdlib(rec: dict, embedded_lrat: dict, stats: Counter) -> None:
    orbs3 = enum_3col_orbits(8, 8, 8)
    s3 = orbs3[16]
    cols16 = cols_from_3col(s3)
    require(cols16 == [16320, 15420, 13107], f"Unexpected ORB3[16] cols: {cols16}")
    require(rec["profile"] == P3_STR and int(rec["orb3_idx"]) == 16, "P3_ORB16 header mismatch")
    require(tuple(rec["sig3"]) == s3 and list(rec["cols3"]) == cols16, "P3_ORB16 sig3/cols3 mismatch")

    cf16 = [sum(1 for c in cols16 if (c & t) == t) for t in TRIPLES]
    bt16 = [TRIPLES[i] for i, v in enumerate(cf16) if v >= 2]
    c7_orb16_tight = [
        m for m in ALL_MASKS[7]
        if all((m & c).bit_count() in (2, 3, 4) for c in cols16)
        and not any((m & t) == t for t in bt16)
    ]
    orbs4_16_tight: dict[tuple[int, ...], list[int]] = {}
    for m in c7_orb16_tight:
        orbs4_16_tight.setdefault(canon4_w8887(cols16 + [m]), []).append(m)
    by_rep16 = {int(ms[0]): sorted(int(x) for x in ms) for ms in orbs4_16_tight.values()}
    core32_p2 = sorted(m for r in (4303, 12367, 1807, 3847) for m in by_rep16[r])
    require(len(core32_p2) == 32, f"Expected 32 masks in core32_p2, got {len(core32_p2)}")

    steps_t5461 = verify_c7_pure_rup_lrat_stdlib(
        [16320, 15420, 13107, 5461],
        8,
        {"7_8": [2, 3, 4], "7_7": [2, 3, 4]},
        T5461,
        embedded_lrat["fano_orb16_tight77_t5461_kmax8_pure_rup_lrat"],
    )
    steps_core32 = verify_c7_pure_rup_lrat_stdlib(
        cols16,
        5,
        {"7_8": [2, 3, 4], "7_7": [2, 3, 4]},
        core32_p2,
        embedded_lrat["fano_orb16_core32_p2_max4_pure_rup_lrat"],
    )
    stats["pure_rup_lrat_proofs"] += 2
    stats["pure_rup_lrat_add_steps"] += steps_t5461 + steps_core32

    rem_base = {7: 9, 6: 7, 5: 1}
    rem_m1 = {7: 8, 6: 7, 5: 1}
    rem_m2 = {7: 7, 6: 7, 5: 1}
    surv4 = verify_stage0_stdlib(cols16, rem_base, P3_AP, rec["killed_4col_orbs"], stats)
    for r4, ms4 in surv4.items():
        for m in ms4:
            require(all((m & c).bit_count() in (2, 3, 4) for c in cols16), f"Unexpected ov(7,8)=5 survivor {m}")

    pool_w1 = sorted(m for ms in surv4.values() for m in ms)
    for r4_s, wrec in sorted(rec["wave1_5col_kills"].items()):
        r4 = int(r4_s)
        require(r4 in surv4, f"P3_ORB16 Wave1 unknown r4={r4}")
        verify_single_wave_5col_stdlib(cols16, r4, surv4[r4], pool_w1, rem_m1, rem_m2, P3_AP, wrec, stats)
    for r4_s in rec["wave1_5col_kills"]:
        del surv4[int(r4_s)]

    pool_after_w1 = sorted(m for ms in surv4.values() for m in ms)
    pool6 = verify_c6_pool_sieve_stdlib(
        cols16, pool_after_w1, {7: 9, 6: 6, 5: 1}, P3_AP,
        rec["c6_4col_sieve_kills"], int(rec["pool6_surv_count"]), stats,
    )

    for jwave in rec["joint_iter5_waves"]:
        cur_p7 = sorted(m for ms in surv4.values() for m in ms)
        rkills = jwave["killed"]
        require(len(rkills) > 0, "Empty joint_iter5_wave in P3_ORB16")
        for r4_s, jrec in sorted(rkills.items()):
            r4 = int(r4_s)
            require(r4 in surv4, f"P3_ORB16 joint ST unknown r4={r4}")
            verify_iter_5col_joint_stdlib(cols16, r4, surv4[r4], cur_p7, pool6, rem_m1, rem_m2, P3_AP, jrec, stats)
        for r4_s in rkills:
            del surv4[int(r4_s)]

    core_non5461 = sorted(m for r, ms in surv4.items() if r not in T5461_SET for m in ms)
    require(core_non5461 == [int(x) for x in rec["core_non5461_masks"]], "core_non5461_masks mismatch")
    require(set(core_non5461).issubset(set(core32_p2)), "core_non5461_masks is not a subset of core32_p2")

    clqs16, pauts16 = enum_t5461_clqs_orb16_stdlib(cols16, P3_AP)
    branch_map = {(int(b["k_t5461"]), int(b["branch_idx"])): b for b in rec["t5461_branches"]}
    expected_total_branches = sum(len(clqs16[k]) for k in (5, 6, 7, 8))
    require(len(branch_map) == expected_total_branches and len(rec["t5461_branches"]) == expected_total_branches, "t5461_branches count mismatch")

    for k in (5, 6, 7, 8):
        rk = {7: 9 - k, 6: 7, 5: 1}
        need_core = 9 - k
        for b_idx, K in enumerate(clqs16[k]):
            require((k, b_idx) in branch_map, f"Missing T5461 branch (k={k}, b_idx={b_idx})")
            brec = branch_map[(k, b_idx)]
            require([int(x) for x in brec["K_t5461"]] == K, f"K_t5461 mismatch at (k={k}, b_idx={b_idx})")
            fixed_k = cols16 + K
            cf_k = [sum(1 for col in fixed_k if (col & t) == t) for t in TRIPLES]
            bt_k = [TRIPLES[i] for i, v in enumerate(cf_k) if v >= 2]
            compat = [
                m for m in core_non5461
                if all((m & col).bit_count() in P3_AP["7_7"] for col in K)
                and not any((m & t) == t for t in bt_k)
            ]
            require(len(compat) == int(brec["compat_count"]), f"compat_count mismatch at (k={k}, b_idx={b_idx})")
            bmode = brec["mode"]
            if bmode == "DIRECT_MBF":
                verify_mbf_cert_stdlib(fixed_k, rk, P3_AP, brec["cert"], {7: compat}, stats)
                stats["t5461_branches_closed"] += 1
                continue

            stab = get_orb16_k_stabilizer_stdlib(cols16, pauts16, K)
            if bmode == "STAB_SINGLETON_MBF6":
                require(need_core == 1, "STAB_SINGLETON_MBF6 valid only when need_core == 1")
                sing_orbs: dict[int, list[int]] = {}
                for m in compat:
                    best = min(apply_perm(m, pi) for pi in stab)
                    sing_orbs.setdefault(best, []).append(m)
                skills = brec["singleton_orb_kills"]
                require(set(skills.keys()) == {str(sr) for sr in sing_orbs}, "singleton_orb_kills coverage mismatch")
                for s_rep, s_ms in sorted(sing_orbs.items()):
                    sk = skills[str(s_rep)]
                    require(int(sk["rep"]) == s_rep and int(sk["orb_size"]) == len(s_ms), "singleton orb rep/size mismatch")
                    verify_fixed12_mbf6_sieve_stdlib(fixed_k + [s_rep], P3_AP, sk["closure"], stats)
                stats["t5461_branches_closed"] += 1
                continue

            pairs = []
            for i in range(len(compat)):
                m1 = compat[i]
                for j in range(i + 1, len(compat)):
                    m2 = compat[j]
                    if (m1 & m2).bit_count() not in P3_AP["7_7"]:
                        continue
                    inter = m1 & m2
                    if any(((inter & t) == t and cf_k[ti] >= 1) for ti, t in enumerate(TRIPLES)):
                        continue
                    pairs.append((m1, m2))
            require(len(pairs) == int(brec["total_pairs"]), f"total_pairs mismatch at (k={k}, b_idx={b_idx})")
            pair_orbs: dict[tuple[int, int], list[tuple[int, int]]] = {}
            for pr in pairs:
                best = min(tuple(sorted((apply_perm(pr[0], pi), apply_perm(pr[1], pi)))) for pi in stab)
                pair_orbs.setdefault(best, []).append(pr)

            if bmode == "STAB_PAIR_MBF6":
                require(need_core == 2, "STAB_PAIR_MBF6 valid only when need_core == 2")
                pmkills = brec["pair_mbf6_kills"]
                require(set(pmkills.keys()) == {f"{pr[0]}_{pr[1]}" for pr in pair_orbs}, "pair_mbf6_kills coverage mismatch")
                for p_rep, p_ms in sorted(pair_orbs.items()):
                    pk = pmkills[f"{p_rep[0]}_{p_rep[1]}"]
                    require([int(x) for x in pk["pair"]] == list(p_rep) and int(pk["orb_size"]) == len(p_ms), "pair_mbf6 rep/size mismatch")
                    verify_fixed12_mbf6_sieve_stdlib(fixed_k + list(p_rep), P3_AP, pk["closure"], stats)
                stats["t5461_branches_closed"] += 1
                continue

            require(bmode == "PAIR_SIEVE_AND_CLIQUE_MBF" and need_core >= 3, f"Unexpected branch mode {bmode}")
            rk_m2 = {7: need_core - 2, 6: 7, 5: 1}
            pkills = brec["pair_orb_kills"]
            for k_str in pkills:
                p0, p1 = (int(x) for x in k_str.split("_"))
                require((p0, p1) in pair_orbs, f"Unknown pair orbit {k_str}")
            surv_pairs: list[tuple[int, int]] = []
            for p_rep, p_ms in sorted(pair_orbs.items()):
                k_str = f"{p_rep[0]}_{p_rep[1]}"
                if k_str in pkills:
                    pk = pkills[k_str]
                    require([int(x) for x in pk["pair"]] == list(p_rep) and int(pk["orb_size"]) == len(p_ms), "pair_orb rep/size mismatch")
                    verify_mbf_cert_stdlib(fixed_k + list(p_rep), rk_m2, P3_AP, pk["cert"], {7: compat}, stats)
                else:
                    surv_pairs.extend(p_ms)
            require(len(surv_pairs) == int(brec["surv_pair_count"]), "surv_pair_count mismatch")

            adj_c = {m: set() for m in compat}
            for m1, m2 in surv_pairs:
                adj_c[m1].add(m2)
                adj_c[m2].add(m1)
            found_clqs: list[tuple[int, ...]] = []

            def bt_clq(cur: list[int], cands: list[int]) -> None:
                if len(cur) == need_core:
                    found_clqs.append(tuple(cur))
                    return
                need_more = need_core - len(cur)
                for idx_c, m in enumerate(cands):
                    if len(cands) - idx_c < need_more:
                        break
                    nxt_c = [x for x in cands[idx_c + 1 :] if x in adj_c[m]]
                    if len(nxt_c) >= need_more - 1:
                        bt_clq(cur + [m], nxt_c)

            bt_clq([], sorted(adj_c.keys()))
            clq_map = {tuple(int(x) for x in ck["clique"]): ck["cert"] for ck in brec["clq_kills"]}
            require(len(clq_map) == len(brec["clq_kills"]) and set(clq_map.keys()) == set(found_clqs), "Surviving clique coverage mismatch")
            for clq in found_clqs:
                verify_mbf_cert_stdlib(fixed_k + list(clq), {6: 7, 5: 1}, P3_AP, clq_map[clq], {7: []}, stats)
            stats["t5461_branches_closed"] += 1


def verify_bundle_dict(d: dict, embedded_lrat_override: dict | None = None) -> dict:
    require(isinstance(d, dict), "Bundle payload must be a dict")
    require(d.get("schema_version") == "zar14x20_w134_n8eq3_p3orb16_p4orb28_exact_farkas_v1", "Unexpected schema_version")
    require(d.get("ap_p3") == P3_AP and d.get("ap_p4") == P4_AP, "AP tables mismatch")
    closures = d.get("closures", {})
    require(set(closures.keys()) == {"P4_ORB8", "P4_ORB2", "P3_ORB16"}, "Closures keys mismatch")

    embedded_lrat = embedded_lrat_override if embedded_lrat_override is not None else d.get("embedded_orb16_pure_rup_lrat")
    require(
        isinstance(embedded_lrat, dict)
        and "fano_orb16_tight77_t5461_kmax8_pure_rup_lrat" in embedded_lrat
        and "fano_orb16_core32_p2_max4_pure_rup_lrat" in embedded_lrat,
        "Missing embedded_orb16_pure_rup_lrat proofs in self-contained bundle",
    )

    stats = Counter()
    verify_p4_orb8_stdlib(closures["P4_ORB8"], stats)
    verify_p4_orb2_stdlib(closures["P4_ORB2"], stats)
    verify_p3_orb16_stdlib(closures["P3_ORB16"], embedded_lrat, stats)

    sm = d.get("summary", {})
    require(
        sm.get("orbits_closed_this_wave") == [[P4_STR, 8], [P4_STR, 2], [P3_STR, 16]]
        and int(sm.get("open_n8eq3_pairs_before", -1)) == 6
        and int(sm.get("open_n8eq3_pairs_after", -1)) == 3
        and sm.get("remaining_open_n8eq3_pairs") == [[P3_STR, 3], [P4_STR, 3], [P4_STR, 16]],
        "Summary accounting mismatch",
    )
    return {
        "status": "ZAR14X20_W134_N8EQ3_P3ORB16_P4ORB28_VERIFIED_OK",
        "closed_pairs": [[P4_STR, 8], [P4_STR, 2], [P3_STR, 16]],
        "open_n8eq3_pairs_before": 6,
        "open_n8eq3_pairs_after": 3,
        "remaining_open_n8eq3_pairs": [[P3_STR, 3], [P4_STR, 3], [P4_STR, 16]],
        "total_farkas_certs_verified": int(stats["mbf_farkas"] + stats["stage0_venn4_farkas"]),
        "total_trivial_certs_verified": int(stats["mbf_trivial_fixed_k33"] + stats["mbf_trivial_pool_lt"] + stats["stage0_venn4_empty"]),
        "total_pure_rup_lrat_proofs_verified": int(stats["pure_rup_lrat_proofs"]),
        "total_pure_rup_lrat_add_steps": int(stats["pure_rup_lrat_add_steps"]),
        "RAT": 0,
        "derived_empty": True,
        "stats": dict(sorted(stats.items())),
    }


def verify_bundle_bytes(xz_bytes: bytes) -> dict:
    sha = hashlib.sha256(xz_bytes).hexdigest()
    raw_json = lzma.decompress(xz_bytes)
    require(36 not in raw_json, "Unexpected byte 36 in decompressed bundle JSON")
    d = json.loads(raw_json.decode("utf-8"))
    res = verify_bundle_dict(d)
    res["bundle_xz_bytes"] = len(xz_bytes)
    res["bundle_json_bytes"] = len(raw_json)
    res["bundle_sha256"] = sha
    return res


def load_xz_or_b64_bytes(bpath: Path) -> bytes:
    raw = bpath.read_bytes()
    if bpath.name.endswith(".b64"):
        return base64.b64decode(raw)
    return raw


def resolve_default_bundle_path() -> Path:
    here = Path(__file__).resolve()
    candidates = [
        here.parent / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz",
        here.parent / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz.b64",
        here.parent.parent / "data" / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz.b64",
        here.parent.parent / "data" / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz",
    ]
    for c in candidates:
        if c.is_file():
            return c
    return candidates[0]


def main() -> int:
    t0_ns = time.monotonic_ns()
    hygiene = check_self_hygiene()
    bpath = Path(sys.argv[1]) if len(sys.argv) > 1 else resolve_default_bundle_path()
    require(bpath.is_file(), f"Certificate bundle not found: {bpath.name}")
    res = verify_bundle_bytes(load_xz_or_b64_bytes(bpath))
    res["hygiene"] = hygiene
    res["elapsed_ms"] = (time.monotonic_ns() - t0_ns) // 1_000_000
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
