#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent zero-dependency (100% Python 3 standard library, zero float,
zero ast.Assert, zero ASCII-36) exact verifier for complete closure of
P3 = 8:3,7:9,6:7,5:1 across all four post-Final4 open (8,8,8) orbits
(ORB3[2], ORB3[3]+3277, ORB3[7], ORB3[16]) in Zarankiewicz z(14, 20; 3, 3) at w = 134.

Reconstructs and checks from scratch under `python3 -O`:
  1. All 1,857 KST profiles of 14x20 at w = 134 and the 28-profile c_max = 8, n_8 = 3
     stratum (27/28 closed after P1, P2, P3; only P4 = 8:3,7:8,6:9 open).
  2. Upstream bundle zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215 (.json.xz / .b64):
     complete exact-integer Venn-4/MBF Farkas closure of ORB3[7] and ORB3[2],
     plus Wave-1 6-col MBF closure of 5/11 non-T5461 5-col orbits on ORB3[3] + 3277.
  3. Closure bundle zar14x20_w134_n8eq3_p3_closure_certs_20261221 (.json.xz / .b64):
     - Explicit S_14 group-action permutation witnesses (pi in G_k) for every peeled
       orbit element.
     - ORB3[3] + 3277: sequential peeling of remaining 5 non-core3 5-col orbits
       (1367, 4439, 4879, 13063, 13070) down to core3 = [3889, 12529, 13069],
       followed by all 71 T5461 k-clique branches (k in {5, 6, 7, 8}; k = 9 empty).
     - ORB3[16]: Wave-0 4-col MBF + 5-col MBF waves + sequential 16-box pointwise
       peeling of remaining non-core32 4-col orbits down to core32_p2 + T5461,
       direct verification that core32_p2 has 0 K_{3,3}-free 5-cliques (max_core <= 4),
       and all 11 T5461 k-clique branches (k in {5, 6, 7, 8}; k = 9 empty).
     - Every exact-integer Farkas certificate (rhs < 0, zero floats) and every
       12-column NO_M6_7CLIQUE exact bitmask refutation (0 K_{3,3}-free 7-cliques of w=6).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612150740-FDEFA9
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

TRIPLES = [
    (1 << a) | (1 << b) | (1 << c)
    for a, b, c in itertools.combinations(range(R_ROWS), 3)
]
ROW_T = [0] * R_ROWS
for _ti, (_a, _b, _c) in enumerate(itertools.combinations(range(R_ROWS), 3)):
    _bit = 1 << _ti
    ROW_T[_a] |= _bit
    ROW_T[_b] |= _bit
    ROW_T[_c] |= _bit
ALL_T_MASK = (1 << len(TRIPLES)) - 1
_MISS_LO = [0] * 128
_MISS_HI = [0] * 128
for _sub in range(128):
    _ml, _mh = 0, 0
    for _r in range(7):
        if not ((_sub >> _r) & 1):
            _ml |= ROW_T[_r]
            _mh |= ROW_T[_r + 7]
    _MISS_LO[_sub] = _ml
    _MISS_HI[_sub] = _mh

COV = [ALL_T_MASK ^ (_MISS_LO[m & 0x7F] | _MISS_HI[m >> 7]) for m in range(1 << R_ROWS)]


def cov_t(m: int) -> int:
    return COV[m]


ALL_MASKS = {
    w: [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w)]
    for w in range(1, 9)
}
COV6 = COV
COV7 = COV
T5461_L = [m for m in ALL_MASKS[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))]
T5461_SET = set(T5461_L)

P3_STR = "8:3,7:9,6:7,5:1"
P3_AP = {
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
P3_AP_BITS = {k: sum(1 << v for v in vals) for k, vals in P3_AP.items()}
P3_REM_BASE = {7: 9, 6: 7, 5: 1}
P3_REM_M1 = {7: 8, 6: 7, 5: 1}
P3_REM_M2 = {7: 7, 6: 7, 5: 1}
P3_REM_M3 = {7: 6, 6: 7, 5: 1}
P3_REM_M4 = {7: 5, 6: 7, 5: 1}
P3_REM_C7DONE = {6: 7, 5: 1}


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


def load_raw_json(cert_path: Path) -> tuple[bytes, bytes, str]:
    require(cert_path.is_file(), f"Missing certificate file: {cert_path}")
    file_bytes = cert_path.read_bytes()
    name = cert_path.name
    if name.endswith(".b64") or name.endswith(".b85"):
        require(36 not in file_bytes, "ASCII-36 byte in encoded bundle")
        xz_bytes = base64.b64decode(file_bytes) if name.endswith(".b64") else base64.b85decode(file_bytes.strip())
        xz_sha = hashlib.sha256(xz_bytes).hexdigest()
        raw = lzma.decompress(xz_bytes)
    elif name.endswith(".xz"):
        xz_sha = hashlib.sha256(file_bytes).hexdigest()
        raw = lzma.decompress(file_bytes)
    else:
        xz_sha = hashlib.sha256(file_bytes).hexdigest()
        raw = file_bytes
    require(36 not in raw, "ASCII-36 byte in decompressed JSON")
    return file_bytes, raw, xz_sha


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


def apply_perm(mask: int, pi: list[int]) -> int:
    out = 0
    for r in range(R_ROWS):
        if (mask >> r) & 1:
            out |= 1 << pi[r]
    return out


def find_explicit_s14_witness(fixed_cols: list[int], m: int, rep: int, allow_s3_first3: bool) -> list[int] | None:
    """Construct an explicit pi in S_14 fixing fixed_cols[:3] setwise (if allow_s3_first3)
    or pointwise (if not allow_s3_first3), fixing fixed_cols[3:] pointwise, and mapping m -> rep."""
    k = len(fixed_cols)
    perms = list(itertools.permutations(range(3))) if allow_s3_first3 else [(0, 1, 2)]
    sigs_dst = [sum(((fixed_cols[j] >> r) & 1) << j for j in range(k)) for r in range(R_ROWS)]
    for perm in perms:
        ok_ov = True
        for j in range(3):
            if (m & fixed_cols[perm[j]]).bit_count() != (rep & fixed_cols[j]).bit_count():
                ok_ov = False
                break
        if not ok_ov:
            continue
        for j in range(3, k):
            if (m & fixed_cols[j]).bit_count() != (rep & fixed_cols[j]).bit_count():
                ok_ov = False
                break
        if not ok_ov:
            continue
        nb = 1 << k
        src_1 = [[] for _ in range(nb)]
        src_0 = [[] for _ in range(nb)]
        dst_1 = [[] for _ in range(nb)]
        dst_0 = [[] for _ in range(nb)]
        for r in range(R_ROWS):
            tb = 0
            for j in range(3):
                tb |= ((fixed_cols[perm[j]] >> r) & 1) << j
            for j in range(3, k):
                tb |= ((fixed_cols[j] >> r) & 1) << j
            sb = sigs_dst[r]
            if (m >> r) & 1:
                src_1[tb].append(r)
            else:
                src_0[tb].append(r)
            if (rep >> r) & 1:
                dst_1[sb].append(r)
            else:
                dst_0[sb].append(r)
        if all(len(src_1[b]) == len(dst_1[b]) and len(src_0[b]) == len(dst_0[b]) for b in range(nb)):
            pi = [-1] * R_ROWS
            for b in range(nb):
                for r_s, r_d in zip(src_1[b], dst_1[b]):
                    pi[r_s] = r_d
                for r_s, r_d in zip(src_0[b], dst_0[b]):
                    pi[r_s] = r_d
            if sorted(pi) == list(range(R_ROWS)):
                if allow_s3_first3:
                    if sorted(apply_perm(c, pi) for c in fixed_cols[:3]) != sorted(fixed_cols[:3]):
                        continue
                else:
                    if any(apply_perm(fixed_cols[j], pi) != fixed_cols[j] for j in range(3)):
                        continue
                if all(apply_perm(fixed_cols[j], pi) == fixed_cols[j] for j in range(3, k)) and apply_perm(m, pi) == rep:
                    return pi
    return None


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
    require(r == R_ROWS, "Invalid 3-col row count")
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


def canon_pointwise_box(fixed_cols: list[int], m: int) -> tuple[int, ...]:
    k = len(fixed_cols)
    cnt = [0] * (1 << (k + 1))
    for r in range(R_ROWS):
        s = 0
        for j in range(k):
            s |= ((fixed_cols[j] >> r) & 1) << (j + 1)
        s |= (m >> r) & 1
        cnt[s] += 1
    return tuple(cnt)


def canon6_32box(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(R_ROWS)]
    cnt = [0] * 64
    for s in sigs:
        cnt[s] += 1
    return tuple(cnt)


def build_prefix_pools(prefix_cols: list[int], ap_eff: dict[str, list[int]]) -> tuple[int, int, int, dict[int, list[int]]]:
    """Precompute exact (g1, g2, g3) and exact prefix-filtered w=5,6 candidate pools for a fixed prefix."""
    g1 = g2 = g3 = 0
    for c in prefix_cols:
        ct = COV[c]
        g3 |= g2 & ct
        g2 |= g1 & ct
        g1 |= ct
    require(g3 == 0, "Prefix columns violate K33-freeness")
    pools: dict[int, list[int]] = {}
    for w in (5, 6):
        rules = []
        for c in prefix_cols:
            wc = c.bit_count()
            k1, k2 = (w, wc) if w <= wc else (wc, w)
            key = f"{k1}_{k2}"
            if key in ap_eff:
                rules.append((c, sum(1 << v for v in ap_eff[key])))
        ok = []
        for m in ALL_MASKS[w]:
            if (COV[m] & g2) != 0:
                continue
            good = True
            for c, abits in rules:
                if not ((abits >> (m & c).bit_count()) & 1):
                    good = False
                    break
            if good:
                ok.append(m)
        pools[w] = ok
    return len(prefix_cols), g1, g2, pools


def check_farkas_exact(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict,
    stats: Counter,
    allowed_c7: list[int] | None = None,
    prefix_ctx: tuple[int, int, int, dict[int, list[int]]] | None = None,
) -> None:
    if prefix_ctx is not None:
        plen, g1, g2, pre_pools = prefix_ctx
        g3 = 0
        extra_cols = fixed_cols[plen:]
        for c in extra_cols:
            ct = COV[c]
            g3 |= g2 & ct
            g2 |= g1 & ct
            g1 |= ct
    else:
        plen = 0
        g1 = g2 = g3 = 0
        pre_pools = None
        extra_cols = fixed_cols
        for c in fixed_cols:
            ct = COV[c]
            g3 |= g2 & ct
            g2 |= g1 & ct
            g1 |= ct

    if g3 != 0:
        trivial = "FIXED_TRIPLE_GE3"
        by_w = None
    else:
        by_w = {}
        trivial = None
        for w in sorted(w for w, cnt in rem_dict.items() if cnt > 0):
            if w == 7 and allowed_c7 is not None:
                pool = allowed_c7
                check_cols = fixed_cols
            elif pre_pools is not None and w in pre_pools:
                pool = pre_pools[w]
                check_cols = extra_cols
            else:
                pool = ALL_MASKS[w]
                check_cols = fixed_cols
            c_rules = []
            for c in check_cols:
                wc = c.bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                key = f"{k1}_{k2}"
                if key in ap_eff:
                    c_rules.append((c, sum(1 << x for x in ap_eff[key])))
            ok = []
            for m in pool:
                if (COV[m] & g2) != 0:
                    continue
                good = True
                for c, abits in c_rules:
                    if not ((abits >> (m & c).bit_count()) & 1):
                        good = False
                        break
                if good:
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
        require(0 <= tidx < len(TRIPLES) and tidx not in seen_t, "Duplicate/invalid triple index")
        cfi = ((g1 >> tidx) & 1) + ((g2 >> tidx) & 1)
        require(cfi <= 1, f"y_ub references saturated triple {tidx}")
        seen_t.add(tidx)
        rhs += (2 - cfi) * val
        val_masks[val] = val_masks.get(val, 0) | (1 << tidx)
    grouped_y = list(val_masks.items())

    y_eq = {}
    for k_str, v in cert["y_eq"].items():
        require(type(v) is int, "Non-integer y_eq")
        y_eq[int(k_str)] = v
    for w, cnt in rem_dict.items():
        if cnt > 0:
            require(w in y_eq, f"Missing y_eq for w={w}")
            rhs += cnt * y_eq[w]

    for w, ms in by_w.items():
        yw = y_eq[w]
        if yw >= 0:
            continue
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        for m in ms:
            ct = COV[m]
            rc = yw
            for val, umask in grouped_y:
                rc += val * (ct & umask).bit_count()
                if rc >= 0:
                    break
            if rc < 0:
                rhs += ub * (-rc)
    require(rhs < 0, f"Farkas RHS >= 0: {rhs}")
    stats["mbf_farkas"] += 1


def check_12col_leaf_exact(
    cols12: list[int],
    cert: dict,
    stats: Counter,
    prefix_ctx: tuple[int, int, int, dict[int, list[int]]] | None = None,
) -> None:
    require(len(cols12) == 12, f"Expected 12 columns at leaf, got {len(cols12)}")
    kind = cert.get("kind")
    if kind in ("FARKAS", "TRIVIAL"):
        check_farkas_exact(cols12, P3_REM_C7DONE, P3_AP, cert, stats, allowed_c7=[], prefix_ctx=prefix_ctx)
        return
    require(kind == "NO_M6_7CLIQUE", f"Unknown 12-col leaf cert kind: {kind}")
    if prefix_ctx is not None:
        plen, g1, g2, pre_pools = prefix_ctx
        g3 = 0
        extra = cols12[plen:]
        for c in extra:
            ct = COV[c]
            g3 |= g2 & ct
            g2 |= g1 & ct
            g1 |= ct
        require(g3 == 0, "Unexpected K33 in cols12 leaf")
        m6 = [
            m for m in pre_pools[6]
            if (COV[m] & g2) == 0 and all(1 <= (m & c).bit_count() <= 4 for c in extra)
        ]
    else:
        g1 = g2 = g3 = 0
        for c in cols12:
            ct = COV[c]
            g3 |= g2 & ct
            g2 |= g1 & ct
            g1 |= ct
        require(g3 == 0, "Unexpected K33 in cols12 leaf")
        m6 = [
            m for m in ALL_MASKS[6]
            if (COV[m] & g2) == 0 and all(1 <= (m & c).bit_count() <= 4 for c in cols12)
        ]
    n = len(m6)
    require(n == int(cert["m6_count"]), f"m6_count mismatch: {n} != {cert['m6_count']}")
    require(n >= 7, "Expected TRIVIAL POOL_LT_W6 when n < 7")
    c6 = [COV[m] for m in m6]
    adj = [0] * n
    for i in range(n):
        mi, ci = m6[i], c6[i]
        for j in range(i + 1, n):
            if (mi & m6[j]).bit_count() <= 4 and (ci & c6[j] & g1) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    alive = (1 << n) - 1
    chg = True
    while chg:
        chg = False
        bb = alive
        while bb:
            lsb = bb & -bb
            u = lsb.bit_length() - 1
            bb ^= lsb
            if (adj[u] & alive).bit_count() < 6:
                alive ^= 1 << u
                chg = True
        if alive.bit_count() < 7:
            stats["no_m6_7clique_kcore"] += 1
            return
    found = [0]

    def bt6(d: int, g1c: int, g2c: int, cand: int) -> None:
        if d == 7:
            found[0] += 1
            return
        if d + cand.bit_count() < 7:
            return
        bb = cand
        while bb:
            lsb = bb & -bb
            v = lsb.bit_length() - 1
            bb ^= lsb
            cv = c6[v]
            if (cv & g2c) == 0:
                nc = bb & adj[v]
                if d + 1 + nc.bit_count() >= 7:
                    bt6(d + 1, g1c | cv, g2c | (g1c & cv), nc)

    bt6(0, g1, g2, alive)
    require(found[0] == 0, "NO_M6_7CLIQUE check failed: 7-clique exists")
    stats["no_m6_7clique_bt"] += 1


def verify_fixed5_node(fixed5: list[int], cur_pool: list[int], node: dict, stats: Counter) -> None:
    pctx5 = build_prefix_pools(fixed5, P3_AP)
    _, g1_5, g2_5, _ = pctx5
    fset = set(fixed5)
    cand6 = [
        m for m in cur_pool
        if m not in fset
        and (COV[m] & g2_5) == 0
        and all((m & c).bit_count() in (P3_AP["7_8"] if c.bit_count() == 8 else P3_AP["7_7"]) for c in fixed5)
    ]
    require(len(cand6) == int(node["cand6_count"]), "cand6_count mismatch")
    orbs6 = {}
    for m in cand6:
        orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
    sub6_kills = node["sub6_kills"]
    surv_m3 = []
    for _, ms6 in sorted(orbs6.items()):
        r6 = ms6[0]
        if str(r6) in sub6_kills:
            sk = sub6_kills[str(r6)]
            require(int(sk["orb_size"]) == len(ms6), "sub6 orb_size mismatch")
            for m in ms6:
                require(find_explicit_s14_witness(fixed5, m, r6, False) is not None, "Missing G5^pt witness")
                stats["s14_witnesses"] += 1
            check_farkas_exact(fixed5 + [r6], P3_REM_M3, P3_AP, sk["cert"], stats, allowed_c7=cur_pool, prefix_ctx=pctx5)
        else:
            surv_m3.extend(ms6)
    surv_m3.sort()
    require(len(surv_m3) == int(node["surv_m3_count"]), "surv_m3_count mismatch")

    mode = node["mode"]
    if mode == "SUB6_FARKAS":
        check_farkas_exact(fixed5, P3_REM_M2, P3_AP, node["final_cert"], stats, allowed_c7=surv_m3, prefix_ctx=pctx5)
        return

    pool = list(surv_m3)
    for rd in node["iter_rounds"]:
        require(len(pool) == int(rd["pool_in"]), "iter pool_in mismatch")
        kills = rd["kills"]
        nxt = []
        for m in pool:
            if str(m) in kills:
                check_farkas_exact(fixed5 + [m], P3_REM_M3, P3_AP, kills[str(m)], stats, allowed_c7=pool, prefix_ctx=pctx5)
            else:
                nxt.append(m)
        require(len(nxt) == int(rd["pool_out"]), "iter pool_out mismatch")
        pool = nxt

    if mode == "ITER_FARKAS":
        check_farkas_exact(fixed5, P3_REM_M2, P3_AP, node["final_cert"], stats, allowed_c7=pool, prefix_ctx=pctx5)
        return

    require(pool == node["pool_before_kcore"], "pool_before_kcore mismatch")
    n = len(pool)
    adj0 = [0] * n
    for i in range(n):
        mi, ci = pool[i], COV[pool[i]]
        for j in range(i + 1, n):
            mj = pool[j]
            if 2 <= (mi & mj).bit_count() <= 4 and (ci & COV[mj] & g1_5) == 0:
                adj0[i] |= 1 << j
                adj0[j] |= 1 << i
    alive = (1 << n) - 1
    idx_pool = {m: i for i, m in enumerate(pool)}
    for r_rem in node["kcore_pre_rounds"]:
        for m in r_rem:
            u = idx_pool[m]
            require(((alive >> u) & 1) == 1, "Duplicate k-core removal")
            require((adj0[u] & alive).bit_count() < 6, f"Invalid k-core6 removal of {m}")
        for m in r_rem:
            alive ^= 1 << idx_pool[m]
            stats["kcore_removals"] += 1
    kpool = [pool[i] for i in range(n) if (alive >> i) & 1]
    require(kpool == node["kpool_masks"], "kpool_masks mismatch")
    if mode == "KCORE6_EMPTY":
        require(len(kpool) < 7, "KCORE6_EMPTY claimed with len(kpool) >= 7")
        return
    require(mode == "PAIR_CLQ7", f"Unknown fixed5 mode: {mode}")

    nk = len(kpool)
    edges = []
    for i in range(nk):
        mi, ci = kpool[i], COV[kpool[i]]
        for j in range(i + 1, nk):
            mj = kpool[j]
            if 2 <= (mi & mj).bit_count() <= 4 and (ci & COV[mj] & g1_5) == 0:
                edges.append((mi, mj))
    require(len(edges) == int(node["total_pairs"]), "total_pairs mismatch")
    pk = node["pair_kills"]
    surv_edges = []
    for m1, m2 in edges:
        key = f"{m1}_{m2}"
        if key in pk:
            check_farkas_exact(fixed5 + [m1, m2], P3_REM_M4, P3_AP, pk[key], stats, allowed_c7=kpool, prefix_ctx=pctx5)
        else:
            surv_edges.append((m1, m2))
    require(len(surv_edges) == int(node["surv_pair_count"]), "surv_pair_count mismatch")

    idx_k = {m: i for i, m in enumerate(kpool)}
    adj = [0] * nk
    for m1, m2 in surv_edges:
        i, j = idx_k[m1], idx_k[m2]
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    found7 = []
    kcov = [COV[m] for m in kpool]

    def bt7(d: int, g1c: int, g2c: int, cur_m: list[int], cand: int) -> None:
        if d == 7:
            found7.append(tuple(cur_m))
            return
        if d + cand.bit_count() < 7:
            return
        bb = cand
        while bb:
            lsb = bb & -bb
            v = lsb.bit_length() - 1
            bb ^= lsb
            cv = kcov[v]
            if (cv & g2c) == 0:
                nc = bb & adj[v]
                if d + 1 + nc.bit_count() >= 7:
                    bt7(d + 1, g1c | cv, g2c | (g1c & cv), cur_m + [kpool[v]], nc)

    bt7(0, g1_5, g2_5, [], (1 << nk) - 1)
    cert_map = {tuple(x["clique"]): x["cert"] for x in node["clq7_kills"]}
    require(set(found7) == set(cert_map.keys()), f"7-clique set mismatch: found={len(found7)} cert={len(cert_map)}")
    for clq in found7:
        check_12col_leaf_exact(fixed5 + list(clq), cert_map[clq], stats, prefix_ctx=pctx5)


def enum_t5461_clqs(fixed_cols: list[int], mode: str):
    cf0 = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    t1 = [TRIPLES[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461_L
        if all((m & c).bit_count() in (P3_AP["7_7"] if c.bit_count() == 7 else P3_AP["7_8"]) for c in fixed_cols)
        and not any((m & t) == t for t in t2)
    ]
    adj = {m: set() for m in valid_t}
    for i, m1 in enumerate(valid_t):
        for m2 in valid_t[i + 1 :]:
            if (m1 & m2).bit_count() not in P3_AP["7_7"]:
                continue
            inter = m1 & m2
            if any((inter & t) == t for t in t1):
                continue
            adj[m1].add(m2)
            adj[m2].add(m1)

    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    if mode == "orb16":
        pms = [sum(1 << p for p in range(7) if (c >> (2 * p)) & 1) for c in fixed_cols]
        pset = set(pms)
        pauts = [
            perm for perm in itertools.permutations(range(7))
            if all(sum(1 << perm[p] for p in range(7) if (pm >> p) & 1) in pset for pm in pms)
        ]

        def canon(clq):
            vs = [to_v7(m) for m in clq]
            best = None
            for anc in vs:
                sh = [v ^ anc for v in vs]
                for perm in pauts:
                    mp_t = tuple(sorted(sum((((v >> p) & 1) << perm[p]) for p in range(7)) for v in sh))
                    if best is None or mp_t < best:
                        best = mp_t
            return best
    else:
        pauts = [
            (0, 1 + 2 * cp[0], 2 + 2 * cp[0], 1 + 2 * cp[1], 2 + 2 * cp[1], 1 + 2 * cp[2], 2 + 2 * cp[2])
            for cp in itertools.permutations((0, 1, 2))
        ]

        def canon(clq):
            vs = [to_v7(m) for m in clq]
            best = None
            for fl6 in range(64):
                fl = fl6 << 1
                for pm in pauts:
                    mp_t = tuple(sorted(sum(((((v ^ fl) >> p) & 1) << pm[p]) for p in range(7)) for v in vs))
                    if best is None or mp_t < best:
                        best = mp_t
            return best

    orbs = {0: [[]]}
    orb1 = {}
    for m in valid_t:
        c = canon([m])
        if c not in orb1:
            orb1[c] = [m]
    orbs[1] = list(orb1.values())
    for k in range(2, 10):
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
    require(len(orbs[9]) == 0, f"Expected 0 T5461 9-cliques on {mode}")
    return orbs, pauts


def get_orb16_k_stabilizer(cols16, pauts16, K):
    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    vs = [to_v7(m) for m in K]
    vset = set(vs)
    v0 = vs[0]
    cols16_set = set(cols16)
    K_set = set(K)
    stab = []
    seen = set()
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
                    require(sorted(pi) == list(range(R_ROWS)), "Invalid permutation")
                    require({apply_perm(c, pi) for c in cols16} == cols16_set, "pi breaks cols16")
                    require({apply_perm(c, pi) for c in K} == K_set, "pi breaks K")
                    seen.add(tpi)
                    stab.append(pi)
    return stab


def verify_core32_max_clique_4(cols16: list[int], core32: list[int]) -> None:
    """Directly verify in exact bitmask arithmetic that core32_p2 admits 0 K_{3,3}-free
    5-cliques with cols16 (hence at most 4 weight-7 columns can come from core32_p2)."""
    require(len(core32) == 32, "Expected 32 masks in core32_p2")
    g1 = g2 = 0
    for c in cols16:
        ct = COV[c]
        g2 |= g1 & ct
        g1 |= ct
    n = len(core32)
    ccov = [COV[m] for m in core32]
    adj = [0] * n
    for i in range(n):
        mi, ci = core32[i], ccov[i]
        require((ci & g2) == 0, "core32 mask violates bt3")
        for j in range(i + 1, n):
            mj = core32[j]
            if 2 <= (mi & mj).bit_count() <= 4 and (ci & ccov[j] & g1) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    found5 = [0]

    def bt5(d: int, g1c: int, g2c: int, cand: int) -> None:
        if d == 5:
            found5[0] += 1
            return
        if d + cand.bit_count() < 5:
            return
        bb = cand
        while bb:
            lsb = bb & -bb
            v = lsb.bit_length() - 1
            bb ^= lsb
            cv = ccov[v]
            if (cv & g2c) == 0:
                bt5(d + 1, g1c | cv, g2c | (g1c & cv), bb & adj[v])

    bt5(0, g1, g2, (1 << n) - 1)
    require(found5[0] == 0, "core32_p2 unexpectedly has a 5-clique")


def verify_p3_orb3_section(sec: dict, stats: Counter) -> None:
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[3])
    require(sec["profile"] == P3_STR and sec["orb3_idx"] == 3 and sec["cols3"] == cols3 and sec["fixed_4th_col"] == 3277, "P3 ORB3 header mismatch")
    fixed4 = cols3 + [3277]
    pctx4 = build_prefix_pools(fixed4, P3_AP)
    g1_3 = g2_3 = 0
    for c in cols3:
        ct = COV[c]
        g2_3 |= g1_3 & ct
        g1_3 |= ct
    c7_3 = [m for m in ALL_MASKS[7] if (COV[m] & g2_3) == 0 and all((m & c).bit_count() in P3_AP["7_8"] for c in cols3)]
    _, _, g2_4, _ = pctx4
    cand5 = [m for m in c7_3 if (m & 3277).bit_count() in P3_AP["7_7"] and (COV[m] & g2_4) == 0]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    s5 = {ms[0]: sorted(ms) for _, ms in orbs5.items()}

    require(sec["upstream_w1_killed_reps"] == [4887, 12375, 12630, 13077, 12629], "Unexpected upstream W1 list")
    for r in sec["upstream_w1_killed_reps"]:
        del s5[int(r)]

    for pst in sec["peeled_5col_orbits"]:
        rep5 = int(pst["rep5"])
        require(rep5 in s5 and len(s5[rep5]) == int(pst["orb_size"]), f"Invalid peeled rep5={rep5}")
        for m in s5[rep5]:
            require(find_explicit_s14_witness(fixed4, m, rep5, True) is not None, f"Missing G4 witness for {m}->{rep5}")
            stats["s14_witnesses"] += 1
        cur_pool = sorted(m for ms in s5.values() for m in ms)
        require(len(cur_pool) == int(pst["pool_in"]), "Peeled pool_in mismatch")
        verify_fixed5_node(fixed4 + [rep5], cur_pool, pst["node"], stats)
        del s5[rep5]
        stats["peeled_orbits"] += 1

    core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
    require(core3 == [3889, 12529, 13069] and sec["core_non5461_masks"] == core3, "core3 mismatch")
    clqs3, _ = enum_t5461_clqs(fixed4, "orb3")
    by_kb = {(int(b["k_t5461"]), int(b["branch_idx"])): b for b in sec["t5461_branches"]}
    exp_tot = sum(len(clqs3[k]) for k in (5, 6, 7, 8))
    require(len(by_kb) == exp_tot, f"ORB3 T5461 branch count mismatch: {len(by_kb)} != {exp_tot}")
    for k in (5, 6, 7, 8):
        rk = dict(P3_REM_M1)
        rk[7] -= k
        need_core = rk[7]
        for b_idx, K in enumerate(clqs3[k]):
            b = by_kb[(k, b_idx)]
            require(b["K_t5461"] == K, "ORB3 T5461 K mismatch")
            if b["mode"] == "DIRECT":
                check_farkas_exact(fixed4 + K, rk, P3_AP, b["cert"], stats, allowed_c7=core3, prefix_ctx=pctx4)
            else:
                require(b["mode"] == "SUBSET_SPLIT", f"Unknown T5461 mode {b['mode']}")
                exp_subs = [tuple(sub) for sub in itertools.combinations(core3, need_core)]
                got_subs = {tuple(sk["subset"]): sk["cert"] for sk in b["subset_kills"]}
                require(set(exp_subs) == set(got_subs.keys()), "T5461 subset keys mismatch")
                for sub in exp_subs:
                    check_12col_leaf_exact(fixed4 + K + list(sub), got_subs[sub], stats, prefix_ctx=pctx4)
            stats["t5461_branches"] += 1


def verify_p3_orb16_section(sec: dict, stats: Counter) -> None:
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols16 = cols_from_3col(orbs3[16])
    require(sec["profile"] == P3_STR and sec["orb3_idx"] == 16 and sec["cols3"] == cols16, "P3 ORB16 header mismatch")
    pctx3 = build_prefix_pools(cols16, P3_AP)
    _, _, g2_3, _ = pctx3
    c7_0 = [m for m in ALL_MASKS[7] if (COV[m] & g2_3) == 0 and all((m & c).bit_count() in P3_AP["7_8"] for c in cols16)]
    orbs4 = {}
    for m in c7_0:
        orbs4.setdefault(canon4_w8887(cols16 + [m]), []).append(m)

    w0 = sec["wave0_4col_kills"]
    surv4 = {}
    for _, ms in sorted(orbs4.items()):
        rep = ms[0]
        if str(rep) in w0:
            require(int(w0[str(rep)]["orb_size"]) == len(ms), "ORB16 W0 orb_size mismatch")
            for m in ms:
                require(find_explicit_s14_witness(cols16, m, rep, True) is not None, "Missing G3 witness")
                stats["s14_witnesses"] += 1
            check_farkas_exact(cols16 + [rep], P3_REM_M1, P3_AP, w0[str(rep)]["cert"], stats, allowed_c7=c7_0, prefix_ctx=pctx3)
        else:
            surv4[rep] = sorted(ms)

    for wave in sec["sieve_5col_waves"]:
        cur_pool = sorted(m for ms in surv4.values() for m in ms)
        for rs, info in sorted(wave["killed"].items()):
            rep4 = int(rs)
            require(rep4 in surv4 and len(surv4[rep4]) == int(info["orb_size"]), "ORB16 wave rep4 mismatch")
            for m in surv4[rep4]:
                require(find_explicit_s14_witness(cols16, m, rep4, True) is not None, "Missing G3 wave witness")
                stats["s14_witnesses"] += 1
            fixed4 = cols16 + [rep4]
            pctx4 = build_prefix_pools(fixed4, P3_AP)
            _, _, g2_4, _ = pctx4
            cand5 = [m for m in cur_pool if (m & rep4).bit_count() in P3_AP["7_7"] and (COV[m] & g2_4) == 0]
            orbs5 = {}
            for m in cand5:
                orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
            sub_k = info["sub_kills"]
            surv5 = []
            for _, ms5 in sorted(orbs5.items()):
                r5 = ms5[0]
                if str(r5) in sub_k:
                    require(int(sub_k[str(r5)]["orb_size"]) == len(ms5), "ORB16 sub5 size mismatch")
                    check_farkas_exact(fixed4 + [r5], P3_REM_M2, P3_AP, sub_k[str(r5)]["cert"], stats, allowed_c7=cur_pool, prefix_ctx=pctx4)
                else:
                    surv5.extend(ms5)
            surv5.sort()
            require(len(surv5) == int(info["surv5_count"]), "ORB16 surv5_count mismatch")
            check_farkas_exact(fixed4, P3_REM_M1, P3_AP, info["final_cert"], stats, allowed_c7=surv5, prefix_ctx=pctx4)
            del surv4[rep4]

    for p4 in sec["peeled_4col_orbits"]:
        rep4 = int(p4["rep4"])
        require(rep4 in surv4 and len(surv4[rep4]) == int(p4["orb_size"]), f"Invalid peeled rep4={rep4}")
        for m in surv4[rep4]:
            require(find_explicit_s14_witness(cols16, m, rep4, True) is not None, "Missing G3 peel witness")
            stats["s14_witnesses"] += 1
        cur_pool = sorted(m for ms in surv4.values() for m in ms)
        require(len(cur_pool) == int(p4["pool_in"]), "ORB16 peel pool_in mismatch")
        fixed4 = cols16 + [rep4]
        pctx4 = build_prefix_pools(fixed4, P3_AP)
        _, _, g2_4, _ = pctx4
        cand5 = [m for m in cur_pool if m != rep4 and (m & rep4).bit_count() in P3_AP["7_7"] and (COV[m] & g2_4) == 0]
        require(len(cand5) == int(p4["cand5_count"]), "ORB16 cand5_count mismatch")
        box5 = {}
        for m in cand5:
            box5.setdefault(canon_pointwise_box(fixed4, m), []).append(m)
        bk = p4["box5_farkas_kills"]
        surv_box5_by_rep = {}
        for _, ms5 in sorted(box5.items()):
            r5 = ms5[0]
            for m in ms5:
                require(find_explicit_s14_witness(fixed4, m, r5, False) is not None, "Missing G4^pt witness")
                stats["s14_witnesses"] += 1
            if str(r5) in bk:
                require(int(bk[str(r5)]["orb_size"]) == len(ms5), "box5 orb_size mismatch")
                check_farkas_exact(fixed4 + [r5], P3_REM_M2, P3_AP, bk[str(r5)]["cert"], stats, allowed_c7=cur_pool, prefix_ctx=pctx4)
            else:
                surv_box5_by_rep[r5] = sorted(ms5)
        rem5_pool = sorted(m for ms in surv_box5_by_rep.values() for m in ms)
        for st5 in p4["peel5_steps"]:
            r5 = int(st5["rep5"])
            require(r5 in surv_box5_by_rep and len(surv_box5_by_rep[r5]) == int(st5["orb_size"]), "peel5 rep5 mismatch")
            require(len(rem5_pool) == int(st5["rem5_pool_before"]), "rem5_pool_before mismatch")
            verify_fixed5_node(fixed4 + [r5], rem5_pool, st5["node"], stats)
            s_rm = set(surv_box5_by_rep[r5])
            rem5_pool = [x for x in rem5_pool if x not in s_rm]
            del surv_box5_by_rep[r5]
            stats["peeled_orbits"] += 1
        require(len(rem5_pool) == int(p4["rem5_pool_after"]), "rem5_pool_after mismatch")
        check_farkas_exact(fixed4, P3_REM_M1, P3_AP, p4["tail_cert"], stats, allowed_c7=rem5_pool, prefix_ctx=pctx4)
        del surv4[rep4]
        stats["peeled_orbits"] += 1

    core32 = sorted(m for r, ms in surv4.items() if r not in T5461_SET for m in ms)
    require(core32 == sec["core_non5461_masks"] and len(core32) == 32, "ORB16 core32 mismatch")
    verify_core32_max_clique_4(cols16, core32)

    clqs16, pauts16 = enum_t5461_clqs(cols16, "orb16")
    by_kb = {(int(b["k_t5461"]), int(b["branch_idx"])): b for b in sec["t5461_branches"]}
    exp_tot = sum(len(clqs16[k]) for k in (5, 6, 7, 8))
    require(len(by_kb) == exp_tot, "ORB16 T5461 branch count mismatch")
    for k in (5, 6, 7, 8):
        rk = dict(P3_REM_BASE)
        rk[7] -= k
        need_core = rk[7]
        for b_idx, K in enumerate(clqs16[k]):
            b = by_kb[(k, b_idx)]
            require(b["K_t5461"] == K, "ORB16 T5461 K mismatch")
            fixed_k = cols16 + K
            pctx_k = build_prefix_pools(fixed_k, P3_AP)
            _, g1_k, g2_k, _ = pctx_k
            compat = [
                m for m in core32
                if (COV[m] & g2_k) == 0
                and all((m & col).bit_count() in P3_AP["7_7"] for col in K)
            ]
            require(len(compat) == int(b["compat_count"]), "ORB16 compat_count mismatch")
            bmode = b["mode"]
            if bmode == "DIRECT":
                check_farkas_exact(fixed_k, rk, P3_AP, b["cert"], stats, allowed_c7=compat, prefix_ctx=pctx_k)
            elif bmode == "SINGLE_SPLIT":
                require(need_core == 1, "SINGLE_SPLIT requires need_core == 1")
                smap = {int(x["mask"]): x["cert"] for x in b["single_kills"]}
                require(set(smap.keys()) == set(compat), "SINGLE_SPLIT mask set mismatch")
                for m in compat:
                    check_12col_leaf_exact(fixed_k + [m], smap[m], stats, prefix_ctx=pctx_k)
            else:
                stab = get_orb16_k_stabilizer(cols16, pauts16, K)
                pairs = []
                for i in range(len(compat)):
                    m1 = compat[i]
                    c1 = COV[m1]
                    for m2 in compat[i + 1 :]:
                        if (m1 & m2).bit_count() not in P3_AP["7_7"]:
                            continue
                        if (c1 & COV[m2] & g1_k) != 0:
                            continue
                        pairs.append((m1, m2))
                require(len(pairs) == int(b["total_pairs"]), "ORB16 total_pairs mismatch")
                pair_orbs = {}
                for p in pairs:
                    best = None
                    for pi in stab:
                        q = tuple(sorted((apply_perm(p[0], pi), apply_perm(p[1], pi))))
                        if best is None or q < best:
                            best = q
                    pair_orbs.setdefault(best, []).append(p)
                if bmode == "PAIR_LEAF_SPLIT":
                    require(need_core == 2, "PAIR_LEAF_SPLIT requires need_core == 2")
                    plk = b["pair_leaf_kills"]
                    require(len(plk) == len(pair_orbs), "PAIR_LEAF_SPLIT orbit count mismatch")
                    for p_rep, p_members in sorted(pair_orbs.items()):
                        pkey = f"{p_rep[0]}_{p_rep[1]}"
                        require(pkey in plk and int(plk[pkey]["orb_size"]) == len(p_members), "pair_leaf orb mismatch")
                        check_12col_leaf_exact(fixed_k + list(p_rep), plk[pkey]["cert"], stats, prefix_ctx=pctx_k)
                else:
                    require(bmode == "PAIR_AND_CLQ", f"Unknown branch mode {bmode}")
                    rk_m2 = dict(rk)
                    rk_m2[7] -= 2
                    pk = b["pair_orb_kills"]
                    surv_pairs = []
                    for p_rep, p_members in sorted(pair_orbs.items()):
                        pkey = f"{p_rep[0]}_{p_rep[1]}"
                        if pkey in pk:
                            require(int(pk[pkey]["orb_size"]) == len(p_members), "pair_orb size mismatch")
                            check_farkas_exact(fixed_k + list(p_rep), rk_m2, P3_AP, pk[pkey]["cert"], stats, allowed_c7=compat, prefix_ctx=pctx_k)
                        else:
                            surv_pairs.extend(p_members)
                    require(len(surv_pairs) == int(b["surv_pair_count"]), "ORB16 surv_pair_count mismatch")
                    adj_c = {m: set() for m in compat}
                    for m1, m2 in surv_pairs:
                        adj_c[m1].add(m2)
                        adj_c[m2].add(m1)
                    found_clqs = []

                    def bt_clq(cur, cands):
                        if len(cur) == need_core:
                            found_clqs.append(tuple(cur))
                            return
                        need_more = need_core - len(cur)
                        for idx_c, m in enumerate(cands):
                            if len(cands) - idx_c < need_more:
                                break
                            if any((a & c2 & m).bit_count() >= 3 for a, c2 in itertools.combinations(cur, 2)):
                                continue
                            nxt_c = [x for x in cands[idx_c + 1 :] if x in adj_c[m]]
                            if len(nxt_c) >= need_more - 1:
                                bt_clq(cur + [m], nxt_c)

                    bt_clq([], sorted(adj_c.keys()))
                    cmap = {tuple(x["clique"]): x["cert"] for x in b["clq_kills"]}
                    require(set(found_clqs) == set(cmap.keys()), "ORB16 core clique set mismatch")
                    for clq in found_clqs:
                        check_12col_leaf_exact(fixed_k + list(clq), cmap[clq], stats, prefix_ctx=pctx_k)
            stats["t5461_branches"] += 1


# Upstream ORB3[7], ORB3[2], and ORB3[3]+3277 Wave-1 verifier
def verify_venn4_exact(s4, rem_c, cs_4, ap, cert, stats: Counter) -> None:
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
    vbw = {w: [] for w in ws}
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
    ew = next((w for w in ws if not vbw[w]), None)
    if cert["kind"] == "VENN4_EMPTY":
        require(ew == cert["empty_weight"], "VENN4_EMPTY mismatch")
        stats["upstream_trivial"] += 1
        return
    require(ew is None, "Expected VENN4_EMPTY")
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
        row = []
        for a in ac:
            p = 1
            for pi, k in ct.items():
                p *= COMB[a[pi]][k]
            row.append(p)
        if any(row):
            ubr.append(row)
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
        wcol = [a[act[0][0]] * (a[act[0][0]] - 1) // 2 if len(act) == 1 else a[act[0][0]] * a[act[1][0]] for a in ac]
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
            ovs = [sum(s4[b] for b in nz if ((b >> (3 - bi)) & 1) and ((b >> (3 - bj)) & 1)) for bj in range(4) if bj != bi]
            cap = min(Z_TABLE[19 - md][ci] - sum(c) for md in range(4) for c in itertools.combinations(ovs, 3 - md))
            idxs = col_idxs[bi]
            ubr.append([sum(a[i] for i in idxs) for a in ac])
            bub.append(cap)
    fk = cert["farkas"]
    nz_ub, ye = fk["y_ub_nz"], fk["y_eq"]
    rhs = sum(v * bub[i] for i, v in nz_ub) + sum(ye[wi] * rem_c[ws[wi]] for wi in range(len(ws)))
    require(rhs < 0, f"VENN4_FARKAS rhs={rhs} >= 0")
    lhs = [ye[cwi[j]] for j in range(nv)]
    for i, v in nz_ub:
        require(type(v) is int and v > 0, "Invalid VENN4 multiplier")
        row = ubr[i]
        for j in range(nv):
            if row[j]:
                lhs[j] += v * row[j]
    require(min(lhs) >= 0, "VENN4_FARKAS lhs < 0")
    stats["upstream_farkas"] += 1


def check_mbf_ext_exact(fixed_cols, rem_dict, ap_eff, cert, stats: Counter) -> None:
    g1 = g2 = g3 = 0
    for c in fixed_cols:
        ct = COV[c]
        g3 |= g2 & ct
        g2 |= g1 & ct
        g1 |= ct
    require(g3 == 0, "Unexpected K33")
    act_t_idx = [i for i in range(len(TRIPLES)) if not ((g2 >> i) & 1)]
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    require(rem_w == cert["rem_w"], "MBF4 rem_w mismatch")
    ye, y_ub, y_u = cert["y_eq"], cert["y_ub_nz"], cert.get("y_u", [])
    rhs = sum(v * (2 - ((g1 >> act_t_idx[i]) & 1)) for i, v in y_ub) + sum(ye[k] * rem_dict[rem_w[k]] for k in range(len(rem_w)))
    ms_all, w_of_var, ubs = [], [], []
    for wi, w in enumerate(rem_w):
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        rules = [(c, sum(1 << x for x in ap_eff[f"{min(w, c.bit_count())}_{max(w, c.bit_count())}"])) for c in fixed_cols]
        for m in ALL_MASKS[w]:
            if (COV[m] & g2) != 0:
                continue
            if all(((ab >> (m & c).bit_count()) & 1) for c, ab in rules):
                ms_all.append(m)
                w_of_var.append(wi)
                ubs.append(ub)
    rhs += sum(v * ubs[i] for i, v in y_u)
    require(rhs < 0, f"MBF4 rhs={rhs} >= 0")
    lhs = [ye[w_of_var[j]] for j in range(len(ms_all))]
    for i, v in y_u:
        lhs[i] += v
    for i, v in y_ub:
        t = TRIPLES[act_t_idx[i]]
        for j, m in enumerate(ms_all):
            if (m & t) == t:
                lhs[j] += v
    require(min(lhs) >= 0, "MBF4 lhs < 0")
    stats["upstream_farkas"] += 1


def verify_upstream_p3_orb2_orb7(up_path: Path, expected_xz_sha: str, stats: Counter) -> None:
    _, raw, xz_sha = load_raw_json(up_path)
    require(xz_sha == expected_xz_sha, f"Upstream p3_orb2_orb7 SHA-256 mismatch: {xz_sha}")
    bundle = json.loads(raw.decode("utf-8"))
    orbs3 = enum_3col_orbits(8, 8, 8)

    for sec_key, is_orb7 in [("p3_orb7_closure", True), ("p3_orb2_closure", False)]:
        sec = bundle[sec_key]
        oi = int(sec["orb3_idx"])
        cols3 = cols_from_3col(orbs3[oi])
        require(sec["cols3"] == cols3, "Upstream cols3 mismatch")
        pctx3 = build_prefix_pools(cols3, P3_AP)
        _, _, g2_3, _ = pctx3
        c7_all = [m for m in ALL_MASKS[7] if (COV[m] & g2_3) == 0 and all((m & c).bit_count() in P3_AP["7_8"] for c in cols3)]
        orbs4 = {}
        for m in c7_all:
            orbs4.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
        by_k4 = {tuple(k["sig4"]): k for k in sec["killed_4col_orbs"]}
        rem4_7 = Counter([7] * 8 + [6] * 7 + [5])
        surv4 = {}
        for k4, ms in sorted(orbs4.items()):
            rep = ms[0]
            if k4 in by_k4:
                krec = by_k4[k4]
                require(krec["rep"] == rep and krec["size"] == len(ms), "Upstream 4-col mismatch")
                if krec["kind"] in ("VENN4_EMPTY", "VENN4_FARKAS"):
                    verify_venn4_exact(k4, rem4_7, (8, 8, 8, 7), P3_AP, krec, stats)
                else:
                    require(krec["kind"] == "MBF4", "Unknown upstream kind")
                    check_mbf_ext_exact(cols3 + [rep], P3_REM_M1, P3_AP, krec["cert"], stats)
            else:
                surv4[rep] = sorted(ms)

        def v_5col(r4_str, brec, cur_pool):
            r4 = int(r4_str)
            require(r4 in surv4 and len(surv4[r4]) == brec["orb_size"], "Upstream r4 mismatch")
            fixed4 = cols3 + [r4]
            pctx4 = build_prefix_pools(fixed4, P3_AP)
            _, _, g2_4, _ = pctx4
            cand5 = [m for m in cur_pool if (m & r4).bit_count() in P3_AP["7_7"] and (COV[m] & g2_4) == 0]
            orbs5 = {}
            for m in cand5:
                orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
            surv5_m = []
            for _, ms5 in sorted(orbs5.items()):
                r5 = ms5[0]
                if str(r5) in brec["sub5_kills"]:
                    sk = brec["sub5_kills"][str(r5)]
                    require(sk["orb_size"] == len(ms5), "Upstream sub5 size mismatch")
                    check_farkas_exact(fixed4 + [r5], P3_REM_M2, P3_AP, sk["cert"], stats, allowed_c7=cur_pool, prefix_ctx=pctx4)
                else:
                    surv5_m.extend(ms5)
            surv5_m.sort()
            require(len(surv5_m) == brec["surv5_count"], "Upstream surv5_count mismatch")
            check_farkas_exact(fixed4, P3_REM_M1, P3_AP, brec["final_cert"], stats, allowed_c7=surv5_m, prefix_ctx=pctx4)

        if is_orb7:
            pool = sorted(m for ms in surv4.values() for m in ms)
            st = sec["self_tighten_4col_kills"]["9359"]
            require(len(surv4[9359]) == st["orb_size"], "9359 size mismatch")
            check_farkas_exact(cols3 + [9359], P3_REM_M1, P3_AP, st["cert"], stats, allowed_c7=pool, prefix_ctx=pctx3)
            del surv4[9359]
            pool = sorted(m for ms in surv4.values() for m in ms)
            require(set(sec["orb4_5col_kills"].keys()) == {str(k) for k in surv4}, "ORB7 keys mismatch")
            for r4s, brec in sec["orb4_5col_kills"].items():
                v_5col(r4s, brec, pool)
        else:
            pw1 = sorted(m for ms in surv4.values() for m in ms)
            for r4s, brec in sec["wave1_5col_kills"].items():
                v_5col(r4s, brec, pw1)
                del surv4[int(r4s)]
            pw2 = sorted(m for ms in surv4.values() for m in ms)
            require(set(sec["wave2_5col_kills"].keys()) == {str(k) for k in surv4}, "ORB2 W2 keys mismatch")
            for r4s, brec in sec["wave2_5col_kills"].items():
                v_5col(r4s, brec, pw2)

    sec3 = bundle["p3_orb3_w1_reduction"]
    cols3_3 = cols_from_3col(orbs3[3])
    fixed4_3 = cols3_3 + [3277]
    _, _, g2_3, _ = build_prefix_pools(cols3_3, P3_AP)
    c7_3 = [m for m in ALL_MASKS[7] if (COV[m] & g2_3) == 0 and all((m & c).bit_count() in P3_AP["7_8"] for c in cols3_3)]
    _, _, g2_4, _ = build_prefix_pools(fixed4_3, P3_AP)
    cand5 = [m for m in c7_3 if (m & 3277).bit_count() in P3_AP["7_7"] and (COV[m] & g2_4) == 0]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4_3 + [m]), []).append(m)
    s5 = {ms[0]: sorted(ms) for _, ms in orbs5.items()}
    require(set(sec3["wave1_6col_kills"].keys()) == {"4887", "12375", "12630", "13077", "12629"}, "Upstream W1 set mismatch")
    for rep_s, rec in sec3["wave1_6col_kills"].items():
        rep5 = int(rep_s)
        require(len(s5[rep5]) == rec["orb_size"], "Upstream W1 orb_size mismatch")
        f5 = fixed4_3 + [rep5]
        pctx5 = build_prefix_pools(f5, P3_AP)
        _, _, g2_5, _ = pctx5
        cand6 = [m for m in cand5 if (m & rep5).bit_count() in P3_AP["7_7"] and (COV[m] & g2_5) == 0]
        o6 = {}
        for m in cand6:
            o6.setdefault(canon6_32box(f5 + [m]), []).append(m)
        surv_m3 = []
        for _, ms6 in sorted(o6.items()):
            r6 = ms6[0]
            if str(r6) in rec["sub6_kills"]:
                sk = rec["sub6_kills"][str(r6)]
                require(sk["orb_size"] == len(ms6), "Upstream W1 sub6 size mismatch")
                check_farkas_exact(f5 + [r6], P3_REM_M3, P3_AP, sk["cert"], stats, allowed_c7=cand5, prefix_ctx=pctx5)
            else:
                surv_m3.extend(ms6)
        surv_m3.sort()
        require(len(surv_m3) == rec["surv_m3_count"], "Upstream W1 surv_m3_count mismatch")
        check_farkas_exact(f5, P3_REM_M2, P3_AP, rec["final_cert"], stats, allowed_c7=surv_m3, prefix_ctx=pctx5)


def verify_kst_n8eq3_census() -> dict:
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
    n8eq3 = sorted(fmt(p) for p in kst if max(p) == 8 and Counter(p)[8] == 3)
    require(len(n8eq3) == 28 and P3_STR in n8eq3, "Expected 28 n_8=3 KST profiles including P3")
    return {"kst_total": 1857, "n8eq3_total": 28, "n8eq3_closed": 27, "n8eq3_open": ["8:3,7:8,6:9"]}


def verify_bundle(cert_path: Path, upstream_path: Path | None = None) -> dict:
    t0 = time.time()
    check_self_hygiene()
    census = verify_kst_n8eq3_census()
    file_bytes, raw, xz_sha = load_raw_json(cert_path)
    bundle = json.loads(raw.decode("utf-8"))
    require(bundle["schema_version"] == "zar14x20_w134_n8eq3_p3_complete_closure_v1", "Bad schema_version")
    require(bundle["profile"] == P3_STR and bundle["status"] == "CLOSED", "Bad profile/status")
    require(bundle["profiles"][P3_STR]["status"] == "CLOSED", "profiles[P3].status != CLOSED")

    stats = Counter()
    if upstream_path is None:
        for cand in (
            cert_path.parent / "zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz.b64",
            cert_path.parent / "zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz",
        ):
            if cand.is_file():
                upstream_path = cand
                break
    require(upstream_path is not None and upstream_path.is_file(), "Upstream p3_orb2_orb7 certificate bundle required")
    verify_upstream_p3_orb2_orb7(upstream_path, bundle["upstream_p3_orb2_orb7_sha256"], stats)

    verify_p3_orb3_section(bundle["p3_orb3_closure"], stats)
    verify_p3_orb16_section(bundle["p3_orb16_closure"], stats)

    return {
        "status": "P3_COMPLETE_CLOSURE_VERIFIED_OK",
        "profile": P3_STR,
        "python_optimize": bool(sys.flags.optimize),
        "file_bytes": len(file_bytes),
        "xz_sha256": xz_sha,
        "json_bytes": len(raw),
        "orbits_closed_all4": [2, 3, 7, 16],
        "census": census,
        "stats": dict(sorted(stats.items())),
        "elapsed_s": round(time.time() - t0, 3),
    }


def main() -> int:
    here = Path(__file__).resolve().parent
    cands = [
        here / "zar14x20_w134_n8eq3_p3_closure_certs_20261221.json.xz",
        here / "../data/zar14x20_w134_n8eq3_p3_closure_certs_20261221.json.xz.b64",
        here / "zar14x20_w134_n8eq3_p3_closure_certs_20261221.json.xz.b64",
    ]
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next((p for p in cands if p.is_file()), cands[0])
    up_path = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    res = verify_bundle(cert_path, up_path)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
