#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent 100% Python-stdlib, zero-float, zero-assert verifier for:
  Zarankiewicz 14x20 (w = 134) P2 = 8:3,7:10,6:5,5:2 on ORB3[3]
  (completing 100% closure of P2 and 100% closure of n_8 >= 3, n_7 >= 10).

Properties:
  - 100% Python 3 standard library (verified via AST self-check)
  - 100% arbitrary-precision integer arithmetic (zero floats)
  - Zero ast.Assert nodes (python3 -O safe via require())
  - Zero ASCII-36 bytes
  - Supports both .json.xz and UTF-8 .json (xz_b64 + xz_sha256 envelope)
"""

from __future__ import annotations

import ast
import base64
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import sys
import time
from typing import Any

R_ROWS = 14
TRIPLES = [
    (1 << a) | (1 << b) | (1 << c)
    for a, b, c in itertools.combinations(range(R_ROWS), 3)
]
ALL_MASKS = {
    w: [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w)]
    for w in range(1, 9)
}
T5461_L = [m for m in ALL_MASKS[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))]
T5461_SET = set(T5461_L)

AP_TIGHT = {
    "5_5": frozenset([0, 1, 2, 3, 4]),
    "5_6": frozenset([0, 1, 2, 3, 4]),
    "5_7": frozenset([0, 1, 2, 3, 4]),
    "5_8": frozenset([1, 2, 3, 4]),
    "6_6": frozenset([0, 1, 2, 3, 4]),
    "6_7": frozenset([1, 2, 3, 4]),
    "6_8": frozenset([1, 2, 3, 4]),
    "7_7": frozenset([2, 3, 4]),
    "7_8": frozenset([2, 3, 4]),
    "8_8": frozenset([3, 4]),
}


class VerificationError(RuntimeError):
    """Raised whenever any integrity, orbit, or Farkas check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def self_hygiene_check() -> dict[str, Any]:
    self_path = Path(__file__).resolve()
    raw = self_path.read_bytes()
    require(36 not in raw, "ASCII-36 byte found in verifier source")
    tree = ast.parse(raw.decode("utf-8"))
    n_assert = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
    require(n_assert == 0, f"ast.Assert found in verifier source: {n_assert}")
    non_stdlib = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for alias in n.names:
                top = alias.name.split(".")[0]
                if top not in sys.stdlib_module_names:
                    non_stdlib.append(top)
        elif isinstance(n, ast.ImportFrom):
            top = (n.module or "").split(".")[0]
            if n.level != 0 or top not in sys.stdlib_module_names:
                non_stdlib.append(top)
    require(len(non_stdlib) == 0, f"Non-stdlib imports found: {non_stdlib}")
    return {
        "file": self_path.name,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "ascii_36_bytes": 0,
        "ast_assert_nodes": 0,
        "non_stdlib_imports": [],
    }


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
    return cols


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
    require(best is not None, "canon5_s3 failed")
    return best


def canon6_32box(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(R_ROWS)]
    cnt = [0] * 64
    for s in sigs:
        cnt[s] += 1
    return tuple(cnt)


def canon7_pair(fixed5: list[int], m1: int, m2: int) -> tuple[int, ...]:
    s_a, s_b = [], []
    for r in range(R_ROWS):
        base = sum(((fixed5[j] >> r) & 1) << j for j in range(5))
        b1, b2 = (m1 >> r) & 1, (m2 >> r) & 1
        s_a.append((base << 2) | (b1 << 1) | b2)
        s_b.append((base << 2) | (b2 << 1) | b1)
    s_a.sort()
    s_b.sort()
    return tuple(s_a) if s_a <= s_b else tuple(s_b)


def valid_masks_exact(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    allowed_c7: list[int] | None = None,
) -> tuple[list[int], dict[int, list[int]] | None, str | None]:
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    if max(cf) >= 3:
        return cf, None, "FIXED_TRIPLE_GE3"
    bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    fc_w = [(c, c.bit_count()) for c in fixed_cols]
    by_w: dict[int, list[int]] = {}
    for w in sorted(k for k, cnt in rem_dict.items() if cnt > 0):
        src = allowed_c7 if (w == 7 and allowed_c7 is not None) else ALL_MASKS[w]
        if not src:
            return cf, None, f"POOL_LT_W{w}"
        ok = []
        for m in src:
            good = True
            for c, wc in fc_w:
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                if (m & c).bit_count() not in AP_TIGHT[f"{k1}_{k2}"]:
                    good = False
                    break
            if not good:
                continue
            for t in bad_t:
                if (m & t) == t:
                    good = False
                    break
            if good:
                ok.append(m)
        if len(ok) < rem_dict[w]:
            return cf, None, f"POOL_LT_W{w}"
        by_w[w] = ok
    return cf, by_w, None


def verify_farkas_exact(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    cert: dict[str, Any],
    allowed_c7: list[int] | None = None,
) -> str:
    cf, by_w, trivial = valid_masks_exact(fixed_cols, rem_dict, allowed_c7=allowed_c7)
    kind = cert["kind"]
    if kind == "TRIVIAL":
        require(trivial == cert["reason"], f"Trivial mismatch: got {trivial}, cert {cert['reason']}")
        return "TRIVIAL"
    require(kind == "FARKAS", f"Unknown cert kind: {kind}")
    require(trivial is None and by_w is not None, f"Unexpected trivial {trivial} for FARKAS cert")
    y_ub: list[tuple[int, int]] = []
    seen_t: set[int] = set()
    for tidx, val in cert["y_ub"]:
        require(
            type(tidx) is int and type(val) is int and val > 0 and 0 <= tidx < len(TRIPLES),
            f"Invalid y_ub entry: {(tidx, val)}",
        )
        require(tidx not in seen_t and cf[tidx] <= 1, f"Duplicate or inactive triple {tidx}")
        seen_t.add(tidx)
        y_ub.append((tidx, val))
    y_eq = {int(k): v for k, v in cert["y_eq"].items()}
    for w, cnt in rem_dict.items():
        if cnt > 0:
            require(w in y_eq and type(y_eq[w]) is int, f"Missing/non-int y_eq[{w}]")
    rhs = sum((2 - cf[tidx]) * val for tidx, val in y_ub)
    for w, cnt in rem_dict.items():
        if cnt > 0:
            rhs += cnt * y_eq[w]
    y_ub_masks = [(TRIPLES[tidx], val) for tidx, val in y_ub]
    for w, ms in by_w.items():
        ub = 1 if (f"{w}_{w}" in AP_TIGHT and w not in AP_TIGHT[f"{w}_{w}"]) else 2
        yw = y_eq[w]
        for m in ms:
            rc = yw
            for tm, val in y_ub_masks:
                if (m & tm) == tm:
                    rc += val
            if rc < 0:
                rhs += ub * (-rc)
    require(rhs < 0, f"Exact Farkas RHS >= 0: {rhs}")
    return "FARKAS"


def enum_t5461_clqs_orb3(fixed4: list[int]) -> dict[int, list[list[int]]]:
    cf0 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
    t1 = [TRIPLES[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461_L
        if all((m & c).bit_count() in AP_TIGHT["7_7" if c.bit_count() == 7 else "7_8"] for c in fixed4)
        and not any((m & t) == t for t in t2)
    ]
    adj = {m: set() for m in valid_t}
    for i, m1 in enumerate(valid_t):
        for j in range(i + 1, len(valid_t)):
            m2 = valid_t[j]
            if (m1 & m2).bit_count() not in AP_TIGHT["7_7"]:
                continue
            inter = m1 & m2
            if any((inter & t) == t for t in t1):
                continue
            adj[m1].add(m2)
            adj[m2].add(m1)

    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    pauts = [
        (0, 1 + 2 * cp[0], 2 + 2 * cp[0], 1 + 2 * cp[1], 2 + 2 * cp[1], 1 + 2 * cp[2], 2 + 2 * cp[2])
        for cp in itertools.permutations((0, 1, 2))
    ]

    def canon(clq: list[int]) -> tuple[int, ...]:
        vs = [to_v7(m) for m in clq]
        best = None
        for fl6 in range(64):
            fl = fl6 << 1
            for pm in pauts:
                mp = tuple(sorted(sum(((((v ^ fl) >> p) & 1) << pm[p]) for p in range(7)) for v in vs))
                if best is None or mp < best:
                    best = mp
        require(best is not None, "canon failed")
        return best

    orbs: dict[int, list[list[int]]] = {0: [[]]}
    orb1: dict[tuple[int, ...], list[int]] = {}
    for m in valid_t:
        c = canon([m])
        if c not in orb1:
            orb1[c] = [m]
    orbs[1] = list(orb1.values())
    for k in range(2, 9):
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
    return orbs


def verify_bundle(bundle_path: Path) -> dict[str, Any]:
    t0 = time.time()
    hygiene = self_hygiene_check()
    require(bundle_path.exists(), f"Bundle missing: {bundle_path}")
    raw_file = bundle_path.read_bytes()
    file_sha = hashlib.sha256(raw_file).hexdigest()
    if bundle_path.name.endswith(".json"):
        env = json.loads(raw_file.decode("utf-8"))
        comp = base64.b64decode(env["xz_b64"])
        sha = hashlib.sha256(comp).hexdigest()
        require(sha == env["xz_sha256"], f"xz_sha256 mismatch: {sha} != {env['xz_sha256']}")
    else:
        comp = raw_file
        sha = file_sha
    bundle = json.loads(lzma.decompress(comp).decode("utf-8"))
    cl = bundle["closure"]

    require(cl["profile"] == "8:3,7:10,6:5,5:2", "Profile mismatch")
    require(cl["orb3_idx"] == 3 and cl["fixed_4th_col"] == 3277, "Orbit/4th-col mismatch")

    orbs3 = enum_3col_orbits(8, 8, 8)
    require(len(orbs3) == 30, f"Expected 30 (8,8,8) orbits, got {len(orbs3)}")
    cols3 = cols_from_3col(orbs3[3])
    require(cl["cols3"] == cols3, "cols3 mismatch")
    fixed4 = cols3 + [3277]

    rem_m1 = {7: 9, 6: 5, 5: 2}
    rem_m2 = {7: 8, 6: 5, 5: 2}
    rem_m3 = {7: 7, 6: 5, 5: 2}
    rem_m4 = {7: 6, 6: 5, 5: 2}
    rem_done = {6: 5, 5: 2}

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [
        m for m in ALL_MASKS[7]
        if all((m & c).bit_count() in AP_TIGHT["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
    bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m for m in c7_3
        if (m & 3277).bit_count() in AP_TIGHT["7_7"]
        and not any((m & t) == t for t in bt4)
    ]
    orbs5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    s5 = {int(ms[0]): [int(x) for x in ms] for _, ms in sorted(orbs5.items())}
    require(len(s5) == 13 and len(cand5) == 548, f"Expected 13 orbs / 548 masks, got {len(s5)}/{len(cand5)}")

    counts = {"FARKAS": 0, "TRIVIAL": 0}

    def check(fc: list[int], rd: dict[int, int], cert: dict[str, Any], a7: list[int] | None = None) -> None:
        k = verify_farkas_exact(fc, rd, cert, allowed_c7=a7)
        counts[k] += 1

    # Wave 1: 6-col direct kills
    cur_p5 = sorted(m for ms in s5.values() for m in ms)
    w1 = cl["wave1_6col_kills"]
    for r_str, rec in w1.items():
        rep5 = int(r_str)
        require(rep5 in s5 and rec["orb_size"] == len(s5[rep5]), f"Wave 1 rep5 {rep5} invalid")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
        bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in AP_TIGHT["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6: dict[tuple[int, ...], list[int]] = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        sub6_kills = rec["sub6_kills"]
        surv_m3: list[int] = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = int(ms6[0])
            if str(r6) in sub6_kills:
                require(sub6_kills[str(r6)]["orb_size"] == len(ms6), "Wave 1 sub6 orb_size mismatch")
                check(fixed5 + [r6], rem_m3, sub6_kills[str(r6)]["cert"], a7=cur_p5)
            else:
                surv_m3.extend(ms6)
        surv_m3.sort()
        require(len(surv_m3) == rec["surv_m3_count"], "Wave 1 surv_m3_count mismatch")
        check(fixed5, rem_m2, rec["final_cert"], a7=surv_m3)
    for r_str in w1:
        del s5[int(r_str)]
    cur_p5 = sorted(m for ms in s5.values() for m in ms)

    # Wave 2: iterated 7-col self-tightening kills
    w2 = cl["wave2_iter7_kills"]
    for r_str, rec in w2.items():
        rep5 = int(r_str)
        require(rep5 in s5 and rec["orb_size"] == len(s5[rep5]), f"Wave 2 rep5 {rep5} invalid")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
        bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in AP_TIGHT["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        sub6_kills = rec["sub6_kills"]
        pool: list[int] = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = int(ms6[0])
            if str(r6) in sub6_kills:
                require(sub6_kills[str(r6)]["orb_size"] == len(ms6), "Wave 2 sub6 orb_size mismatch")
                check(fixed5 + [r6], rem_m3, sub6_kills[str(r6)]["cert"], a7=cur_p5)
            else:
                pool.extend(ms6)
        pool.sort()
        for rd in rec["iter_rounds"]:
            require(len(pool) == rd["pool_in"], "Wave 2 pool_in mismatch")
            p_orbs: dict[tuple[int, ...], list[int]] = {}
            for m in pool:
                p_orbs.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
            okills = rd["orb_kills"]
            nxt: list[int] = []
            for _, ms_p in sorted(p_orbs.items()):
                rp = int(ms_p[0])
                if str(rp) in okills:
                    require(okills[str(rp)]["orb_size"] == len(ms_p), "Wave 2 iter orb_size mismatch")
                    check(fixed5 + [rp], rem_m3, okills[str(rp)]["cert"], a7=pool)
                else:
                    nxt.extend(ms_p)
            nxt.sort()
            require(len(nxt) == rd["pool_out"], "Wave 2 pool_out mismatch")
            pool = nxt
        check(fixed5, rem_m2, rec["final_cert"], a7=pool)
        del s5[rep5]
        cur_p5 = sorted(m for ms in s5.values() for m in ms)

    # Wave 3: 7-col pair-MBF + 7-core + exact 8-clique MBF kills
    w3 = cl["wave3_pair_clq_kills"]
    for r_str, rec in w3.items():
        rep5 = int(r_str)
        require(rep5 in s5 and rec["orb_size"] == len(s5[rep5]), f"Wave 3 rep5 {rep5} invalid")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
        bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in AP_TIGHT["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        sub6_kills = rec["sub6_kills"]
        surv6: list[int] = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = int(ms6[0])
            if str(r6) in sub6_kills:
                require(sub6_kills[str(r6)]["orb_size"] == len(ms6), "Wave 3 sub6 orb_size mismatch")
                check(fixed5 + [r6], rem_m3, sub6_kills[str(r6)]["cert"], a7=cur_p5)
            else:
                surv6.extend(ms6)
        surv6.sort()
        require(len(surv6) == rec["surv6_count"], "Wave 3 surv6_count mismatch")

        p_orbs = {}
        for m in surv6:
            p_orbs.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        it0 = rec["iter0_orb_kills"]
        pool = []
        for _, ms_p in sorted(p_orbs.items()):
            rp = int(ms_p[0])
            if str(rp) in it0:
                require(it0[str(rp)]["orb_size"] == len(ms_p), "Wave 3 iter0 orb_size mismatch")
                check(fixed5 + [rp], rem_m3, it0[str(rp)]["cert"], a7=surv6)
            else:
                pool.extend(ms_p)
        pool.sort()
        require(len(pool) == rec["pool_count"], "Wave 3 pool_count mismatch")

        pairs: list[tuple[int, int]] = []
        for i in range(len(pool)):
            m1 = pool[i]
            for j in range(i + 1, len(pool)):
                m2 = pool[j]
                if (m1 & m2).bit_count() not in AP_TIGHT["7_7"]:
                    continue
                inter = m1 & m2
                if any((inter & TRIPLES[ti]) == TRIPLES[ti] for ti in range(len(TRIPLES)) if cf5[ti] >= 1):
                    continue
                pairs.append((m1, m2))
        require(len(pairs) == rec["total_compat_pairs"], "Wave 3 total_compat_pairs mismatch")
        pair_orbs: dict[tuple[int, ...], list[tuple[int, int]]] = {}
        for m1, m2 in pairs:
            pair_orbs.setdefault(canon7_pair(fixed5, m1, m2), []).append((m1, m2))
        pkills = rec["pair_orb_kills"]
        surv_pairs: list[tuple[int, int]] = []
        for _, pl in sorted(pair_orbs.items()):
            p_rep = pl[0]
            pkey = f"{p_rep[0]}_{p_rep[1]}"
            if pkey in pkills:
                require(
                    pkills[pkey]["pair"] == [p_rep[0], p_rep[1]] and pkills[pkey]["orb_size"] == len(pl),
                    f"Wave 3 pair_orb_kill mismatch on {pkey}",
                )
                check(fixed5 + [p_rep[0], p_rep[1]], rem_m4, pkills[pkey]["cert"], a7=pool)
            else:
                surv_pairs.extend(pl)
        require(len(surv_pairs) == rec["surv_pair_count"], "Wave 3 surv_pair_count mismatch")

        adj: dict[int, set[int]] = {m: set() for m in pool}
        for m1, m2 in surv_pairs:
            adj[m1].add(m2)
            adj[m2].add(m1)
        active = set(pool)
        while True:
            drop = {m for m in active if len(adj[m] & active) < 7}
            if not drop:
                break
            active -= drop
        verts = sorted(active)
        require(len(verts) == rec["seven_core_count"], "Wave 3 seven_core_count mismatch")

        clqs8: list[tuple[int, ...]] = []

        def bt(cur: list[int], cands: list[int]) -> None:
            if len(cur) == 8:
                clqs8.append(tuple(cur))
                return
            need = 8 - len(cur)
            for idx_c, m in enumerate(cands):
                if len(cands) - idx_c < need:
                    break
                ok = True
                for a, b in itertools.combinations(cur, 2):
                    if (a & b & m).bit_count() >= 3:
                        ok = False
                        break
                if not ok:
                    continue
                nxt = [x for x in cands[idx_c + 1:] if x in adj[m]]
                if len(nxt) >= need - 1:
                    bt(cur + [m], nxt)

        bt([], verts)
        clq_map = {tuple(e["clique"]): e["cert"] for e in rec["clq8_kills"]}
        require(len(clqs8) == len(clq_map) and set(clqs8) == set(clq_map.keys()), "Wave 3 8-clique set mismatch")
        for clq in clqs8:
            check(fixed5 + list(clq), rem_done, clq_map[clq], a7=[])

        del s5[rep5]
        cur_p5 = sorted(m for ms in s5.values() for m in ms)

    core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
    require(core3 == [3889, 12529, 13069] and cl["core_non5461_masks"] == core3, f"core3 mismatch: {core3}")

    clqs3 = enum_t5461_clqs_orb3(fixed4)
    branches = cl["t5461_branches"]
    expected_total = len(clqs3[6]) + len(clqs3[7]) + len(clqs3[8])
    require(len(branches) == expected_total, f"T5461 branch count mismatch: {len(branches)} vs {expected_total}")
    b_map = {(b["k_t5461"], b["branch_idx"]): b for b in branches}
    for k in (6, 7, 8):
        rk = dict(rem_m1)
        rk[7] -= k
        need_c = rk[7]
        for b_idx, K in enumerate(clqs3[k]):
            b = b_map[(k, b_idx)]
            require(b["K_t5461"] == K, f"T5461 K mismatch at k={k} b={b_idx}")
            if b["mode"] == "direct_mbf":
                check(fixed4 + K, rk, b["cert"], a7=core3)
            elif b["mode"] == "core3_subset_mbf":
                expected_subs = [tuple(comb) for comb in itertools.combinations(core3, need_c)]
                sub_map = {tuple(e["core_subset"]): e["cert"] for e in b["sub_kills"]}
                require(set(expected_subs) == set(sub_map.keys()), f"core3 subset coverage mismatch at k={k} b={b_idx}")
                for comb in expected_subs:
                    check(fixed4 + K + list(comb), rem_done, sub_map[comb], a7=[])
            else:
                raise VerificationError(f"Unknown branch mode: {b['mode']}")

    return {
        "status": "VERIFIED_OK",
        "profile": "8:3,7:10,6:5,5:2",
        "orb3_idx": 3,
        "bundle_file": bundle_path.name,
        "bundle_bytes": len(comp),
        "bundle_sha256": sha,
        "exact_farkas_certs_verified": counts["FARKAS"],
        "trivial_pool_exhaustion_verified": counts["TRIVIAL"],
        "total_certs_verified": counts["FARKAS"] + counts["TRIVIAL"],
        "t5461_branches_verified": expected_total,
        "verifier_hygiene": hygiene,
        "elapsed_s": round(time.time() - t0, 3),
    }


def main() -> int:
    bp = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent / "zar14x20_w134_n8eq3_p2_orb3_certs_20261215.json"
    res = verify_bundle(bp)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
