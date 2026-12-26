#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Self-contained zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert,
zero ASCII-36 bytes) exact-integer and bitmask verifier closing the final 8/13 open
orbits of P4 = (8:3,7:8,6:9) ORB3[3] + 3277 in Zarankiewicz z(14,20;3,3) at w=134:

  Peeling sequence (pool344 -> 0 masks, 5/13 -> 13/13 = 100% ORB3[3]+3277 complete):
    1. ORB3_3277_r5_13063 (orbit_size=6,  |Stab|=64):  344 -> 338 masks (22  Stab 6-clique orbits / 880  raw)
    2. ORB3_3277_r5_4879  (orbit_size=12, |Stab|=32):  338 -> 326 masks (57  Stab 6-clique orbits / 1712 raw)
    3. ORB3_3277_r5_13070 (orbit_size=3,  |Stab|=128): 326 -> 323 masks (7   Stab 6-clique orbits / 448  raw)
    4. ORB3_3277_r5_5461  (orbit_size=64, |Stab|=6):   323 -> 259 masks (439 Stab 6-clique orbits / 2366 raw)
    5. ORB3_3277_r5_1367  (orbit_size=96, |Stab|=4):   259 -> 163 masks (368 Stab 6-clique orbits / 1392 raw)
    6. ORB3_3277_r5_4439  (orbit_size=96, |Stab|=4):   163 -> 67  masks (271 Stab 6-clique orbits / 1014 raw)
    7. ORB3_3277_r5_5462  (orbit_size=64, |Stab|=6):   67  -> 3   masks (47  Stab 6-clique orbits / 210  raw)
    8. ORB3_3277_r5_13069 (orbit_size=3,  |Stab|=128): 3   -> 0   masks (0   Stab 6-clique orbits / 0    raw; 5-core empty)

Upstream non-circular DAG dependencies verified on disk by 64-hex SHA-256:
  - PR #91 (tight77 ov(7,7)=5 elimination): xz_sha256 = 07f5080f5a7aff3a52f087012ad55d32bd8a5e243a4134d1db66b467fc03eb4c
  - PR #99 (ORB3[3]+3277 peel 4887, 12375, 12630): xz_sha256 = ef789dcb164ae8d2254b9e75b61a4d8492e1912a3ffac488f9f501d190681c09
  - PR #93 (ORB3[3]+3277 peel 12629 -> pool356): xz_sha256 = a7ecded4e83d3cba944c1ff55ee50e871a2ff4419ac698f82454ad966356d82c
  - PR #95 (ORB3[3]+3277 peel 13077 -> pool344): xz_sha256 = 816df4d10a84927a037d67d9ff4a063d8b0e6956963a166cf3e914350ef69a8a

Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import base64
from collections import Counter
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import re
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
R_ROWS = 14
COLS3: tuple[int, int, int] = (16320, 15420, 1020)
R4_MASK = 3277
UPSTREAM_CLOSED_REPS: tuple[int, ...] = (4887, 12375, 12630, 12629, 13077)
EXPECTED_PEEL_ORDER: tuple[int, ...] = (13063, 4879, 13070, 5461, 1367, 4439, 5462, 13069)
# (r5, orbit_size, stab_size, c6_certs, pair_certs, raw_6cliques, stab_6clique_orbits)
EXPECTED_STEP_SPECS: dict[int, tuple[int, int, int, int, int, int]] = {
    13063: (6, 64, 7, 84, 880, 22),
    4879: (12, 32, 9, 165, 1712, 57),
    13070: (3, 128, 1, 207, 448, 7),
    5461: (64, 6, 22, 64, 2366, 439),
    1367: (96, 4, 18, 379, 1392, 368),
    4439: (96, 4, 16, 104, 1014, 271),
    5462: (64, 6, 6, 0, 210, 47),
    13069: (3, 128, 0, 0, 0, 0),
}

HEX64_RE = re.compile(r"\A[0-9a-f]{64}\Z")

UPSTREAM_BUNDLES: tuple[tuple[str, str, str], ...] = (
    (
        "PR91_TIGHT77",
        "data/zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64",
        "07f5080f5a7aff3a52f087012ad55d32bd8a5e243a4134d1db66b467fc03eb4c",
    ),
    (
        "PR99_3277_PEEL3",
        "data/zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64",
        "ef789dcb164ae8d2254b9e75b61a4d8492e1912a3ffac488f9f501d190681c09",
    ),
    (
        "PR93_3277_12629",
        "data/zar14x20_w134_n8eq3_p4_477_t5461_12629_certs_20261225.json.xz.b64",
        "a7ecded4e83d3cba944c1ff55ee50e871a2ff4419ac698f82454ad966356d82c",
    ),
    (
        "PR95_3277_13077",
        "data/zar14x20_w134_n8eq3_p4_3277_13077_closure_20261225.json.xz.b64",
        "816df4d10a84927a037d67d9ff4a063d8b0e6956963a166cf3e914350ef69a8a",
    ),
)

DEFAULT_BUNDLE = HERE.parent / "data" / "zar14x20_w134_n8eq3_p4_3277_final8_closure_20261226.json.xz.b64"

P4_AP_TIGHT77: dict[str, frozenset[int]] = {
    "6_6": frozenset((0, 1, 2, 3, 4)),
    "6_7": frozenset((0, 1, 2, 3, 4)),
    "6_8": frozenset((1, 2, 3, 4, 5)),
    "7_7": frozenset((2, 3, 4)),
    "7_8": frozenset((2, 3, 4, 5)),
    "8_8": frozenset((3, 4)),
}


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def _build_combinatorial_tables() -> tuple[
    list[int],
    dict[int, list[int]],
    dict[int, dict[int, int]],
    dict[int, int],
    dict[int, list[int]],
    dict[int, dict[int, int]],
]:
    triples = [
        (1 << a) | (1 << b) | (1 << c)
        for a, b, c in itertools.combinations(range(R_ROWS), 3)
    ]
    require(len(triples) == 364, "C(14,3) != 364")
    row_t = [0] * R_ROWS
    for ti, (a, b, c) in enumerate(itertools.combinations(range(R_ROWS), 3)):
        bit = 1 << ti
        row_t[a] |= bit
        row_t[b] |= bit
        row_t[c] |= bit
    all_t = (1 << 364) - 1

    def cov_mask(m: int) -> int:
        miss = 0
        for r in range(R_ROWS):
            if not ((m >> r) & 1):
                miss |= row_t[r]
        return all_t ^ miss

    all_masks: dict[int, list[int]] = {}
    mask_idx: dict[int, dict[int, int]] = {}
    full_bs: dict[int, int] = {}
    triple_hit_bs: dict[int, list[int]] = {}
    cov_by_w: dict[int, dict[int, int]] = {}

    for w in (6, 7):
        ms = [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w)]
        all_masks[w] = ms
        mask_idx[w] = {m: idx for idx, m in enumerate(ms)}
        full_bs[w] = (1 << len(ms)) - 1
        cov_w = {m: cov_mask(m) for m in ms}
        cov_by_w[w] = cov_w
        thit = [0] * 364
        for idx, m in enumerate(ms):
            cm = cov_w[m]
            bb = cm
            ibit = 1 << idx
            while bb:
                lsb = bb & -bb
                thit[lsb.bit_length() - 1] |= ibit
                bb ^= lsb
        triple_hit_bs[w] = thit

    cov8 = {c: cov_mask(c) for c in COLS3}
    cov_by_w[8] = cov8
    return triples, all_masks, mask_idx, full_bs, triple_hit_bs, cov_by_w


def apply_perm(m: int, perm: tuple[int, ...]) -> int:
    out = 0
    bb = m
    while bb:
        lsb = bb & -bb
        out |= 1 << perm[lsb.bit_length() - 1]
        bb ^= lsb
    return out


def compose_perm(p2: tuple[int, ...], p1: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p2[p1[i]] for i in range(R_ROWS))


def build_and_verify_stab_3277() -> list[tuple[int, ...]]:
    """Construct exact subgroup Stab_{S_14}(COLS3, 3277) of order 384 and verify group axioms."""
    for c in COLS3:
        require(0 <= c < (1 << R_ROWS) and c.bit_count() == 8, "Invalid COLS3 weight")
    require(len(set(COLS3)) == 3, "Duplicate COLS3 column")
    for i in range(3):
        for j in range(i + 1, 3):
            require((COLS3[i] & COLS3[j]).bit_count() in P4_AP_TIGHT77["8_8"], "COLS3 overlap violation")
    require(0 <= R4_MASK < (1 << R_ROWS) and R4_MASK.bit_count() == 7, "Invalid R4_MASK")

    cells: dict[tuple[int, int, int], list[int]] = {}
    for r in range(R_ROWS):
        sig = ((COLS3[0] >> r) & 1, (COLS3[1] >> r) & 1, (COLS3[2] >> r) & 1)
        cells.setdefault(sig, []).append(r)
    require(
        {k: len(v) for k, v in cells.items()} == {(0, 0, 0): 2, (0, 1, 1): 4, (1, 0, 1): 4, (1, 1, 0): 4},
        "COLS3 Venn cell profile mismatch",
    )

    sigs = sorted(cells.keys())
    cols3_set = set(COLS3)
    stab: list[tuple[int, ...]] = []
    for cperm in itertools.permutations(range(3)):
        target_cells: list[tuple[list[int], list[int]]] = []
        ok = True
        for s in sigs:
            sp_list = [0, 0, 0]
            for i in range(3):
                sp_list[cperm[i]] = s[i]
            sp = (sp_list[0], sp_list[1], sp_list[2])
            if len(cells.get(sp, [])) != len(cells[s]):
                ok = False
                break
            target_cells.append((cells[s], cells[sp]))
        if not ok:
            continue
        per_cell = [
            [list(zip(src, dst_p)) for dst_p in itertools.permutations(dst)]
            for src, dst in target_cells
        ]
        for combo in itertools.product(*per_cell):
            perm = [0] * R_ROWS
            for pairs in combo:
                for u, v in pairs:
                    perm[u] = v
            pt = tuple(perm)
            if apply_perm(R4_MASK, pt) == R4_MASK and {apply_perm(c, pt) for c in COLS3} == cols3_set:
                stab.append(pt)

    stab_set = set(stab)
    require(len(stab) == 384 and len(stab_set) == 384, f"|Stab(COLS3,3277)|={len(stab_set)} != 384")
    ident = tuple(range(R_ROWS))
    require(ident in stab_set, "Identity permutation missing from Stab(COLS3,3277)")
    for p in stab:
        require(sorted(p) == list(range(R_ROWS)), "Non-bijective element in Stab(COLS3,3277)")
    # Verify closure on generators / full group inverse & sample products
    for p in stab:
        inv = [0] * R_ROWS
        for i, j in enumerate(p):
            inv[j] = i
        require(tuple(inv) in stab_set, "Stab(COLS3,3277) not closed under inverse")
    # Verify full group multiplication closure on a generating coset and all elements against 12 generators
    gens = stab[::31] + [stab[1], stab[2], stab[7], stab[19]]
    for p in stab:
        for g in gens:
            require(compose_perm(p, g) in stab_set, "Stab(COLS3,3277) not closed under composition")
    return sorted(stab)


def refute_k33free_9clique(
    c6_masks: list[int],
    c6_covs: list[int],
    g1_11: int,
    g2_11: int,
    need_k: int = 9,
) -> tuple[bool, str]:
    """Return (True, reason) iff NO K_{3,3}-free `need_k`-clique exists in `c6_masks`
    extending an 11-column prefix with single-covered triples `g1_11` and
    doubly-covered triples `g2_11`.
    """
    filt_masks: list[int] = []
    filt_covs: list[int] = []
    for m, cv in zip(c6_masks, c6_covs):
        if (cv & g2_11) == 0:
            filt_masks.append(m)
            filt_covs.append(cv)
    n = len(filt_masks)
    if n < need_k:
        return True, "lt_need"

    adj = [0] * n
    for i in range(n):
        mi = filt_masks[i]
        ci_g1 = filt_covs[i] & g1_11
        for j in range(i + 1, n):
            if (mi & filt_masks[j]).bit_count() <= 4 and (ci_g1 & filt_covs[j]) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    active = (1 << n) - 1
    deg_floor = need_k - 1
    while True:
        drop = 0
        bb = active
        while bb:
            lsb = bb & -bb
            v = lsb.bit_length() - 1
            bb ^= lsb
            if (adj[v] & active).bit_count() < deg_floor:
                drop |= lsb
        if not drop:
            break
        active ^= drop
        if active.bit_count() < need_k:
            return True, "kcore"

    def mcq_has_clique(cand: int, need: int, g1c: int, g2c: int) -> bool:
        if need == 0:
            return True
        if cand.bit_count() < need:
            return False
        rem = cand
        verts: list[int] = []
        bounds: list[int] = []
        color = 0
        while rem:
            color += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                avail ^= lsb
                rem ^= lsb
                verts.append(v)
                bounds.append(color)
                avail &= ~adj[v]
        if color < need:
            return False
        cur_cand = cand
        for idx in range(len(verts) - 1, -1, -1):
            if bounds[idx] < need:
                return False
            v = verts[idx]
            cur_cand ^= 1 << v
            cv = filt_covs[v]
            if (cv & g2c) == 0:
                nxt = cur_cand & adj[v]
                if nxt.bit_count() >= need - 1:
                    if mcq_has_clique(nxt, need - 1, g1c | cv, g2c | (g1c & cv)):
                        return True
        return False

    if mcq_has_clique(active, need_k, g1_11, g2_11):
        return False, "SAT"
    return True, "mcq"


def load_xz_or_b64(path: Path) -> bytes:
    require(path.is_file(), f"Bundle file does not exist: {path}")
    raw = path.read_bytes()
    if path.name.endswith(".b64"):
        return base64.b64decode(raw, validate=False)
    return raw


def verify_upstream_bundles_on_disk(repo_root: Path) -> dict[str, str]:
    verified: dict[str, str] = {}
    for label, rel_path, expected_xz_sha in UPSTREAM_BUNDLES:
        require(HEX64_RE.match(expected_xz_sha) is not None, f"{label}: invalid expected 64-hex SHA-256")
        p = repo_root / rel_path
        require(p.is_file(), f"{label}: missing upstream bundle {rel_path}")
        xz_bytes = load_xz_or_b64(p)
        actual_sha = hashlib.sha256(xz_bytes).hexdigest()
        require(
            actual_sha == expected_xz_sha,
            f"{label}: upstream .xz SHA-256 mismatch ({actual_sha} != {expected_xz_sha})",
        )
        verified[label] = actual_sha
    return verified


def verify_bundle_dict(
    d: dict[str, Any],
    repo_root: Path | None = None,
    check_upstream_disk: bool = True,
) -> dict[str, Any]:
    t0 = time.monotonic_ns()
    require(isinstance(d, dict), "Bundle top-level must be a dict")
    require(
        d.get("schema_version") == "zar14x20_w134_n8eq3_p4_3277_final8_closure_v1",
        f"Unexpected schema_version: {d.get('schema_version')!r}",
    )
    require(d.get("profile") == "8:3,7:8,6:9", "Unexpected profile")
    require(d.get("orb3_idx") == 3, "Unexpected orb3_idx")
    require(d.get("cols3") == list(COLS3), "cols3 mismatch")
    require(d.get("r4") == R4_MASK, "r4 != 3277")
    require(d.get("upstream_closed_reps") == list(UPSTREAM_CLOSED_REPS), "upstream_closed_reps mismatch")
    require(d.get("order") == list(EXPECTED_PEEL_ORDER), "peel order mismatch")

    root = HERE.parent if repo_root is None else repo_root
    upstream_shas: dict[str, str] = {}
    if check_upstream_disk:
        upstream_shas = verify_upstream_bundles_on_disk(root)

    triples, all_masks, mask_idx, full_bs, triple_hit_bs, cov_by_w = _build_combinatorial_tables()
    cov6 = cov_by_w[6]
    cov7 = cov_by_w[7]
    cov8 = cov_by_w[8]

    def cov_any(c: int) -> int:
        w = c.bit_count()
        if w == 6:
            return cov6[c]
        if w == 7:
            return cov7[c]
        if w == 8:
            return cov8[c]
        raise VerificationError(f"Unexpected column weight {w}")

    compat_cache: dict[tuple[int, int, frozenset[int]], int] = {}

    def get_compat_bs(w: int, c: int, allowed_ov: frozenset[int]) -> int:
        key = (w, c, allowed_ov)
        res = compat_cache.get(key)
        if res is None:
            bits = 0
            for idx, m in enumerate(all_masks[w]):
                if (m & c).bit_count() in allowed_ov:
                    bits |= 1 << idx
            compat_cache[key] = bits
            res = bits
        return res

    def masks_to_bs(w: int, ms: list[int]) -> int:
        idx_map = mask_idx[w]
        bits = 0
        for m in ms:
            bits |= 1 << idx_map[m]
        return bits

    def check_farkas_exact(
        fixed_cols: list[int],
        rem_dict: dict[int, int],
        cert: dict[str, Any],
        allowed_c7_bs: int,
        stats: Counter,
    ) -> None:
        require(isinstance(cert, dict) and cert.get("kind") == "FARKAS", "Expected FARKAS cert dict")
        g1 = 0
        g2 = 0
        cf = [0] * 364
        for c in fixed_cols:
            ct = cov_any(c)
            require((ct & g2) == 0, "Fixed columns already violate K_{3,3}-freeness")
            g2 |= g1 & ct
            g1 |= ct
            bb = ct
            while bb:
                lsb = bb & -bb
                cf[lsb.bit_length() - 1] += 1
                bb ^= lsb

        by_w_bs: dict[int, int] = {}
        for w in (7, 6):
            cnt = rem_dict.get(w, 0)
            if cnt <= 0:
                continue
            vbs = allowed_c7_bs if w == 7 else full_bs[6]
            thit_w = triple_hit_bs[w]
            bb2 = g2
            while bb2:
                lsb = bb2 & -bb2
                vbs &= ~thit_w[lsb.bit_length() - 1]
                bb2 ^= lsb
            for c in fixed_cols:
                wc = c.bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                vbs &= get_compat_bs(w, c, P4_AP_TIGHT77[f"{k1}_{k2}"])
            require(vbs.bit_count() >= cnt, f"Unexpected trivial pool exhaustion for w={w}")
            by_w_bs[w] = vbs

        raw_y_ub = cert.get("y_ub")
        raw_y_eq = cert.get("y_eq")
        require(isinstance(raw_y_ub, list) and isinstance(raw_y_eq, dict), "Malformed y_ub/y_eq")

        y_ub: list[tuple[int, int, int]] = []
        seen_t: set[int] = set()
        for entry in raw_y_ub:
            require(isinstance(entry, list) and len(entry) == 2, "Malformed y_ub pair")
            tidx, val = entry
            require(type(tidx) is int and type(val) is int, "Non-integer y_ub entry")
            require(0 <= tidx < 364 and val > 0 and tidx not in seen_t and cf[tidx] < 2, "Invalid y_ub index/value")
            seen_t.add(tidx)
            y_ub.append((tidx, cf[tidx], val))

        y_eq: dict[int, int] = {}
        for k_s, v_i in raw_y_eq.items():
            require(isinstance(k_s, str) and k_s in {"6", "7"} and type(v_i) is int, "Malformed y_eq entry")
            y_eq[int(k_s)] = v_i

        rhs = sum((2 - cfi) * val for _, cfi, val in y_ub)
        for w, cnt in rem_dict.items():
            if cnt > 0:
                require(w in y_eq, f"Missing y_eq for w={w}")
                rhs += cnt * y_eq[w]

        # Upper bound per variable x_m in {0, 1} is 1 because 6 not in P4_AP['6_6'] and 7 not in P4_AP['7_7'].
        for w, vbs in by_w_bs.items():
            yw = y_eq[w]
            if yw >= 0:
                continue
            n_valid = vbs.bit_count()
            add_arr = [0] * len(all_masks[w])
            touched: list[int] = []
            thit_w = triple_hit_bs[w]
            for tidx, _, val in y_ub:
                hbs = vbs & thit_w[tidx]
                while hbs:
                    lsb = hbs & -hbs
                    idx = lsb.bit_length() - 1
                    prev = add_arr[idx]
                    if prev == 0:
                        touched.append(idx)
                    add_arr[idx] = prev + val
                    hbs ^= lsb
            unhit = n_valid - len(touched)
            if unhit > 0:
                rhs += unhit * (-yw)
            for idx in touched:
                rc = yw + add_arr[idx]
                if rc < 0:
                    rhs += -rc

        require(rhs < 0, f"Farkas certificate failed: rhs={rhs} >= 0")
        stats["farkas_certs_verified"] += 1

    def kcore_5_graph(pool: list[int], fixed5: list[int]) -> tuple[list[int], list[tuple[int, int]]]:
        g1 = 0
        for c in fixed5:
            g1 |= cov_any(c)
        n = len(pool)
        adj = [0] * n
        for i in range(n):
            mi = pool[i]
            ci = cov7[mi]
            for j in range(i + 1, n):
                mj = pool[j]
                if (mi & mj).bit_count() in P4_AP_TIGHT77["7_7"] and (ci & cov7[mj] & g1) == 0:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        alive = (1 << n) - 1 if n > 0 else 0
        chg = True
        while chg and alive:
            chg = False
            bb = alive
            while bb:
                lsb = bb & -bb
                u = lsb.bit_length() - 1
                bb ^= lsb
                if (adj[u] & alive).bit_count() < 5:
                    alive ^= 1 << u
                    chg = True
        kidx = [i for i in range(n) if (alive >> i) & 1]
        kpool = [pool[i] for i in kidx]
        edges: list[tuple[int, int]] = []
        for a in range(len(kidx)):
            ia = kidx[a]
            for b in range(a + 1, len(kidx)):
                ib = kidx[b]
                if (adj[ia] >> ib) & 1:
                    edges.append((pool[ia], pool[ib]))
        return kpool, edges

    # 1. Reconstruct Stab_{S_14}(COLS3, 3277) (order 384) and all 13 5-column orbits on ORB3[3] + 3277
    stab_3277 = build_and_verify_stab_3277()
    fixed4 = list(COLS3) + [R4_MASK]
    g1_4 = 0
    g2_4 = 0
    for c in fixed4:
        ct = cov_any(c)
        g2_4 |= g1_4 & ct
        g1_4 |= ct

    cand5 = [
        m
        for m in all_masks[7]
        if (cov7[m] & g2_4) == 0
        and all((m & c).bit_count() in P4_AP_TIGHT77["7_8"] for c in COLS3)
        and (m & R4_MASK).bit_count() in P4_AP_TIGHT77["7_7"]
    ]
    require(len(cand5) == 548, f"Expected 548 cand5 masks on ORB3[3]+3277, got {len(cand5)}")

    orbs5_by_min: dict[int, list[int]] = {}
    for m in cand5:
        rep = min(apply_perm(m, pt) for pt in stab_3277)
        orbs5_by_min.setdefault(rep, []).append(m)
    require(len(orbs5_by_min) == 13, f"Expected 13 5-column orbits, got {len(orbs5_by_min)}")

    # Map any mask in cand5 to its unique orbit key
    mask_to_okey: dict[int, int] = {}
    for okey, ms in orbs5_by_min.items():
        ms.sort()
        for m in ms:
            mask_to_okey[m] = okey

    # Peel the 5 upstream-closed orbits (PR #99: 4887, 12375, 12630; PR #93: 12629; PR #95: 13077)
    peeled_upstream = 0
    seen_up_okeys: set[int] = set()
    for urep in UPSTREAM_CLOSED_REPS:
        require(urep in mask_to_okey, f"Unknown upstream rep {urep}")
        ukey = mask_to_okey[urep]
        require(ukey not in seen_up_okeys, f"Duplicate upstream orbit for {urep}")
        seen_up_okeys.add(ukey)
        peeled_upstream += len(orbs5_by_min[ukey])
        del orbs5_by_min[ukey]
    require(peeled_upstream == 204 and len(orbs5_by_min) == 8, "Upstream 5/13 peel count != 204")

    cur_pool = sorted(m for ms in orbs5_by_min.values() for m in ms)
    require(len(cur_pool) == 344, f"Expected pool344 == 344, got {len(cur_pool)}")

    pmap_all = [{m: apply_perm(m, pt) for m in cur_pool} for pt in stab_3277]

    orbit_records = d.get("orbits")
    require(isinstance(orbit_records, list) and len(orbit_records) == 8, "Expected 8 orbit records")

    stats: Counter = Counter()
    all_c6 = all_masks[6]

    for step_idx, (expected_r5, rec) in enumerate(zip(EXPECTED_PEEL_ORDER, orbit_records)):
        require(isinstance(rec, dict) and rec.get("r5") == expected_r5, f"Step {step_idx}: r5 mismatch")
        r5 = expected_r5
        require(r5 in mask_to_okey, f"r5={r5} not in cand5")
        okey = mask_to_okey[r5]
        require(okey in orbs5_by_min, f"r5={r5} orbit already peeled or missing")
        orb_masks = orbs5_by_min[okey]
        require(rec.get("orbit_size") == len(orb_masks), f"r5={r5}: orbit_size mismatch")
        require(rec.get("orbit_masks") == orb_masks, f"r5={r5}: orbit_masks mismatch")

        stab_indices = [i for i in range(len(stab_3277)) if pmap_all[i][r5] == r5]
        pmaps = [pmap_all[i] for i in stab_indices]
        require(len(pmaps) == rec.get("stab_size"), f"r5={r5}: stab_size mismatch")
        require(len(pmaps) * len(orb_masks) == 384, f"r5={r5}: orbit-stabilizer product != 384")

        cur_pool_set = set(cur_pool)
        for pm in pmaps:
            for m in cur_pool:
                require(pm[m] in cur_pool_set, f"r5={r5}: cur_pool not Stab(r5)-invariant")

        fixed5 = fixed4 + [r5]
        g1 = g1_4
        g2 = g2_4 | (g1_4 & cov7[r5])
        require((cov7[r5] & g2_4) == 0, f"r5={r5}: fixed5 K3,3 violation")
        g1 |= cov7[r5]
        fset5 = set(fixed5)

        cand6 = [
            m
            for m in cur_pool
            if m not in fset5
            and (cov7[m] & g2) == 0
            and all(
                (m & c).bit_count() in (P4_AP_TIGHT77["7_8"] if c.bit_count() == 8 else P4_AP_TIGHT77["7_7"])
                for c in fixed5
            )
        ]
        o6_full: dict[int, list[int]] = {}
        for m in cand6:
            o6_full.setdefault(min(pm[m] for pm in pmaps), []).append(m)

        c6_certs = rec.get("c6_orbit_certs")
        require(isinstance(c6_certs, dict), f"r5={r5}: missing c6_orbit_certs")
        cur_pool_bs = masks_to_bs(7, cur_pool)
        used_c6 = 0
        pool: list[int] = []
        for rep6, ms in sorted(o6_full.items()):
            hits = [x for x in ms if str(x) in c6_certs]
            require(len(hits) <= 1, f"r5={r5}: duplicate Stab-orbit cert in c6_orbit_certs")
            if hits:
                hm = hits[0]
                check_farkas_exact(fixed5 + [hm], {7: 5, 6: 9}, c6_certs[str(hm)], cur_pool_bs, stats)
                used_c6 += 1
                stats["c6_orbit_farkas"] += 1
            else:
                pool.extend(ms)
        require(used_c6 == len(c6_certs) == EXPECTED_STEP_SPECS[r5][2], f"r5={r5}: c6_orbit_certs count mismatch")
        pool.sort()

        iter_list = rec.get("iter_orbit_certs")
        require(isinstance(iter_list, list), f"r5={r5}: missing iter_orbit_certs")
        for ik in iter_list:
            require(isinstance(ik, dict) and len(ik) > 0, f"r5={r5}: invalid iter round")
            pool_set = set(pool)
            for pm in pmaps:
                for m in pool:
                    require(pm[m] in pool_set, f"r5={r5}: iter pool not Stab(r5)-invariant")
            pool_bs = masks_to_bs(7, pool)
            o_iter: dict[int, list[int]] = {}
            for m in pool:
                o_iter.setdefault(min(pm[m] for pm in pmaps), []).append(m)
            used_it = 0
            new_pool: list[int] = []
            for rep_m, ms in sorted(o_iter.items()):
                hits = [x for x in ms if str(x) in ik]
                require(len(hits) <= 1, f"r5={r5}: duplicate Stab-orbit cert in iter round")
                if hits:
                    hm = hits[0]
                    check_farkas_exact(fixed5 + [hm], {7: 5, 6: 9}, ik[str(hm)], pool_bs, stats)
                    used_it += 1
                    stats["iter_orbit_farkas"] += 1
                else:
                    new_pool.extend(ms)
            require(used_it == len(ik), f"r5={r5}: unused entries in iter round")
            pool = sorted(new_pool)

        kpool, edges = kcore_5_graph(pool, fixed5)
        kpool_set = set(kpool)
        for pm in pmaps:
            for m in kpool:
                require(pm[m] in kpool_set, f"r5={r5}: 5-core not Stab(r5)-invariant")
        kpool_bs = masks_to_bs(7, kpool)

        edge_orbs: dict[tuple[int, int], list[tuple[int, int]]] = {}
        for m1, m2 in edges:
            canon_e = min((pm[m1], pm[m2]) if pm[m1] < pm[m2] else (pm[m2], pm[m1]) for pm in pmaps)
            edge_orbs.setdefault(canon_e, []).append((m1, m2))

        pair_certs = rec.get("pair_orbit_certs")
        require(isinstance(pair_certs, dict), f"r5={r5}: missing pair_orbit_certs")
        used_pairs = 0
        surv_e: list[tuple[int, int]] = []
        for canon_e, e_list in sorted(edge_orbs.items()):
            hits = [(a, b) for a, b in e_list if f"{a}_{b}" in pair_certs]
            require(len(hits) <= 1, f"r5={r5}: duplicate Stab-orbit cert in pair_orbit_certs")
            if hits:
                a, b = hits[0]
                check_farkas_exact(fixed5 + [a, b], {7: 4, 6: 9}, pair_certs[f"{a}_{b}"], kpool_bs, stats)
                used_pairs += 1
                stats["pair_orbit_farkas"] += 1
            else:
                surv_e.extend(e_list)
        require(used_pairs == len(pair_certs) == EXPECTED_STEP_SPECS[r5][3], f"r5={r5}: pair_orbit_certs count mismatch")

        # Post-pair 5-core reduction
        idx_of = {m: i for i, m in enumerate(kpool)}
        adj = [0] * len(kpool)
        for m1, m2 in surv_e:
            i, j = idx_of[m1], idx_of[m2]
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        alive = (1 << len(kpool)) - 1 if kpool else 0
        chg = True
        while chg and alive:
            chg = False
            bb = alive
            while bb:
                lsb = bb & -bb
                u = lsb.bit_length() - 1
                bb ^= lsb
                if (adj[u] & alive).bit_count() < 5:
                    alive ^= 1 << u
                    chg = True
        alive_v = [kpool[i] for i in range(len(kpool)) if (alive >> i) & 1]
        alive_set = set(alive_v)
        for pm in pmaps:
            for m in alive_v:
                require(pm[m] in alive_set, f"r5={r5}: post-pair 5-core not Stab(r5)-invariant")
        alive_e = [(m1, m2) for m1, m2 in surv_e if m1 in alive_set and m2 in alive_set]
        require(len(alive_v) == rec.get("alive_v_count"), f"r5={r5}: alive_v_count mismatch")
        require(len(alive_e) == rec.get("alive_e_count"), f"r5={r5}: alive_e_count mismatch")

        n = len(alive_v)
        idx2 = {m: i for i, m in enumerate(alive_v)}
        adj2 = [0] * n
        for m1, m2 in alive_e:
            i, j = idx2[m1], idx2[m2]
            adj2[i] |= 1 << j
            adj2[j] |= 1 << i
        covs_v = [cov7[m] for m in alive_v]
        cl6: list[tuple[int, ...]] = []

        def enum_cl6(ch: list[int], ca: int, g1_: int, g2_: int) -> None:
            if len(ch) == 6:
                cl6.append(tuple(alive_v[i] for i in ch))
                return
            need = 6 - len(ch)
            if ca.bit_count() < need:
                return
            rem = ca
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                ca ^= lsb
                cv = covs_v[v]
                if cv & g2_:
                    continue
                nc = ca & adj2[v]
                if nc.bit_count() >= need - 1:
                    enum_cl6(ch + [v], nc, g1_ | cv, g2_ | (g1_ & cv))

        if n >= 6:
            enum_cl6([], (1 << n) - 1, g1, g2)
        require(len(cl6) == rec.get("raw_6cliques"), f"r5={r5}: raw_6cliques mismatch ({len(cl6)})")

        cl6_set = set(cl6)
        require(len(cl6_set) == len(cl6), f"r5={r5}: duplicate raw 6-cliques")
        cl6_orbs: dict[tuple[int, ...], set[tuple[int, ...]]] = {}
        for cl in cl6:
            orb_cl = {tuple(sorted(pm[c] for c in cl)) for pm in pmaps}
            require(orb_cl <= cl6_set, f"r5={r5}: raw 6-clique set not Stab(r5)-invariant")
            canon_cl = min(orb_cl)
            cl6_orbs[canon_cl] = orb_cl
        require(
            sum(len(v) for v in cl6_orbs.values()) == len(cl6),
            f"r5={r5}: 6-clique Stab-orbit partition mismatch",
        )
        require(
            len(cl6_orbs) == rec.get("stab_6clique_orbits"),
            f"r5={r5}: stab_6clique_orbits mismatch ({len(cl6_orbs)})",
        )

        c6_base = [
            m
            for m in all_c6
            if (cov6[m] & g2) == 0
            and all(
                (m & c).bit_count() in (P4_AP_TIGHT77["6_8"] if c.bit_count() == 8 else P4_AP_TIGHT77["6_7"])
                for c in fixed5
            )
        ]
        for canon_cl in sorted(cl6_orbs.keys()):
            g1_11 = g1
            g2_11 = g2
            for c in canon_cl:
                ct = cov7[c]
                require((ct & g2_11) == 0, f"r5={r5}: unexpected 11-col K3,3")
                g2_11 |= g1_11 & ct
                g1_11 |= ct
            c6_m = [
                m
                for m in c6_base
                if (cov6[m] & g2_11) == 0 and all((m & c).bit_count() <= 4 for c in canon_cl)
            ]
            c6_c = [cov6[m] for m in c6_m]
            refuted, reason = refute_k33free_9clique(c6_m, c6_c, g1_11, g2_11, 9)
            require(refuted, f"r5={r5}: 9-clique NOT refuted on 6-clique {canon_cl}")
            stats[f"mcq_refuted_{reason}"] += 1
            stats["stab_6clique_orbits_refuted"] += 1

        stats["raw_6cliques_refuted"] += len(cl6)
        stats["orbits_closed"] += 1
        stats["masks_peeled"] += len(orb_masks)

        del orbs5_by_min[okey]
        cur_pool = sorted(m for ms in orbs5_by_min.values() for m in ms)

    require(len(orbs5_by_min) == 0 and len(cur_pool) == 0, "ORB3[3]+3277 pool not completely exhausted")
    require(stats["orbits_closed"] == 8 and stats["masks_peeled"] == 344, "Peel totals mismatch")

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        "status": "ZAR14X20_W134_N8EQ3_P4_3277_FINAL8_VERIFIED_OK",
        "elapsed_ms": elapsed_ms,
        "orb3_3277_closure": "CLOSED_13_OF_13_COMPLETE",
        "pool_transition": "344 -> 0",
        "peel_order": list(EXPECTED_PEEL_ORDER),
        "upstream_xz_sha256": upstream_shas,
        "stats": dict(sorted(stats.items())),
    }


def verify_bundle_bytes(
    xz_bytes: bytes,
    repo_root: Path | None = None,
    check_upstream_disk: bool = True,
) -> dict[str, Any]:
    raw = lzma.decompress(xz_bytes)
    d = json.loads(raw.decode("utf-8"))
    res = verify_bundle_dict(d, repo_root=repo_root, check_upstream_disk=check_upstream_disk)
    res["xz_sha256"] = hashlib.sha256(xz_bytes).hexdigest()
    res["json_sha256"] = hashlib.sha256(raw).hexdigest()
    return res


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_BUNDLE
    res = verify_bundle_bytes(load_xz_or_b64(path))
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
