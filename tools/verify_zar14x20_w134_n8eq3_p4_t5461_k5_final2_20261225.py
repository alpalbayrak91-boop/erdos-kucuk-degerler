#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert, zero byte-36)
exact bitmask verifier closing the final 2/77 open cliques of
Zarankiewicz z(14,20;3,3) w=134 P4 = (8:3,7:8,6:9) ORB3[16] T5461 U core32
under tight77 (PR #91) and PR #93:
  - T5461_k5_orb00: [5461, 5801, 6566, 6746, 9626] (|Stab|=6, 2048 raw core32
    3-cliques -> 360 canonical 11-col orbits -> 0 K_{3,3}-free w=6 9-cliques)
  - T5461_k5_orb01: [5461, 5801, 6566, 9626, 9830] (|Stab|=2, 2048 raw core32
    3-cliques -> 1040 canonical 11-col orbits -> 0 K_{3,3}-free w=6 9-cliques)

Completes P4 ORB3[16] T5461 U core32 from 75/77 to 77/77 (100% closed).

Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import base64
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
DEFAULT_PR93_BUNDLE = HERE.parent / "data" / "zar14x20_w134_n8eq3_p4_477_t5461_12629_certs_20261225.json.xz.b64"
EXPECTED_PR93_XZ_SHA256 = "a7ecded4e83d3cba944c1ff55ee50e871a2ff4419ac698f82454ad966356d82c"
HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")

R_ROWS = 14
COLS16: tuple[int, int, int] = (16320, 15420, 13107)
CORE32_SEEDS: tuple[int, int, int, int] = (508, 892, 4303, 12367)
TARGET_K5_CLIQUES: dict[str, tuple[int, ...]] = {
    "T5461_k5_orb00": (5461, 5801, 6566, 6746, 9626),
    "T5461_k5_orb01": (5461, 5801, 6566, 9626, 9830),
}
EXPECTED_ORBIT_SPECS: dict[str, dict[str, int]] = {
    "T5461_k5_orb00": {"stab_order": 6, "c7_compat": 32, "raw_core32_3cliques": 2048, "canonical_11col_orbits": 360},
    "T5461_k5_orb01": {"stab_order": 2, "c7_compat": 32, "raw_core32_3cliques": 2048, "canonical_11col_orbits": 1040},
}
P4_AP_TIGHT77: dict[str, tuple[int, ...]] = {
    "6_6": (0, 1, 2, 3, 4),
    "6_7": (0, 1, 2, 3, 4),
    "6_8": (1, 2, 3, 4, 5),
    "7_7": (2, 3, 4),
    "7_8": (2, 3, 4, 5),
    "8_8": (3, 4),
}


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def _build_tables() -> tuple[list[int], list[int], list[int], int]:
    triples = [
        (1 << a) | (1 << b) | (1 << c)
        for a, b, c in itertools.combinations(range(R_ROWS), 3)
    ]
    row_t = [0] * R_ROWS
    for ti, (a, b, c) in enumerate(itertools.combinations(range(R_ROWS), 3)):
        bit = 1 << ti
        row_t[a] |= bit
        row_t[b] |= bit
        row_t[c] |= bit
    all_t = (1 << len(triples)) - 1
    miss_lo = [0] * 128
    miss_hi = [0] * 128
    for sub in range(128):
        ml = 0
        mh = 0
        for r in range(7):
            if not ((sub >> r) & 1):
                ml |= row_t[r]
                mh |= row_t[r + 7]
        miss_lo[sub] = ml
        miss_hi[sub] = mh
    cov = [all_t ^ (miss_lo[m & 0x7F] | miss_hi[m >> 7]) for m in range(1 << R_ROWS)]

    all_w6 = [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), 6)]
    row_w6 = [0] * R_ROWS
    for idx, m in enumerate(all_w6):
        bit = 1 << idx
        for r in range(R_ROWS):
            if (m >> r) & 1:
                row_w6[r] |= bit
    th6 = [
        row_w6[a] & row_w6[b] & row_w6[c]
        for a, b, c in itertools.combinations(range(R_ROWS), 3)
    ]
    full6 = (1 << len(all_w6)) - 1
    return cov, all_w6, th6, full6


def apply_perm(mask: int, pi: tuple[int, ...]) -> int:
    out = 0
    for r in range(R_ROWS):
        if (mask >> r) & 1:
            out |= 1 << pi[r]
    return out


def build_wreath_stabilizer(cols16: tuple[int, int, int]) -> list[tuple[int, ...]]:
    for c in cols16:
        require(c.bit_count() == 8, "cols16 weight != 8")
        for p in range(7):
            require(((c >> (2 * p)) & 1) == ((c >> (2 * p + 1)) & 1), "cols16 not pair-constant")
    pair_masks = {sum(((c >> (2 * p)) & 1) << p for p in range(7)) for c in cols16}
    pauts = [
        perm
        for perm in itertools.permutations(range(7))
        if {sum(((pm >> i) & 1) << perm[i] for i in range(7)) for pm in pair_masks} == pair_masks
    ]
    require(len(pauts) == 6, f"Expected |pauts|=6, got {len(pauts)}")
    cols16_set = set(cols16)
    g_wreath: list[tuple[int, ...]] = []
    for fl in range(128):
        for perm7 in pauts:
            pi = [0] * R_ROWS
            for p in range(7):
                q = perm7[p]
                if (fl >> p) & 1:
                    pi[2 * p] = 2 * q + 1
                    pi[2 * p + 1] = 2 * q
                else:
                    pi[2 * p] = 2 * q
                    pi[2 * p + 1] = 2 * q + 1
            tpi = tuple(pi)
            require(len(set(tpi)) == R_ROWS, "Invalid permutation in G_wreath")
            require({apply_perm(c, tpi) for c in cols16} == cols16_set, "G_wreath element breaks cols16")
            g_wreath.append(tpi)
    require(len(g_wreath) == 768, f"Expected |G_wreath|=768, got {len(g_wreath)}")
    return g_wreath


def refute_k33free_9clique(
    c6_masks: list[int],
    c6_covs: list[int],
    g1_11: int,
    g2_11: int,
    need_k: int = 9,
) -> tuple[bool, str]:
    """Return (True, reason) iff NO K_{3,3}-free `need_k`-clique exists in `c6_masks`
    extending an 11-column prefix with single-covered triples `g1_11` and
    doubly-covered triples `g2_11`. Returns (False, 'SAT') if such a clique exists.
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


def verify_upstream_pr93_on_disk(pr93_path: Path, expected_xz_sha256: str) -> set[tuple[int, ...]]:
    require(HEX64_RE.match(expected_xz_sha256) is not None, "Expected PR93 SHA-256 must be 64 lowercase hex chars")
    require(pr93_path.is_file(), f"Missing upstream PR93 bundle: {pr93_path}")
    xz_bytes = (
        base64.b64decode(pr93_path.read_text(encoding="ascii"))
        if pr93_path.name.endswith(".b64")
        else pr93_path.read_bytes()
    )
    actual_sha = hashlib.sha256(xz_bytes).hexdigest()
    require(actual_sha == expected_xz_sha256, f"Upstream PR93 .xz SHA-256 mismatch: {actual_sha} != {expected_xz_sha256}")
    d93 = json.loads(lzma.decompress(xz_bytes).decode("utf-8"))
    open_k5 = {tuple(int(x) for x in clq) for clq in d93["p4_orb16_t5461_core32_farkas"]["open_clqs_by_k"]["5"]}
    return open_k5


def verify_k5_final2(
    pr93_path: Path = DEFAULT_PR93_BUNDLE,
    targets: dict[str, tuple[int, ...]] | None = None,
    expected_xz_sha256: str = EXPECTED_PR93_XZ_SHA256,
) -> dict[str, Any]:
    t0 = time.monotonic_ns()
    target_map = dict(TARGET_K5_CLIQUES if targets is None else targets)
    require(set(target_map.keys()) == set(TARGET_K5_CLIQUES.keys()), "Target clique key set mismatch")

    open_k5_pr93 = verify_upstream_pr93_on_disk(pr93_path, expected_xz_sha256)
    for cid, clq in target_map.items():
        require(clq == TARGET_K5_CLIQUES[cid], f"{cid}: canonical clique mismatch")
        require(clq in open_k5_pr93, f"{cid}: clique not in upstream PR93 open k=5 set")

    cov, all_w6, th6, full6 = _build_tables()
    g_wreath = build_wreath_stabilizer(COLS16)
    t5461_set = {apply_perm(5461, pi) for pi in g_wreath}
    core32 = sorted({apply_perm(r, pi) for r in CORE32_SEEDS for pi in g_wreath})
    core32_set = set(core32)
    require(len(t5461_set) == 128 and len(core32) == 32, "T5461 or core32 size mismatch")
    require(not (t5461_set & core32_set), "T5461 and core32 must be disjoint")

    compat6: dict[int, int] = {}
    ov_6_8 = set(P4_AP_TIGHT77["6_8"])
    ov_6_7 = set(P4_AP_TIGHT77["6_7"])
    for c in COLS16:
        acc = 0
        for idx, m in enumerate(all_w6):
            if (m & c).bit_count() in ov_6_8:
                acc |= 1 << idx
        compat6[c] = acc
    for c in core32_set | t5461_set:
        acc = 0
        for idx, m in enumerate(all_w6):
            if (m & c).bit_count() in ov_6_7:
                acc |= 1 << idx
        compat6[c] = acc

    g1_3 = 0
    g2_3 = 0
    bs6_3 = full6
    for c in COLS16:
        ct = cov[c]
        g2_3 |= g1_3 & ct
        g1_3 |= ct
        bs6_3 &= compat6[c]

    ov_7_8 = set(P4_AP_TIGHT77["7_8"])
    ov_7_7 = set(P4_AP_TIGHT77["7_7"])
    for m in core32:
        require((cov[m] & g2_3) == 0 and all((m & c).bit_count() in ov_7_8 for c in COLS16), "Invalid core32 mask")

    results_by_clique: dict[str, dict[str, Any]] = {}
    total_raw_triples = 0
    total_orbits = 0

    for cid in sorted(target_map.keys()):
        clq = target_map[cid]
        require(len(clq) == 5 and set(clq).issubset(t5461_set), f"{cid}: invalid T5461 5-clique")
        g1 = g1_3
        g2 = g2_3
        base_bs6 = bs6_3
        for idx_a, ma in enumerate(clq):
            require((cov[ma] & g2) == 0, f"{cid}: clique violates K_{{3,3}} with prefix")
            require(all((ma & c).bit_count() in ov_7_8 for c in COLS16), f"{cid}: bad 7_8 overlap")
            for mb in clq[:idx_a]:
                require((ma & mb).bit_count() in ov_7_7, f"{cid}: bad 7_7 overlap")
            ct = cov[ma]
            g2 |= g1 & ct
            g1 |= ct
            base_bs6 &= compat6[ma]

        clq_set = set(clq)
        stab = [pi for pi in g_wreath if {apply_perm(m, pi) for m in clq} == clq_set]
        for pi in stab:
            require({apply_perm(m, pi) for m in core32} == core32_set, f"{cid}: stabilizer breaks core32")

        c7_compat = [
            m
            for m in core32
            if (cov[m] & g2) == 0 and all((m & c).bit_count() in ov_7_7 for c in clq)
        ]
        raw_triples: list[tuple[int, int, int]] = []
        for i, m1 in enumerate(c7_compat):
            c1 = cov[m1]
            for j in range(i + 1, len(c7_compat)):
                m2 = c7_compat[j]
                if (m1 & m2).bit_count() not in ov_7_7 or (c1 & cov[m2] & g1) != 0:
                    continue
                g2_2 = g2 | (g1 & (c1 | cov[m2])) | (c1 & cov[m2])
                for k_i in range(j + 1, len(c7_compat)):
                    m3 = c7_compat[k_i]
                    if (cov[m3] & g2_2) != 0:
                        continue
                    if (m1 & m3).bit_count() in ov_7_7 and (m2 & m3).bit_count() in ov_7_7:
                        raw_triples.append((m1, m2, m3))

        orbits: dict[tuple[int, int, int], list[tuple[int, int, int]]] = {}
        for tr in raw_triples:
            best_rep: tuple[int, int, int] | None = None
            for pi in stab:
                img = tuple(sorted(apply_perm(x, pi) for x in tr))
                if best_rep is None or img < best_rep:
                    best_rep = img
            require(best_rep is not None, "Empty stabilizer")
            orbits.setdefault(best_rep, []).append(tr)

        covered_triples = sum(len(ms) for ms in orbits.values())
        exp = EXPECTED_ORBIT_SPECS[cid]
        require(len(stab) == exp["stab_order"], f"{cid}: stab_order {len(stab)} != {exp['stab_order']}")
        require(len(c7_compat) == exp["c7_compat"], f"{cid}: c7_compat {len(c7_compat)} != {exp['c7_compat']}")
        require(len(raw_triples) == covered_triples == exp["raw_core32_3cliques"], f"{cid}: raw_triples mismatch")
        require(len(orbits) == exp["canonical_11col_orbits"], f"{cid}: orbit count {len(orbits)} != {exp['canonical_11col_orbits']}")

        reason_counts: dict[str, int] = {}
        max_c6 = 0
        for rep in sorted(orbits.keys()):
            g1_11 = g1
            g2_11 = g2
            bs6 = base_bs6
            for c in rep:
                ct = cov[c]
                g2_11 |= g1_11 & ct
                g1_11 |= ct
                bs6 &= compat6[c]
            gg = g2_11
            while gg:
                lsb = gg & -gg
                bs6 &= ~th6[lsb.bit_length() - 1]
                gg ^= lsb
            c6_masks: list[int] = []
            c6_covs: list[int] = []
            bb = bs6
            while bb:
                lsb = bb & -bb
                idx = lsb.bit_length() - 1
                bb ^= lsb
                m6 = all_w6[idx]
                c6_masks.append(m6)
                c6_covs.append(cov[m6])
            if len(c6_masks) > max_c6:
                max_c6 = len(c6_masks)
            refuted, reason = refute_k33free_9clique(c6_masks, c6_covs, g1_11, g2_11, need_k=9)
            require(refuted, f"{cid}: unexpected satisfiable 9-clique at 11-col orbit {rep}")
            reason_counts[reason] = reason_counts.get(reason, 0) + 1

        total_raw_triples += len(raw_triples)
        total_orbits += len(orbits)
        results_by_clique[cid] = {
            "clq": list(clq),
            "stab_order": len(stab),
            "c7_compat": len(c7_compat),
            "raw_core32_3cliques": len(raw_triples),
            "canonical_11col_orbits": len(orbits),
            "max_c6_candidates": max_c6,
            "refutation_reasons": dict(sorted(reason_counts.items())),
        }

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        "status": "ZAR14X20_W134_N8EQ3_P4_T5461_K5_FINAL2_VERIFIED_OK",
        "profile": "8:3,7:8,6:9",
        "orb3_idx": 16,
        "cols3": list(COLS16),
        "upstream_pr93_xz_sha256": expected_xz_sha256,
        "t5461_orb16_closure": "CLOSED_77_OF_77_COMPLETE",
        "closed_k5_cliques": 2,
        "total_raw_core32_3cliques_refuted": total_raw_triples,
        "total_canonical_11col_orbits_refuted": total_orbits,
        "cliques": results_by_clique,
        "elapsed_ms": elapsed_ms,
    }


def main() -> int:
    pr93_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_PR93_BUNDLE
    res = verify_k5_final2(pr93_path=pr93_path)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
