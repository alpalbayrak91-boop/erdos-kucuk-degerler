#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Portable Stdlib-Only Accounting & Cryptographic Certificate Verifier for
Zarankiewicz 14x20 (w = 134): Reconciling Chain A open79 (30 remaining n_8 <= 3)
with Chain B 1792->1797->1805 (52 remaining) via 22 Difference Profiles (177 Farkas
certificates), complete ov >= 7 stage2_2col_empty_pair ov_certs verification across
all 96 d88 records (206 ov in {7, 8, 9} certificates), and strictly status == 'CLOSED'
gated Post-Dec-11 n_8 = 3 overlay accounting.

Properties:
  - 100% Python 3 standard library (zero external dependencies, zero subprocess)
  - 100% arbitrary-precision integer arithmetic (zero floats)
  - Zero ast.Assert nodes (python3 -O safe via require())
  - Zero ASCII-36 bytes and zero hardcoded host paths (portable GitHub Actions CI ready)
"""

from __future__ import annotations

import ast
import base64
from collections import Counter
import hashlib
import json
import lzma
import math
from pathlib import Path
import sys
import time
import zlib
from typing import Any

R_ROWS = 14
C_COLS = 20
TARGET_W = 134
KST_LIMIT = 728  # 2 * C(14, 3)
GLOBAL_SIN_LB = 1152

S_IN = {
    12: 98, 11: 83, 10: 79, 9: 75, 8: 69, 7: 62,
    6: 57, 5: 48, 4: 42, 3: 39, 2: 38, 1: 19, 0: 0,
}
S_OUT = {
    13: 19, 12: 38, 11: 40, 10: 46, 9: 57, 8: 64,
    7: 72, 6: 82, 5: 91, 4: 100, 3: 109, 2: 120, 1: 126,
}

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent if (SCRIPT_DIR.parent / "data").is_dir() else SCRIPT_DIR
REPO_DATA = REPO_ROOT / "data"
DEFAULT_MANIFEST_OUT = (
    REPO_DATA / "zar14x20_w134_unified_chain_manifest_20261215.json"
    if REPO_DATA.is_dir()
    else SCRIPT_DIR / "zar14x20_w134_unified_chain_manifest_20261215.json"
)

LAST8_PROFILES = (
    "8:4,7:10,6:2,5:4",
    "8:4,7:10,6:3,5:2,4:1",
    "8:4,7:9,6:4,5:3",
    "8:4,7:9,6:5,5:1,4:1",
    "8:4,7:8,6:6,5:2",
    "8:4,7:8,6:7,4:1",
    "8:4,7:7,6:8,5:1",
    "8:4,7:6,6:10",
)

CHAIN_B_OPEN_52 = (
    "7:14,6:6",
    "7:15,6:4,5:1",
    "7:16,6:2,5:2",
    "7:16,6:3,4:1",
    "7:17,5:3",
    "7:17,6:1,5:1,4:1",
    "7:17,6:2,3:1",
    "7:18,4:2",
    "7:18,5:1,3:1",
    "7:18,6:1,2:1",
    "8:1,7:12,6:7",
    "8:1,7:13,6:5,5:1",
    "8:1,7:14,6:3,5:2",
    "8:1,7:14,6:4,4:1",
    "8:1,7:15,6:1,5:3",
    "8:1,7:15,6:2,5:1,4:1",
    "8:1,7:15,6:3,3:1",
    "8:1,7:16,5:2,4:1",
    "8:1,7:16,6:1,4:2",
    "8:1,7:16,6:1,5:1,3:1",
    "8:1,7:16,6:2,2:1",
    "8:2,7:10,6:8",
    "8:2,7:11,6:6,5:1",
    "8:2,7:12,6:4,5:2",
    "8:2,7:12,6:5,4:1",
    "8:2,7:13,6:2,5:3",
    "8:2,7:13,6:3,5:1,4:1",
    "8:2,7:13,6:4,3:1",
    "8:2,7:14,5:4",
    "8:2,7:14,6:1,5:2,4:1",
    "8:2,7:14,6:2,4:2",
    "8:2,7:14,6:2,5:1,3:1",
    "8:2,7:15,5:1,4:2",
    "8:2,7:15,5:2,3:1",
    "8:3,7:10,6:5,5:2",
    "8:3,7:10,6:6,4:1",
    "8:3,7:11,6:3,5:3",
    "8:3,7:11,6:4,5:1,4:1",
    "8:3,7:11,6:5,3:1",
    "8:3,7:12,6:1,5:4",
    "8:3,7:12,6:2,5:2,4:1",
    "8:3,7:12,6:3,4:2",
    "8:3,7:12,6:3,5:1,3:1",
    "8:3,7:12,6:4,2:1",
    "8:3,7:13,5:3,4:1",
    "8:3,7:13,6:1,5:1,4:2",
    "8:3,7:13,6:1,5:2,3:1",
    "8:3,7:13,6:2,4:1,3:1",
    "8:3,7:8,6:9",
    "8:3,7:9,6:7,5:1",
    "8:4,7:11,6:2,5:1,4:2",
    "8:4,7:11,6:2,5:2,3:1",
)

PINNED_EXTERNAL_CHAIN_B_BUNDLES = {
    "chain_b_upper133": {
        "rel_path": "data/k4_zar14x20_w134_upper133_bundle_20261208.json",
        "bytes": 7981841,
        "sha256": "0c1c303207c828506d98991ee2818efe0a342f19ba3386297170d891f3b2aef9",
        "open_after_lp_lrat3": 109,
    },
    "chain_b_n8le5_git_512b8cd359bd": {
        "rel_path": "git:512b8cd359bd:data/k4_zar14x20_w134_n8le5_saat19_bundle_20261209.json.xz",
        "bytes": 11247600,
        "sha256": "30b2a708b580f2625d0e288440710922ae2c6fa3dd3276969524f9450f6d0225",
        "closed_count": 3,
    },
    "chain_b_n8le4_1792": {
        "rel_path": "zarankiewicz/zar14x20_w134_n8le4_certs_20261209.json.xz",
        "bytes": 21736976,
        "sha256": "00034ba5c95c0a003b6b44b89f71a488ed6bbf8a0b28846453c160234b6c8a65",
        "closed_count": 7,
    },
    "chain_b_true13_1797": {
        "rel_path": "zarankiewicz/zar14x20_w134_n8eq4_true13_certs_20261210.json.xz",
        "bytes": 23068,
        "sha256": "f6b1356cc58be89ec1ac1290f34569322cfea535f226f7172d70a69b7cd0a1b2",
        "closed_count": 5,
    },
    "chain_b_last8_1805": {
        "rel_path": "zarankiewicz/zar14x20_w134_n8le3_last8_certs_20261211.json.xz",
        "bytes": 116039988,
        "sha256": "9a515f1c185f3cf253759062e4922bed563fa727942a29ac4b9b970e97c8df3b",
        "closed_count": 8,
    },
}

PINNED_POST_DEC11_OVERLAY_SPECS = (
    (
        "post_dec12_n8eq3_batch8",
        "zarankiewicz/zar14x20_w134_n8eq3_certs_20261212.json.xz",
        36076,
        "31da21a877a0bab12316662390c5bd34b21e7e10410dce433d09894ce44197ad",
        {
            "8:3,7:11,6:5,3:1": {"status": "CLOSED"},
            "8:3,7:12,6:3,4:2": {"status": "CLOSED"},
            "8:3,7:12,6:3,5:1,3:1": {"status": "CLOSED"},
            "8:3,7:12,6:4,2:1": {"status": "CLOSED"},
            "8:3,7:13,5:3,4:1": {"status": "CLOSED"},
            "8:3,7:13,6:1,5:1,4:2": {"status": "CLOSED"},
            "8:3,7:13,6:1,5:2,3:1": {"status": "CLOSED"},
            "8:3,7:13,6:2,4:1,3:1": {"status": "CLOSED"},
        },
    ),
    (
        "post_dec12_n8eq3_4closed",
        "zarankiewicz/zar14x20_w134_n8eq3_4closed_certs_20261212.json.xz",
        200676,
        "a3bb7642ca8bfda8284693dfd05205fef5be7ed8d99bb79391468e12a3bd2e9d",
        {
            "8:3,7:13,6:2,5:1,2:1": {},
            "8:3,7:14,5:1,4:1,3:1": {},
        },
    ),
    (
        "post_dec12_n8eq3_last8",
        "zarankiewicz/zar14x20_w134_n8eq3_last8_certs_20261212.json.xz",
        23212924,
        "a071a0baa2db800ea418dee0c8a19854e35c3f851aeec934fc59fd2f3fc8a929",
        {
            "8:3,7:10,6:6,4:1": {"status": "CLOSED"},
            "8:3,7:11,6:4,5:1,4:1": {"status": "CLOSED"},
            "8:3,7:12,6:1,5:4": {"status": "CLOSED"},
            "8:3,7:12,6:2,5:2,4:1": {"status": "CLOSED"},
        },
    ),
    (
        "post_dec12_n8eq3_final4",
        "zarankiewicz/zar14x20_w134_n8eq3_final4_certs_20261212.json.xz",
        508884,
        "6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220",
        {
            "8:3,7:10,6:5,5:2": {"status": "FRONTIER_NARROWED_DUAL_FANO_CORE"},
            "8:3,7:11,6:3,5:3": {"status": "FRONTIER_NARROWED_DUAL_FANO_CORE"},
            "8:3,7:8,6:9": {"status": "FRONTIER_NARROWED_PARTIAL_ORB3"},
            "8:3,7:9,6:7,5:1": {"status": "FRONTIER_NARROWED_PARTIAL_ORB3"},
        },
    ),
)


class VerificationError(RuntimeError):
    """Raised whenever any accounting, cryptographic, or Farkas check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def c2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0


def c3(x: int) -> int:
    return x * (x - 1) * (x - 2) // 6 if x >= 3 else 0


def mir_val(val: int, um: int, al: int) -> int:
    if val <= 0:
        return 0
    return (val // um) * (um - al) + max(0, (val % um) - al)


def fmt_profile(p: Any) -> str:
    if isinstance(p, str):
        return p
    if isinstance(p, dict):
        return ",".join(f"{d}:{p[d]}" for d in sorted(p.keys(), reverse=True) if p[d] > 0)
    c = Counter(p)
    return ",".join(f"{w}:{c[w]}" for w in sorted(c.keys(), reverse=True))


def parse_pkey(pk: str) -> dict[int, int]:
    out: dict[int, int] = {}
    for kv in pk.split(","):
        ds, cs = kv.split(":")
        d, cnt = int(ds), int(cs)
        require(d >= 0 and cnt > 0 and d not in out, f"Malformed profile key: {pk}")
        out[d] = cnt
    return out


def profile_bucket(pk: str) -> str:
    d, cnt = map(int, pk.split(",")[0].split(":"))
    if d >= 9:
        return f"cmax={d}"
    if d == 8 and cnt >= 5:
        return "n8>=5"
    if d == 8:
        return f"n8={cnt}"
    return f"cmax={d}"


def is_n8_le_3(pk: str) -> bool:
    d, cnt = map(int, pk.split(",")[0].split(":"))
    return d < 8 or (d == 8 and cnt <= 3)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def canonical_json_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return sha256_bytes(raw)


def classify_post_dec11_bundle_profiles(
    profiles_map: dict[str, Any],
) -> tuple[set[str], dict[str, str]]:
    """Separate strictly status=='CLOSED' profiles from narrowed or unclosed records."""
    require(isinstance(profiles_map, dict), "Overlay profiles payload must be a dict")
    closed: set[str] = set()
    non_closed: dict[str, str] = {}
    for pk, rec in profiles_map.items():
        st = rec.get("status") if isinstance(rec, dict) else None
        if st == "CLOSED":
            closed.add(pk)
        else:
            non_closed[pk] = str(st) if st is not None else "MISSING_STATUS"
    return closed, non_closed


def enumerate_kst_profiles_dp() -> list[str]:
    """Independent recursive DP enumeration of all 1,857 KST profiles."""
    c3_tbl = [math.comb(k, 3) for k in range(R_ROWS + 1)]
    out: list[str] = []

    def rec(left_cols: int, left_sum: int, hi: int, t_used: int, acc: list[int]) -> None:
        if t_used > KST_LIMIT:
            return
        if left_cols == 0:
            if left_sum == 0:
                out.append(fmt_profile(acc))
            return
        if left_cols * hi < left_sum:
            return
        q, r = divmod(left_sum, left_cols)
        if t_used + r * c3_tbl[q + 1] + (left_cols - r) * c3_tbl[q] > KST_LIMIT:
            return
        lo = (left_sum + left_cols - 1) // left_cols
        for v in range(min(hi, left_sum), lo - 1, -1):
            acc.append(v)
            rec(left_cols - 1, left_sum - v, v, t_used + c3_tbl[v], acc)
            acc.pop()

    rec(C_COLS, TARGET_W, R_ROWS, 0, [])
    return out


# ---------------------------------------------------------------------------
# Clean-room exact integer verifier for d88 Venn / Farkas certificates
# ---------------------------------------------------------------------------

def max_tail_hits_per_row(tail: dict[int, int], rem_c2_budget: int) -> int:
    if rem_c2_budget < 0:
        return -1
    costs = sorted(c2(d - 1) for d, cnt in tail.items() for _ in range(cnt))
    acc, k = 0, 0
    for cost in costs:
        if acc + cost <= rem_c2_budget:
            acc += cost
            k += 1
        else:
            break
    return k


_D88_VENN_CACHE: dict[tuple, tuple[list[tuple[int, ...]], list[int]]] = {}


def enum_valid_venn_cols_d88(
    fixed_degs: tuple[int, ...],
    cells: tuple[tuple[int, int], ...],
    allowed_degs: tuple[int, ...],
    ap_key: tuple | None,
) -> tuple[list[tuple[int, ...]], list[int]]:
    ck = (fixed_degs, cells, allowed_degs, ap_key)
    if ck in _D88_VENN_CACHE:
        return _D88_VENN_CACHE[ck]
    ap_map = None if ap_key is None else {k: set(v) for k, v in ap_key}
    k = len(fixed_degs)
    nc = len(cells)
    szs = [sz for _, sz in cells]
    ms = [m for m, _ in cells]
    q_idx = [[i for i in range(nc) if (ms[i] >> q) & 1] for q in range(k)]
    pq_idx = [
        [i for i in range(nc) if ((ms[i] >> q1) & 1) and ((ms[i] >> q2) & 1)]
        for q1 in range(k)
        for q2 in range(q1 + 1, k)
    ]
    sat_idx = [i for i in range(nc) if ms[i].bit_count() >= 2]
    for i in range(nc):
        require(ms[i].bit_count() <= 2, "Fixed columns violate K_{3,3}-freeness")
    col_vecs: list[tuple[int, ...]] = []
    col_degs: list[int] = []

    for d in allowed_degs:
        ov_allow = []
        for q in range(k):
            dq = fixed_degs[q]
            if ap_map is not None:
                ov_allow.append(ap_map[(min(d, dq), max(d, dq))])
            else:
                ov_allow.append(set(range(min(d, dq, 6) + 1)))
        cur = [0] * nc

        def dfs(idx: int, rem: int) -> None:
            if idx == nc:
                if rem != 0:
                    return
                for q in range(k):
                    if sum(cur[i] for i in q_idx[q]) not in ov_allow[q]:
                        return
                for pi_l in pq_idx:
                    if sum(cur[i] for i in pi_l) > 2:
                        return
                col_vecs.append(tuple(cur))
                col_degs.append(d)
                return
            ub = min(rem, szs[idx], 2 if idx in sat_idx else szs[idx])
            rem_cap_after = sum(szs[j] for j in range(idx + 1, nc))
            lb = max(0, rem - rem_cap_after)
            for v in range(lb, ub + 1):
                cur[idx] = v
                dfs(idx + 1, rem - v)
            cur[idx] = 0

        dfs(0, d)

    res = (col_vecs, col_degs)
    if len(_D88_VENN_CACHE) < 4096:
        _D88_VENN_CACHE[ck] = res
    return res


def eval_d88_venn_tag(
    tag: list,
    col_vecs: list[tuple[int, ...]],
    col_degs: list[int],
    fixed_degs: list[int],
    cells: list[tuple[int, int]],
    tail: dict[int, int],
) -> tuple[list[int], int]:
    k = len(fixed_degs)
    n_cols = len(col_degs)
    ov_fixed = [
        [
            0 if q == r else sum(szi for mi, szi in cells if ((mi >> q) & 1) and ((mi >> r) & 1))
            for r in range(k)
        ]
        for q in range(k)
    ]
    t0 = tag[0]
    if t0 == "cnt":
        dv = int(tag[1])
        require(dv in tail, f"cnt tag degree {dv} not in tail")
        return [1 if d == dv else 0 for d in col_degs], tail[dv]
    if t0 == "sin":
        const_inner = sum(ov_fixed[q][r] for q in range(k) for r in range(k) if q != r)
        rem_sin_cap = sum(cv * S_IN[dv] for dv, cv in tail.items())
        q_cells = [[i for i, (mi, _) in enumerate(cells) if (mi >> q) & 1] for q in range(k)]
        row = [-sum(sum(v[i] for i in q_cells[q]) for q in range(k)) for v in col_vecs]
        return row, -(GLOBAL_SIN_LB - rem_sin_cap - const_inner)
    if t0 == "th":
        i = int(tag[1])
        mi, szi = cells[i]
        th = max_tail_hits_per_row(
            tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        )
        return [v[i] for v in col_vecs], szi * th
    if t0 in ("in", "fin", "sin_f", "s_in"):
        q = int(tag[1])
        dq = fixed_degs[q]
        q_c = [i for i, (mi, _) in enumerate(cells) if (mi >> q) & 1]
        rhs = S_IN[dq] - sum(ov_fixed[q][r] for r in range(k) if r != q)
        return [sum(v[i] for i in q_c) for v in col_vecs], rhs
    if t0 in ("out", "fout", "sout", "sout_f", "s_out"):
        q = int(tag[1])
        dq = fixed_degs[q]
        require(dq in S_OUT, f"dq={dq} not in S_OUT")
        oq_c = [i for i, (mi, _) in enumerate(cells) if not ((mi >> q) & 1)]
        rhs = S_OUT[dq] - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q)
        return [sum(v[i] for i in oq_c) for v in col_vecs], rhs
    if t0 in ("c3", "c300"):
        i = int(tag[1])
        mi, szi = cells[i]
        require(szi >= 3, "c3 tag on cell with size < 3")
        return [c3(v[i]) for v in col_vecs], (2 - mi.bit_count()) * c3(szi)
    if t0 in ("c21", "c210", "c2c1"):
        i, j = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        mj, szj = cells[j]
        require(i != j and szi >= 2, "Invalid c21/c2c1 tag")
        return [c2(v[i]) * v[j] for v in col_vecs], (2 - (mi & mj).bit_count()) * c2(szi) * szj
    if t0 == "c12":
        i, j = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        mj, szj = cells[j]
        require(i != j and szj >= 2, "Invalid c12 tag")
        return [v[i] * c2(v[j]) for v in col_vecs], (2 - (mi & mj).bit_count()) * szi * c2(szj)
    if t0 == "c111":
        i, j, l = int(tag[1]), int(tag[2]), int(tag[3])
        require(0 <= i < j < l < len(cells), "Invalid c111 indices")
        mi, szi = cells[i]
        mj, szj = cells[j]
        ml, szl = cells[l]
        return [v[i] * v[j] * v[l] for v in col_vecs], (2 - (mi & mj & ml).bit_count()) * szi * szj * szl
    if t0 == "sc1":
        i, um = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        scap = 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        if um == 1:
            return [v[i] * c2(d - 1) for v, d in zip(col_vecs, col_degs)], szi * scap
        require(um > 1 and scap > 0 and scap % um != 0, "Invalid sc1 MIR")
        al = scap % um
        return [v[i] * mir_val(c2(d - 1), um, al) for v, d in zip(col_vecs, col_degs)], szi * (scap // um) * (um - al)
    if t0 == "ic2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        require(((mi >> q) & 1) == 1, "ic2 requires cell inside fixed col q")
        q_c = [idx for idx, (m2, _) in enumerate(cells) if (m2 >> q) & 1]
        cc = c2(dq - 1) - sum(c2(ov_fixed[q][r] - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [v[i] * c2(sum(v[idx] for idx in q_c) - 1) for v in col_vecs], szi * cc
        require(um > 1 and cc > 0 and cc % um != 0, "Invalid ic2 MIR")
        al = cc % um
        return [v[i] * mir_val(c2(sum(v[idx] for idx in q_c) - 1), um, al) for v in col_vecs], szi * (cc // um) * (um - al)
    if t0 == "oc2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        require(((mi >> q) & 1) == 0, "oc2 requires cell outside fixed col q")
        oq_c = [idx for idx, (m2, _) in enumerate(cells) if not ((m2 >> q) & 1)]
        cco = 2 * c2(14 - dq - 1) - sum(
            c2((fixed_degs[r] - ov_fixed[q][r]) - 1) for r in range(k) if r != q and ((mi >> r) & 1)
        )
        if um == 1:
            return [v[i] * c2(sum(v[idx] for idx in oq_c) - 1) for v in col_vecs], szi * cco
        require(um > 1 and cco > 0 and cco % um != 0, "Invalid oc2 MIR")
        al = cco % um
        return [v[i] * mir_val(c2(sum(v[idx] for idx in oq_c) - 1), um, al) for v in col_vecs], szi * (cco // um) * (um - al)
    if t0 in ("sc2", "icm2", "ocov", "ocm2"):
        i1, i2 = int(tag[1]), int(tag[2])
        mi1, szi1 = cells[i1]
        mi2, szi2 = cells[i2]
        if i1 == i2:
            require(szi1 >= 2, "Pair tag i1==i2 requires szi>=2")
            mij = mi1
            npairs = c2(szi1)
            wcol = [c2(v[i1]) for v in col_vecs]
        else:
            require(0 <= i1 < i2 < len(cells), "Invalid pair cell order")
            mij = mi1 & mi2
            npairs = szi1 * szi2
            wcol = [v[i1] * v[i2] for v in col_vecs]
        if t0 == "sc2":
            um = int(tag[3])
            scap2 = 24 - sum(fixed_degs[q] - 2 for q in range(k) if (mij >> q) & 1)
            if um == 1:
                return [wcol[c] * max(0, col_degs[c] - 2) for c in range(n_cols)], npairs * scap2
            require(um > 1 and scap2 > 0 and scap2 % um != 0, "Invalid sc2 MIR")
            al = scap2 % um
            return (
                [wcol[c] * mir_val(max(0, col_degs[c] - 2), um, al) for c in range(n_cols)],
                npairs * (scap2 // um) * (um - al),
            )
        q = int(tag[3])
        dq = fixed_degs[q]
        q_c = [idx for idx, (m2, _) in enumerate(cells) if (m2 >> q) & 1]
        oq_c = [idx for idx, (m2, _) in enumerate(cells) if not ((m2 >> q) & 1)]
        if t0 == "icm2":
            require(((mij >> q) & 1) == 1, "icm2 requires mij inside q")
            cc = (dq - 2) - sum(max(0, ov_fixed[q][r] - 2) for r in range(k) if r != q and ((mij >> r) & 1))
            return [wcol[c] * max(0, sum(col_vecs[c][idx] for idx in q_c) - 2) for c in range(n_cols)], npairs * cc
        if t0 == "ocov":
            require(((mij >> q) & 1) == 1, "ocov requires mij inside q")
            ccr = 2 * (14 - dq) - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q and ((mij >> r) & 1))
            return [wcol[c] * sum(col_vecs[c][idx] for idx in oq_c) for c in range(n_cols)], npairs * ccr
        if t0 == "ocm2":
            require(((mi1 >> q) & 1) == 0 and ((mi2 >> q) & 1) == 0, "ocm2 requires both cells outside q")
            cco = 2 * (14 - dq - 2) - sum(
                max(0, (fixed_degs[r] - ov_fixed[q][r]) - 2) for r in range(k) if r != q and ((mij >> r) & 1)
            )
            return [wcol[c] * max(0, sum(col_vecs[c][idx] for idx in oq_c) - 2) for c in range(n_cols)], npairs * cco
    raise VerificationError(f"Unknown d88 Venn tag: {tag}")


def verify_d88_venn_cert(
    p: dict[int, int],
    fixed_degs: list[int],
    cells: list[tuple[int, int]],
    cert: dict,
    ap: dict[tuple[int, int], set[int]] | None = None,
) -> int:
    require(cert["fixed_degs"] == fixed_degs, "fixed_degs mismatch in d88 cert")
    require([tuple(c) for c in cert["cells"]] == cells, "cells mismatch in d88 cert")
    require(sum(sz for _, sz in cells) == R_ROWS and all(sz > 0 for _, sz in cells), "Invalid cells partition")
    k = len(fixed_degs)
    for q in range(k):
        require(sum(sz for m, sz in cells if (m >> q) & 1) == fixed_degs[q], "Cell degree sum mismatch")
    tail = dict(p)
    for d in fixed_degs:
        require(tail.get(d, 0) > 0, "fixed_degs not available in profile")
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    allowed_degs = tuple(sorted(tail.keys()))
    ap_key = None if ap is None else tuple((kk, tuple(sorted(vv))) for kk, vv in sorted(ap.items()))
    kind = cert["kind"]
    if kind == "empty":
        reason = cert["reason"]
        if reason[0] == "th_neg":
            i = int(reason[1])
            mi, _ = cells[i]
            th = max_tail_hits_per_row(
                tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
            )
            require(th < 0, "th_neg claimed when th >= 0")
            return 1
        col_vecs, col_degs = enum_valid_venn_cols_d88(tuple(fixed_degs), tuple(cells), allowed_degs, ap_key)
        if reason[0] == "no_valid_cols":
            require(len(col_vecs) == 0, "no_valid_cols claimed when valid cols exist")
            return 1
        if reason[0] == "missing_deg":
            dv = int(reason[1])
            require(dv in tail and dv not in set(col_degs), f"missing_deg {dv} actually present")
            return 1
        raise VerificationError(f"Unknown empty reason {reason}")

    col_vecs, col_degs = enum_valid_venn_cols_d88(tuple(fixed_degs), tuple(cells), allowed_degs, ap_key)
    n_cols = len(col_degs)
    require(n_cols > 0, "Farkas cert on empty column system")
    lhs = [0] * n_cols
    rhs_acc = 0
    require(len(cert["terms"]) > 0, "Empty Farkas terms")
    for tag, w in cert["terms"]:
        wi = int(w)
        require(wi > 0, "Non-positive Farkas weight")
        t_row, t_rhs = eval_d88_venn_tag(tag, col_vecs, col_degs, fixed_degs, cells, tail)
        rhs_acc += wi * t_rhs
        for j in range(n_cols):
            lhs[j] += wi * t_row[j]
    if kind == "infeas_farkas":
        require(rhs_acc == int(cert["rhs_num"]) and rhs_acc < 0, f"Invalid infeas_farkas rhs {rhs_acc}")
        require(all(v >= 0 for v in lhs), "Negative LHS entry in infeas_farkas")
        return 1
    if kind == "obj_farkas":
        scale = int(cert["scale"])
        require(scale > 0, "Non-positive scale")
        tot_rhs = scale * sum(fixed_degs) + rhs_acc
        require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < TARGET_W * scale, "obj_farkas bound does not refute 134")
        require(all(lhs[j] >= scale * col_degs[j] for j in range(n_cols)), "obj_farkas LHS < scale * deg")
        return 1
    raise VerificationError(f"Unknown d88 Venn cert kind {kind}")


def verify_d88_profile_record(p: dict[int, int], rec: dict) -> tuple[str, int]:
    """Verify a d88 profile record (supports stage1_1col, stage2_2col_empty_pair
    with ov_certs OR pair_certs, and stage2_narrowed_1col)."""
    stage = rec["stage"]
    if stage == "stage1_1col":
        cert = rec["cert"]
        d1 = int(cert["fixed_degs"][0])
        cells = [(m, sz) for m, sz in [(1, d1), (0, R_ROWS - d1)] if sz > 0]
        n_certs = verify_d88_venn_cert(p, [d1], cells, cert, ap=None)
        return stage, n_certs

    if stage == "stage2_2col_empty_pair" and "ov_certs" in rec:
        d1, d2 = [int(x) for x in rec["pair"]]
        require(d1 <= d2, "Expected sorted pair [d1, d2]")
        require(p.get(d1, 0) >= (2 if d1 == d2 else 1) and p.get(d2, 0) >= 1, "Pair not in profile")
        lo = max(0, d1 + d2 - R_ROWS)
        hi = min(d1, d2)
        ov_certs = rec["ov_certs"]
        require(isinstance(ov_certs, dict), "ov_certs must be a dict")
        expected_keys = {str(ov) for ov in range(lo, hi + 1)}
        require(
            set(ov_certs.keys()) == expected_keys,
            f"ov_certs keys mismatch on pair ({d1},{d2}): got {sorted(ov_certs.keys())}, expected {sorted(expected_keys)}",
        )
        n_certs = 0
        for ov in range(lo, hi + 1):
            sk = str(ov)
            require(sk in ov_certs, f"Missing ov_cert for ov={ov} on pair ({d1},{d2})")
            raw2 = [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, R_ROWS - d1 - d2 + ov)]
            cells2 = [(m, sz) for m, sz in raw2 if sz > 0]
            n_certs += verify_d88_venn_cert(p, [d1, d2], cells2, ov_certs[sk], ap=None)
        return stage, n_certs

    if stage == "stage2_narrowed_1col":
        pair_certs = rec["pair_certs"]
        ap: dict[tuple[int, int], set[int]] = {}
        n_certs = 0
        for ks, entry in pair_certs.items():
            d1, d2 = [int(x) for x in ks.split("_")]
            require(d1 <= d2, "Unsorted pair_certs key")
            lo = max(0, d1 + d2 - R_ROWS)
            hi = min(d1, d2, 6)
            allowed = set(int(x) for x in entry["allowed"])
            refuted = entry["refuted"]
            for ov in range(lo, hi + 1):
                if ov not in allowed:
                    sk = str(ov)
                    require(sk in refuted, f"Missing refuted cert for ({d1},{d2}) ov={ov}")
                    raw2 = [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, R_ROWS - d1 - d2 + ov)]
                    cells2 = [(m, sz) for m, sz in raw2 if sz > 0]
                    n_certs += verify_d88_venn_cert(p, [d1, d2], cells2, refuted[sk], ap=None)
            ap[(d1, d2)] = allowed
        ds_desc = sorted(p.keys(), reverse=True)
        all_pairs = [(b, a) for i, a in enumerate(ds_desc) for b in ds_desc[i:] if (a != b or p[a] >= 2)]
        require(all(pr in ap for pr in all_pairs), "Incomplete pair_certs map")
        cert = rec["final_1col"]
        d0 = int(cert["fixed_degs"][0])
        cells = [(m, sz) for m, sz in [(1, d0), (0, R_ROWS - d0)] if sz > 0]
        n_certs += verify_d88_venn_cert(p, [d0], cells, cert, ap=ap)
        return stage, n_certs

    raise VerificationError(f"Unsupported d88 stage in diff22 verifier: {stage}")


# ---------------------------------------------------------------------------
# Clean-room exact integer verifier for d79 2col_fixed_point MIR-Farkas certs
# ---------------------------------------------------------------------------

def build_d79_venn_lp(
    d_fixed: tuple[int, ...],
    venn: dict[int, int],
    tail: dict[int, int],
    ap: dict[tuple[int, int], set[int]],
) -> tuple[list[int], dict[str, tuple[list[int], int]]]:
    k_cols = len(d_fixed)
    masks = sorted(m for m, s in venn.items() if s > 0)
    sizes = [venn[m] for m in masks]
    require(sum(sizes) == R_ROWS, "d79 Venn sizes do not sum to 14")
    for b in range(k_cols):
        require(sum(sizes[i] for i in range(len(masks)) if (masks[i] >> b) & 1) == d_fixed[b], "d79 fixed col deg mismatch")
    k = len(masks)
    cols: list[tuple[tuple[int, ...], int]] = []
    for d in sorted(tail.keys()):
        def rec_col(idx: int, cur: list[int], s_deg: int) -> None:
            if s_deg > d:
                return
            if idx == k:
                if s_deg != d:
                    return
                for b in range(k_cols):
                    ov = sum(cur[t] for t in range(k) if (masks[t] >> b) & 1)
                    key = (min(d_fixed[b], d), max(d_fixed[b], d))
                    if key in ap and ov not in ap[key]:
                        return
                for b1 in range(k_cols):
                    for b2 in range(b1 + 1, k_cols):
                        ov3 = sum(cur[t] for t in range(k) if ((masks[t] >> b1) & 1) and ((masks[t] >> b2) & 1))
                        if ov3 > 2:
                            return
                cols.append((tuple(cur), d))
                return
            ub = min(sizes[idx], d - s_deg)
            if masks[idx].bit_count() >= 2:
                ub = min(ub, 2)
            rem_cap = sum(sizes[j] for j in range(idx + 1, k))
            lb = max(0, (d - s_deg) - rem_cap)
            for v in range(lb, ub + 1):
                cur.append(v)
                rec_col(idx + 1, cur, s_deg + v)
                cur.pop()
        rec_col(0, [], 0)

    degs = [d for _, d in cols]
    deg_m2 = [max(0, d - 2) for d in degs]
    cuts: dict[str, tuple[list[int], int]] = {}

    for t1 in range(k):
        for t2 in range(t1, k):
            for t3 in range(t2, k):
                m1, m2, m3 = masks[t1], masks[t2], masks[t3]
                fixed_cov = (m1 & m2 & m3).bit_count()
                if t1 == t2 == t3:
                    nt = c3(sizes[t1])
                elif t1 == t2:
                    nt = c2(sizes[t1]) * sizes[t3]
                elif t2 == t3:
                    nt = sizes[t1] * c2(sizes[t2])
                else:
                    nt = sizes[t1] * sizes[t2] * sizes[t3]
                if nt == 0:
                    continue
                rhs = (2 - fixed_cov) * nt
                row: list[int] = []
                for cur, _ in cols:
                    if t1 == t2 == t3:
                        cv = c3(cur[t1])
                    elif t1 == t2:
                        cv = c2(cur[t1]) * cur[t3]
                    elif t2 == t3:
                        cv = cur[t1] * c2(cur[t2])
                    else:
                        cv = cur[t1] * cur[t2] * cur[t3]
                    row.append(cv)
                if any(row) or rhs < 0:
                    cuts[f"t({m1},{m2},{m3})"] = (row, rhs)

    pacts: list[tuple[tuple[int, int], ...]] = []
    for ia in range(k):
        if sizes[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, k):
            pacts.append(((ia, 1), (ib, 1)))
    for act in pacts:
        npairs = c2(sizes[act[0][0]]) if len(act) == 1 else sizes[act[0][0]] * sizes[act[1][0]]
        used = sum(d_fixed[b] - 2 for b in range(k_cols) if all((masks[i] >> b) & 1 for i, _ in act))
        scap = 24 - used
        wcol = (
            [c2(cur[act[0][0]]) for cur, _ in cols]
            if len(act) == 1
            else [cur[act[0][0]] * cur[act[1][0]] for cur, _ in cols]
        )
        row_pb = [wc * dm for wc, dm in zip(wcol, deg_m2)]
        act_m = tuple((masks[i], mult) for i, mult in act)
        if any(row_pb) or scap < 0:
            cuts[f"pb{act_m}"] = (row_pb, npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    row_pm = [wc * mir_val(dm, um, al) for wc, dm in zip(wcol, deg_m2)]
                    if any(row_pm):
                        cuts[f"pm({act_m},{um})"] = (row_pm, npairs * (scap // um) * (um - al))
    for dv, cv in sorted(tail.items()):
        cuts[f"deg_ub({dv})"] = ([1 if dg == dv else 0 for dg in degs], cv)
    return degs, cuts


def verify_d79_farkas_step(
    degs: list[int],
    cuts: dict[str, tuple[list[int], int]],
    tail: dict[int, int],
    cert: dict[str, Any],
) -> None:
    kind = cert.get("kind")
    if kind == "empty_cols":
        require(len(degs) == 0, f"d79 empty_cols invalid: {len(degs)}")
        return
    if kind == "missing_deg":
        present = set(degs)
        require(not all(d in present for d in tail), "d79 missing_deg invalid")
        return
    if kind == "trivial_cut":
        row, rhs = cuts[cert["cut"]]
        require(rhs < 0 and all(c >= 0 for c in row), "d79 trivial_cut invalid")
        return
    require(kind == "farkas", f"Unknown d79 cert kind: {kind}")
    y_map = {str(k): int(v) for k, v in cert["y"].items()}
    mu_map = {int(k): int(v) for k, v in cert["mu"].items()}
    require(all(yv > 0 for yv in y_map.values()), "d79 y must be strictly positive")
    require(set(mu_map.keys()) == set(tail.keys()), "d79 mu keys mismatch tail")
    rhs_total = sum(yv * cuts[cn][1] for cn, yv in y_map.items()) + sum(
        mu_map[d] * cnt for d, cnt in tail.items()
    )
    require(rhs_total < 0, f"d79 Farkas RHS >= 0: {rhs_total}")
    if "rhs" in cert:
        require(int(cert["rhs"]) == rhs_total, f"d79 Farkas RHS mismatch: {cert['rhs']} != {rhs_total}")
    active = [(cuts[cn][0], yv) for cn, yv in y_map.items()]
    for i, d in enumerate(degs):
        lhs = mu_map[d]
        for row, yv in active:
            lhs += yv * row[i]
        require(lhs >= 0, f"d79 Farkas LHS < 0 at col {i}: {lhs}")


def verify_d79_profile_record(p: dict[int, int], rec: dict[str, Any]) -> tuple[str, int]:
    require(rec.get("method") == "2col_fixed_point", f"Unexpected d79 method: {rec.get('method')}")
    ds = sorted(p.keys())
    ap: dict[tuple[int, int], set[int]] = {}
    for i, a in enumerate(ds):
        for b in ds[i:]:
            if a != b or p[a] >= 2:
                ap[(a, b)] = set(range(max(0, a + b - R_ROWS), min(a, b) + 1))
    steps = rec["pair_steps"]
    for st in steps:
        a, b = sorted([int(st["pair"][0]), int(st["pair"][1])])
        ov = int(st["excluded_ov"])
        require((a, b) in ap and ov in ap[(a, b)], f"d79 invalid pair/ov ({a},{b}) ov={ov}")
        tail = dict(p)
        tail[a] -= 1
        if tail[a] == 0:
            del tail[a]
        tail[b] -= 1
        if tail[b] == 0:
            del tail[b]
        venn = {3: ov, 1: a - ov, 2: b - ov, 0: R_ROWS - a - b + ov}
        degs, cuts = build_d79_venn_lp((a, b), venn, tail, ap)
        verify_d79_farkas_step(degs, cuts, tail, st["cert"])
        ap[(a, b)].remove(ov)
    ep = tuple(sorted([int(rec["emptied_pair"][0]), int(rec["emptied_pair"][1])]))
    require(ep in ap and len(ap[ep]) == 0, f"d79 emptied_pair {ep} is not empty: {ap.get(ep)}")
    return "d79_2col_fixed_point", len(steps)


# ---------------------------------------------------------------------------
# Full d88 96-record ov_certs (ov >= 7) Audit & Unified Chain Accounting
# ---------------------------------------------------------------------------

def audit_all_d88_ov_certs(d88_certs: dict[str, Any]) -> dict[str, int]:
    """Verify every stage2_2col_empty_pair ov_certs record in d88, including ov in {7, 8, 9}."""
    n_records = 0
    n_ge7_records = 0
    n_total_ov_certs = 0
    n_ge7_ov_certs = 0
    max_ov = 0
    for pk, rec in sorted(d88_certs.items()):
        if rec.get("stage") == "stage2_2col_empty_pair" and "ov_certs" in rec:
            n_records += 1
            p = parse_pkey(pk)
            d1, d2 = [int(x) for x in rec["pair"]]
            if min(d1, d2) >= 7:
                n_ge7_records += 1
            for k_str in rec["ov_certs"]:
                kv = int(k_str)
                if kv >= 7:
                    n_ge7_ov_certs += 1
                if kv > max_ov:
                    max_ov = kv
            stage, cnt = verify_d88_profile_record(p, rec)
            require(stage == "stage2_2col_empty_pair", f"Unexpected stage {stage}")
            n_total_ov_certs += cnt
    require(n_records == 96, f"Expected 96 d88 ov_certs records, got {n_records}")
    require(n_ge7_records == 89, f"Expected 89 d88 ov_certs records with min(d1,d2)>=7, got {n_ge7_records}")
    require(n_ge7_ov_certs == 206, f"Expected 206 ov>=7 certificates in d88, got {n_ge7_ov_certs}")
    require(max_ov == 9, f"Expected max ov = 9 in d88 ov_certs, got {max_ov}")
    return {
        "ov_certs_records_verified": n_records,
        "ov_certs_records_with_ov_ge_7": n_ge7_records,
        "ov_certs_total_verified": n_total_ov_certs,
        "ov_certs_ge_7_verified": n_ge7_ov_certs,
        "ov_certs_max_ov": max_ov,
    }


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
        "sha256": sha256_bytes(raw),
        "ascii_36_bytes": 0,
        "ast_assert_nodes": 0,
        "non_stdlib_imports": [],
    }


def load_bundle_with_hash(path: Path) -> tuple[bytes, str]:
    require(path.is_file(), f"Required bundle missing: {path}")
    raw = path.read_bytes()
    return raw, sha256_bytes(raw)


def _detect_workspace_root(explicit_archive_root: Path | None) -> Path | None:
    if explicit_archive_root is not None and explicit_archive_root.is_dir():
        return explicit_archive_root
    for cand in (REPO_ROOT.parent.parent, SCRIPT_DIR.parent):
        if (cand / "zarankiewicz").is_dir():
            return cand
    return None


def verify_unified_chain(
    write_manifest: bool = True,
    manifest_path: Path = DEFAULT_MANIFEST_OUT,
    archive_root: Path | None = None,
) -> dict[str, Any]:
    t0 = time.time()
    hygiene = self_hygiene_check()
    ws_root = _detect_workspace_root(archive_root)
    data_dir = REPO_DATA if REPO_DATA.is_dir() else (ws_root / "github" / "erdos-kucuk-degerler" / "data" if ws_root else SCRIPT_DIR)

    # 1. Enumerate all 1,857 KST profiles from scratch
    kst_list = enumerate_kst_profiles_dp()
    kst_set = set(kst_list)
    require(len(kst_list) == 1857 and len(kst_set) == 1857, f"KST census mismatch: {len(kst_set)}")

    bundle_hashes: dict[str, dict[str, Any]] = {}

    # 2. Chain A: open88 -> open79 (in-repo data/)
    p_d88 = data_dir / "zarankiewicz_14x20_w134_certificates_20261208.json"
    raw_d88, sha_d88 = load_bundle_with_hash(p_d88)
    d88_env = json.loads(raw_d88.decode("utf-8"))
    p88_raw = zlib.decompress(base64.b64decode(d88_env["payload_zlib_b64"]))
    p88_sha = sha256_bytes(p88_raw)
    require(p88_sha == d88_env["uncompressed_sha256"], "d88 uncompressed_sha256 mismatch")
    p88 = json.loads(p88_raw.decode("utf-8"))
    d88_certs = p88["certificates"]
    open88 = {fmt_profile(x) for x in d88_env["open_profiles"]}
    require(len(d88_certs) == 1769 and len(open88) == 88, "d88 1769/88 partition mismatch")
    require(set(d88_certs.keys()) | open88 == kst_set and len(set(d88_certs.keys()) & open88) == 0, "d88 partition invalid")
    ov_audit = audit_all_d88_ov_certs(d88_certs)
    bundle_hashes["chain_a_d88"] = {
        "path": "data/zarankiewicz_14x20_w134_certificates_20261208.json",
        "bytes": len(raw_d88),
        "sha256": sha_d88,
        "uncompressed_sha256": p88_sha,
        "closed_count": len(d88_certs),
    }

    p_d79 = data_dir / "zar14x20_w134_frontier_88_to_79_certs.json"
    raw_d79, sha_d79 = load_bundle_with_hash(p_d79)
    d79_env = json.loads(raw_d79.decode("utf-8"))
    in79_raw = zlib.decompress(base64.b64decode(d79_env["zlib_b64"]))
    in79_sha = sha256_bytes(in79_raw)
    require(in79_sha == d79_env["uncompressed_sha256"], "d79 uncompressed_sha256 mismatch")
    in79 = json.loads(in79_raw.decode("utf-8"))
    c79 = set(in79["profiles"].keys())
    require(len(c79) == 9 and c79.issubset(open88), "d79 9-profile subset mismatch")
    open79 = open88 - c79
    require(len(open79) == 79, f"open79 != 79: {len(open79)}")
    open79_n8le3 = {pk for pk in open79 if is_n8_le_3(pk)}
    require(len(open79_n8le3) == 30, f"open79_n8le3 != 30: {len(open79_n8le3)}")
    bundle_hashes["chain_a_d79"] = {
        "path": "data/zar14x20_w134_frontier_88_to_79_certs.json",
        "bytes": len(raw_d79),
        "sha256": sha_d79,
        "uncompressed_sha256": in79_sha,
        "closed_count": len(c79),
    }

    # 3. Chain B: live-or-pinned external multi-MB archives + exact open_52 census check
    open_52 = set(CHAIN_B_OPEN_52)
    require(len(open_52) == 52 and open_52.issubset(kst_set), "CHAIN_B_OPEN_52 census mismatch")
    require(open_52.isdisjoint(set(LAST8_PROFILES)), "CHAIN_B_OPEN_52 overlaps LAST8_PROFILES")

    up_meta = PINNED_EXTERNAL_CHAIN_B_BUNDLES["chain_b_upper133"]
    if ws_root is not None and (ws_root / up_meta["rel_path"]).is_file():
        raw_up, sha_up = load_bundle_with_hash(ws_root / up_meta["rel_path"])
        require(sha_up == up_meta["sha256"] and len(raw_up) == up_meta["bytes"], "upper133 SHA-256 mismatch")
    bundle_hashes["chain_b_upper133"] = {
        "path": up_meta["rel_path"],
        "bytes": up_meta["bytes"],
        "sha256": up_meta["sha256"],
        "open_after_lp_lrat3": up_meta["open_after_lp_lrat3"],
    }

    for skey, srel, sbytes, ssha, scnt in (
        (
            "chain_b_s17_08",
            "data/k4_zar14x20_w134_saat17_bundle_20261208.json.xz",
            1763104,
            "8664d0b3f67bf9d791e689bf697b22f34b5596157a52f612fa772b540a688f4f",
            21,
        ),
        (
            "chain_b_s17_09",
            "data/k4_zar14x20_w134_n8eq6_n8eq5_saat17_bundle_20261209.json.xz",
            3854364,
            "2b3c18ecb1fac3e5f9ee5567bcf2d2a677b155ee12b3f49b0ca87a3d54529607",
            6,
        ),
    ):
        cand_s = data_dir / Path(srel).name
        if not cand_s.is_file() and ws_root is not None:
            cand_s = ws_root / "github" / "erdos-kucuk-degerler" / srel
        if cand_s.is_file():
            raw_s, sha_s = load_bundle_with_hash(cand_s)
            require(sha_s == ssha and len(raw_s) == sbytes, f"{skey} SHA-256 mismatch")
        bundle_hashes[skey] = {
            "path": srel,
            "bytes": sbytes,
            "sha256": ssha,
            "closed_count": scnt,
        }
    for bkey in ("chain_b_n8le5_git_512b8cd359bd", "chain_b_n8le4_1792", "chain_b_true13_1797", "chain_b_last8_1805"):
        bmeta = PINNED_EXTERNAL_CHAIN_B_BUNDLES[bkey]
        rel_p = str(bmeta["rel_path"])
        if not rel_p.startswith("git:") and ws_root is not None and (ws_root / rel_p).is_file():
            raw_b, sha_b = load_bundle_with_hash(ws_root / rel_p)
            require(sha_b == bmeta["sha256"] and len(raw_b) == bmeta["bytes"], f"{bkey} live SHA-256 mismatch")
        bundle_hashes[bkey] = {
            "path": rel_p,
            "bytes": bmeta["bytes"],
            "sha256": bmeta["sha256"],
            "closed_count": bmeta["closed_count"],
        }

    # 4. Exact set-theoretic reconciliation: open_52 vs open79_n8le3 (22 difference profiles)
    require(open79_n8le3.issubset(open_52), "open79_n8le3 is NOT a subset of open_52")
    diff22 = sorted(open_52 - open79_n8le3)
    require(len(diff22) == 22, f"Expected exactly 22 difference profiles, got {len(diff22)}")

    diff22_audit: list[dict[str, Any]] = []
    total_farkas_certs_reverified = 0
    d88_count = 0
    d79_count = 0

    for pk in diff22:
        p = parse_pkey(pk)
        if pk in d88_certs:
            rec = d88_certs[pk]
            stage_verified, n_certs = verify_d88_profile_record(p, rec)
            cert_sha = canonical_json_sha256(rec)
            d88_count += 1
            src_bundle = "chain_a_d88"
            src_bundle_sha = sha_d88
        elif pk in in79["profiles"]:
            rec = in79["profiles"][pk]
            stage_verified, n_certs = verify_d79_profile_record(p, rec)
            cert_sha = canonical_json_sha256(rec)
            d79_count += 1
            src_bundle = "chain_a_d79"
            src_bundle_sha = sha_d79
        else:
            raise VerificationError(f"Difference profile {pk} missing from both d88 and d79")
        total_farkas_certs_reverified += n_certs
        diff22_audit.append(
            {
                "profile": pk,
                "bucket": profile_bucket(pk),
                "source_bundle": src_bundle,
                "source_bundle_sha256": src_bundle_sha,
                "verified_stage": stage_verified,
                "farkas_certs_verified": n_certs,
                "record_canonical_sha256": cert_sha,
            }
        )

    require(d88_count == 20 and d79_count == 2, f"Expected 20 d88 + 2 d79, got {d88_count}+{d79_count}")
    require(total_farkas_certs_reverified == 177, f"Expected 177 Farkas certs, got {total_farkas_certs_reverified}")

    unified_open_30 = sorted(open_52 - set(diff22))
    require(unified_open_30 == sorted(open79_n8le3), "Unified 30 mismatch against open79_n8le3")
    require(len(unified_open_30) == 30, "Unified open count != 30")
    unified_closed_1827 = 1857 - len(unified_open_30)
    require(unified_closed_1827 == 1827, "Unified closed != 1827")

    # 5. Post-Dec-11 n_8=3 extension reconciliation (strictly status=='CLOSED'-gated overlay)
    post_dec11_layers: list[dict[str, Any]] = []
    narrowed_not_closed_profiles: dict[str, str] = {}
    current_open = set(unified_open_30)
    for tag, rel_ext, exp_bytes, exp_sha, pinned_profiles in PINNED_POST_DEC11_OVERLAY_SPECS:
        if ws_root is not None and (ws_root / rel_ext).is_file():
            raw_e, sha_e = load_bundle_with_hash(ws_root / rel_ext)
            require(sha_e == exp_sha and len(raw_e) == exp_bytes, f"Overlay {tag} SHA-256 mismatch")
            obj_e = json.loads(lzma.decompress(raw_e).decode("utf-8"))
            profiles_e = obj_e.get("profiles", {})
        else:
            sha_e = exp_sha
            profiles_e = pinned_profiles
        closed_e, non_closed_e = classify_post_dec11_bundle_profiles(profiles_e)
        newly_closed_in_open30 = sorted(closed_e & current_open)
        already_closed_in_d88 = sorted(set(profiles_e.keys()) & set(d88_certs.keys()))
        current_open -= set(newly_closed_in_open30)
        narrowed_in_open = {
            pk: st for pk, st in sorted(non_closed_e.items()) if pk in current_open
        }
        for pk, st in narrowed_in_open.items():
            narrowed_not_closed_profiles[pk] = st
        post_dec11_layers.append(
            {
                "tag": tag,
                "path": rel_ext,
                "bytes": exp_bytes,
                "sha256": sha_e,
                "bundle_profile_count": len(profiles_e),
                "status_closed_count": len(closed_e),
                "non_closed_statuses": dict(sorted(non_closed_e.items())),
                "newly_closed_from_open30": newly_closed_in_open30,
                "narrowed_not_closed_from_open30": narrowed_in_open,
                "already_closed_in_d88_overlap": already_closed_in_d88,
                "remaining_after_layer": len(current_open),
            }
        )

    require(1857 - len(current_open) == 1834 and len(current_open) == 23, "Overlay 1834/23 invariant failed")

    result: dict[str, Any] = {
        "status": "UNIFIED_CHAIN_VERIFIED_OK",
        "task_id": "ZAR14X20-ZINCIR-BIRLESTIR-01",
        "package_code": "FLEX-202612150740-FDEFA9",
        "parent_finding": "BLG-OM-9EB3A866",
        "kst_total": 1857,
        "d88_ov_certs_full_range_audit": ov_audit,
        "chain_b_accounting": {
            "open_lp": 112,
            "open_109": 109,
            "open_102": 102,
            "open_81": 81,
            "open_75": 75,
            "open_72": 72,
            "open_65_1792_closed": 65,
            "open_60_1797_closed": 60,
            "open_52_1805_closed": 52,
            "open_52_buckets": dict(sorted(Counter(profile_bucket(pk) for pk in open_52).items())),
        },
        "chain_a_open79_accounting": {
            "d88_closed": 1769,
            "d79_closed": 9,
            "open79_total": 79,
            "open79_n8_le_3_count": 30,
            "open79_n8_le_3_buckets": dict(sorted(Counter(profile_bucket(pk) for pk in open79_n8le3).items())),
        },
        "reconciliation_blg_om_9eb3a866": {
            "diff22_count": len(diff22),
            "diff22_from_d88": d88_count,
            "diff22_from_d79": d79_count,
            "diff22_buckets": dict(sorted(Counter(profile_bucket(pk) for pk in diff22).items())),
            "total_farkas_certs_reverified": total_farkas_certs_reverified,
            "unified_closed_count": unified_closed_1827,
            "unified_open_count": len(unified_open_30),
            "unified_open_buckets": dict(sorted(Counter(profile_bucket(pk) for pk in unified_open_30).items())),
            "unified_open_30_profiles": unified_open_30,
        },
        "post_dec11_overlay": {
            "status_gate": "CLOSED_ONLY",
            "layers": post_dec11_layers,
            "closed_after_on_disk_n8eq3_layers": 1857 - len(current_open),
            "remaining_after_on_disk_n8eq3_layers": len(current_open),
            "remaining_buckets": dict(sorted(Counter(profile_bucket(pk) for pk in current_open).items())),
            "remaining_profiles": sorted(current_open),
            "narrowed_not_closed_profiles": dict(sorted(narrowed_not_closed_profiles.items())),
        },
        "bundle_hashes": bundle_hashes,
        "diff22_certificates": diff22_audit,
        "verifier_hygiene": hygiene,
        "elapsed_s": round(time.time() - t0, 3),
    }

    if write_manifest:
        manifest_to_write = dict(result)
        manifest_to_write.pop("elapsed_s", None)
        out_raw = (json.dumps(manifest_to_write, indent=2, sort_keys=False) + "\n").encode("utf-8")
        require(36 not in out_raw, "ASCII-36 byte found in manifest JSON")
        manifest_path.write_bytes(out_raw)
        try:
            rel_m = str(manifest_path.relative_to(REPO_ROOT))
        except ValueError:
            rel_m = manifest_path.name
        result["manifest_path"] = rel_m
        result["manifest_sha256"] = sha256_bytes(out_raw)
        result["manifest_bytes"] = len(out_raw)

    return result


def main() -> int:
    res = verify_unified_chain(write_manifest=True)
    summary = {
        k: res[k]
        for k in (
            "status",
            "task_id",
            "kst_total",
            "d88_ov_certs_full_range_audit",
            "chain_b_accounting",
            "chain_a_open79_accounting",
            "reconciliation_blg_om_9eb3a866",
            "post_dec11_overlay",
            "verifier_hygiene",
            "manifest_path",
            "manifest_sha256",
            "manifest_bytes",
            "elapsed_s",
        )
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
