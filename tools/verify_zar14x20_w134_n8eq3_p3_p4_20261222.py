#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Fast Pre-Indexed Stdlib-Only Exact-Integer Certificate Verifier for
Zarankiewicz z(14, 20; 3, 3) w = 134 n_8 = 3 Profiles P3 and P4:
  - P3 = 8:3,7:9,6:7,5:1: Complete closures of ORB3[7] and ORB3[2] +
    Wave-1 6-col MBF reduction on ORB3[3] + 3277 (742 Farkas + 8 trivial = 750 certs).
  - P4 = 8:3,7:8,6:9: Complete 2-wave 5-col MBF closure of ORB3[7]
    (813 Farkas + 9 trivial = 822 certs).
  - Exact n_8 = 3 remaining-pair ledger across {P1, P2, P3, P4}: 13 -> 9 -> 6 open
    (profile, ORB3) pairs (P3: ORB3[3, 16]; P4: ORB3[2, 3, 8, 16]).

Properties:
  - 100% Python 3 standard library (zero external dependencies)
  - 100% arbitrary-precision integer arithmetic (zero floats)
  - Zero ast.Assert nodes (python3 -O safe via require())
  - Zero ASCII-36 bytes
"""

from __future__ import annotations

import base64
import hashlib
import itertools
import json
import lzma
import math
from pathlib import Path
import time as time_mod
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
DEFAULT_P3_BUNDLE = (
    REPO_ROOT / "data" / "zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz.b64"
    if (REPO_ROOT / "data" / "zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz.b64").is_file()
    else SCRIPT_DIR / "zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz"
)
DEFAULT_P4_BUNDLE = (
    REPO_ROOT / "data" / "zar14x20_w134_n8eq3_p4_orb7_certs_20261215.json.xz.b64"
    if (REPO_ROOT / "data" / "zar14x20_w134_n8eq3_p4_orb7_certs_20261215.json.xz.b64").is_file()
    else SCRIPT_DIR / "zar14x20_w134_n8eq3_p4_orb7_certs_20261215.json.xz"
)

EXPECTED_P3_XZ_SHA256 = "918a7387bebfd6f71f3630e49bcd7eaf813b45b43ce23aadef49b8257cde254e"
EXPECTED_P4_XZ_SHA256 = "5790ffba9efd65fad53dd1b53de1e21f4bc2dc01ed4ed2fb5cce221430b83c6f"

R_ROWS = 14
Z19 = {9: 75, 8: 69, 7: 62, 6: 57}
Z_TABLE: dict[int, dict[int, int]] = {19: Z19}
for _m in range(18, 12, -1):
    Z_TABLE[_m] = {k: (_m * v) // (_m + 1) for k, v in Z_TABLE[_m + 1].items()}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

TRIPLES = tuple(
    (1 << a) | (1 << b) | (1 << c)
    for a, b, c in itertools.combinations(range(R_ROWS), 3)
)
ALL_MASKS: dict[int, tuple[int, ...]] = {
    w: tuple(sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w))
    for w in (5, 6, 7, 8)
}
MASK_TO_IDX: dict[int, dict[int, int]] = {
    w: {m: idx for idx, m in enumerate(ms)} for w, ms in ALL_MASKS.items()
}
FULL_BS: dict[int, int] = {
    w: (1 << len(ms)) - 1 for w, ms in ALL_MASKS.items()
}

# Precompute 364 triple-hit bitsets per weight w in (5, 6, 7)
TRIPLE_HIT_BS: dict[int, tuple[int, ...]] = {}
for _w in (5, 6, 7):
    _ms = ALL_MASKS[_w]
    _row_bs = [0] * R_ROWS
    for _idx, _m in enumerate(_ms):
        _bit = 1 << _idx
        _tmp = _m
        while _tmp:
            _lsb = _tmp & -_tmp
            _row_bs[_lsb.bit_length() - 1] |= _bit
            _tmp ^= _lsb
    _th = []
    for _a, _b, _c in itertools.combinations(range(R_ROWS), 3):
        _th.append(_row_bs[_a] & _row_bs[_b] & _row_bs[_c])
    TRIPLE_HIT_BS[_w] = tuple(_th)

_COMPAT_BS_CACHE: dict[tuple[int, int, tuple[int, ...]], int] = {}


class VerificationError(RuntimeError):
    """Raised whenever any certificate, hash, or orbit invariant check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def get_compat_bs(w: int, col_mask: int, allowed_ovs: tuple[int, ...]) -> int:
    key = (w, col_mask, allowed_ovs)
    cached = _COMPAT_BS_CACHE.get(key)
    if cached is not None:
        return cached
    allowed_set = set(allowed_ovs)
    acc = 0
    for idx, m in enumerate(ALL_MASKS[w]):
        if (m & col_mask).bit_count() in allowed_set:
            acc |= 1 << idx
    if len(_COMPAT_BS_CACHE) < 8192:
        _COMPAT_BS_CACHE[key] = acc
    return acc


def masks_to_bs(w: int, masks: list[int]) -> int:
    m2i = MASK_TO_IDX[w]
    acc = 0
    for m in masks:
        acc |= 1 << m2i[m]
    return acc


P3_STR = "8:3,7:9,6:7,5:1"
P3_AP: dict[str, list[int]] = {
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
P3_REM_M1 = {7: 8, 6: 7, 5: 1}
P3_REM_M2 = {7: 7, 6: 7, 5: 1}
P3_REM_M3 = {7: 6, 6: 7, 5: 1}

P4_STR = "8:3,7:8,6:9"
P4_AP: dict[str, list[int]] = {
    "6_6": [0, 1, 2, 3, 4],
    "6_7": [0, 1, 2, 3, 4],
    "6_8": [1, 2, 3, 4, 5],
    "7_7": [2, 3, 4, 5],
    "7_8": [2, 3, 4, 5],
    "8_8": [3, 4],
}
P4_REM_M1 = {7: 7, 6: 9}
P4_REM_M2 = {7: 6, 6: 9}

# Post-final4 open (profile, ORB3) table from zar14x20_w134_n8eq3_final4_certs_20261212.json.xz
FINAL4_INITIAL_OPEN_ORB3: dict[str, tuple[int, ...]] = {
    "8:3,7:11,6:3,5:3": (3, 16),
    "8:3,7:10,6:5,5:2": (3, 16),
    "8:3,7:9,6:7,5:1": (2, 3, 7, 16),
    "8:3,7:8,6:9": (2, 3, 7, 8, 16),
}


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


def enum_3col_orbits(c1: int, c2: int, c3: int) -> list[tuple[int, ...]]:
    orbits: list[tuple[int, ...]] = []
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


_REMAP4 = tuple(
    tuple(
        (((s >> (3 - p0)) & 1) << 3) | (((s >> (3 - p1)) & 1) << 2) | (((s >> (3 - p2)) & 1) << 1) | (s & 1)
        for s in range(16)
    )
    for p0, p1, p2 in itertools.permutations(range(3))
)
_REMAP5 = tuple(
    tuple(
        (((s >> (4 - p0)) & 1) << 4) | (((s >> (4 - p1)) & 1) << 3) | (((s >> (4 - p2)) & 1) << 2) | (s & 3)
        for s in range(32)
    )
    for p0, p1, p2 in itertools.permutations(range(3))
)


def canon4_w8887(cols: list[int]) -> tuple[int, ...]:
    c0, c1, c2, c3 = cols
    sigs = [
        (((c0 >> r) & 1) << 3) | (((c1 >> r) & 1) << 2) | (((c2 >> r) & 1) << 1) | ((c3 >> r) & 1)
        for r in range(R_ROWS)
    ]
    best: tuple[int, ...] | None = None
    for rm in _REMAP4:
        cnt = [0] * 16
        for s in sigs:
            cnt[rm[s]] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    require(best is not None, "Empty canon4_w8887")
    return best  # type: ignore[return-value]


def canon5_s3(cols: list[int]) -> tuple[int, ...]:
    c0, c1, c2, c3, c4 = cols
    sigs = [
        (((c0 >> r) & 1) << 4)
        | (((c1 >> r) & 1) << 3)
        | (((c2 >> r) & 1) << 2)
        | (((c3 >> r) & 1) << 1)
        | ((c4 >> r) & 1)
        for r in range(R_ROWS)
    ]
    best: tuple[int, ...] | None = None
    for rm in _REMAP5:
        cnt = [0] * 32
        for s in sigs:
            cnt[rm[s]] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    require(best is not None, "Empty canon5_s3")
    return best  # type: ignore[return-value]


def canon6_32box(cols: list[int]) -> tuple[int, ...]:
    c0, c1, c2, c3, c4, c5 = cols
    cnt = [0] * 64
    for r in range(R_ROWS):
        s = (
            ((c0 >> r) & 1)
            | (((c1 >> r) & 1) << 1)
            | (((c2 >> r) & 1) << 2)
            | (((c3 >> r) & 1) << 3)
            | (((c4 >> r) & 1) << 4)
            | (((c5 >> r) & 1) << 5)
        )
        cnt[s] += 1
    return tuple(cnt)


def verify_venn4_exact(
    s4: tuple[int, ...],
    rem_c: dict[int, int],
    cs_4: tuple[int, int, int, int],
    ap: dict[str, list[int]],
    cert: dict[str, Any],
    stats: dict[str, int],
) -> None:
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
    b2p: list[list[int]] = [[] for _ in range(knz)]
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
    ew = None
    for w in ws:
        if not vbw[w]:
            ew = w
            break
    if cert["kind"] == "VENN4_EMPTY":
        require(ew == cert["empty_weight"], "VENN4_EMPTY mismatch")
        stats["trivial"] += 1
        return
    require(ew is None, "Expected VENN4_EMPTY")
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
    comb2 = [c[2] for c in COMB]
    comb3 = [c[3] for c in COMB]
    for i1, i2, i3 in itertools.combinations_with_replacement(range(knz), 3):
        b_and = nz[i1] & nz[i2] & nz[i3]
        cov = b_and.bit_count()
        if cov >= 2:
            continue
        if i1 == i3:
            if caps[i1] < 3:
                continue
            cap = (2 - cov) * comb3[caps[i1]]
            row = [comb3[a[i1]] for a in ac]
        elif i1 == i2:
            if caps[i1] < 2 or caps[i3] < 1:
                continue
            cap = (2 - cov) * comb2[caps[i1]] * caps[i3]
            row = [comb2[a[i1]] * a[i3] for a in ac]
        elif i2 == i3:
            if caps[i1] < 1 or caps[i2] < 2:
                continue
            cap = (2 - cov) * caps[i1] * comb2[caps[i2]]
            row = [a[i1] * comb2[a[i2]] for a in ac]
        else:
            cap = (2 - cov) * caps[i1] * caps[i2] * caps[i3]
            row = [a[i1] * a[i2] * a[i3] for a in ac]
        if any(row):
            ubr.append(row)
            bub.append(cap)
    pacts: list[tuple[tuple[int, int], ...]] = []
    for ia in range(knz):
        if caps[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, knz):
            pacts.append(((ia, 1), (ib, 1)))
    for act in pacts:
        npairs = COMB[caps[act[0][0]]][2] if len(act) == 1 else caps[act[0][0]] * caps[act[1][0]]
        used = sum(cs_4[bi] - 2 for bi in range(4) if all((nz[i] >> (3 - bi)) & 1 for i, _ in act))
        scap = 24 - used
        wcol = [
            a[act[0][0]] * (a[act[0][0]] - 1) // 2 if len(act) == 1 else a[act[0][0]] * a[act[1][0]]
            for a in ac
        ]
        row_pb = [wcol[j] * deg_m2[j] for j in range(nv)]
        if any(row_pb) or scap < 0:
            ubr.append(row_pb)
            bub.append(npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    mir_lut = [mir_int(um, al, dm) for dm in range(8)]
                    mir_col = [mir_lut[dm] for dm in deg_m2]
                    if any(mir_col):
                        row_pm = [wc * mc for wc, mc in zip(wcol, mir_col)]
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
            ubr.append([sum(a[i] for i in idxs) for a in ac])
            bub.append(cap)
    fk = cert["farkas"]
    nz_ub, ye = fk["y_ub_nz"], fk["y_eq"]
    rhs = sum(v * bub[i] for i, v in nz_ub) + sum(ye[wi] * rem_c[ws[wi]] for wi in range(len(ws)))
    require(rhs < 0, f"VENN4_FARKAS rhs={rhs} >= 0")
    lhs = [ye[cwi[j]] for j in range(nv)]
    for i, v in nz_ub:
        require(type(v) is int and v > 0, "Invalid VENN4_FARKAS multiplier")
        row = ubr[i]
        for j in range(nv):
            if row[j]:
                lhs[j] += v * row[j]
    require(min(lhs) >= 0, "VENN4_FARKAS lhs < 0")
    stats["farkas"] += 1


def check_mbf_ext_exact(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict[str, Any],
    stats: dict[str, int],
) -> None:
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    require(max(cf) < 3, "Unexpected K33 in fixed_cols")
    bad_tidx = [i for i, v in enumerate(cf) if v >= 2]
    act_t_idx = [i for i, v in enumerate(cf) if v <= 1]
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    require(rem_w == cert["rem_w"], "MBF4 rem_w mismatch")
    ye = cert["y_eq"]
    y_ub = cert["y_ub_nz"]
    y_u = cert.get("y_u", [])
    rhs = sum(v * (2 - cf[act_t_idx[i]]) for i, v in y_ub) + sum(
        ye[k] * rem_dict[rem_w[k]] for k in range(len(rem_w))
    )
    ms_all: list[int] = []
    w_of_var: list[int] = []
    ubs: list[int] = []
    for wi, w in enumerate(rem_w):
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        vbs = FULL_BS[w]
        t_hit_w = TRIPLE_HIT_BS[w]
        for tidx in bad_tidx:
            vbs &= ~t_hit_w[tidx]
        for c in fixed_cols:
            wc = c.bit_count()
            k1, k2 = (w, wc) if w <= wc else (wc, w)
            key = f"{k1}_{k2}"
            if key in ap_eff:
                vbs &= get_compat_bs(w, c, tuple(ap_eff[key]))
        masks_w = ALL_MASKS[w]
        tmp = vbs
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            ms_all.append(masks_w[idx])
            w_of_var.append(wi)
            ubs.append(ub)
            tmp ^= lsb
    rhs += sum(v * ubs[i] for i, v in y_u)
    require(rhs < 0, f"MBF4 rhs={rhs} >= 0")
    lhs = [ye[w_of_var[j]] for j in range(len(ms_all))]
    for i, v in y_u:
        require(type(v) is int and v > 0, "Invalid MBF4 y_u multiplier")
        lhs[i] += v
    for i, v in y_ub:
        require(type(v) is int and v > 0, "Invalid MBF4 y_ub multiplier")
        t = TRIPLES[act_t_idx[i]]
        for j, m in enumerate(ms_all):
            if (m & t) == t:
                lhs[j] += v
    require(min(lhs) >= 0, "MBF4 lhs < 0")
    stats["farkas"] += 1


def check_farkas_exact_bitset(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict[str, Any],
    stats: dict[str, int],
    allowed_c7_bs: int | None = None,
) -> None:
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    if max(cf) >= 3:
        trivial: str | None = "FIXED_TRIPLE_GE3"
        by_w_bs: dict[int, int] | None = None
    else:
        bad_tidx = [i for i, v in enumerate(cf) if v >= 2]
        by_w_bs = {}
        trivial = None
        for w in sorted(w for w, cnt in rem_dict.items() if cnt > 0):
            vbs = allowed_c7_bs if (w == 7 and allowed_c7_bs is not None) else FULL_BS[w]
            t_hit_w = TRIPLE_HIT_BS[w]
            for tidx in bad_tidx:
                vbs &= ~t_hit_w[tidx]
            for c in fixed_cols:
                wc = c.bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                key = f"{k1}_{k2}"
                if key in ap_eff:
                    vbs &= get_compat_bs(w, c, tuple(ap_eff[key]))
            if vbs.bit_count() < rem_dict[w]:
                trivial = f"POOL_LT_W{w}"
                break
            by_w_bs[w] = vbs
    kind = cert.get("kind")
    if kind == "TRIVIAL":
        require(trivial == cert.get("reason"), f"Trivial mismatch: {trivial} != {cert.get('reason')}")
        stats["trivial"] += 1
        return
    require(kind == "FARKAS" and trivial is None and by_w_bs is not None, f"Invalid FARKAS cert or trivial={trivial}")
    y_ub: list[tuple[int, int, int]] = []
    seen_t: set[int] = set()
    for tidx, val in cert["y_ub"]:
        require(
            type(tidx) is int
            and type(val) is int
            and 0 <= tidx < len(TRIPLES)
            and val > 0
            and tidx not in seen_t
            and cf[tidx] < 2,
            "Invalid y_ub entry in FARKAS cert",
        )
        seen_t.add(tidx)
        y_ub.append((tidx, cf[tidx], val))
    y_eq = {int(k): int(v) for k, v in cert["y_eq"].items()}
    rhs = sum((2 - cfi) * val for _, cfi, val in y_ub)
    for w, cnt in rem_dict.items():
        if cnt > 0:
            require(w in y_eq, f"Missing y_eq for weight {w}")
            rhs += cnt * y_eq[w]
    for w, vbs in by_w_bs.items():
        yw = y_eq[w]
        if yw >= 0:
            continue
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        n_valid = vbs.bit_count()
        add_arr = [0] * len(ALL_MASKS[w])
        touched: list[int] = []
        t_hit_w = TRIPLE_HIT_BS[w]
        for tidx, _, val in y_ub:
            hbs = vbs & t_hit_w[tidx]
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
            rhs += unhit * ub * (-yw)
        for idx in touched:
            rc = yw + add_arr[idx]
            if rc < 0:
                rhs += ub * (-rc)
    require(rhs < 0, f"Farkas rhs={rhs} >= 0")
    stats["farkas"] += 1


def load_xz_or_b64_bundle(path: Path) -> tuple[dict[str, Any], int, str]:
    require(path.is_file(), f"Missing bundle: {path}")
    raw = path.read_bytes()
    if path.name.endswith(".b64"):
        require(36 not in raw, f"ASCII-36 byte found in {path.name}")
        comp = base64.b64decode(raw)
    else:
        comp = raw
    sha_xz = hashlib.sha256(comp).hexdigest()
    obj = json.loads(lzma.decompress(comp).decode("utf-8"))
    return obj, len(comp), sha_xz


def verify_p3_stage0_and_5col(sec: dict[str, Any], is_orb7: bool, stats: dict[str, int]) -> None:
    oi = int(sec["orb3_idx"])
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[oi])
    require(sec["cols3"] == cols3, f"cols3 mismatch on P3 ORB3[{oi}]")
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_all = [
        m
        for m in ALL_MASKS[7]
        if all((m & c).bit_count() in P3_AP["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        orbs4.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
    by_k4 = {tuple(k["sig4"]): k for k in sec["killed_4col_orbs"]}
    rem4_7 = {7: 8, 6: 7, 5: 1}
    surv4: dict[int, list[int]] = {}
    for k4 in sorted(orbs4.keys()):
        ms = orbs4[k4]
        rep = ms[0]
        if k4 in by_k4:
            krec = by_k4[k4]
            require(krec["rep"] == rep and krec["size"] == len(ms), f"P3 4-col orb mismatch rep={rep}")
            if krec["kind"] in ("VENN4_EMPTY", "VENN4_FARKAS"):
                verify_venn4_exact(k4, rem4_7, (8, 8, 8, 7), P3_AP, krec, stats)
            elif krec["kind"] == "MBF4":
                check_mbf_ext_exact(cols3 + [rep], P3_REM_M1, P3_AP, krec["cert"], stats)
            else:
                raise VerificationError(f"Unknown P3 4-col kind {krec['kind']}")
        else:
            surv4[rep] = sorted(ms)

    def verify_5col_block(r4_str: str, brec: dict[str, Any], cur_pool: list[int], cur_pool_bs: int) -> None:
        r4 = int(r4_str)
        require(r4 in surv4 and len(surv4[r4]) == brec["orb_size"], f"Invalid P3 r4={r4}")
        fixed4 = cols3 + [r4]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
        bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [
            m
            for m in cur_pool
            if (m & r4).bit_count() in P3_AP["7_7"] and not any((m & t) == t for t in bt4)
        ]
        orbs5: dict[tuple[int, ...], list[int]] = {}
        for m in cand5:
            orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
        surv5_m: list[int] = []
        for _, ms5 in sorted(orbs5.items()):
            r5 = ms5[0]
            if str(r5) in brec["sub5_kills"]:
                sk = brec["sub5_kills"][str(r5)]
                require(sk["orb_size"] == len(ms5), f"P3 sub5 orb_size mismatch r5={r5}")
                check_farkas_exact_bitset(fixed4 + [r5], P3_REM_M2, P3_AP, sk["cert"], stats, allowed_c7_bs=cur_pool_bs)
            else:
                surv5_m.extend(ms5)
        surv5_m.sort()
        require(len(surv5_m) == brec["surv5_count"], f"P3 surv5_count mismatch r4={r4}")
        check_farkas_exact_bitset(fixed4, P3_REM_M1, P3_AP, brec["final_cert"], stats, allowed_c7_bs=masks_to_bs(7, surv5_m))

    if is_orb7:
        pool = sorted(m for ms in surv4.values() for m in ms)
        pool_bs = masks_to_bs(7, pool)
        st = sec["self_tighten_4col_kills"]["9359"]
        require(len(surv4[9359]) == st["orb_size"], "9359 orb_size mismatch")
        check_farkas_exact_bitset(cols3 + [9359], P3_REM_M1, P3_AP, st["cert"], stats, allowed_c7_bs=pool_bs)
        del surv4[9359]
        pool = sorted(m for ms in surv4.values() for m in ms)
        pool_bs = masks_to_bs(7, pool)
        require(
            set(sec["orb4_5col_kills"].keys()) == {str(k) for k in surv4.keys()},
            "P3 ORB3[7] remaining 4-col keys mismatch",
        )
        for r4_str, brec in sec["orb4_5col_kills"].items():
            verify_5col_block(r4_str, brec, pool, pool_bs)
    else:
        pool_w1 = sorted(m for ms in surv4.values() for m in ms)
        pool_w1_bs = masks_to_bs(7, pool_w1)
        for r4_str, brec in sec["wave1_5col_kills"].items():
            verify_5col_block(r4_str, brec, pool_w1, pool_w1_bs)
            del surv4[int(r4_str)]
        pool_w2 = sorted(m for ms in surv4.values() for m in ms)
        pool_w2_bs = masks_to_bs(7, pool_w2)
        require(
            set(sec["wave2_5col_kills"].keys()) == {str(k) for k in surv4.keys()},
            "P3 ORB3[2] Wave 2 keys mismatch",
        )
        for r4_str, brec in sec["wave2_5col_kills"].items():
            verify_5col_block(r4_str, brec, pool_w2, pool_w2_bs)


def verify_p3_orb3_w1(sec: dict[str, Any], stats: dict[str, int]) -> int:
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[3])
    require(sec["cols3"] == cols3 and sec["fixed_4th_col"] == 3277, "P3 ORB3[3] header mismatch")
    fixed4 = cols3 + [3277]
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [
        m
        for m in ALL_MASKS[7]
        if all((m & c).bit_count() in P3_AP["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
    bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m
        for m in c7_3
        if (m & 3277).bit_count() in P3_AP["7_7"] and not any((m & t) == t for t in bt4)
    ]
    cand5_bs = masks_to_bs(7, cand5)
    orbs5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    s5 = {ms[0]: sorted(ms) for _, ms in orbs5.items()}
    killed_5col = 0
    for rep_str, rec in sec["wave1_6col_kills"].items():
        rep5 = int(rep_str)
        require(rep5 in s5 and len(s5[rep5]) == rec["orb_size"], f"P3 ORB3[3] W1 rep5={rep5} mismatch")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
        bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m
            for m in cand5
            if (m & rep5).bit_count() in P3_AP["7_7"] and not any((m & t) == t for t in bt5)
        ]
        orbs6: dict[tuple[int, ...], list[int]] = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        surv_m3: list[int] = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = ms6[0]
            if str(r6) in rec["sub6_kills"]:
                sk = rec["sub6_kills"][str(r6)]
                require(sk["orb_size"] == len(ms6), f"P3 ORB3[3] sub6 orb_size mismatch r6={r6}")
                check_farkas_exact_bitset(fixed5 + [r6], P3_REM_M3, P3_AP, sk["cert"], stats, allowed_c7_bs=cand5_bs)
            else:
                surv_m3.extend(ms6)
        surv_m3.sort()
        require(len(surv_m3) == rec["surv_m3_count"], f"P3 ORB3[3] surv_m3_count mismatch rep5={rep5}")
        check_farkas_exact_bitset(fixed5, P3_REM_M2, P3_AP, rec["final_cert"], stats, allowed_c7_bs=masks_to_bs(7, surv_m3))
        killed_5col += 1
    return killed_5col


def verify_p4_orb7(sec: dict[str, Any], stats: dict[str, int]) -> None:
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[7])
    require(sec["cols3"] == cols3, "cols3 mismatch on P4 ORB3[7]")
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_all = [
        m
        for m in ALL_MASKS[7]
        if all((m & c).bit_count() in P4_AP["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        orbs4.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
    by_k4 = {tuple(k["sig4"]): k for k in sec["killed_4col_orbs"]}
    rem4_7 = {7: 7, 6: 9}
    surv4: dict[int, list[int]] = {}
    for k4 in sorted(orbs4.keys()):
        ms = orbs4[k4]
        rep = ms[0]
        if k4 in by_k4:
            krec = by_k4[k4]
            require(krec["rep"] == rep and krec["size"] == len(ms), f"P4 4-col orb mismatch rep={rep}")
            if krec["kind"] in ("VENN4_EMPTY", "VENN4_FARKAS"):
                verify_venn4_exact(k4, rem4_7, (8, 8, 8, 7), P4_AP, krec, stats)
            elif krec["kind"] == "MBF4":
                check_mbf_ext_exact(cols3 + [rep], P4_REM_M1, P4_AP, krec["cert"], stats)
            else:
                raise VerificationError(f"Unknown P4 4-col kind {krec['kind']}")
        else:
            surv4[rep] = sorted(ms)

    def verify_5col_block(r4_str: str, brec: dict[str, Any], cur_pool: list[int], cur_pool_bs: int) -> None:
        r4 = int(r4_str)
        require(r4 in surv4 and len(surv4[r4]) == brec["orb_size"], f"Invalid P4 r4={r4}")
        fixed4 = cols3 + [r4]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
        bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [
            m
            for m in cur_pool
            if (m & r4).bit_count() in P4_AP["7_7"] and not any((m & t) == t for t in bt4)
        ]
        orbs5: dict[tuple[int, ...], list[int]] = {}
        for m in cand5:
            orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
        surv5_m: list[int] = []
        for _, ms5 in sorted(orbs5.items()):
            r5 = ms5[0]
            if str(r5) in brec["sub5_kills"]:
                sk = brec["sub5_kills"][str(r5)]
                require(sk["orb_size"] == len(ms5), f"P4 sub5 orb_size mismatch r5={r5}")
                check_farkas_exact_bitset(fixed4 + [r5], P4_REM_M2, P4_AP, sk["cert"], stats, allowed_c7_bs=cur_pool_bs)
            else:
                surv5_m.extend(ms5)
        surv5_m.sort()
        require(len(surv5_m) == brec["surv5_count"], f"P4 surv5_count mismatch r4={r4}")
        check_farkas_exact_bitset(fixed4, P4_REM_M1, P4_AP, brec["final_cert"], stats, allowed_c7_bs=masks_to_bs(7, surv5_m))

    pool_w1 = sorted(m for ms in surv4.values() for m in ms)
    pool_w1_bs = masks_to_bs(7, pool_w1)
    for r4_str, brec in sec["wave1_5col_kills"].items():
        verify_5col_block(r4_str, brec, pool_w1, pool_w1_bs)
        del surv4[int(r4_str)]
    pool_w2 = sorted(m for ms in surv4.values() for m in ms)
    pool_w2_bs = masks_to_bs(7, pool_w2)
    require(
        set(sec["wave2_5col_kills"].keys()) == {str(k) for k in surv4.keys()},
        "P4 ORB3[7] Wave 2 keys mismatch",
    )
    for r4_str, brec in sec["wave2_5col_kills"].items():
        verify_5col_block(r4_str, brec, pool_w2, pool_w2_bs)


def verify_p3_p4_bundles(
    p3_path: Path = DEFAULT_P3_BUNDLE,
    p4_path: Path = DEFAULT_P4_BUNDLE,
) -> dict[str, Any]:
    t0 = time_mod.time()
    orbs3 = enum_3col_orbits(8, 8, 8)
    require(len(orbs3) == 30, f"Expected 30 (8,8,8) 3-col orbits, got {len(orbs3)}")

    b_p3, xz_bytes_p3, sha_p3 = load_xz_or_b64_bundle(p3_path)
    require(sha_p3 == EXPECTED_P3_XZ_SHA256, f"P3 xz SHA-256 mismatch: {sha_p3}")
    s_p3_orb7 = {"farkas": 0, "trivial": 0}
    verify_p3_stage0_and_5col(b_p3["p3_orb7_closure"], True, s_p3_orb7)
    s_p3_orb2 = {"farkas": 0, "trivial": 0}
    verify_p3_stage0_and_5col(b_p3["p3_orb2_closure"], False, s_p3_orb2)
    s_p3_orb3_w1 = {"farkas": 0, "trivial": 0}
    p3_w1_5col = verify_p3_orb3_w1(b_p3["p3_orb3_w1_reduction"], s_p3_orb3_w1)

    b_p4, xz_bytes_p4, sha_p4 = load_xz_or_b64_bundle(p4_path)
    require(sha_p4 == EXPECTED_P4_XZ_SHA256, f"P4 xz SHA-256 mismatch: {sha_p4}")
    s_p4_orb7 = {"farkas": 0, "trivial": 0}
    verify_p4_orb7(b_p4["p4_orb7_closure"], s_p4_orb7)

    p3_farkas = s_p3_orb7["farkas"] + s_p3_orb2["farkas"] + s_p3_orb3_w1["farkas"]
    p3_trivial = s_p3_orb7["trivial"] + s_p3_orb2["trivial"] + s_p3_orb3_w1["trivial"]
    require(p3_farkas == 742 and p3_trivial == 8, f"Unexpected P3 counts: {p3_farkas}, {p3_trivial}")
    require(s_p4_orb7["farkas"] == 813 and s_p4_orb7["trivial"] == 9, f"Unexpected P4 counts: {s_p4_orb7}")

    initial_13 = sum(len(v) for v in FINAL4_INITIAL_OPEN_ORB3.values())
    require(initial_13 == 13, "Initial final4 ORB3 pair count != 13")
    remaining_after_p1_p2_p3_p4 = {
        P3_STR: [oi for oi in FINAL4_INITIAL_OPEN_ORB3[P3_STR] if oi not in (2, 7)],
        P4_STR: [oi for oi in FINAL4_INITIAL_OPEN_ORB3[P4_STR] if oi not in (7,)],
    }
    rem_pair_count = sum(len(v) for v in remaining_after_p1_p2_p3_p4.values())
    require(rem_pair_count == 6, f"Remaining (profile, ORB3) pair count != 6: {rem_pair_count}")

    return {
        "status": "VERIFIED_OK",
        "p3_xz_bytes": xz_bytes_p3,
        "p3_xz_sha256": sha_p3,
        "p3_orb7": s_p3_orb7,
        "p3_orb2": s_p3_orb2,
        "p3_orb3_w1": s_p3_orb3_w1,
        "p3_orb3_w1_5col_closed": p3_w1_5col,
        "p3_total_farkas": p3_farkas,
        "p3_total_trivial": p3_trivial,
        "p4_xz_bytes": xz_bytes_p4,
        "p4_xz_sha256": sha_p4,
        "p4_orb7": s_p4_orb7,
        "total_certificates_verified": p3_farkas + p3_trivial + s_p4_orb7["farkas"] + s_p4_orb7["trivial"],
        "n8eq3_final4_initial_open_pairs": initial_13,
        "n8eq3_after_p1_p2_open_pairs": 9,
        "n8eq3_remaining_open_pairs_count": rem_pair_count,
        "n8eq3_remaining_open_pairs": remaining_after_p1_p2_p3_p4,
        "elapsed_s": round(time_mod.time() - t0, 3),
    }


def main() -> int:
    res = verify_p3_p4_bundles()
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
