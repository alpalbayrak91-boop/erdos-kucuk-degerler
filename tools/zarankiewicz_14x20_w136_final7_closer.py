#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Independent zero-dependency exact verifier closing all 7 remaining w = 136
KST column-degree profiles (513/520 -> 520/520, n_8 <= 3) for Zarankiewicz
z(14, 20; 3, 3), establishing the unconditional upper bound:

    z(14, 20; 3, 3) <= 135   (narrowing 131 <= z(14, 20; 3, 3) <= 135).

Covers:
  - Profiles 1..5 (from data/zar14x20_w136_n8_le1_5prof_certificates.json):
      P1 = 8:3,7:11,6:5,5:1  (66 exact integer MIR-Farkas certs)
      P2 = 8:3,7:10,6:7      (82 exact integer MIR-Farkas certs)
      P3 = 8:2,7:13,6:4,5:1  (38 exact integer MIR-Farkas certs + pigeonhole 13 > 12)
      P4 = 8:2,7:12,6:6      (64 exact integer MIR-Farkas certs, 3-round proj FP)
      P5 = 8:1,7:15,6:3,5:1  (31 exact integer MIR-Farkas certs + KST 15*C(4,3)=60 > 56)
    Plus 40 base 2-col/3-col overlap-narrowing certs for P6 (24) and P7 (16).
  - Profile 6 = 8:1,7:14,6:5 (from data/zarankiewicz_14x20_w136_final2_p6_p7_certificates.json
    + data/zarankiewicz_14x20_w136_final2_p6_p7_lrat.json):
      Step 1: 14 Venn MIR-Farkas certs narrowing ap6 to ov(6,7)>=1, ov(6,8)>=2, ov(7,7)>=2, ov(7,8)>=3.
      Step 2: Outside-triple law k_4 + 4*(14 - k_4) <= 40 => k_4 >= 6; 444 Venn MIR-Farkas certs
              killing 6 of 8 S_8 x S_6 C_4-pair orbits, leaving (a,b) in {(0,3), (2,1)}.
      Step 3: Second-moment pure-(2,1) bound k_4 <= 4 + pure-RUP LRAT proof + 30/30 canonical
              Stab_64 C_4 cliques (k_4 in {6,7,8}) refuted by 14-bit Mask-Box-Farkas + pure-RUP LRAT.
  - Profile 7 = 7:16,6:4 (from data/zarankiewicz_14x20_w136_final2_p6_p7_certificates.json
    + data/zarankiewicz_14x20_w136_final2_p6_p7_lrat.json):
      Step 1: Row-pair barrier r_i <= 11 (r_7 <= 10) + 4 Venn MIR-Farkas certs killing ov(6,7)=0.
      Step 2: Convexity sum C(r_i^{(7)},2) >= 392 => e_4 >= 32 => max k_4 >= 4 (plus 1_7-orthogonal
              rank-6 PSD-Mantel contradiction at N_1=15: e_M >= 58 > 56); 310 Venn MIR-Farkas certs
              killing (1,1),(1,2),(1,3),(2,0), leaving (a,b) in {(2,1), (2,2)}.
      Step 3: 50 canonical S_7 x S_7 5-column orbits (35 on V_1, 15 on V_2): 49 refuted by 14-bit
              Mask-Box-Farkas; unique survivor #48 ([127, 911, 3251, 5461, 6761], |Aut|=24) has 23/24
              compatible weight-7 Aut-orbits refuted by 6th-column Mask-Box-Farkas, leaving 4 < 11
              candidate masks, independently certified UNSAT via Kissat + drat-trim pure-RUP LRAT.

Strict compliance:
  - Python 3 standard library only (zero NumPy, zero SciPy, zero big-M MILP, zero k<=10 local LNS).
  - On-demand named cut evaluation for sub-5-second deterministic full verification.
  - Zero ASCII-36 bytes.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

S_IN_CAP: Dict[int, int] = {8: 69, 7: 62, 6: 57, 5: 48}
S_OUT_CAP: Dict[int, int] = {8: 64, 7: 74, 6: 82}
ALL14: int = (1 << 14) - 1
TRIPLES: Tuple[int, ...] = tuple(
    (1 << r1) | (1 << r2) | (1 << r3) for r1, r2, r3 in itertools.combinations(range(14), 3)
)
PAIRS: Tuple[int, ...] = tuple(
    (1 << r1) | (1 << r2) for r1, r2 in itertools.combinations(range(14), 2)
)
ALL7: Tuple[int, ...] = tuple(m for m in range(1 << 14) if m.bit_count() == 7)
ALL6: Tuple[int, ...] = tuple(m for m in range(1 << 14) if m.bit_count() == 6)

SEVEN_PROFILES: Tuple[str, ...] = (
    "8:3,7:11,6:5,5:1",
    "8:3,7:10,6:7",
    "8:2,7:13,6:4,5:1",
    "8:2,7:12,6:6",
    "8:1,7:15,6:3,5:1",
    "8:1,7:14,6:5",
    "7:16,6:4",
)


def c2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0


def c3(x: int) -> int:
    return x * (x - 1) * (x - 2) // 6 if x >= 3 else 0


def mir_int(u: int, alpha: int, val: int) -> int:
    if val <= 0:
        return 0
    return (val // u) * (u - alpha) + max(0, (val % u) - alpha)


def parse_profile(s: str) -> Dict[int, int]:
    return {int(a): int(b) for a, b in (kv.split(":") for kv in s.split(","))}


def split_cells(cells: Sequence[Tuple[int, int]], a: Sequence[int], bit: int) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    for (m, sz), ai in zip(cells, a):
        if sz - ai > 0:
            out.append((m, sz - ai))
        if ai > 0:
            out.append((m | (1 << bit), ai))
    return out


def apply_perm14(m: int, mp: Sequence[int]) -> int:
    return sum((1 << mp[r]) for r in range(14) if (m >> r) & 1)


def canon_s3_a(base_masks: Sequence[int], a: Sequence[int]) -> Tuple[int, ...]:
    idx_of = {m: i for i, m in enumerate(base_masks)}
    best: Optional[Tuple[int, ...]] = None
    for perm in itertools.permutations(range(3)):
        vec = [0] * len(base_masks)
        for i, m in enumerate(base_masks):
            nm = 0
            for b in range(3):
                if (m >> b) & 1:
                    nm |= 1 << perm[b]
            vec[idx_of[nm]] = a[i]
        t = tuple(vec)
        if best is None or t < best:
            best = t
    if best is None:
        raise ValueError("Empty S3 permutation set")
    return best


def canon_z2_12(cells3: Sequence[Tuple[int, int]], v: Tuple[int, ...]) -> Tuple[int, ...]:
    m2i = {m: i for i, (m, _) in enumerate(cells3)}
    v_sw = [0] * len(cells3)
    for i, (m, _) in enumerate(cells3):
        msw = (m & 1) | (((m >> 2) & 1) << 1) | (((m >> 1) & 1) << 2)
        v_sw[m2i[msw]] = v[i]
    tsv = tuple(v_sw)
    return v if v <= tsv else tsv


def proj_filter(
    c3_cells: Sequence[Tuple[int, int]],
    base_cells: Sequence[Tuple[int, int]],
    d: int,
    surv_base: Set[Tuple[int, ...]],
    fdegs3: Sequence[int],
    ap: Dict[Tuple[int, int], Set[int]],
) -> Set[Tuple[int, ...]]:
    m2i = {m: i for i, (m, _) in enumerate(base_cells)}
    col_c = [[i for i, (m, _) in enumerate(c3_cells) if (m >> q) & 1] for q in range(3)]
    pair_c = [
        [i for i, (m, _) in enumerate(c3_cells) if ((m >> q1) & 1) and ((m >> q2) & 1)]
        for q1 in range(3)
        for q2 in range(q1 + 1, 3)
    ]
    res: Set[Tuple[int, ...]] = set()
    ranges = [range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in c3_cells]
    for a in itertools.product(*ranges):
        if sum(a) != d:
            continue
        if any(sum(a[i] for i in pc) > 2 for pc in pair_c):
            continue
        if any(sum(a[i] for i in col_c[q]) not in ap[(min(d, fdegs3[q]), max(d, fdegs3[q]))] for q in range(3)):
            continue
        pr = [0] * len(base_cells)
        for i, (m, _) in enumerate(c3_cells):
            pr[m2i[m & 3]] += a[i]
        if tuple(pr) in surv_base:
            res.add(a)
    return res


def enumerate_venn_cols(
    p: Dict[int, int],
    fixed_degs: Sequence[int],
    cells: Sequence[Tuple[int, int]],
    ap: Optional[Dict[Tuple[int, int], Set[int]]] = None,
    allowed_vecs: Optional[Dict[int, Set[Tuple[int, ...]]]] = None,
) -> Tuple[Dict[int, int], List[Tuple[Tuple[int, ...], int]], List[List[int]]]:
    k = len(fixed_degs)
    nc = len(cells)
    tail = dict(p)
    for d in fixed_degs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    allowed_degs = set(tail.keys())
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    pair_cells = [
        [i for i, (m, _) in enumerate(cells) if ((m >> q1) & 1) and ((m >> q2) & 1)]
        for q1 in range(k)
        for q2 in range(q1 + 1, k)
    ]
    cols: List[Tuple[Tuple[int, ...], int]] = []
    max_d, min_d = max(allowed_degs), min(allowed_degs)
    rem_max = [0] * (nc + 1)
    for i in range(nc - 1, -1, -1):
        rem_max[i] = rem_max[i + 1] + cells[i][1]
    x = [0] * nc

    def rec(idx: int, cur_sum: int) -> None:
        if cur_sum > max_d or cur_sum + rem_max[idx] < min_d:
            return
        if idx == nc:
            if cur_sum not in allowed_degs:
                return
            for pc in pair_cells:
                if sum(x[i] for i in pc) > 2:
                    return
            if ap is not None:
                for q in range(k):
                    dq = fixed_degs[q]
                    key = (min(cur_sum, dq), max(cur_sum, dq))
                    if key in ap and sum(x[i] for i in col_cells[q]) not in ap[key]:
                        return
            tx = tuple(x)
            if allowed_vecs is not None and cur_sum in allowed_vecs and tx not in allowed_vecs[cur_sum]:
                return
            cols.append((tx, cur_sum))
            return
        sz = cells[idx][1]
        m_idx = cells[idx][0]
        ub = min(sz, max_d - cur_sum)
        if m_idx.bit_count() >= 2:
            ub = min(ub, 2)
        for v in range(ub + 1):
            x[idx] = v
            rec(idx + 1, cur_sum + v)

    rec(0, 0)
    return tail, cols, col_cells


_RE_INT1 = re.compile(r"^([a-z0-9_]+)\((\d+)\)\Z")
_RE_INT2 = re.compile(r"^([a-z0-9_]+)\((\d+),(\d+)\)\Z")
_RE_INT3 = re.compile(r"^([a-z0-9_]+)\((\d+),(\d+),(\d+)\)\Z")


class VennLPContext:
    """Lazy/on-demand exact integer cut evaluator for a k-column Venn LP."""

    def __init__(
        self,
        p: Dict[int, int],
        fixed_degs: Sequence[int],
        cells: Sequence[Tuple[int, int]],
        ap: Optional[Dict[Tuple[int, int], Set[int]]] = None,
        allowed_vecs: Optional[Dict[int, Set[Tuple[int, ...]]]] = None,
    ) -> None:
        self.p = p
        self.fixed_degs = list(fixed_degs)
        self.cells = list(cells)
        self.k = len(self.fixed_degs)
        self.nc = len(self.cells)
        self.tail, self.cols, self.col_cells = enumerate_venn_cols(p, fixed_degs, cells, ap, allowed_vecs)
        self.degs = [d for _, d in self.cols]
        self.ov_fixed = [[0] * self.k for _ in range(self.k)]
        for q1 in range(self.k):
            for q2 in range(self.k):
                if q1 != q2:
                    self.ov_fixed[q1][q2] = sum(
                        sz for m, sz in self.cells if ((m >> q1) & 1) and ((m >> q2) & 1)
                    )
        self._ic_ov: Dict[int, List[int]] = {}
        self._oc_ov: Dict[int, List[int]] = {}
        self._deg_c2: Optional[List[int]] = None
        self._deg_m2: Optional[List[int]] = None

    def ic_ov(self, q: int) -> List[int]:
        if q not in self._ic_ov:
            cc = self.col_cells[q]
            self._ic_ov[q] = [sum(xv[i] for i in cc) for xv, _ in self.cols]
        return self._ic_ov[q]

    def oc_ov(self, q: int) -> List[int]:
        if q not in self._oc_ov:
            ic = self.ic_ov(q)
            self._oc_ov[q] = [d - ic[idx] for idx, d in enumerate(self.degs)]
        return self._oc_ov[q]

    def deg_c2(self) -> List[int]:
        if self._deg_c2 is None:
            self._deg_c2 = [c2(d - 1) for d in self.degs]
        return self._deg_c2

    def deg_m2(self) -> List[int]:
        if self._deg_m2 is None:
            self._deg_m2 = [d - 2 for d in self.degs]
        return self._deg_m2

    def _pair_data(self, i1: int, i2: int) -> Tuple[int, int, List[int]]:
        if i1 == i2:
            mi, szi = self.cells[i1]
            if szi < 2:
                raise ValueError(f"Diagonal pair cut on cell {i1} with size {szi} < 2")
            return mi, c2(szi), [c2(xv[i1]) for xv, _ in self.cols]
        if not (0 <= i1 < i2 < self.nc):
            raise ValueError(f"Invalid pair cell indices ({i1}, {i2})")
        m1, sz1 = self.cells[i1]
        m2, sz2 = self.cells[i2]
        return m1 & m2, sz1 * sz2, [xv[i1] * xv[i2] for xv, _ in self.cols]

    def eval_cut(self, cname: str) -> Tuple[List[int], int]:
        if cname == "sin_global_1188":
            rem_sin_cap = sum(cv * S_IN_CAP[dv] for dv, cv in self.tail.items())
            min_fixed_sin = 1188 - rem_sin_cap
            const_inner = sum(
                self.ov_fixed[q1][q2] for q1 in range(self.k) for q2 in range(self.k) if q1 != q2
            )
            mbits = [m.bit_count() for m, _ in self.cells]
            return (
                [-sum(xv[i] * mbits[i] for i in range(self.nc)) for xv, _ in self.cols],
                -(min_fixed_sin - const_inner),
            )
        if cname.startswith("sin_c"):
            q = int(cname[5:]) - 1
            dq = self.fixed_degs[q]
            return (
                self.ic_ov(q),
                S_IN_CAP[dq] - sum(self.ov_fixed[q][r] for r in range(self.k) if r != q),
            )
        if cname.startswith("sout_c"):
            q = int(cname[6:]) - 1
            dq = self.fixed_degs[q]
            return (
                self.oc_ov(q),
                S_OUT_CAP[dq] - sum(self.fixed_degs[r] - self.ov_fixed[q][r] for r in range(self.k) if r != q),
            )

        m1 = _RE_INT1.match(cname)
        if m1:
            op, a = m1.group(1), int(m1.group(2))
            if op == "deg_ub":
                if a not in self.tail:
                    raise KeyError(f"Degree {a} not in tail")
                return ([1 if d == a else 0 for d in self.degs], self.tail[a])
            mi, szi = self.cells[a]
            if op == "rmax":
                if self.p.get(8, 0) > 1 or any(d > 8 for d in self.p):
                    raise ValueError("rmax cut valid only on n_8 <= 1 profiles")
                rmax_c = 11 if (self.p.get(8, 0) == 0 or ((mi & 1) and self.fixed_degs[0] == 8)) else 12
                return ([xv[a] for xv, _ in self.cols], szi * (rmax_c - mi.bit_count()))
            if op == "t3":
                if szi < 3:
                    raise ValueError("t3 requires szi >= 3")
                return ([c3(xv[a]) for xv, _ in self.cols], (2 - mi.bit_count()) * c3(szi))
            if op == "rb":
                scap = 156 - sum(c2(self.fixed_degs[q] - 1) for q in range(self.k) if (mi >> q) & 1)
                dc2 = self.deg_c2()
                return ([xv[a] * dc2[idx] for idx, (xv, _) in enumerate(self.cols)], szi * scap)
            if op.startswith("rc"):
                q = int(op[2:]) - 1
                if not ((mi >> q) & 1):
                    raise ValueError(f"{cname} requires cell in col {q}")
                dq = self.fixed_degs[q]
                cc = c2(dq - 1) - sum(
                    c2(self.ov_fixed[q][r] - 1) for r in range(self.k) if r != q and ((mi >> r) & 1)
                )
                ic = self.ic_ov(q)
                return ([xv[a] * c2(ic[idx] - 1) for idx, (xv, _) in enumerate(self.cols)], szi * cc)
            if op.startswith("ro"):
                q = int(op[2:]) - 1
                if (mi >> q) & 1:
                    raise ValueError(f"{cname} requires cell outside col {q}")
                dq = self.fixed_degs[q]
                cco = 2 * c2(14 - dq - 1) - sum(
                    c2((self.fixed_degs[r] - self.ov_fixed[q][r]) - 1)
                    for r in range(self.k)
                    if r != q and ((mi >> r) & 1)
                )
                oc = self.oc_ov(q)
                return ([xv[a] * c2(oc[idx] - 1) for idx, (xv, _) in enumerate(self.cols)], szi * cco)

        m2 = _RE_INT2.match(cname)
        if m2:
            op, a, b = m2.group(1), int(m2.group(2)), int(m2.group(3))
            if op == "t21":
                mi, szi = self.cells[a]
                mj, szj = self.cells[b]
                if szi < 2 or a == b:
                    raise ValueError(f"Invalid t21({a},{b})")
                return (
                    [c2(xv[a]) * xv[b] for xv, _ in self.cols],
                    (2 - (mi & mj).bit_count()) * c2(szi) * szj,
                )
            if op == "rm":
                mi, szi = self.cells[a]
                scap = 156 - sum(c2(self.fixed_degs[q] - 1) for q in range(self.k) if (mi >> q) & 1)
                if scap <= 0 or scap % b == 0:
                    raise ValueError(f"Invalid rm({a},{b})")
                al = scap % b
                dc2 = self.deg_c2()
                return (
                    [xv[a] * mir_int(b, al, dc2[idx]) for idx, (xv, _) in enumerate(self.cols)],
                    szi * (scap // b) * (b - al),
                )
            if op.startswith("rc") and op.endswith("m"):
                q = int(op[2:-1]) - 1
                mi, szi = self.cells[a]
                if not ((mi >> q) & 1):
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                cc = c2(dq - 1) - sum(
                    c2(self.ov_fixed[q][r] - 1) for r in range(self.k) if r != q and ((mi >> r) & 1)
                )
                if cc <= 0 or cc % b == 0:
                    raise ValueError(f"Invalid {cname}")
                al = cc % b
                ic = self.ic_ov(q)
                return (
                    [xv[a] * mir_int(b, al, c2(ic[idx] - 1)) for idx, (xv, _) in enumerate(self.cols)],
                    szi * (cc // b) * (b - al),
                )
            if op.startswith("ro") and op.endswith("m"):
                q = int(op[2:-1]) - 1
                mi, szi = self.cells[a]
                if (mi >> q) & 1:
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                cco = 2 * c2(14 - dq - 1) - sum(
                    c2((self.fixed_degs[r] - self.ov_fixed[q][r]) - 1)
                    for r in range(self.k)
                    if r != q and ((mi >> r) & 1)
                )
                if cco <= 0 or cco % b == 0:
                    raise ValueError(f"Invalid {cname}")
                al = cco % b
                oc = self.oc_ov(q)
                return (
                    [xv[a] * mir_int(b, al, c2(oc[idx] - 1)) for idx, (xv, _) in enumerate(self.cols)],
                    szi * (cco // b) * (b - al),
                )
            if op == "pb":
                mij, npairs, wcol = self._pair_data(a, b)
                scap = 24 - sum(self.fixed_degs[q] - 2 for q in range(self.k) if (mij >> q) & 1)
                dm2 = self.deg_m2()
                return ([wc * dm2[idx] for idx, wc in enumerate(wcol)], npairs * scap)
            if op.startswith("pc") and not op.endswith("m"):
                q = int(op[2:]) - 1
                mij, npairs, wcol = self._pair_data(a, b)
                if not ((mij >> q) & 1):
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                cc = (dq - 2) - sum(
                    max(0, self.ov_fixed[q][r] - 2) for r in range(self.k) if r != q and ((mij >> r) & 1)
                )
                ic = self.ic_ov(q)
                return ([wc * max(0, ic[idx] - 2) for idx, wc in enumerate(wcol)], npairs * cc)
            if op.startswith("px") and not op.endswith("m"):
                q = int(op[2:]) - 1
                mij, npairs, wcol = self._pair_data(a, b)
                if not ((mij >> q) & 1):
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                ccr = 2 * (14 - dq) - sum(
                    self.fixed_degs[r] - self.ov_fixed[q][r] for r in range(self.k) if r != q and ((mij >> r) & 1)
                )
                oc = self.oc_ov(q)
                return ([wc * oc[idx] for idx, wc in enumerate(wcol)], npairs * ccr)
            if op.startswith("po") and not op.endswith("m"):
                q = int(op[2:]) - 1
                mij, npairs, wcol = self._pair_data(a, b)
                if ((self.cells[a][0] >> q) & 1) or ((self.cells[b][0] >> q) & 1):
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                cco = 2 * (14 - dq - 2) - sum(
                    max(0, (self.fixed_degs[r] - self.ov_fixed[q][r]) - 2)
                    for r in range(self.k)
                    if r != q and ((mij >> r) & 1)
                )
                oc = self.oc_ov(q)
                return ([wc * max(0, oc[idx] - 2) for idx, wc in enumerate(wcol)], npairs * cco)

        m3 = _RE_INT3.match(cname)
        if m3:
            op, a, b, c = m3.group(1), int(m3.group(2)), int(m3.group(3)), int(m3.group(4))
            if op == "t111":
                if not (0 <= a < b < c < self.nc):
                    raise ValueError(f"Invalid {cname}")
                ma, sza = self.cells[a]
                mb, szb = self.cells[b]
                mc, szc = self.cells[c]
                return (
                    [xv[a] * xv[b] * xv[c] for xv, _ in self.cols],
                    (2 - (ma & mb & mc).bit_count()) * sza * szb * szc,
                )
            if op == "pm":
                mij, npairs, wcol = self._pair_data(a, b)
                scap = 24 - sum(self.fixed_degs[q] - 2 for q in range(self.k) if (mij >> q) & 1)
                if scap <= 0 or scap % c == 0:
                    raise ValueError(f"Invalid {cname}")
                al = scap % c
                dm2 = self.deg_m2()
                return (
                    [wc * mir_int(c, al, dm2[idx]) for idx, wc in enumerate(wcol)],
                    npairs * (scap // c) * (c - al),
                )
            if op.startswith("pc") and op.endswith("m"):
                q = int(op[2:-1]) - 1
                mij, npairs, wcol = self._pair_data(a, b)
                if not ((mij >> q) & 1):
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                cc = (dq - 2) - sum(
                    max(0, self.ov_fixed[q][r] - 2) for r in range(self.k) if r != q and ((mij >> r) & 1)
                )
                if cc <= 0 or cc % c == 0:
                    raise ValueError(f"Invalid {cname}")
                al = cc % c
                ic = self.ic_ov(q)
                return (
                    [wc * mir_int(c, al, max(0, ic[idx] - 2)) for idx, wc in enumerate(wcol)],
                    npairs * (cc // c) * (c - al),
                )
            if op.startswith("px") and op.endswith("m"):
                q = int(op[2:-1]) - 1
                mij, npairs, wcol = self._pair_data(a, b)
                if not ((mij >> q) & 1):
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                ccr = 2 * (14 - dq) - sum(
                    self.fixed_degs[r] - self.ov_fixed[q][r] for r in range(self.k) if r != q and ((mij >> r) & 1)
                )
                if ccr <= 0 or ccr % c == 0:
                    raise ValueError(f"Invalid {cname}")
                al = ccr % c
                oc = self.oc_ov(q)
                return (
                    [wc * mir_int(c, al, oc[idx]) for idx, wc in enumerate(wcol)],
                    npairs * (ccr // c) * (c - al),
                )
            if op.startswith("po") and op.endswith("m"):
                q = int(op[2:-1]) - 1
                mij, npairs, wcol = self._pair_data(a, b)
                if ((self.cells[a][0] >> q) & 1) or ((self.cells[b][0] >> q) & 1):
                    raise ValueError(f"Invalid {cname}")
                dq = self.fixed_degs[q]
                cco = 2 * (14 - dq - 2) - sum(
                    max(0, (self.fixed_degs[r] - self.ov_fixed[q][r]) - 2)
                    for r in range(self.k)
                    if r != q and ((mij >> r) & 1)
                )
                if cco <= 0 or cco % c == 0:
                    raise ValueError(f"Invalid {cname}")
                al = cco % c
                oc = self.oc_ov(q)
                return (
                    [wc * mir_int(c, al, max(0, oc[idx] - 2)) for idx, wc in enumerate(wcol)],
                    npairs * (cco // c) * (c - al),
                )

        raise KeyError(f"Unknown Venn cut name: {cname}")


def verify_venn_cert(
    p: Dict[int, int],
    fixed_degs: Sequence[int],
    cells: Sequence[Tuple[int, int]],
    cert: Dict[str, Any],
    ap: Optional[Dict[Tuple[int, int], Set[int]]] = None,
    allowed_vecs: Optional[Dict[int, Set[Tuple[int, ...]]]] = None,
    strict_cap: int = 136,
) -> Fraction:
    base_sum = sum(fixed_degs)
    ctx = VennLPContext(p, fixed_degs, cells, ap=ap, allowed_vecs=allowed_vecs)
    ctype = cert.get("type", "FARKAS")
    if ctype == "EMPTY_DOMAIN":
        if ctx.cols:
            raise ValueError(f"EMPTY_DOMAIN claimed but {len(ctx.cols)} admissible columns exist")
        ub = Fraction(base_sum, 1)
        if ub >= strict_cap:
            raise ValueError(f"EMPTY_DOMAIN UB {ub} >= {strict_cap}")
        return ub
    scale = int(cert["scale"])
    if scale <= 0:
        raise ValueError(f"Non-positive scale: {scale}")
    lhs = [0] * len(ctx.degs)
    rhs = 0
    for cname, wt in cert["cuts"]:
        wi = int(wt)
        if wi <= 0:
            raise ValueError(f"Non-positive multiplier {wi} on {cname}")
        coeffs, bval = ctx.eval_cut(cname)
        rhs += wi * bval
        for idx, cv in enumerate(coeffs):
            if cv:
                lhs[idx] += wi * cv
    for idx, d in enumerate(ctx.degs):
        if lhs[idx] < scale * d:
            raise ValueError(f"Dual dominance failed at col {idx}: {lhs[idx]} < {scale * d}")
    ub = Fraction(scale * base_sum + rhs, scale)
    if ub != Fraction(cert["ub"]):
        raise ValueError(f"UB mismatch: computed {ub} != recorded {cert['ub']}")
    if ub >= strict_cap:
        raise ValueError(f"UB {ub} is not strictly less than {strict_cap}")
    return ub


def build_mask_keep_pool(
    fixed_cols: Sequence[int],
    ap: Dict[Tuple[int, int], Set[int]],
    cand_pool: Optional[Sequence[int]] = None,
    forbid_more_c4_on_c0: bool = False,
    use_p7_ov4_rule: bool = False,
) -> Tuple[List[int], List[int]]:
    k = len(fixed_cols)
    fdegs = [fc.bit_count() for fc in fixed_cols]
    f_pairs = [fixed_cols[i] & fixed_cols[j] for i, j in itertools.combinations(range(k), 2)]
    f_tri = [sum(1 for fc in fixed_cols if (fc & tr) == tr) for tr in TRIPLES]
    if any(u > 2 for u in f_tri):
        raise ValueError("Fixed columns already contain K_{3,3}")
    ov4_adj = {
        q: [
            r for r in range(k)
            if r != q and fdegs[q] == 7 and fdegs[r] == 7 and (fixed_cols[q] & fixed_cols[r]).bit_count() == 4
        ]
        for q in range(k)
    }
    src: Sequence[int] = (ALL7 + ALL6) if cand_pool is None else sorted(cand_pool)
    fset = set(fixed_cols)
    keep: List[int] = []
    for m in src:
        if m in fset:
            continue
        d = m.bit_count()
        if forbid_more_c4_on_c0 and d == 7 and (m & fixed_cols[0]).bit_count() == 4:
            continue
        if any((m & fp).bit_count() > 2 for fp in f_pairs):
            continue
        if any(f_tri[ti] == 2 and (m & TRIPLES[ti]) == TRIPLES[ti] for ti in range(364)):
            continue
        ok = True
        for q, (fc, dq) in enumerate(zip(fixed_cols, fdegs)):
            ov = (m & fc).bit_count()
            if ov not in ap[(min(d, dq), max(d, dq))]:
                ok = False
                break
            if use_p7_ov4_rule and d == 7 and dq == 7 and ov == 4:
                comp_fc = ALL14 ^ fc
                for r in ov4_adj[q]:
                    fc2 = fixed_cols[r]
                    if (m & fc2 & fc).bit_count() != 2 or (m & fc2 & comp_fc).bit_count() not in (1, 2):
                        ok = False
                        break
                if not ok:
                    break
        if ok and use_p7_ov4_rule and d == 7:
            ov4_fcs = [fc for fc, dq in zip(fixed_cols, fdegs) if dq == 7 and (m & fc).bit_count() == 4]
            if len(ov4_fcs) >= 2:
                comp_m = ALL14 ^ m
                for f1, f2 in itertools.combinations(ov4_fcs, 2):
                    if (f1 & f2 & m).bit_count() != 2 or (f1 & f2 & comp_m).bit_count() not in (1, 2):
                        ok = False
                        break
        if ok:
            keep.append(m)
    return keep, f_tri


def eval_named_mask_cut(
    cname: str,
    prof_n8: int,
    n7_rem: int,
    n6_rem: int,
    fixed_cols: Sequence[int],
    fdegs: Sequence[int],
    f_tri: Sequence[int],
    keep: Sequence[int],
    degs: Sequence[int],
) -> Tuple[List[int], int]:
    k = len(fixed_cols)
    if cname == "sin_1188":
        rem_sin_cap = n7_rem * 62 + n6_rem * 57
        min_fixed_sin = 1188 - rem_sin_cap
        const_inner = sum(
            (fixed_cols[q1] & fixed_cols[q2]).bit_count()
            for q1 in range(k)
            for q2 in range(k)
            if q1 != q2
        )
        return (
            [-sum((m & fc).bit_count() for fc in fixed_cols) for m in keep],
            -(min_fixed_sin - const_inner),
        )
    parts = cname.split(":")
    op = parts[0]
    if op == "tri":
        ti = int(parts[1])
        tr = TRIPLES[ti]
        u = f_tri[ti]
        if u >= 2:
            raise ValueError(f"Invalid tri:{ti} with u={u}")
        return ([1 if (m & tr) == tr else 0 for m in keep], 2 - u)
    if op in ("pair", "pmir"):
        pi = int(parts[1])
        pr = PAIRS[pi]
        scap = 24 - sum(d - 2 for fc, d in zip(fixed_cols, fdegs) if (fc & pr) == pr)
        if op == "pair":
            return ([(d - 2) if (m & pr) == pr else 0 for m, d in zip(keep, degs)], scap)
        u = int(parts[2])
        if scap <= 0 or scap % u == 0:
            raise ValueError(f"Invalid {cname}")
        al = scap % u
        return (
            [mir_int(u, al, d - 2) if (m & pr) == pr else 0 for m, d in zip(keep, degs)],
            (scap // u) * (u - al),
        )
    if op in ("rmax", "row", "rmir"):
        r = int(parts[1])
        bit = 1 << r
        if op == "rmax":
            if prof_n8 > 1:
                raise ValueError("rmax valid only for n_8 <= 1")
            rmax_r = 11 if (prof_n8 == 0 or (fixed_cols[0] & bit)) else 12
            used_deg = sum(1 for fc in fixed_cols if (fc & bit))
            return ([1 if (m & bit) else 0 for m in keep], rmax_r - used_deg)
        scap = 156 - sum(c2(d - 1) for fc, d in zip(fixed_cols, fdegs) if (fc & bit))
        if op == "row":
            return ([c2(d - 1) if (m & bit) else 0 for m, d in zip(keep, degs)], scap)
        u = int(parts[2])
        if scap <= 0 or scap % u == 0:
            raise ValueError(f"Invalid {cname}")
        al = scap % u
        return (
            [mir_int(u, al, c2(d - 1)) if (m & bit) else 0 for m, d in zip(keep, degs)],
            (scap // u) * (u - al),
        )
    if op == "sin":
        q = int(parts[1])
        fc, dq = fixed_cols[q], fdegs[q]
        ov_other = sum((fc & fixed_cols[r]).bit_count() for r in range(k) if r != q)
        return ([(m & fc).bit_count() for m in keep], S_IN_CAP[dq] - ov_other)
    if op == "sout":
        q = int(parts[1])
        fc, dq = fixed_cols[q], fdegs[q]
        out_other = sum(fdegs[r] - (fc & fixed_cols[r]).bit_count() for r in range(k) if r != q)
        return ([d - (m & fc).bit_count() for m, d in zip(keep, degs)], S_OUT_CAP[dq] - out_other)
    raise KeyError(f"Unknown mask cut name: {cname}")


def verify_mask_box_farkas(
    prof_n8: int,
    prof_n7: int,
    prof_n6: int,
    fixed_cols: Sequence[int],
    ap: Dict[Tuple[int, int], Set[int]],
    cert: Dict[str, Any],
    cand_pool: Optional[Sequence[int]] = None,
    forbid_more_c4_on_c0: bool = False,
    use_p7_ov4_rule: bool = False,
) -> int:
    fdegs = [fc.bit_count() for fc in fixed_cols]
    n7_rem = prof_n7 - sum(1 for d in fdegs if d == 7)
    n6_rem = prof_n6 - sum(1 for d in fdegs if d == 6)
    keep, f_tri = build_mask_keep_pool(
        fixed_cols, ap, cand_pool=cand_pool,
        forbid_more_c4_on_c0=forbid_more_c4_on_c0,
        use_p7_ov4_rule=use_p7_ov4_rule,
    )
    ctype = cert["type"]
    if ctype == "INSUFFICIENT_CANDIDATES":
        cnt7 = sum(1 for m in keep if m.bit_count() == 7)
        cnt6 = sum(1 for m in keep if m.bit_count() == 6)
        if not (cnt7 < n7_rem or cnt6 < n6_rem):
            raise ValueError(f"INSUFFICIENT_CANDIDATES false: cnt7={cnt7}/{n7_rem}, cnt6={cnt6}/{n6_rem}")
        return -1
    if ctype != "MASK_BOX_FARKAS":
        raise ValueError(f"Unexpected mask cert type: {ctype}")
    if len(keep) != int(cert["keep_len"]):
        raise ValueError(f"keep_len mismatch: {len(keep)} != {cert['keep_len']}")
    degs = [m.bit_count() for m in keep]
    z7 = int(cert["z7"])
    z6 = int(cert["z6"])
    col_c = [z7 if d == 7 else z6 for d in degs]
    rhs_val = n7_rem * z7 + n6_rem * z6
    for cname, wt in cert["cuts"]:
        wi = int(wt)
        if wi <= 0:
            raise ValueError(f"Non-positive multiplier {wi} on {cname}")
        coeffs, bval = eval_named_mask_cut(cname, prof_n8, n7_rem, n6_rem, fixed_cols, fdegs, f_tri, keep, degs)
        rhs_val += wi * bval
        for idx, cv in enumerate(coeffs):
            if cv:
                col_c[idx] += wi * cv
    tot_rhs = rhs_val + sum(max(0, -val) for val in col_c)
    if tot_rhs != int(cert["rhs"]):
        raise ValueError(f"Mask Box-Farkas rhs mismatch: {tot_rhs} != {cert['rhs']}")
    if tot_rhs >= 0:
        raise ValueError(f"Mask Box-Farkas rhs {tot_rhs} >= 0 (not infeasible)")
    return tot_rhs


class CNFBuilder:
    def __init__(self, nvars: int) -> None:
        self.nvars = nvars
        self.clauses: List[Tuple[int, ...]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        self.clauses.append(tuple(lits))

    def add_alo_forward(self, lits: Sequence[int], lb: int) -> None:
        n = len(lits)
        if lb <= 0:
            return
        if lb > n:
            self.add()
            return
        s = [[self.new_var() for _ in range(lb)] for _ in range(n)]
        self.add(-s[0][0], lits[0])
        for j in range(1, lb):
            self.add(-s[0][j])
        for i in range(1, n):
            self.add(-s[i][0], s[i - 1][0], lits[i])
            for j in range(1, lb):
                self.add(-s[i][j], s[i - 1][j], lits[i])
                self.add(-s[i][j], s[i - 1][j], s[i - 1][j - 1])
        self.add(s[n - 1][lb - 1])

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nvars} {len(self.clauses)}"]
        for cl in self.clauses:
            lines.append(" ".join(str(x) for x in cl) + " 0")
        return "\n".join(lines) + "\n"


def verify_pure_rup_lrat(clauses: Sequence[Tuple[int, ...]], lrat_text: str) -> Dict[str, Any]:
    db: Dict[int, Tuple[int, ...]] = {idx + 1: tuple(cl) for idx, cl in enumerate(clauses)}
    add_steps = 0
    del_steps = 0
    derived_empty = False
    for raw in lrat_text.splitlines():
        parts = raw.strip().split()
        if not parts:
            continue
        if len(parts) >= 2 and parts[1] == "d":
            for tok in parts[2:]:
                cid = int(tok)
                if cid != 0:
                    db.pop(cid, None)
                    del_steps += 1
            continue
        nums = [int(x) for x in parts]
        cid = nums[0]
        z0 = nums.index(0)
        lits = tuple(nums[1:z0])
        rest = nums[z0 + 1:]
        z1 = rest.index(0)
        hints = rest[:z1]
        if any(h < 0 for h in hints):
            raise ValueError(f"RAT hint detected in clause {cid}: pure-RUP required")
        false_lits = set(lits)
        conflict = False
        for h in hints:
            if h not in db:
                raise KeyError(f"Missing hint clause {h} while checking {cid}")
            hcl = db[h]
            rem = [l for l in hcl if l not in false_lits]
            if len(rem) == 0:
                conflict = True
                break
            if len(rem) != 1:
                raise ValueError(f"Non-unit propagation on clause {cid}, hint {h}, rem={rem}")
            u = rem[0]
            if -u in false_lits:
                conflict = True
                break
            false_lits.add(-u)
        if not conflict:
            raise ValueError(f"RUP propagation did not reach conflict on clause {cid}")
        db[cid] = lits
        add_steps += 1
        if len(lits) == 0:
            derived_empty = True
    if not derived_empty:
        raise ValueError("LRAT certificate did not derive the empty clause")
    return {"add_steps": add_steps, "del_steps": del_steps, "pure_rup": True, "rat_steps": 0}


def build_p6_pure21_sym_cnf() -> CNFBuilder:
    c0 = (1 << 8) - 1
    m0 = 0b00001111 | (0b000111 << 8)
    m1 = 0b00110011 | (0b011001 << 8)
    cand = [
        v | (w << 8)
        for v in range(1 << 8) if v.bit_count() == 4
        for w in range(1 << 6) if w.bit_count() == 3
    ]
    def is21(x: int, y: int) -> bool:
        return ((x & y & c0).bit_count(), ((x & y) >> 8).bit_count()) == (2, 1)
    pool = [
        m for m in cand
        if m not in (m0, m1) and is21(m0, m) and is21(m1, m) and (m0 & m1 & m).bit_count() <= 2
    ]
    n = len(pool)
    cnf = CNFBuilder(n)
    comp: List[Set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if (
                not is21(pool[i], pool[j])
                or (m0 & pool[i] & pool[j]).bit_count() > 2
                or (m1 & pool[i] & pool[j]).bit_count() > 2
            ):
                cnf.add(-(i + 1), -(j + 1))
            else:
                comp[i].add(j)
    for i in range(n):
        for j in sorted(comp[i]):
            for k in sorted(comp[i] & comp[j]):
                if (pool[i] & pool[j] & pool[k]).bit_count() > 2:
                    cnf.add(-(i + 1), -(j + 1), -(k + 1))
    cnf.add_alo_forward(list(range(1, n + 1)), 3)
    return cnf


def build_p6_c4_30orbits_exhaustion_cnf(refuted_k4_6_orbits: Sequence[Sequence[int]]) -> CNFBuilder:
    c0 = (1 << 8) - 1
    m0 = 0b00001111 | (0b000111 << 8)
    m1 = 0b11110000 | (0b000111 << 8)
    m2 = 0b00110011 | (0b011001 << 8)
    cand = [
        v | (w << 8)
        for v in range(1 << 8) if v.bit_count() == 4
        for w in range(1 << 6) if w.bit_count() == 3
    ]
    def ok_pair6(x: int, y: int) -> bool:
        return ((x & y & c0).bit_count(), ((x & y) >> 8).bit_count()) in ((0, 3), (2, 1))
    pool = [
        m for m in cand
        if m not in (m0, m1, m2)
        and all(ok_pair6(x, m) for x in (m0, m1, m2))
        and all((m & x & y).bit_count() <= 2 for x, y in itertools.combinations([c0, m0, m1, m2], 2))
    ]
    m2idx = {m: idx + 1 for idx, m in enumerate(pool)}
    n = len(pool)
    cnf = CNFBuilder(n)
    comp: List[Set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if not ok_pair6(pool[i], pool[j]) or any(
                (fc & pool[i] & pool[j]).bit_count() > 2 for fc in (c0, m0, m1, m2)
            ):
                cnf.add(-(i + 1), -(j + 1))
            else:
                comp[i].add(j)
    for i in range(n):
        for j in sorted(comp[i]):
            for k in sorted(comp[i] & comp[j]):
                if (pool[i] & pool[j] & pool[k]).bit_count() > 2:
                    cnf.add(-(i + 1), -(j + 1), -(k + 1))
    swaps = [(0, 1), (2, 3), (4, 5), (6, 7), (9, 10), (11, 12)]
    perms64 = []
    for bits in range(64):
        mp = list(range(14))
        for idx, (u, v) in enumerate(swaps):
            if (bits >> idx) & 1:
                mp[u], mp[v] = mp[v], mp[u]
        perms64.append(mp)
    blocked = set()
    for orb6 in refuted_k4_6_orbits:
        extra = [x for x in orb6 if x not in (m0, m1, m2)]
        for mp in perms64:
            img = tuple(sorted(m2idx[apply_perm14(x, mp)] for x in extra))
            blocked.add(img)
    for u, v, w in sorted(blocked):
        cnf.add(-u, -v, -w)
    cnf.add_alo_forward(list(range(1, n + 1)), 3)
    return cnf


def build_p7_survivor48_farkas_contracted_cnf(
    fc5: Sequence[int],
    ap7: Dict[Tuple[int, int], Set[int]],
    rem_keep7: Set[int],
) -> CNFBuilder:
    keep7, _ = build_mask_keep_pool(fc5, ap7, cand_pool=ALL7, use_p7_ov4_rule=True)
    cnf = CNFBuilder(len(keep7))
    for idx, m in enumerate(keep7):
        if m not in rem_keep7:
            cnf.add(-(idx + 1))
    cnf.add_alo_forward(list(range(1, len(keep7) + 1)), 11)
    return cnf


def verify_psd_mantel_rank6_barrier() -> Dict[str, Any]:
    """Verifies the 1_7-orthogonal rank-6 Gram Cauchy-Schwarz + Mantel barrier
    around a weight-7 column c_0:
      10 * N_1 * (N_1 - 7) <= 21 * e_M   vs   e_M <= floor(N_1^2 / 4).
    At N_1 = 15, 10 * 15 * 8 = 1200 forces e_M >= ceil(1200 / 21) = 58 > 56 = floor(225 / 4).
    """
    n1 = 15
    lhs = 10 * n1 * (n1 - 7)
    mantel_cap = (n1 * n1) // 4
    rhs_at_mantel = 21 * mantel_cap
    min_em = (lhs + 20) // 21
    if not (lhs > rhs_at_mantel and min_em == 58 and min_em > mantel_cap):
        raise ValueError("1_7-orthogonal PSD-Mantel barrier arithmetic check failed")
    return {
        "N_1": n1,
        "cauchy_schwarz_lhs": lhs,
        "mantel_edge_cap": mantel_cap,
        "rhs_at_mantel_cap": rhs_at_mantel,
        "forced_min_edges": min_em,
        "contradiction": f"{min_em} > {mantel_cap}",
    }


def verify_2col_narrow(
    p: Dict[int, int], n2: Dict[str, Any], strict_cap: int
) -> Tuple[Dict[Tuple[int, int], Set[int]], int, Fraction]:
    ds = sorted(p.keys())
    expected_keys = {f"{d1}_{d2}" for i, d1 in enumerate(ds) for d2 in ds[i:] if not (d1 == d2 and p[d1] < 2)}
    if set(n2.keys()) != expected_keys:
        raise ValueError(f"2-col key mismatch: {set(n2.keys())} != {expected_keys}")
    ap: Dict[Tuple[int, int], Set[int]] = {}
    cnt = 0
    max_ub = Fraction(0)
    for pk in sorted(expected_keys):
        d1, d2 = (int(x) for x in pk.split("_"))
        lo, hi = max(0, d1 + d2 - 14), min(d1, d2)
        pv = n2[pk]
        allowed = [int(x) for x in pv["allowed"]]
        cert_ovs = [int(k) for k in pv["certs"].keys()]
        if sorted(allowed + cert_ovs) != list(range(lo, hi + 1)) or (set(allowed) & set(cert_ovs)):
            raise ValueError(f"2-col partition mismatch on {pk}")
        for ok, ct in pv["certs"].items():
            ov = int(ok)
            cells = [(m, s) for m, s in [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)] if s > 0]
            ub = verify_venn_cert(p, [d1, d2], cells, ct, strict_cap=strict_cap)
            cnt += 1
            if ub > max_ub:
                max_ub = ub
        ap[(d1, d2)] = set(allowed)
    return ap, cnt, max_ub


def verify_3col_888(
    p: Dict[int, int],
    ap: Dict[Tuple[int, int], Set[int]],
    surv3_raw: Any,
    certs3: Dict[str, Any],
    strict_cap: int,
) -> Tuple[int, Fraction]:
    a88 = sorted(ap[(8, 8)])
    expected: Set[Tuple[int, int, int, int]] = set()
    for p12 in a88:
        for p13 in a88:
            if p12 < p13:
                continue
            for p23 in a88:
                if p13 < p23:
                    continue
                for n111 in (0, 1, 2):
                    raw = (
                        n111, p12 - n111, p13 - n111, 8 - p12 - p13 + n111,
                        p23 - n111, 8 - p12 - p23 + n111, 8 - p13 - p23 + n111,
                        14 - (24 - p12 - p13 - p23 + n111),
                    )
                    if all(s >= 0 for s in raw):
                        expected.add((p12, p13, p23, n111))
    surv_set = {tuple(int(x) for x in s) for s in surv3_raw}
    cert_set = {tuple(int(x) for x in k.split("_")) for k in certs3.keys()}
    if expected != (surv_set | cert_set) or (surv_set & cert_set):
        raise ValueError("3-col (8,8,8) partition mismatch")
    if surv_set != {(4, 4, 4, 0), (4, 4, 4, 2)}:
        raise ValueError(f"Unexpected 3-col survivors: {surv_set}")
    cnt = 0
    max_ub = Fraction(0)
    for sk, ct in certs3.items():
        p12, p13, p23, n111 = (int(x) for x in sk.split("_"))
        raw_c = [
            (7, n111), (3, p12 - n111), (5, p13 - n111), (1, 8 - p12 - p13 + n111),
            (6, p23 - n111), (2, 8 - p12 - p23 + n111), (4, 8 - p13 - p23 + n111),
            (0, 14 - (24 - p12 - p13 - p23 + n111)),
        ]
        cells = [(m, s) for m, s in raw_c if s > 0]
        ub = verify_venn_cert(p, [8, 8, 8], cells, ct, ap=ap, strict_cap=strict_cap)
        cnt += 1
        if ub > max_ub:
            max_ub = ub
    return cnt, max_ub


def verify_all_7_profiles(
    cert5_path: Path,
    cert2_path: Path,
    lrat_path: Path,
    run_live_kissat: bool = False,
) -> Dict[str, Any]:
    t0 = time.time()
    raw5 = cert5_path.read_bytes()
    raw2 = cert2_path.read_bytes()
    raw_lrat = lrat_path.read_bytes()
    if chr(36).encode() in raw5 or chr(36).encode() in raw2 or chr(36).encode() in raw_lrat:
        raise ValueError("Forbidden ASCII-36 byte detected in certificate bundle")

    b5 = json.loads(raw5.decode("utf-8"))
    b2 = json.loads(raw2.decode("utf-8"))
    bl = json.loads(raw_lrat.decode("utf-8"))
    cap = int(b5["strict_cap"])
    if cap != 136 or int(b2["strict_cap"]) != 136:
        raise ValueError("strict_cap must equal 136")

    def count_col_kst() -> Tuple[int, List[str]]:
        tot = 0
        cmax8_n8le3: List[str] = []
        c3t = [c3(x) for x in range(15)]
        seq = [0] * 20
        def rec(idx: int, rem_s: int, mx: int, used_c3: int) -> None:
            nonlocal tot
            rem_k = 20 - idx
            if rem_k == 0:
                if rem_s == 0:
                    tot += 1
                    if seq[0] <= 8 and sum(1 for v in seq if v == 8) <= 3:
                        cnts = Counter(seq)
                        cmax8_n8le3.append(",".join(f"{k}:{cnts[k]}" for k in sorted(cnts, reverse=True)))
                return
            if rem_s < 0 or rem_s > rem_k * mx:
                return
            q, r = divmod(rem_s, rem_k)
            if used_c3 + r * c3t[q + 1] + (rem_k - r) * c3t[q] > 728:
                return
            for v in range(min(mx, rem_s), (rem_s + rem_k - 1) // rem_k - 1, -1):
                if used_c3 + c3t[v] <= 728:
                    seq[idx] = v
                    rec(idx + 1, rem_s - v, v, used_c3 + c3t[v])
        rec(0, 136, 10, 0)
        return tot, cmax8_n8le3

    kst_total, cmax8_n8le3_all = count_col_kst()
    if kst_total != 520:
        raise ValueError(f"Expected 520 KST profiles at w=136, got {kst_total}")
    for pr_str in SEVEN_PROFILES:
        if pr_str not in cmax8_n8le3_all:
            raise ValueError(f"Profile {pr_str} missing from w=136 KST census")

    table: Dict[str, Any] = {}
    total_farkas_certs = 0

    # --- Profile 1: 8:3,7:11,6:5,5:1 ---
    p1 = parse_profile("8:3,7:11,6:5,5:1")
    d1 = b5["eliminated_profiles"]["8:3,7:11,6:5,5:1"]
    ap1, c2_1, mu1 = verify_2col_narrow(p1, d1["pair_narrow_2col"], cap)
    c3_1, mu3_1 = verify_3col_888(p1, ap1, d1["surv3"], d1["certs_3col_888"], cap)
    mu1 = max(mu1, mu3_1)
    c4_1 = 0
    for bname, base_cells in (
        ("4_4_4_0", [(3, 4), (5, 4), (6, 4), (0, 2)]),
        ("4_4_4_2", [(7, 2), (3, 2), (5, 2), (1, 2), (6, 2), (2, 2), (4, 2)]),
    ):
        bmasks = [m for m, _ in base_cells]
        col_c = [[i for i, (m, _) in enumerate(base_cells) if (m >> q) & 1] for q in range(3)]
        pair_c = [[i for i, (m, _) in enumerate(base_cells) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(3) for q2 in range(q1 + 1, 3)]
        exp_orbs = {
            canon_s3_a(bmasks, a)
            for a in itertools.product(*[range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in base_cells])
            if sum(a) == 6 and all(sum(a[i] for i in pc) <= 2 for pc in pair_c) and all(sum(a[i] for i in cc) in ap1[(6, 8)] for cc in col_c)
        }
        got = d1["certs_4col_d4_6"][bname]
        if {tuple(int(x) for x in k.split(",")) for k in got.keys()} != exp_orbs:
            raise ValueError(f"P1 orbit mismatch on {bname}")
        for k, ct in got.items():
            a = tuple(int(x) for x in k.split(","))
            mu1 = max(mu1, verify_venn_cert(p1, [8, 8, 8, 6], split_cells(base_cells, a, 3), ct, ap=ap1, strict_cap=cap))
            c4_1 += 1
    tot1 = c2_1 + c3_1 + c4_1
    total_farkas_certs += tot1
    table["8:3,7:11,6:5,5:1"] = {
        "status": "CLOSED_UNSAT",
        "method": "Exact 2/3/4-col Venn MIR-Farkas (all 34 S3-orbits at d4=6)",
        "farkas_certs": tot1,
        "max_lp_ub": str(mu1),
    }

    # --- Profile 2: 8:3,7:10,6:7 ---
    p2 = parse_profile("8:3,7:10,6:7")
    d2_5 = b5["eliminated_profiles"]["8:3,7:10,6:7"]
    ap2, c2_2, mu2 = verify_2col_narrow(p2, d2_5["pair_narrow_2col"], cap)
    c3_2, mu3_2 = verify_3col_888(p2, ap2, d2_5["surv3"], d2_5["certs_3col_888"], cap)
    mu2 = max(mu2, mu3_2)
    c4_2 = 0
    for bname, base_cells in (
        ("4_4_4_0", [(3, 4), (5, 4), (6, 4), (0, 2)]),
        ("4_4_4_2", [(7, 2), (3, 2), (5, 2), (1, 2), (6, 2), (2, 2), (4, 2)]),
    ):
        bmasks = [m for m, _ in base_cells]
        col_c = [[i for i, (m, _) in enumerate(base_cells) if (m >> q) & 1] for q in range(3)]
        pair_c = [[i for i, (m, _) in enumerate(base_cells) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(3) for q2 in range(q1 + 1, 3)]
        br = d2_5["branches"][bname]
        av2: Dict[int, Set[Tuple[int, ...]]] = {}
        for d4 in (6, 7):
            raw_by_orb: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
            for a in itertools.product(*[range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in base_cells]):
                if sum(a) == d4 and all(sum(a[i] for i in pc) <= 2 for pc in pair_c) and all(sum(a[i] for i in cc) in ap2[(d4, 8)] for cc in col_c):
                    raw_by_orb.setdefault(canon_s3_a(bmasks, a), []).append(a)
            rec = br["d4_orbit_filter"][str(d4)]
            surv_o = {tuple(int(x) for x in s) for s in rec["surviving_orbits"]}
            kill_o = {tuple(int(x) for x in k.split(",")) for k in rec["killed_orbit_certs"].keys()}
            if set(raw_by_orb.keys()) != (surv_o | kill_o) or (surv_o & kill_o):
                raise ValueError(f"P2 orbit mismatch on {bname} d4={d4}")
            for k, ct in rec["killed_orbit_certs"].items():
                a = tuple(int(x) for x in k.split(","))
                mu2 = max(mu2, verify_venn_cert(p2, [8, 8, 8, d4], split_cells(base_cells, a, 3), ct, ap=ap2, strict_cap=cap))
                c4_2 += 1
            av2[d4] = {v for o in surv_o for v in raw_by_orb[o]}
        mu2 = max(mu2, verify_venn_cert(p2, [8, 8, 8], base_cells, br["final_restricted_3col_cert"], ap=ap2, allowed_vecs=av2, strict_cap=cap))
        c4_2 += 1
    tot2 = c2_2 + c3_2 + c4_2
    total_farkas_certs += tot2
    table["8:3,7:10,6:7"] = {
        "status": "CLOSED_UNSAT",
        "method": "Exact 2/3/4-col Venn MIR-Farkas + restricted 3-col closure",
        "farkas_certs": tot2,
        "max_lp_ub": str(mu2),
    }

    # --- Profile 3: 8:2,7:13,6:4,5:1 ---
    p3 = parse_profile("8:2,7:13,6:4,5:1")
    d3 = b5["eliminated_profiles"]["8:2,7:13,6:4,5:1"]
    ap3, c2_3, mu3 = verify_2col_narrow(p3, d3["pair_narrow_2col"], cap)
    if ap3[(8, 8)] != {4}:
        raise ValueError("P3 expected ov(8,8)=4")
    base88 = [(3, 4), (1, 4), (2, 4), (0, 2)]
    all7_3 = {a for a in itertools.product(range(3), range(5), range(5), range(3)) if sum(a) == 7 and (a[0] + a[1]) in ap3[(7, 8)] and (a[0] + a[2]) in ap3[(7, 8)]}
    r1_s = {tuple(int(x) for x in s) for s in d3["round1_surv_d3_7"]}
    r1_k = {tuple(int(x) for x in k.split(",")) for k in d3["round1_killed_certs"].keys()}
    if all7_3 != (r1_s | r1_k) or (r1_s & r1_k):
        raise ValueError("P3 round 1 mismatch")
    cx3 = 0
    for k, ct in d3["round1_killed_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        mu3 = max(mu3, verify_venn_cert(p3, [8, 8, 7], split_cells(base88, a, 2), ct, ap=ap3, strict_cap=cap))
        cx3 += 1
    r2_s = {tuple(int(x) for x in s) for s in d3["round2_surv_d3_7"]}
    r2_k = {tuple(int(x) for x in k.split(",")) for k in d3["round2_killed_certs"].keys()}
    if r1_s != (r2_s | r2_k) or (r2_s & r2_k) or r2_s != {(2, 2, 2, 1)}:
        raise ValueError("P3 round 2 mismatch")
    for k, ct in d3["round2_killed_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        c3c = split_cells(base88, a, 2)
        av7 = proj_filter(c3c, base88, 7, r1_s, [8, 8, 7], ap3)
        mu3 = max(mu3, verify_venn_cert(p3, [8, 8, 7], c3c, ct, ap=ap3, allowed_vecs={7: av7}, strict_cap=cap))
        cx3 += 1
    ub_f3 = verify_venn_cert(p3, [8, 8], base88, d3["final_restricted_2col_cert"], ap=ap3, allowed_vecs={7: r2_s}, strict_cap=cap)
    mu3 = max(mu3, ub_f3)
    cx3 += 1
    tot3 = c2_3 + cx3
    total_farkas_certs += tot3
    table["8:2,7:13,6:4,5:1"] = {
        "status": "CLOSED_UNSAT",
        "method": "Exact 2/3-col MIR-Farkas (2-round proj -> (2,2,2,1), UB=129 & pigeonhole 13>12)",
        "farkas_certs": tot3,
        "max_lp_ub": str(mu3),
    }

    # --- Profile 4: 8:2,7:12,6:6 ---
    p4 = parse_profile("8:2,7:12,6:6")
    d4_rec = b5["eliminated_profiles"]["8:2,7:12,6:6"]
    ap4, c2_4, mu4 = verify_2col_narrow(p4, d4_rec["pair_narrow_2col"], cap)
    cx4 = 0
    base88_3 = [(3, 3), (1, 5), (2, 5), (0, 1)]
    exp_88_3 = {a for a in itertools.product(range(3), range(6), range(6), range(2)) if sum(a) == 7 and (a[0] + a[1]) in ap4[(7, 8)] and (a[0] + a[2]) in ap4[(7, 8)]}
    if {tuple(int(x) for x in k.split(",")) for k in d4_rec["kill_88_ov3_d3_7_certs"].keys()} != exp_88_3:
        raise ValueError("P4 88 ov=3 mismatch")
    for k, ct in d4_rec["kill_88_ov3_d3_7_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        mu4 = max(mu4, verify_venn_cert(p4, [8, 8, 7], split_cells(base88_3, a, 2), ct, ap=ap4, strict_cap=cap))
        cx4 += 1
    ap4[(8, 8)].discard(3)
    base87_2 = [(3, 2), (1, 6), (2, 5), (0, 1)]
    exp_87_2 = {a for a in itertools.product(range(3), range(7), range(6), range(2)) if sum(a) == 8 and (a[0] + a[1]) in ap4[(8, 8)] and (a[0] + a[2]) in ap4[(7, 8)]}
    if {tuple(int(x) for x in k.split(",")) for k in d4_rec["kill_87_ov2_d3_8_certs"].keys()} != exp_87_2:
        raise ValueError("P4 87 ov=2 mismatch")
    for k, ct in d4_rec["kill_87_ov2_d3_8_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        mu4 = max(mu4, verify_venn_cert(p4, [8, 7, 8], split_cells(base87_2, a, 2), ct, ap=ap4, strict_cap=cap))
        cx4 += 1
    ap4[(7, 8)].discard(2)
    surv4 = {dv: {a for a in itertools.product(range(3), range(5), range(5), range(3)) if sum(a) == dv and (a[0] + a[1]) in ap4[(dv, 8)] and (a[0] + a[2]) in ap4[(dv, 8)]} for dv in (6, 7)}
    for rrec in d4_rec["rounds_88_ov4"]:
        prev = {dv: set(surv4[dv]) for dv in (6, 7)}
        for dv in (6, 7):
            ks = rrec["killed_certs"][str(dv)]
            sv = {tuple(int(x) for x in s) for s in rrec["surviving"][str(dv)]}
            kv = {tuple(int(x) for x in k.split(",")) for k in ks.keys()}
            if prev[dv] != (sv | kv) or (sv & kv):
                raise ValueError(f"P4 round mismatch d={dv}")
            for k, ct in ks.items():
                a = tuple(int(x) for x in k.split(","))
                c3c = split_cells(base88, a, 2)
                av3 = {dt: proj_filter(c3c, base88, dt, prev[dt], [8, 8, dv], ap4) for dt in (6, 7)}
                mu4 = max(mu4, verify_venn_cert(p4, [8, 8, dv], c3c, ct, ap=ap4, allowed_vecs=av3, strict_cap=cap))
                cx4 += 1
            surv4[dv] = sv
    mu4 = max(mu4, verify_venn_cert(p4, [8, 8], base88, d4_rec["final_restricted_2col_cert"], ap=ap4, allowed_vecs=surv4, strict_cap=cap))
    cx4 += 1
    tot4 = c2_4 + cx4
    total_farkas_certs += tot4
    table["8:2,7:12,6:6"] = {
        "status": "CLOSED_UNSAT",
        "method": "Exact 2/3-col MIR-Farkas (3-round 3-col projection fixed-point)",
        "farkas_certs": tot4,
        "max_lp_ub": str(mu4),
    }

    # --- Profile 5: 8:1,7:15,6:3,5:1 ---
    p5 = parse_profile("8:1,7:15,6:3,5:1")
    d5 = b5["eliminated_profiles"]["8:1,7:15,6:3,5:1"]
    ap5, c2_5, mu5 = verify_2col_narrow(p5, d5["pair_narrow_2col"], cap)
    base87_3 = [(3, 3), (1, 5), (2, 4), (0, 2)]
    all7_5 = {a for a in itertools.product(range(3), range(6), range(5), range(3)) if sum(a) == 7 and (a[0] + a[1]) in ap5[(7, 8)] and (a[0] + a[2]) in ap5[(7, 7)]}
    sv5 = {tuple(int(x) for x in s) for s in d5["base_87_ov3_surv_d3_7"]}
    kv5 = {tuple(int(x) for x in k.split(",")) for k in d5["base_87_ov3_killed_d3_7_certs"].keys()}
    if all7_5 != (sv5 | kv5) or (sv5 & kv5):
        raise ValueError("P5 87 ov=3 mismatch")
    cx5 = 0
    for k, ct in d5["base_87_ov3_killed_d3_7_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        mu5 = max(mu5, verify_venn_cert(p5, [8, 7, 7], split_cells(base87_3, a, 2), ct, ap=ap5, strict_cap=cap))
        cx5 += 1
    mu5 = max(mu5, verify_venn_cert(p5, [8, 7], base87_3, d5["kill_87_ov3_restricted_2col_cert"], ap=ap5, allowed_vecs={7: sv5}, strict_cap=cap))
    cx5 += 1
    if not (15 * c3(4) > c3(8)):
        raise ValueError("P5 KST contradiction failed")
    tot5 = c2_5 + cx5
    total_farkas_certs += tot5
    table["8:1,7:15,6:3,5:1"] = {
        "status": "CLOSED_UNSAT",
        "method": "Exact 2/3-col MIR-Farkas (ov(8,7)=4 forced -> 15*C(4,3)=60 > 56=C(8,3))",
        "farkas_certs": tot5,
        "max_lp_ub": str(mu5),
    }

    # --- Profile 6: 8:1,7:14,6:5 ---
    p6 = parse_profile("8:1,7:14,6:5")
    d6_base = b5["remaining_2_overlap_narrowing"]["8:1,7:14,6:5"]
    ap6, c2_6, mu6 = verify_2col_narrow(p6, d6_base["pair_narrow_2col"], cap)
    cx6 = 0
    base87_2_6 = [(3, 2), (1, 6), (2, 5), (0, 1)]
    exp6_0 = {a for a in itertools.product(range(3), range(7), range(6), range(2)) if sum(a) == 7 and (a[0] + a[1]) in ap6[(7, 8)] and (a[0] + a[2]) in ap6[(7, 7)]}
    got6_0 = d6_base["extra_3col_kills"]["kill_87_ov2_d3_7_certs"]
    if {tuple(int(x) for x in k.split(",")) for k in got6_0.keys()} != exp6_0:
        raise ValueError("P6 base 87 ov=2 mismatch")
    for k, ct in got6_0.items():
        a = tuple(int(x) for x in k.split(","))
        mu6 = max(mu6, verify_venn_cert(p6, [8, 7, 7], split_cells(base87_2_6, a, 2), ct, ap=ap6, strict_cap=cap))
        cx6 += 1
    ap6[(7, 8)].discard(2)

    d6 = b2["profile_8_1_7_14_6_5"]
    base86_1 = [(3, 1), (1, 7), (2, 5), (0, 1)]
    exp_68_1 = {a for a in itertools.product(range(2), range(8), range(6), range(2)) if sum(a) == 7 and (a[0] + a[1]) in ap6[(7, 8)] and (a[0] + a[2]) in ap6[(6, 7)]}
    sv_68_1 = {tuple(int(x) for x in s) for s in d6["kill_68_ov1"]["surv_d3_7"]}
    kv_68_1 = {tuple(int(x) for x in k.split(",")) for k in d6["kill_68_ov1"]["killed_certs"].keys()}
    if exp_68_1 != (sv_68_1 | kv_68_1) or (sv_68_1 & kv_68_1):
        raise ValueError("P6 kill_68_ov1 partition mismatch")
    for k, ct in d6["kill_68_ov1"]["killed_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        mu6 = max(mu6, verify_venn_cert(p6, [8, 6, 7], split_cells(base86_1, a, 2), ct, ap=ap6, strict_cap=cap))
        cx6 += 1
    mu6 = max(mu6, verify_venn_cert(p6, [8, 6], base86_1, d6["kill_68_ov1"]["final_2col_cert"], ap=ap6, allowed_vecs={7: sv_68_1}, strict_cap=cap))
    cx6 += 1
    ap6[(6, 8)].discard(1)

    base77_1 = [(3, 1), (1, 6), (2, 6), (0, 1)]
    exp_77_1 = {a for a in itertools.product(range(2), range(7), range(7), range(2)) if sum(a) == 8 and (a[0] + a[1]) in ap6[(7, 8)] and (a[0] + a[2]) in ap6[(7, 8)]}
    got_77_1 = d6["kill_77_ov1"]["killed_d3_8_certs"]
    if {tuple(int(x) for x in k.split(",")) for k in got_77_1.keys()} != exp_77_1:
        raise ValueError("P6 kill_77_ov1 mismatch")
    for k, ct in got_77_1.items():
        a = tuple(int(x) for x in k.split(","))
        mu6 = max(mu6, verify_venn_cert(p6, [7, 7, 8], split_cells(base77_1, a, 2), ct, ap=ap6, strict_cap=cap))
        cx6 += 1
    ap6[(7, 7)].discard(1)

    base76_0 = [(1, 7), (2, 6), (0, 1)]
    exp_67_0 = {a for a in itertools.product(range(8), range(7), range(2)) if sum(a) == 8 and a[0] in ap6[(7, 8)] and a[1] in ap6[(6, 8)]}
    got_67_0 = d6["kill_67_ov0"]["killed_d3_8_certs"]
    if {tuple(int(x) for x in k.split(",")) for k in got_67_0.keys()} != exp_67_0:
        raise ValueError("P6 kill_67_ov0 mismatch")
    for k, ct in got_67_0.items():
        a = tuple(int(x) for x in k.split(","))
        mu6 = max(mu6, verify_venn_cert(p6, [7, 6, 8], split_cells(base76_0, a, 2), ct, ap=ap6, strict_cap=cap))
        cx6 += 1
    ap6[(6, 7)].discard(0)

    all_ab6 = {(a, b) for a in (0, 1, 2) for b in range(4) if (a + b) in ap6[(7, 7)] and b <= 3}
    expected_killed_ab6 = {(0, 2), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2)}
    if all_ab6 - expected_killed_ab6 != {(0, 3), (2, 1)}:
        raise ValueError("P6 (a,b) orbit universe mismatch")
    for a, b in sorted(expected_killed_ab6):
        rec_ab = d6["c4_pair_orbit_kills"][f"{a}_{b}"]
        p12, p13, p23, n111 = 4, 4, a + b, a
        raw_c = [
            (7, n111), (3, p12 - n111), (5, p13 - n111), (1, 8 - p12 - p13 + n111),
            (6, p23 - n111), (2, 7 - p12 - p23 + n111), (4, 7 - p13 - p23 + n111),
            (0, 14 - (22 - p12 - p13 - p23 + n111)),
        ]
        cells3 = [(m, s) for m, s in raw_c if s > 0]
        if rec_ab["mode"] == "DIRECT_3COL":
            mu6 = max(mu6, verify_venn_cert(p6, [8, 7, 7], cells3, rec_ab["cert"], ap=ap6, strict_cap=cap))
            cx6 += 1
        else:
            col_c = [[i for i, (m, _) in enumerate(cells3) if (m >> q) & 1] for q in range(3)]
            pair_c = [[i for i, (m, _) in enumerate(cells3) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(3) for q2 in range(q1 + 1, 3)]
            fdegs3 = [8, 7, 7]
            av6: Dict[int, Set[Tuple[int, ...]]] = {}
            for d4 in (6, 7):
                by_orb6: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
                for v in itertools.product(*[range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in cells3]):
                    if sum(v) == d4 and all(sum(v[i] for i in pc) <= 2 for pc in pair_c) and all(sum(v[i] for i in col_c[q]) in ap6[(min(d4, fdegs3[q]), max(d4, fdegs3[q]))] for q in range(3)):
                        by_orb6.setdefault(canon_z2_12(cells3, v), []).append(v)
                drec = rec_ab["d4_filter"][str(d4)]
                so = {tuple(int(x) for x in s) for s in drec["surviving_orbits"]}
                ko = {tuple(int(x) for x in k.split(",")) for k in drec["killed_orbit_certs"].keys()}
                if set(by_orb6.keys()) != (so | ko) or (so & ko):
                    raise ValueError(f"P6 4-col Z2 orbit mismatch on ({a},{b}) d4={d4}")
                for k, ct in drec["killed_orbit_certs"].items():
                    rep = tuple(int(x) for x in k.split(","))
                    mu6 = max(mu6, verify_venn_cert(p6, [8, 7, 7, d4], split_cells(cells3, rep, 3), ct, ap=ap6, strict_cap=cap))
                    cx6 += 1
                av6[d4] = {v for o in so for v in by_orb6[o]}
            mu6 = max(mu6, verify_venn_cert(p6, [8, 7, 7], cells3, rec_ab["final_3col_cert"], ap=ap6, allowed_vecs=av6, strict_cap=cap))
            cx6 += 1

    c0_6 = (1 << 8) - 1
    m0_6, m1_6, m2_6 = 0b00001111 | (0b000111 << 8), 0b11110000 | (0b000111 << 8), 0b00110011 | (0b011001 << 8)
    cand_c4 = [v | (w << 8) for v in range(1 << 8) if v.bit_count() == 4 for w in range(1 << 6) if w.bit_count() == 3]
    def ok_pair6(x: int, y: int) -> bool:
        return ((x & y & c0_6).bit_count(), ((x & y) >> 8).bit_count()) in ((0, 3), (2, 1))
    pool3 = [
        m for m in cand_c4
        if m not in (m0_6, m1_6, m2_6)
        and all(ok_pair6(x, m) for x in (m0_6, m1_6, m2_6))
        and all((m & x & y).bit_count() <= 2 for x, y in itertools.combinations([c0_6, m0_6, m1_6, m2_6], 2))
    ]
    swaps = [(0, 1), (2, 3), (4, 5), (6, 7), (9, 10), (11, 12)]
    perms64 = []
    for bits in range(64):
        mp = list(range(14))
        for idx, (u, v) in enumerate(swaps):
            if (bits >> idx) & 1:
                mp[u], mp[v] = mp[v], mp[u]
        perms64.append(mp)
    adj3 = {m: {mo for mo in pool3 if mo != m and ok_pair6(m, mo)} for m in pool3}
    exp_orbs_p6: Set[Tuple[int, Tuple[int, ...]]] = set()
    def bk6(R: List[int], P: Set[int]) -> None:
        sz = 3 + len(R)
        if sz >= 6:
            cs = tuple(sorted([m0_6, m1_6, m2_6] + R))
            exp_orbs_p6.add((sz, min(tuple(sorted(apply_perm14(x, mp) for x in cs)) for mp in perms64)))
        if sz + len(P) < 6:
            return
        for v in list(P):
            if all((v & x & y).bit_count() <= 2 for x, y in itertools.combinations([c0_6, m0_6, m1_6, m2_6] + R, 2)):
                bk6(R + [v], P & adj3[v])
            P.remove(v)
    bk6([], set(pool3))
    if len(exp_orbs_p6) != 30:
        raise ValueError(f"Expected 30 canonical C_4 cliques on P6, got {len(exp_orbs_p6)}")
    got_cliques6 = d6["c4_canonical_30_clique_certs"]
    if {(int(rec["k4"]), tuple(int(x) for x in rec["c4_cols"])) for rec in got_cliques6} != exp_orbs_p6:
        raise ValueError("P6 30 C_4 clique orbit coverage mismatch")
    for rec in got_cliques6:
        c4_cols = [int(x) for x in rec["c4_cols"]]
        verify_mask_box_farkas(1, 14, 5, [c0_6] + c4_cols, ap6, rec["cert"], forbid_more_c4_on_c0=True)
        cx6 += 1

    cnf_p6_21 = build_p6_pure21_sym_cnf()
    if hashlib.sha256(cnf_p6_21.to_dimacs().encode()).hexdigest() != bl["p6_pure21_sym_k4_ge5_unsat"]["dimacs_sha256"]:
        raise ValueError("DIMACS SHA-256 mismatch on p6_pure21_sym_k4_ge5_unsat")
    lrat_stats_p6_21 = verify_pure_rup_lrat(cnf_p6_21.clauses, bl["p6_pure21_sym_k4_ge5_unsat"]["lrat_text"])

    k4_6_orbs = [list(orb) for k4, orb in sorted(exp_orbs_p6) if k4 == 6]
    cnf_p6_ex = build_p6_c4_30orbits_exhaustion_cnf(k4_6_orbs)
    if hashlib.sha256(cnf_p6_ex.to_dimacs().encode()).hexdigest() != bl["p6_c4_30orbits_exhaustion_unsat"]["dimacs_sha256"]:
        raise ValueError("DIMACS SHA-256 mismatch on p6_c4_30orbits_exhaustion_unsat")
    lrat_stats_p6_ex = verify_pure_rup_lrat(cnf_p6_ex.clauses, bl["p6_c4_30orbits_exhaustion_unsat"]["lrat_text"])

    tot6 = c2_6 + cx6
    total_farkas_certs += tot6
    table["8:1,7:14,6:5"] = {
        "status": "CLOSED_UNSAT",
        "method": "24+458 Venn MIR-Farkas + 30/30 14-bit Mask-Box-Farkas + 2 pure-RUP Kissat/LRAT cores",
        "farkas_certs": tot6,
        "lrat_rup_steps": lrat_stats_p6_21["add_steps"] + lrat_stats_p6_ex["add_steps"],
        "max_venn_lp_ub": str(mu6),
    }

    # --- Profile 7: 7:16,6:4 ---
    p7 = parse_profile("7:16,6:4")
    d7_base = b5["remaining_2_overlap_narrowing"]["7:16,6:4"]
    ap7, c2_7, mu7 = verify_2col_narrow(p7, d7_base["pair_narrow_2col"], cap)
    cx7 = 0
    ext7 = d7_base["extra_3col_kills"]
    exp7_0 = {a for a in itertools.product(range(2), range(7), range(7), range(2)) if sum(a) == 7 and (a[0] + a[1]) in ap7[(7, 7)] and (a[0] + a[2]) in ap7[(7, 7)]}
    sv7_0 = {tuple(int(x) for x in s) for s in ext7["kill_77_ov1_d3_7_surv"]}
    kv7_0 = {tuple(int(x) for x in k.split(",")) for k in ext7["kill_77_ov1_d3_7_certs"].keys()}
    if exp7_0 != (sv7_0 | kv7_0) or (sv7_0 & kv7_0):
        raise ValueError("P7 base 77 ov=1 mismatch")
    for k, ct in ext7["kill_77_ov1_d3_7_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        mu7 = max(mu7, verify_venn_cert(p7, [7, 7, 7], split_cells(base77_1, a, 2), ct, ap=ap7, strict_cap=cap))
        cx7 += 1
    mu7 = max(mu7, verify_venn_cert(p7, [7, 7], base77_1, ext7["kill_77_ov1_restricted_2col_cert"], ap=ap7, allowed_vecs={7: sv7_0}, strict_cap=cap))
    cx7 += 1
    ap7[(7, 7)].discard(1)

    d7 = b2["profile_7_16_6_4"]
    exp7_67 = {a for a in itertools.product(range(8), range(7), range(2)) if sum(a) == 7 and a[0] in ap7[(7, 7)] and a[1] in ap7[(6, 7)]}
    sv7_67 = {tuple(int(x) for x in s) for s in d7["kill_67_ov0"]["surv_d3_7"]}
    kv7_67 = {tuple(int(x) for x in k.split(",")) for k in d7["kill_67_ov0"]["killed_certs"].keys()}
    if exp7_67 != (sv7_67 | kv7_67) or (sv7_67 & kv7_67):
        raise ValueError("P7 kill_67_ov0 mismatch")
    for k, ct in d7["kill_67_ov0"]["killed_certs"].items():
        a = tuple(int(x) for x in k.split(","))
        mu7 = max(mu7, verify_venn_cert(p7, [7, 6, 7], split_cells(base76_0, a, 2), ct, ap=ap7, strict_cap=cap))
        cx7 += 1
    mu7 = max(mu7, verify_venn_cert(p7, [7, 6], base76_0, d7["kill_67_ov0"]["final_2col_cert"], ap=ap7, allowed_vecs={7: sv7_67}, strict_cap=cap))
    cx7 += 1
    ap7[(6, 7)].discard(0)

    all_ab7 = {(a, b) for a in (1, 2) for b in range(4) if (a + b) in ap7[(7, 7)] and b <= 3}
    expected_killed_ab7 = {(1, 1), (1, 2), (1, 3), (2, 0)}
    if all_ab7 - expected_killed_ab7 != {(2, 1), (2, 2)}:
        raise ValueError("P7 (a,b) orbit universe mismatch")
    for a, b in sorted(expected_killed_ab7):
        rec_ab = d7["c4_pair_orbit_kills"][f"{a}_{b}"]
        p12, p13, p23, n111 = 4, 4, a + b, a
        raw_c = [
            (7, n111), (3, p12 - n111), (5, p13 - n111), (1, 7 - p12 - p13 + n111),
            (6, p23 - n111), (2, 7 - p12 - p23 + n111), (4, 7 - p13 - p23 + n111),
            (0, 14 - (21 - p12 - p13 - p23 + n111)),
        ]
        cells3 = [(m, s) for m, s in raw_c if s > 0]
        col_c = [[i for i, (m, _) in enumerate(cells3) if (m >> q) & 1] for q in range(3)]
        pair_c = [[i for i, (m, _) in enumerate(cells3) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(3) for q2 in range(q1 + 1, 3)]
        fdegs3 = [7, 7, 7]
        av7_map: Dict[int, Set[Tuple[int, ...]]] = {}
        for d4 in (6, 7):
            by_orb7: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
            for v in itertools.product(*[range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in cells3]):
                if sum(v) == d4 and all(sum(v[i] for i in pc) <= 2 for pc in pair_c) and all(sum(v[i] for i in col_c[q]) in ap7[(min(d4, fdegs3[q]), max(d4, fdegs3[q]))] for q in range(3)):
                    by_orb7.setdefault(canon_z2_12(cells3, v), []).append(v)
            drec = rec_ab["d4_filter"][str(d4)]
            so = {tuple(int(x) for x in s) for s in drec["surviving_orbits"]}
            ko = {tuple(int(x) for x in k.split(",")) for k in drec["killed_orbit_certs"].keys()}
            if set(by_orb7.keys()) != (so | ko) or (so & ko):
                raise ValueError(f"P7 4-col Z2 orbit mismatch on ({a},{b}) d4={d4}")
            for k, ct in drec["killed_orbit_certs"].items():
                rep = tuple(int(x) for x in k.split(","))
                mu7 = max(mu7, verify_venn_cert(p7, [7, 7, 7, d4], split_cells(cells3, rep, 3), ct, ap=ap7, strict_cap=cap))
                cx7 += 1
            av7_map[d4] = {v for o in so for v in by_orb7[o]}
        mu7 = max(mu7, verify_venn_cert(p7, [7, 7, 7], cells3, rec_ab["final_3col_cert"], ap=ap7, allowed_vecs=av7_map, strict_cap=cap))
        cx7 += 1

    def row_sig4(U: Tuple[int, int, int, int]) -> Tuple[int, ...]:
        return tuple(sorted(
            ((U[0] >> r) & 1) | (((U[1] >> r) & 1) << 1) | (((U[2] >> r) & 1) << 2) | (((U[3] >> r) & 1) << 3)
            for r in range(7)
        ))

    w4_7 = [m for m in range(1 << 7) if m.bit_count() == 4]
    u0 = 0b0001111
    u1 = 0b0110011
    inside_sigs = set()
    for u2 in w4_7:
        if (u0 & u2).bit_count() != 2 or (u1 & u2).bit_count() != 2 or (u0 & u1 & u2).bit_count() > 2:
            continue
        for u3 in w4_7:
            if (u0 & u3).bit_count() != 2 or (u1 & u3).bit_count() != 2 or (u2 & u3).bit_count() != 2:
                continue
            if (u0 & u1 & u3).bit_count() > 2 or (u0 & u2 & u3).bit_count() > 2 or (u1 & u2 & u3).bit_count() > 2:
                continue
            U = (u0, u1, u2, u3)
            inside_sigs.add(min(row_sig4((U[p[0]], U[p[1]], U[p[2]], U[p[3]])) for p in itertools.permutations(range(4))))
    V1, V2 = (15, 51, 60, 85), (15, 51, 85, 105)
    if inside_sigs != {min(row_sig4((V[p[0]], V[p[1]], V[p[2]], V[p[3]])) for p in itertools.permutations(range(4))) for V in (V1, V2)}:
        raise ValueError("Inside S_7 4-subset classification mismatch")

    c0_7 = (1 << 7) - 1
    w3_all = [m for m in range(1 << 7) if m.bit_count() == 3]
    w0 = 0b0000111
    cand_w = [w for w in w3_all if (w & w0).bit_count() in (1, 2)]
    reps50: List[List[int]] = []
    for V in (V1, V2):
        base_sig = row_sig4(V)
        stab_pis = [pi for pi in itertools.permutations(range(4)) if row_sig4((V[pi[0]], V[pi[1]], V[pi[2]], V[pi[3]])) == base_sig]
        seen = set()
        for w1 in cand_w:
            for w2 in cand_w:
                if (w1 & w2).bit_count() not in (1, 2) or (V[0] & V[1] & V[2]).bit_count() + (w0 & w1 & w2).bit_count() > 2:
                    continue
                for w3 in cand_w:
                    if (w1 & w3).bit_count() not in (1, 2) or (w2 & w3).bit_count() not in (1, 2):
                        continue
                    if (
                        (V[0] & V[1] & V[3]).bit_count() + (w0 & w1 & w3).bit_count() > 2
                        or (V[0] & V[2] & V[3]).bit_count() + (w0 & w2 & w3).bit_count() > 2
                        or (V[1] & V[2] & V[3]).bit_count() + (w1 & w2 & w3).bit_count() > 2
                    ):
                        continue
                    W = (w0, w1, w2, w3)
                    bsig = min(row_sig4((W[pi[0]], W[pi[1]], W[pi[2]], W[pi[3]])) for pi in stab_pis)
                    if bsig not in seen:
                        seen.add(bsig)
                        reps50.append([c0_7] + [V[k] | (W[k] << 7) for k in range(4)])
    if len(reps50) != 50:
        raise ValueError(f"Expected 50 S7xS7 5-col orbits, got {len(reps50)}")

    killed49 = d7["s7xs7_5col_killed_49"]
    s48 = d7["survivor_48"]
    fc5_surv = [int(x) for x in s48["cols5"]]
    killed_tuples = {tuple(int(x) for x in rec["cols5"]) for rec in killed49}
    if len(killed49) != 49 or (killed_tuples | {tuple(fc5_surv)}) != {tuple(r) for r in reps50}:
        raise ValueError("50-orbit partition mismatch on P7")
    for rec in killed49:
        verify_mask_box_farkas(0, 16, 4, [int(x) for x in rec["cols5"]], ap7, rec["cert"], use_p7_ov4_rule=True)
        cx7 += 1

    row_sigs = [tuple((fc >> r) & 1 for fc in fc5_surv) for r in range(14)]
    base_ms = sorted(row_sigs)
    aut_perms: List[List[int]] = []
    for cperm in itertools.permutations(range(5)):
        new_sigs = [tuple(row_sigs[r][cperm[j]] for j in range(5)) for r in range(14)]
        if sorted(new_sigs) == base_ms:
            by_src: Dict[Tuple[int, ...], List[int]] = {}
            by_dst: Dict[Tuple[int, ...], List[int]] = {}
            for r in range(14):
                by_src.setdefault(new_sigs[r], []).append(r)
                by_dst.setdefault(row_sigs[r], []).append(r)
            blks = [(by_src[s], by_dst[s]) for s in sorted(by_src)]
            for prod in itertools.product(*[itertools.permutations(d) for _, d in blks]):
                mp = [0] * 14
                for (sr, _), p in zip(blks, prod):
                    for u, v in zip(sr, p):
                        mp[u] = v
                aut_perms.append(mp)
    if len(aut_perms) != 24:
        raise ValueError(f"Expected |Aut(survivor_48)| = 24, got {len(aut_perms)}")

    init_pool, _ = build_mask_keep_pool(fc5_surv, ap7, use_p7_ov4_rule=True)
    orbs7: Dict[int, List[int]] = {}
    for m in init_pool:
        if m.bit_count() == 7:
            orbs7.setdefault(min(apply_perm14(m, mp) for mp in aut_perms), []).append(m)
    killed23 = s48["killed_keep7_orbits_23"]
    rem_masks = [int(x) for x in s48["remaining_keep7_masks"]]
    rem_covered: List[int] = []
    for rep, members in sorted(orbs7.items()):
        if str(rep) in killed23:
            verify_mask_box_farkas(
                0, 16, 4, fc5_surv + [rep], ap7, killed23[str(rep)]["cert"],
                cand_pool=init_pool, use_p7_ov4_rule=True,
            )
            cx7 += 1
        else:
            rem_covered.extend(members)
    if sorted(rem_covered) != sorted(rem_masks) or len(rem_masks) != 4 or len(rem_masks) >= 11:
        raise ValueError(f"Survivor #48 remaining wt-7 mismatch: {rem_covered}")

    cnf_p7_s48 = build_p7_survivor48_farkas_contracted_cnf(fc5_surv, ap7, set(rem_masks))
    if hashlib.sha256(cnf_p7_s48.to_dimacs().encode()).hexdigest() != bl["p7_survivor48_farkas_contracted_unsat"]["dimacs_sha256"]:
        raise ValueError("DIMACS SHA-256 mismatch on p7_survivor48_farkas_contracted_unsat")
    lrat_stats_p7 = verify_pure_rup_lrat(cnf_p7_s48.clauses, bl["p7_survivor48_farkas_contracted_unsat"]["lrat_text"])

    psd_mantel = verify_psd_mantel_rank6_barrier()

    live_kissat_result: Dict[str, Any] = {"executed": False}
    if run_live_kissat:
        kissat_bin = shutil.which("kissat") or "/home/alp/.local/bin/kissat"
        drat_bin = shutil.which("drat-trim") or "/home/alp/.local/bin/drat-trim"
        if Path(kissat_bin).exists() and Path(drat_bin).exists():
            with tempfile.TemporaryDirectory() as td:
                tdp = Path(td)
                live_checked = []
                for nm, cb in (
                    ("p6_pure21_sym_k4_ge5_unsat", cnf_p6_21),
                    ("p6_c4_30orbits_exhaustion_unsat", cnf_p6_ex),
                    ("p7_survivor48_farkas_contracted_unsat", cnf_p7_s48),
                ):
                    cp = tdp / f"{nm}.cnf"
                    dp = tdp / f"{nm}.drat"
                    lp = tdp / f"{nm}.lrat"
                    cp.write_text(cb.to_dimacs())
                    rk = subprocess.run([kissat_bin, "--no-binary", "--plain", "-q", str(cp), str(dp)], capture_output=True, text=True, timeout=10)
                    if rk.returncode != 20:
                        raise RuntimeError(f"Live Kissat failed on {nm}: rc={rk.returncode}")
                    rd = subprocess.run([drat_bin, str(cp), str(dp), "-U", "-L", str(lp)], capture_output=True, text=True, timeout=10)
                    if "s VERIFIED" not in rd.stdout:
                        raise RuntimeError(f"Live drat-trim failed on {nm}")
                    verify_pure_rup_lrat(cb.clauses, lp.read_text())
                    live_checked.append(nm)
                live_kissat_result = {"executed": True, "verified_instances": live_checked}

    tot7 = c2_7 + cx7
    total_farkas_certs += tot7
    table["7:16,6:4"] = {
        "status": "CLOSED_UNSAT",
        "method": "16+314 Venn MIR-Farkas + 72 14-bit Mask-Box-Farkas (49/50 + 23/24) + PSD-Mantel + pure-RUP LRAT",
        "farkas_certs": tot7,
        "lrat_rup_steps": lrat_stats_p7["add_steps"],
        "max_venn_lp_ub": str(mu7),
    }

    return {
        "target": "z(14, 20; 3, 3) <= 135",
        "weight_refuted": 136,
        "kst_total_profiles_w136": kst_total,
        "previously_closed_profiles": 513,
        "newly_closed_profiles": len(table),
        "total_closed_profiles": 513 + len(table),
        "unconditional_interval": "131 <= z(14, 20; 3, 3) <= 135",
        "total_exact_integer_farkas_certs": total_farkas_certs,
        "total_pure_rup_lrat_instances": 3,
        "total_rat_steps": 0,
        "psd_mantel_rank6_barrier": psd_mantel,
        "live_kissat_drat_trim": live_kissat_result,
        "files": {
            "cert5_sha256": hashlib.sha256(raw5).hexdigest(),
            "cert2_sha256": hashlib.sha256(raw2).hexdigest(),
            "lrat_sha256": hashlib.sha256(raw_lrat).hexdigest(),
        },
        "profiles": table,
        "elapsed_s": round(time.time() - t0, 4),
    }


def fuzz_cut_soundness(num_matrices: int = 10, seed: int = 20261206) -> Dict[str, int]:
    rng = random.Random(seed)
    evals = 0
    for _ in range(num_matrices):
        rows_mat = [0] * 14
        order = [(i, j) for i in range(14) for j in range(20)]
        rng.shuffle(order)
        for i, j in order:
            ok = True
            for a in range(14):
                if a == i or not ((rows_mat[a] >> j) & 1):
                    continue
                for b in range(a + 1, 14):
                    if b == i or not ((rows_mat[b] >> j) & 1):
                        continue
                    if (rows_mat[i] & rows_mat[a] & rows_mat[b]).bit_count() >= 2:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                rows_mat[i] |= 1 << j
        col_masks = [sum(((rows_mat[i] >> j) & 1) << i for i in range(14)) for j in range(20)]
        cdegs = [m.bit_count() for m in col_masks]
        pt: Dict[int, int] = {}
        for d in cdegs:
            pt[d] = pt.get(d, 0) + 1
        fcols = col_masks[:3]
        fdegs = cdegs[:3]
        cell_rows: Dict[int, List[int]] = {}
        for r in range(14):
            m = sum((((fcols[q] >> r) & 1) << q) for q in range(3))
            cell_rows.setdefault(m, []).append(r)
        cells = [(m, len(rs)) for m, rs in sorted(cell_rows.items())]
        ctx = VennLPContext(pt, fdegs, cells)
        c2i = {xv: idx for idx, (xv, _) in enumerate(ctx.cols)}
        y = [0] * len(ctx.cols)
        for j in range(3, 20):
            xv = tuple(sum((col_masks[j] >> r) & 1 for r in cell_rows[m]) for m, _ in cells)
            y[c2i[xv]] += 1
        test_names = [f"deg_ub({dv})" for dv in sorted(ctx.tail)]
        for q in range(3):
            if fdegs[q] in S_IN_CAP:
                test_names.append(f"sin_c{q+1}")
            if fdegs[q] in S_OUT_CAP:
                test_names.append(f"sout_c{q+1}")
        for i in range(len(cells)):
            test_names.append(f"rb({i})")
            if cells[i][1] >= 3:
                test_names.append(f"t3({i})")
        for cname in test_names:
            cf, bv = ctx.eval_cut(cname)
            if sum(a * b for a, b in zip(cf, y)) > bv:
                raise ValueError(f"Soundness violation on {cname}")
            evals += 1
    return {"matrices_tested": num_matrices, "cut_evaluations": evals, "violations": 0}


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify unconditional z(14, 20; 3, 3) <= 135 closure across all 7 final w=136 profiles.")
    root = Path(__file__).resolve().parents[1]
    ap.add_argument("--cert5", type=Path, default=root / "data" / "zar14x20_w136_n8_le1_5prof_certificates.json")
    ap.add_argument("--cert2", type=Path, default=root / "data" / "zarankiewicz_14x20_w136_final2_p6_p7_certificates.json")
    ap.add_argument("--lrat", type=Path, default=root / "data" / "zarankiewicz_14x20_w136_final2_p6_p7_lrat.json")
    ap.add_argument("--live-kissat", action="store_true", help="Re-run live Kissat + drat-trim on all 3 residual CNF cores.")
    args = ap.parse_args()

    res = verify_all_7_profiles(args.cert5, args.cert2, args.lrat, run_live_kissat=args.live_kissat)
    res["cut_soundness_fuzz"] = fuzz_cut_soundness(10, 20261206)
    out_txt = json.dumps(res, indent=2)
    if chr(36) in out_txt:
        raise RuntimeError("Forbidden ASCII-36 in output")
    print(out_txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
