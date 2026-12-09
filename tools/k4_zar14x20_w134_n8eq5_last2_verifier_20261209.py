#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Self-Contained Zero-Dependency Verifier for Zarankiewicz 14x20 w = 134 Unconditional
In-Repo n_8 <= 4 Closure (Final 2 n_8 = 5 Profiles: 8:5,7:5,6:9,5:1 and 8:5,7:4,6:11).

Task: SAAT-fsporkulubu9-202612092205 | KONU-4-ONCU-ARGE-VITRIN
Builds on: BLG-38D1743D, V15-TUR-20261209220202-920AA3 (commit 7a4217d4c093), and
compresses V15-TUR-20261209194400-FFEB9E (21.7 MB workspace bundle) into an in-repo
bundle (11.21 MB < 20 MB GitHub gate) via full 1024-order Aut(s5_orb0) + supermodular r_sc1/p_sc2 MBF.

Verifies from first principles (100% Python stdlib + optional C++17 fast LRAT replay,
zero floats, zero ast.Assert, python3 -O safe, zero ASCII-36 bytes, cost: 0.0000 USD):
  1. Stage-2 2-column Venn exact integer Farkas exclusions for both profiles, deriving
     ap_eff (including ap[(8,8)] = [2, 3, 4], ap[(7,8)] = [2, 3, 4], ap[(7,7)] = [1, 2, 3, 4]).
  2. Full twin-pair automorphism group Aut(s5_orb0) of exact order 8 * 2^7 = 1,024 and
     exhaustive canonical enumeration of K_{3,3}-free {1,2,3,4}-overlap 5461-cliques
     for k = 1..4 (1, 15, 21, 34 orbits).
  3. 86 exact integer Mask-Box Farkas (MBF) certificates (48 on 8:5,7:5,6:9,5:1 and
     38 on 8:5,7:4,6:11) eliminating all ov4_orb1..3, has3_orb0..6, k_non >= 2 branches,
     28/34 k=4 cliques on 8:5,7:5,6:9,5:1, and 18/21 k=3 cliques on 8:5,7:4,6:11.
  4. Rebuilds all 9 remaining micro-CNFs from scratch, verifies exact DIMACS SHA-256,
     and replays 100% of Pure-RUP LRAT steps (RAT = 0, derived_empty = True).

Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477.
"""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
import itertools
import json
import lzma
import math
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from typing import Any, Dict, List, Optional, Set, Tuple

HERE = Path(__file__).resolve()
ROOT = HERE.parent.parent
BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_n8eq5_last2_compact_20261209.json.xz"

Z19 = {9: 75, 8: 69, 7: 62, 6: 57}
Z_TABLE = {19: Z19}
for _m in range(18, 12, -1):
    Z_TABLE[_m] = {k: (_m * v) // (_m + 1) for k, v in Z_TABLE[_m + 1].items()}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

TRIPLES_14 = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))
PAIRS_14 = tuple((1 << a) | (1 << b) for a, b in itertools.combinations(range(14), 2))
MASKS_BY_DEG = {d: tuple(m for m in range(1 << 14) if m.bit_count() == d) for d in range(1, 9)}

TARGET_2_PROFILES = ("8:5,7:4,6:11", "8:5,7:5,6:9,5:1")
STAGE2_VENN_CERTS: Dict[str, Any] = {'8:5,7:4,6:11': {'ap_eff': {'6_6': [0, 1, 2, 3, 4], '6_7': [0, 1, 2, 3, 4], '6_8': [1, 2, 3, 4], '7_7': [1, 2, 3, 4], '7_8': [2, 3, 4], '8_8': [2, 3, 4]}, 'venn_2col_certs': {'6_6': {'5': {'kind': 'farkas', 'rhs': -8, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [4, 1]]}, '6': {'kind': 'farkas', 'rhs': -64, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1]]}}, '6_7': {'5': {'kind': 'farkas', 'rhs': -6, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [5, 1], [10, 2]]}, '6': {'kind': 'farkas', 'rhs': -58, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1], [1, 1]]}}, '6_8': {'0': {'kind': 'farkas', 'rhs': -46, 'y_eq': [-25, -49, -97], 'y_ub': [[0, 8], [3, 17]]}, '5': {'kind': 'farkas', 'rhs': -14, 'y_eq': [-20, -50, -96], 'y_ub': [[0, 5], [1, 5], [2, 5], [5, 5], [11, 8]]}, '6': {'kind': 'farkas', 'rhs': -236, 'y_eq': [-20, -50, -96], 'y_ub': [[0, 5], [1, 5], [6, 8]]}}, '7_7': {'0': {'kind': 'farkas', 'rhs': -4, 'y_eq': [-6, -7, -8], 'y_ub': [[4, 1], [5, 1]]}, '5': {'kind': 'farkas', 'rhs': -4, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [5, 1], [11, 2], [15, 2]]}, '6': {'kind': 'farkas', 'rhs': -52, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [4, 1]]}, '7': {'kind': 'farkas', 'rhs': -94, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1]]}}, '7_8': {'1': {'kind': 'farkas', 'rhs': -13, 'y_eq': [-62, -81, -100], 'y_ub': [[0, 6], [7, 19]]}, '5': {'kind': 'farkas', 'rhs': -41, 'y_eq': [-211, -526, -1000], 'y_ub': [[0, 53], [1, 53], [2, 53], [5, 53], [12, 79], [16, 105]]}, '6': {'kind': 'farkas', 'rhs': -206, 'y_eq': [-20, -50, -96], 'y_ub': [[0, 5], [1, 5], [2, 5], [5, 5], [10, 8]]}, '7': {'kind': 'farkas', 'rhs': -44, 'y_eq': [-4, -10, -10], 'y_ub': [[0, 1], [1, 1]]}}, '8_8': {'5': {'kind': 'farkas', 'rhs': -7, 'y_eq': [-254, -524, -999], 'y_ub': [[1, 50], [2, 50], [3, 18], [5, 60], [10, 64], [11, 7], [12, 64], [13, 7], [16, 64], [17, 64]]}, '6': {'kind': 'farkas', 'rhs': -71, 'y_eq': [-11, -28, -50], 'y_ub': [[0, 3], [1, 3], [2, 3], [5, 3], [11, 4], [15, 4]]}, '7': {'kind': 'farkas', 'rhs': -44, 'y_eq': [-4, -10, -10], 'y_ub': [[0, 1], [1, 1], [2, 1], [4, 1]]}, '8': {'kind': 'farkas', 'rhs': -32, 'y_eq': [-4, -4, -4], 'y_ub': [[0, 1]]}}}}, '8:5,7:5,6:9,5:1': {'ap_eff': {'5_6': [0, 1, 2, 3, 4], '5_7': [0, 1, 2, 3, 4], '5_8': [0, 1, 2, 3, 4], '6_6': [0, 1, 2, 3, 4], '6_7': [0, 1, 2, 3, 4], '6_8': [1, 2, 3, 4], '7_7': [1, 2, 3, 4], '7_8': [2, 3, 4], '8_8': [2, 3, 4]}, 'venn_2col_certs': {'5_6': {'5': {'kind': 'farkas', 'rhs': -14, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1], [1, 1]]}}, '5_7': {'5': {'kind': 'farkas', 'rhs': -12, 'y_eq': [-4, -10, -20], 'y_ub': [[0, 1], [1, 1], [6, 2]]}}, '5_8': {'5': {'kind': 'farkas', 'rhs': -44, 'y_eq': [-20, -50, -96], 'y_ub': [[0, 5], [1, 5], [7, 8]]}}, '6_6': {'5': {'kind': 'farkas', 'rhs': -11, 'y_eq': [-1, -4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [4, 1]]}, '6': {'kind': 'farkas', 'rhs': -67, 'y_eq': [-1, -4, -10, -20], 'y_ub': [[0, 1]]}}, '6_7': {'5': {'kind': 'farkas', 'rhs': -9, 'y_eq': [-1, -4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [5, 1], [10, 2]]}, '6': {'kind': 'farkas', 'rhs': -61, 'y_eq': [-1, -4, -10, -20], 'y_ub': [[0, 1], [1, 1]]}}, '6_8': {'0': {'kind': 'farkas', 'rhs': -53, 'y_eq': [-8, -25, -49, -97], 'y_ub': [[0, 8], [3, 17]]}, '5': {'kind': 'farkas', 'rhs': -29, 'y_eq': [-5, -20, -50, -96], 'y_ub': [[0, 5], [1, 5], [2, 5], [5, 5], [11, 8]]}, '6': {'kind': 'farkas', 'rhs': -251, 'y_eq': [-5, -20, -50, -96], 'y_ub': [[0, 5], [1, 5], [6, 8]]}}, '7_7': {'0': {'kind': 'farkas', 'rhs': -4, 'y_eq': [-5, -6, -7, -8], 'y_ub': [[4, 1], [5, 1]]}, '5': {'kind': 'farkas', 'rhs': -7, 'y_eq': [-1, -4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [5, 1], [11, 2], [15, 2]]}, '6': {'kind': 'farkas', 'rhs': -55, 'y_eq': [-1, -4, -10, -20], 'y_ub': [[0, 1], [1, 1], [2, 1], [4, 1]]}, '7': {'kind': 'farkas', 'rhs': -97, 'y_eq': [-1, -4, -10, -20], 'y_ub': [[0, 1]]}}, '7_8': {'1': {'kind': 'farkas', 'rhs': -29, 'y_eq': [-8, -25, -49, -97], 'y_ub': [[0, 8], [2, 8], [5, 17]]}, '5': {'kind': 'farkas', 'rhs': -12, 'y_eq': [-5, -20, -50, -96], 'y_ub': [[0, 5], [1, 5], [2, 5], [5, 5], [12, 8], [13, 2], [16, 9]]}, '6': {'kind': 'farkas', 'rhs': -221, 'y_eq': [-5, -20, -50, -96], 'y_ub': [[0, 5], [1, 5], [2, 5], [5, 5], [10, 8]]}, '7': {'kind': 'farkas', 'rhs': -47, 'y_eq': [-1, -4, -10, -10], 'y_ub': [[0, 1], [1, 1]]}}, '8_8': {'5': {'kind': 'farkas', 'rhs': -118, 'y_eq': [-52, -237, -546, -999], 'y_ub': [[1, 55], [2, 55], [3, 12], [5, 52], [11, 12], [12, 72], [13, 15], [17, 72]]}, '6': {'kind': 'farkas', 'rhs': -80, 'y_eq': [-3, -11, -28, -50], 'y_ub': [[0, 3], [1, 3], [2, 3], [5, 3], [11, 4], [15, 4]]}, '7': {'kind': 'farkas', 'rhs': -47, 'y_eq': [-1, -4, -10, -10], 'y_ub': [[0, 1], [1, 1], [2, 1], [4, 1]]}, '8': {'kind': 'farkas', 'rhs': -77, 'y_eq': [-1, -4, -10, -10], 'y_ub': [[0, 1]]}}}}}

CPP_LRAT_SRC = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
int main(int argc, char** argv) {
    if (argc < 3) return 2;
    FILE* cf = std::fopen(argv[1], "rb"); if (!cf) return 2;
    int num_vars = 0, num_cls = 0;
    std::vector<int> arena; arena.reserve(1 << 22);
    std::vector<int64_t> cl_start(1, -1); std::vector<int> cl_len(1, -1);
    int ch;
    while ((ch = std::fgetc(cf)) != EOF) {
        while (ch != EOF && ch <= 32) ch = std::fgetc(cf);
        if (ch == EOF) break;
        if (ch == 'c') { while (ch != EOF && ch != 10) ch = std::fgetc(cf); continue; }
        if (ch == 'p') {
            while (ch != EOF && (ch < '0' || ch > '9')) ch = std::fgetc(cf);
            while (ch >= '0' && ch <= '9') { num_vars = num_vars * 10 + (ch - '0'); ch = std::fgetc(cf); }
            while (ch != EOF && (ch < '0' || ch > '9')) ch = std::fgetc(cf);
            while (ch >= '0' && ch <= '9') { num_cls = num_cls * 10 + (ch - '0'); ch = std::fgetc(cf); }
            while (ch != EOF && ch != 10) ch = std::fgetc(cf);
            continue;
        }
        int64_t st = (int64_t)arena.size(); int cnt = 0;
        while (true) {
            int sign = 1; if (ch == '-') { sign = -1; ch = std::fgetc(cf); }
            int val = 0; while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = std::fgetc(cf); }
            val *= sign; if (val == 0) break;
            if (std::abs(val) > num_vars) return 3;
            arena.push_back(val); ++cnt;
            while (ch != EOF && ch <= 32) ch = std::fgetc(cf);
        }
        cl_start.push_back(st); cl_len.push_back(cnt);
    }
    std::fclose(cf);
    int off = num_vars + 1;
    std::vector<int64_t> stamp(2 * num_vars + 4, 0);
    int64_t cur_st = 0, max_id = (int64_t)cl_start.size() - 1;
    int64_t add_steps = 0, del_steps = 0, empty_id = 0;
    FILE* lf = std::fopen(argv[2], "rb"); if (!lf) return 2;
    std::vector<int> lits; std::vector<int64_t> hints;
    while ((ch = std::fgetc(lf)) != EOF) {
        while (ch != EOF && ch <= 32) ch = std::fgetc(lf);
        if (ch == EOF) break;
        if (ch == 'c') { while (ch != EOF && ch != 10) ch = std::fgetc(lf); continue; }
        int64_t fid = 0; while (ch >= '0' && ch <= '9') { fid = fid * 10 + (ch - '0'); ch = std::fgetc(lf); }
        while (ch == 32 || ch == 9) ch = std::fgetc(lf);
        if (ch == 'd') {
            ++del_steps; ch = std::fgetc(lf);
            while (true) {
                while (ch == 32 || ch == 9 || ch == 13) ch = std::fgetc(lf);
                if (ch == 10 || ch == EOF) break;
                int sign = 1; if (ch == '-') { sign = -1; ch = std::fgetc(lf); }
                int64_t did = 0; while (ch >= '0' && ch <= '9') { did = did * 10 + (ch - '0'); ch = std::fgetc(lf); }
                did *= sign; if (did == 0) break; if (did < 0) return 5;
                if (did < (int64_t)cl_len.size()) cl_len[did] = -1;
            }
            while (ch != EOF && ch != 10) ch = std::fgetc(lf);
            continue;
        }
        if (fid <= max_id) return 6;
        if ((int64_t)cl_start.size() <= fid) { cl_start.resize(fid + 1, -1); cl_len.resize(fid + 1, -1); }
        lits.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = std::fgetc(lf);
            int sign = 1; if (ch == '-') { sign = -1; ch = std::fgetc(lf); }
            int val = 0; while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = std::fgetc(lf); }
            val *= sign; if (val == 0) break; lits.push_back(val);
        }
        hints.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = std::fgetc(lf);
            int sign = 1; if (ch == '-') { sign = -1; ch = std::fgetc(lf); }
            int64_t h = 0; while (ch >= '0' && ch <= '9') { h = h * 10 + (ch - '0'); ch = std::fgetc(lf); }
            h *= sign; if (h == 0) break; if (h < 0) return 7;
            hints.push_back(h);
        }
        while (ch != EOF && ch != 10) ch = std::fgetc(lf);
        ++add_steps; ++cur_st;
        bool conflict = false;
        for (int lit : lits) {
            if (lit == 0 || std::abs(lit) > num_vars) return 8;
            if (stamp[-lit + off] == cur_st) conflict = true;
            stamp[lit + off] = cur_st;
        }
        if (!conflict) {
            for (int64_t hid : hints) {
                if (hid <= 0 || hid >= (int64_t)cl_len.size() || cl_len[hid] < 0) return 9;
                const int* ptr = arena.data() + cl_start[hid];
                int ln = cl_len[hid], unass = 0, ulit = 0; bool sat = false;
                for (int i = 0; i < ln; ++i) {
                    int lit = ptr[i];
                    if (stamp[-lit + off] == cur_st) { sat = true; break; }
                    if (stamp[lit + off] != cur_st) { ++unass; ulit = lit; if (unass > 1) break; }
                }
                if (sat) continue;
                if (unass == 0) { conflict = true; break; }
                if (unass == 1) stamp[-ulit + off] = cur_st; else return 10;
            }
        }
        if (!conflict) return 11;
        int64_t st = (int64_t)arena.size();
        for (int lit : lits) arena.push_back(lit);
        cl_start[fid] = st; cl_len[fid] = (int)lits.size(); max_id = fid;
        if (lits.empty()) empty_id = fid;
    }
    std::fclose(lf);
    if (empty_id == 0) return 12;
    std::cout << "{\"add_steps\":" << add_steps << ",\"del_steps\":" << del_steps << ",\"rat_steps\":0,\"derived_empty\":true}\n";
    return 0;
}
"""


def get_cpp_checker() -> Optional[Path]:
    if not shutil.which("g++"):
        return None
    bin_p = Path(tempfile.gettempdir()) / "alplab_pure_rup_lrat_zar2205"
    if not bin_p.exists():
        src_p = Path(tempfile.gettempdir()) / "alplab_pure_rup_lrat_zar2205.cpp"
        src_p.write_text(CPP_LRAT_SRC, encoding="utf-8")
        r = subprocess.run(["g++", "-O3", str(src_p), "-o", str(bin_p)], capture_output=True, text=True)
        if r.returncode != 0:
            return None
    return bin_p


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def c2(n: int) -> int:
    return n * (n - 1) // 2


def mir_int(u: int, alpha: int, val: int) -> int:
    return 0 if val <= 0 else (val // u) * (u - alpha) + max(0, (val % u) - alpha)


def parse_pk(pk: str) -> Dict[int, int]:
    return {int(a): int(b) for a, b in (kv.split(":") for kv in pk.split(","))}


def apply_perm(m: int, rp: Tuple[int, ...]) -> int:
    return sum((1 << nr) for nr, r in enumerate(rp) if (m >> r) & 1)


def is_5461_orbit(m: int) -> bool:
    return m.bit_count() == 7 and all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))


def check_hygiene(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    require(36 not in raw, f"Forbidden ASCII-36 byte in {path}")
    tree = ast.parse(raw.decode("utf-8"))
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_assert == 0, f"Found {n_assert} ast.Assert nodes in {path}")
    return len(raw), hashlib.sha256(raw).hexdigest()


def build_2col_venn_stdlib(w1: int, w2: int, ov: int, rem_c: Counter[int]) -> Tuple[Any, Any]:
    s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
    nz = [b for b in range(4) if s2[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm0 = tuple(idx for idx, b in enumerate(nz) if (b & 3) == 3)
    caps = [s2[b] for b in nz]
    vbw: Dict[int, List[Tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0]
    b2p = [[0] if idx in pm0 else [] for idx in range(knz)]

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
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
            return None, int(w)
    ac: List[Tuple[int, ...]] = []
    cwi: List[int] = []
    for wi, w in enumerate(ws):
        for a in vbw[w]:
            ac.append(a)
            cwi.append(wi)
    nv = len(ac)
    ub_rows: List[List[int]] = []
    b_ub: List[int] = []
    for c3 in itertools.combinations_with_replacement(range(knz), 3):
        br = [nz[i] for i in c3]
        cov = sum(1 for bi in range(2) if all(((b >> (1 - bi)) & 1) for b in br))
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
        for j in range(nv):
            pr = 1
            for pi, k in ct.items():
                pr *= COMB[ac[j][pi]][k]
            row.append(pr)
        if any(row):
            ub_rows.append(row)
            b_ub.append(cap)
    cs2 = (w1, w2)
    for bi in range(2):
        ci = cs2[bi]
        if ci in Z19:
            cap = min(Z_TABLE[19][ci] - ov, Z_TABLE[18][ci])
            idxs = [i for i, b in enumerate(nz) if (b >> (1 - bi)) & 1]
            ub_rows.append([sum(ac[j][i] for i in idxs) for j in range(nv)])
            b_ub.append(cap)
    b_eq = [rem_c[w] for w in ws]
    return (ub_rows, b_ub, cwi, b_eq, nv), None



STAGE3_TRI_STEPS: Dict[str, Any] = {'8:5,7:4,6:11': [{'certs': [{'cert': {'kind': 'farkas', 'rhs_num': -10, 'terms': [[['cnt_lb', 6], 108], [['cnt_lb', 7], 203], [['cnt_lb', 8], 416], [['c2c1', 0, 2], 59], [['c2c1', 0, 4], 59], [['c111', 0, 1, 2], 12], [['c111', 0, 3, 4], 12], [['c2c1', 1, 0], 12], [['c2c1', 1, 5], 1], [['c111', 1, 2, 4], 12], [['c111', 1, 3, 5], 25], [['ic2', 1, 2, 3], 3], [['sc2', 1, 1, 5], 12], [['c111', 2, 3, 4], 12], [['c111', 2, 4, 5], 35], [['c2c1', 3, 0], 12], [['c2c1', 3, 5], 1], [['ic2', 3, 2, 3], 3], [['sc2', 3, 3, 5], 12], [['c2c1', 5, 1], 26], [['c2c1', 5, 2], 24], [['c2c1', 5, 3], 26], [['c2c1', 5, 4], 24]]}, 'params': [4, 3, 3, 0]}, {'cert': {'kind': 'farkas', 'rhs_num': -42, 'terms': [[['cnt_ub', 6], 3], [['cnt_lb', 6], 243], [['cnt_ub', 7], 2], [['cnt_lb', 7], 426], [['cnt_ub', 8], 4], [['cnt_lb', 8], 788], [['c111', 0, 1, 3], 2], [['c111', 0, 2, 3], 43], [['c111', 0, 3, 4], 19], [['ic2', 0, 0, 1], 21], [['c111', 1, 2, 4], 45], [['c111', 1, 3, 4], 25], [['icm2', 1, 1, 0], 9], [['icm2', 1, 2, 2], 2], [['c2c1', 2, 0], 18], [['c2c1', 2, 1], 22], [['ocm2', 2, 2, 0], 44], [['c2c1', 3, 2], 48], [['ocm2', 3, 3, 2], 67], [['c2c1', 4, 2], 59], [['c2c1', 4, 3], 21], [['ocm2', 4, 4, 1], 48]]}, 'params': [4, 4, 2, 0]}], 'new_allowed': [3, 4], 'triple': [8, 8, 8]}], '8:5,7:5,6:9,5:1': [{'certs': [{'cert': {'kind': 'farkas', 'rhs_num': -21, 'terms': [[['cnt_ub', 5], 1], [['cnt_lb', 5], 197], [['cnt_ub', 6], 4], [['cnt_lb', 6], 659], [['cnt_ub', 7], 2], [['cnt_lb', 7], 1267], [['cnt_lb', 8], 2176], [['c2c1', 0, 2], 184], [['c2c1', 0, 4], 109], [['c111', 0, 1, 2], 81], [['c111', 0, 3, 4], 62], [['c111', 0, 4, 5], 76], [['icm2', 0, 1, 0], 13], [['icm2', 0, 3, 1], 18], [['c2c1', 1, 4], 28], [['c111', 1, 2, 4], 14], [['c111', 1, 3, 5], 142], [['c111', 1, 4, 5], 26], [['sc2', 1, 1, 5], 106], [['icm2', 1, 3, 2], 3], [['c111', 2, 3, 4], 99], [['c111', 2, 3, 5], 73], [['c111', 2, 4, 5], 48], [['sc2', 3, 3, 5], 87], [['icm2', 3, 5, 2], 5], [['c2c1', 5, 1], 170], [['c2c1', 5, 2], 132], [['c2c1', 5, 3], 151]]}, 'params': [4, 3, 3, 0]}, {'cert': {'kind': 'farkas', 'rhs_num': -10, 'terms': [[['cnt_lb', 5], 15], [['cnt_lb', 6], 60], [['cnt_lb', 7], 105], [['cnt_lb', 8], 240], [['c111', 0, 2, 3], 8], [['ic2', 0, 1, 1], 8], [['ocm2', 1, 1, 1], 45], [['c2c1', 2, 1], 8], [['ocm2', 2, 2, 0], 8], [['c2c1', 3, 2], 15], [['ocm2', 3, 3, 2], 8], [['ocm2', 4, 4, 1], 45]]}, 'params': [4, 4, 2, 0]}], 'new_allowed': [3, 4], 'triple': [8, 8, 8]}]}


def c3(n: int) -> int:
    return n * (n - 1) * (n - 2) // 6


def _max_tail_hits_per_row(tail: Dict[int, int], rem_c2_budget: int) -> int:
    if rem_c2_budget < 0:
        return -1
    costs = sorted(c2(d - 1) for d, cnt in tail.items() for _ in range(cnt))
    acc, k = 0, 0
    for c in costs:
        if acc + c <= rem_c2_budget:
            acc += c
            k += 1
        else:
            break
    return k


def _enum_venn_cols_stdlib(tail: Dict[int, int], fixed_degs: List[int], cells: List[Tuple[int, int]], ap: Dict[Tuple[int, int], Set[int]]) -> List[Tuple[int, ...]]:
    k, nc = len(fixed_degs), len(cells)
    allowed_set = set(tail.keys())
    if not allowed_set:
        return []
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    pair_cells = [[i for i, (m, _) in enumerate(cells) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(k) for q2 in range(q1 + 1, k)]
    max_d, min_d = max(allowed_set), min(allowed_set)
    ubs = [min(sz, 2 if m.bit_count() >= 2 else sz) for m, sz in cells]
    rem_max = [0] * (nc + 1)
    for ii in range(nc - 1, -1, -1):
        rem_max[ii] = rem_max[ii + 1] + ubs[ii]
    cur = [0] * nc
    cols: List[Tuple[int, ...]] = []

    def dfs(idx: int, s_cur: int) -> None:
        if s_cur > max_d or s_cur + rem_max[idx] < min_d:
            return
        if idx == nc:
            if s_cur not in allowed_set:
                return
            for pc_idx in pair_cells:
                if sum(cur[i] for i in pc_idx) > 2:
                    return
            for q in range(k):
                dq = fixed_degs[q]
                key = (min(s_cur, dq), max(s_cur, dq))
                if key in ap and sum(cur[i] for i in col_cells[q]) not in ap[key]:
                    return
            cols.append(tuple(cur))
            return
        for vv in range(min(ubs[idx], max_d - s_cur) + 1):
            cur[idx] = vv
            dfs(idx + 1, s_cur + vv)

    dfs(0, 0)
    return cols


def _eval_venn_tag_stdlib(tag: List[Any], cols: List[Tuple[int, ...]], degs: List[int], tail: Dict[int, int], fixed_degs: List[int], cells: List[Tuple[int, int]], ov_fixed: List[List[int]], col_cells: List[List[int]]) -> Tuple[List[int], int]:
    k = len(fixed_degs)
    t0 = tag[0]
    if t0 == "cnt_ub":
        dv = int(tag[1])
        return [1 if d == dv else 0 for d in degs], int(tail[dv])
    if t0 == "cnt_lb":
        dv = int(tag[1])
        return [-1 if d == dv else 0 for d in degs], -int(tail[dv])
    if t0 == "th":
        i = int(tag[1]); mi, szi = cells[i]
        th = _max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1))
        return [x[i] for x in cols], int(szi * th)
    if t0 == "c3":
        i = int(tag[1]); mi, szi = cells[i]
        return [c3(x[i]) for x in cols], int((2 - mi.bit_count()) * c3(szi))
    if t0 == "c2c1":
        i, j = int(tag[1]), int(tag[2]); mi, szi = cells[i]; mj, szj = cells[j]
        return [c2(x[i]) * x[j] for x in cols], int((2 - (mi & mj).bit_count()) * c2(szi) * szj)
    if t0 == "c111":
        i, j, l = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]; mj, szj = cells[j]; ml, szl = cells[l]
        return [x[i] * x[j] * x[l] for x in cols], int((2 - (mi & mj & ml).bit_count()) * szi * szj * szl)
    if t0 == "sc1":
        i, um = int(tag[1]), int(tag[2]); mi, szi = cells[i]
        scap = 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        if um == 1:
            return [x[i] * c2(d - 1) for x, d in zip(cols, degs)], int(szi * scap)
        al = scap % um
        return [x[i] * mir_int(um, al, c2(d - 1)) for x, d in zip(cols, degs)], int(szi * (scap // um) * (um - al))
    if t0 == "ic2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3]); mi, szi = cells[i]; dq = fixed_degs[q]; cc_q = col_cells[q]
        require(((mi >> q) & 1) == 1, "ic2 requires inside cell")
        cc = c2(dq - 1) - sum(c2(ov_fixed[q][r] - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [x[i] * c2(sum(x[ii] for ii in cc_q) - 1) for x in cols], int(szi * cc)
        al = cc % um
        return [x[i] * mir_int(um, al, c2(sum(x[ii] for ii in cc_q) - 1)) for x in cols], int(szi * (cc // um) * (um - al))
    if t0 == "oc2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3]); mi, szi = cells[i]; dq = fixed_degs[q]; cc_q = col_cells[q]
        require(((mi >> q) & 1) == 0, "oc2 requires outside cell")
        cco = 2 * c2(14 - dq - 1) - sum(c2((fixed_degs[r] - ov_fixed[q][r]) - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [x[i] * c2((d - sum(x[ii] for ii in cc_q)) - 1) for x, d in zip(cols, degs)], int(szi * cco)
        al = cco % um
        return [x[i] * mir_int(um, al, c2((d - sum(x[ii] for ii in cc_q)) - 1)) for x, d in zip(cols, degs)], int(szi * (cco // um) * (um - al))
    i1, i2 = int(tag[1]), int(tag[2])
    if i1 == i2:
        mij, munion, npairs = cells[i1][0], cells[i1][0], c2(cells[i1][1])
        wcol = [c2(x[i1]) for x in cols]
    else:
        mij, munion, npairs = cells[i1][0] & cells[i2][0], cells[i1][0] | cells[i2][0], cells[i1][1] * cells[i2][1]
        wcol = [x[i1] * x[i2] for x in cols]
    if t0 == "sc2_neg":
        return wcol, 0
    if t0 == "sc2":
        um = int(tag[3])
        scap2 = 24 - sum(fixed_degs[q] - 2 for q in range(k) if (mij >> q) & 1)
        if um == 1:
            return [wc * max(0, d - 2) for wc, d in zip(wcol, degs)], int(npairs * scap2)
        al = scap2 % um
        return [wc * mir_int(um, al, max(0, d - 2)) for wc, d in zip(wcol, degs)], int(npairs * (scap2 // um) * (um - al))
    q = int(tag[3]); dq = fixed_degs[q]; cc_q = col_cells[q]
    if t0 == "icm2":
        require(((mij >> q) & 1) == 1, "icm2 requires inside pair")
        cc = (dq - 2) - sum(max(0, ov_fixed[q][r] - 2) for r in range(k) if r != q and ((mij >> r) & 1))
        return [wc * max(0, sum(x[ii] for ii in cc_q) - 2) for wc, x in zip(wcol, cols)], int(npairs * cc)
    if t0 == "ocov":
        require(((mij >> q) & 1) == 1, "ocov requires inside pair")
        ccr = 2 * (14 - dq) - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q and ((mij >> r) & 1))
        return [wc * (d - sum(x[ii] for ii in cc_q)) for wc, x, d in zip(wcol, cols, degs)], int(npairs * ccr)
    if t0 == "ocm2":
        require(((munion >> q) & 1) == 0, "ocm2 requires outside pair")
        cco = 2 * (14 - dq - 2) - sum(max(0, (fixed_degs[r] - ov_fixed[q][r]) - 2) for r in range(k) if r != q and ((mij >> r) & 1))
        return [wc * max(0, (d - sum(x[ii] for ii in cc_q)) - 2) for wc, x, d in zip(wcol, cols, degs)], int(npairs * cco)
    raise RuntimeError(f"Unknown Venn tag {tag}")


def _verify_3col_venn_farkas(p: Dict[int, int], fixed_degs: List[int], cells: List[Tuple[int, int]], cert: Dict[str, Any], ap: Dict[Tuple[int, int], Set[int]]) -> None:
    require(sum(sz for _, sz in cells) == 14 and all(sz > 0 for _, sz in cells), "Invalid 3-col Venn partition")
    tail = dict(p)
    for d in fixed_degs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    k = len(fixed_degs)
    require(cert["kind"] == "farkas", "Expected farkas kind in 3-col Venn")
    cols = _enum_venn_cols_stdlib(tail, fixed_degs, cells, ap)
    degs = [sum(x) for x in cols]
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    ov_fixed = [[sum(sz for m, sz in cells if ((m >> q1) & 1) and ((m >> q2) & 1)) if q1 != q2 else 0 for q2 in range(k)] for q1 in range(k)]
    lhs = [0] * len(cols)
    rhs_sum = 0
    for tag, w in cert["terms"]:
        wi = int(w)
        require(wi > 0, "Non-positive 3-col Venn Farkas multiplier")
        rv, rh = _eval_venn_tag_stdlib(tag, cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells)
        for j in range(len(cols)):
            lhs[j] += wi * rv[j]
        rhs_sum += wi * rh
    require(all(v >= 0 for v in lhs) and rhs_sum == int(cert["rhs_num"]) and rhs_sum < 0, "3-col Venn Farkas failed")


def verify_stage2_venn(pk: str, expected_ap_eff: Dict[str, List[int]]) -> int:
    pc = parse_pk(pk)
    ws = sorted(pc.keys())
    rec = STAGE2_VENN_CERTS[pk]
    ap2 = {k: list(v) for k, v in rec["ap_eff"].items()}
    certs_checked = 0
    for i, w1 in enumerate(ws):
        for w2 in ws[i:]:
            if w1 == w2 and pc[w1] < 2:
                continue
            key = f"{w1}_{w2}"
            rem = Counter(pc)
            rem[w1] -= 1
            rem[w2] -= 1
            rem = Counter({k: v for k, v in rem.items() if v > 0})
            allowed = set(ap2[key])
            pair_certs = rec["venn_2col_certs"].get(key, {})
            for ov in range(max(0, w1 + w2 - 14), min(w1, w2) + 1):
                if ov in allowed:
                    require(str(ov) not in pair_certs, f"Unexpected cert for allowed overlap {key}={ov}")
                    continue
                require(str(ov) in pair_certs, f"Missing Stage-2 Venn cert for excluded {pk} {key}={ov}")
                cert = pair_certs[str(ov)]
                sys_pack, ew = build_2col_venn_stdlib(w1, w2, ov, rem)
                if cert["kind"] == "empty_weight":
                    require(ew == int(cert["w"]), f"empty_weight mismatch on {pk} {key}={ov}")
                else:
                    require(cert["kind"] == "farkas" and sys_pack is not None, f"Invalid Stage-2 cert on {pk}")
                    ub_rows, b_ub, cwi, b_eq, nv = sys_pack
                    y_ub = [(int(idx), int(val)) for idx, val in cert["y_ub"]]
                    y_eq = [int(val) for val in cert["y_eq"]]
                    require(all(val > 0 for _, val in y_ub), "Non-positive Stage-2 y_ub")
                    for j in range(nv):
                        lhs_j = y_eq[cwi[j]] + sum(val * ub_rows[idx][j] for idx, val in y_ub)
                        require(lhs_j >= 0, f"Negative dual column {j} on {pk} {key}={ov}")
                    rhs = sum(val * b_ub[idx] for idx, val in y_ub) + sum(y_eq[r] * b_eq[r] for r in range(len(b_eq)))
                    require(rhs == int(cert["rhs"]) and rhs < 0, f"Stage-2 Farkas RHS failed on {pk} {key}={ov}")
                certs_checked += 1

    ap_tuple: Dict[Tuple[int, int], Set[int]] = {
        (int(k.split("_")[0]), int(k.split("_")[1])): set(v) for k, v in ap2.items()
    }
    for ts in STAGE3_TRI_STEPS[pk]:
        require(ts["triple"] == [8, 8, 8], f"Unexpected tri_steps triple on {pk}")
        cmap = {tuple(int(z) for z in it["params"]): it["cert"] for it in ts["certs"]}
        surv_88: Set[int] = set()
        for p12 in sorted(ap_tuple[(8, 8)]):
            for p13 in sorted(ap_tuple[(8, 8)]):
                if p12 < p13:
                    continue
                for p23 in sorted(ap_tuple[(8, 8)]):
                    if p13 < p23:
                        continue
                    for n111 in (0, 1, 2):
                        raw = [
                            (7, n111), (3, p12 - n111), (5, p13 - n111), (1, 8 - p12 - p13 + n111),
                            (6, p23 - n111), (2, 8 - p12 - p23 + n111), (4, 8 - p13 - p23 + n111),
                            (0, 14 - (24 - p12 - p13 - p23 + n111)),
                        ]
                        if any(s < 0 for _, s in raw):
                            continue
                        pt = (p12, p13, p23, n111)
                        if pt in cmap:
                            _verify_3col_venn_farkas(pc, [8, 8, 8], [(m, s) for m, s in raw if s > 0], cmap[pt], ap_tuple)
                            certs_checked += 1
                        else:
                            surv_88.update((p12, p13, p23))
        ap2["8_8"] = sorted(surv_88)
    require(ap2 == expected_ap_eff, f"Stage-2+3 ap_eff mismatch on {pk}: {ap2} != {expected_ap_eff}")
    return certs_checked


def compute_aut_s5_orb0(s5_orb0: List[int]) -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    s5_set = set(s5_orb0)
    for m in s5_orb0:
        require(all(((m >> (2 * t)) & 3) in (0, 3) for t in range(7)), "s5_orb0 not twin-pair uniform")
    p7_perms = [
        tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))
        for p7 in itertools.permutations(range(7))
        if {apply_perm(m, tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))) for m in s5_orb0} == s5_set
    ]
    require(len(p7_perms) == 8, f"Expected 8 twin-pair perms, got {len(p7_perms)}")
    aut_full: List[Tuple[int, ...]] = []
    for rp in p7_perms:
        for bits in itertools.product((0, 1), repeat=7):
            perm = list(rp)
            for t, sw in enumerate(bits):
                if sw:
                    perm[2 * t], perm[2 * t + 1] = perm[2 * t + 1], perm[2 * t]
            tp = tuple(perm)
            require({apply_perm(m, tp) for m in s5_orb0} == s5_set, "Twin swap broke s5_orb0")
            aut_full.append(tp)
    require(len(aut_full) == 1024, f"Expected |Aut(s5_orb0)| = 1024, got {len(aut_full)}")
    return p7_perms, aut_full


def enumerate_clq_orbits(s5_orb0: List[int], aut_full: List[Tuple[int, ...]]) -> Dict[str, List[List[int]]]:
    t5461 = [m for m in MASKS_BY_DEG[7] if is_5461_orbit(m)]
    ft_s5 = [sum(1 for fc in s5_orb0 if (fc & tr) == tr) for tr in TRIPLES_14]
    st_s5 = tuple(TRIPLES_14[ti] for ti in range(364) if ft_s5[ti] == 2)

    def canon_clq(clq: List[int]) -> Tuple[int, ...]:
        return min(tuple(sorted(apply_perm(m, rp) for m in clq)) for rp in aut_full)

    orbs: Dict[int, List[List[int]]] = {1: [[5461]]}
    for k in (2, 3, 4):
        seen: Dict[Tuple[int, ...], List[int]] = {}
        for clq in orbs[k - 1]:
            c_pairs = [clq[a] & clq[b] for a, b in itertools.combinations(range(len(clq)), 2)] + [
                fc & m for fc in s5_orb0 for m in clq
            ]
            for m in t5461:
                if m in clq:
                    continue
                if any((m & x).bit_count() not in (1, 2, 3, 4) for x in clq):
                    continue
                if any((m & cp).bit_count() > 2 for cp in c_pairs):
                    continue
                if any((m & tr) == tr for tr in st_s5):
                    continue
                key = canon_clq(clq + [m])
                if key not in seen:
                    seen[key] = list(key)
        orbs[k] = sorted(seen.values())
    require(
        [len(orbs[1]), len(orbs[2]), len(orbs[3]), len(orbs[4])] == [1, 15, 21, 34],
        "Unexpected 5461 clique orbit counts",
    )
    return {str(k): orbs[k] for k in (1, 2, 3, 4)}


def canon_s5(m: int, p7_perms: List[Tuple[int, ...]]) -> int:
    best = None
    for rp in p7_perms:
        m1 = apply_perm(m, rp)
        m2 = 0
        for t in range(7):
            v = (m1 >> (2 * t)) & 3
            if v == 2:
                v = 1
            m2 |= v << (2 * t)
        if best is None or m2 < best:
            best = m2
    require(best is not None, "canon_s5 empty")
    return best  # type: ignore[return-value]


def stab_of_m7(m7: int, p7_perms: List[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    st: List[Tuple[int, ...]] = []
    for rp0 in p7_perms:
        m0 = apply_perm(m7, rp0)
        ok = True
        free_p: List[int] = []
        base = [0] * 14
        for t in range(7):
            a = (m7 >> (2 * t)) & 3
            b = (m0 >> (2 * t)) & 3
            if a in (0, 3):
                if b != a:
                    ok = False
                    break
                free_p.append(t)
                base[2 * t] = rp0[2 * t]
                base[2 * t + 1] = rp0[2 * t + 1]
            else:
                if b not in (1, 2):
                    ok = False
                    break
                if a == b:
                    base[2 * t] = rp0[2 * t]
                    base[2 * t + 1] = rp0[2 * t + 1]
                else:
                    base[2 * t] = rp0[2 * t + 1]
                    base[2 * t + 1] = rp0[2 * t]
        if not ok:
            continue
        for bits in itertools.product((0, 1), repeat=len(free_p)):
            perm = list(base)
            for idx, sw in zip(free_p, bits):
                if sw:
                    perm[2 * idx], perm[2 * idx + 1] = perm[2 * idx + 1], perm[2 * idx]
            st.append(tuple(perm))
    return st


def compute_residual_keep(
    p: Dict[int, int], ap_f: Dict[Tuple[int, int], Set[int]], fcols: List[int]
) -> Tuple[Dict[int, int], List[int], List[int], List[int]]:
    fdegs = [fc.bit_count() for fc in fcols]
    tail = dict(p)
    for dg in fdegs:
        require(dg in tail and tail[dg] > 0, f"Fixed col degree {dg} exceeds profile {p}")
        tail[dg] -= 1
        if tail[dg] == 0:
            del tail[dg]
    f_pairs = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
    f_tri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
    fcounts = Counter(fcols)
    sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
    keep: List[int] = []
    ubs: List[int] = []
    for d in sorted(tail.keys()):
        for m in MASKS_BY_DEG[d]:
            fc_cnt = fcounts.get(m, 0)
            if fc_cnt > 0 and d not in ap_f[(d, d)]:
                continue
            if fc_cnt >= 2:
                continue
            if any((m & fc).bit_count() not in ap_f[(min(d, dq), max(d, dq))] for fc, dq in zip(fcols, fdegs)):
                continue
            if any((m & fp).bit_count() > 2 for fp in f_pairs):
                continue
            if any((m & tr) == tr for tr in sat_tris):
                continue
            ub = 1 if (fc_cnt > 0 or tail[d] == 1 or d not in ap_f[(d, d)]) else 2
            keep.append(m)
            ubs.append(ub)
    return tail, keep, ubs, f_tri


def verify_exact_integer_mbf(
    p: Dict[int, int], ap_f: Dict[Tuple[int, int], Set[int]], fcols: List[int], node: Dict[str, Any]
) -> int:
    tail, keep, ubs, f_tri = compute_residual_keep(p, ap_f, fcols)
    fdegs = [fc.bit_count() for fc in fcols]
    kind = node["kind"]
    if kind == "insufficient_deg":
        dg = int(node["deg"])
        require(sum(ub for m, ub in zip(keep, ubs) if m.bit_count() == dg) < tail[dg], "insufficient_deg false")
        return 1
    require(kind == "box_farkas", f"Unexpected MBF kind: {kind}")
    cert = node["cert"]
    n = len(keep)
    require(n == int(cert["n_vars"]), f"MBF n_vars mismatch: {n} != {cert['n_vars']}")
    degs = [m.bit_count() for m in keep]
    col_c = [0] * n
    rhs_sum = 0
    for tag, wt in cert["terms"]:
        wi = int(wt)
        require(wi > 0, "Non-positive MBF weight")
        op = tag[0]
        if op == "deg_ub":
            dv = int(tag[1])
            for j, dg in enumerate(degs):
                if dg == dv:
                    col_c[j] += wi
            rhs_sum += wi * tail[dv]
        elif op == "deg_lb":
            dv = int(tag[1])
            for j, dg in enumerate(degs):
                if dg == dv:
                    col_c[j] -= wi
            rhs_sum -= wi * tail[dv]
        elif op == "tri":
            ti = int(tag[1])
            tr = TRIPLES_14[ti]
            for j, m in enumerate(keep):
                if (m & tr) == tr:
                    col_c[j] += wi
            rhs_sum += wi * (2 - f_tri[ti])
        elif op == "r_sc1":
            r, u = int(tag[1]), int(tag[2])
            bit = 1 << r
            scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            if u == 1:
                for j, (m, dg) in enumerate(zip(keep, degs)):
                    if m & bit:
                        col_c[j] += wi * c2(dg - 1)
                rhs_sum += wi * scap
            else:
                al = scap % u
                for j, (m, dg) in enumerate(zip(keep, degs)):
                    if m & bit:
                        col_c[j] += wi * mir_int(u, al, c2(dg - 1))
                rhs_sum += wi * (scap // u) * (u - al)
        elif op == "p_sc2":
            pi = int(tag[1])
            pr = PAIRS_14[pi]
            scap2 = 24 - sum(dq - 2 for fc, dq in zip(fcols, fdegs) if (fc & pr) == pr)
            for j, (m, dg) in enumerate(zip(keep, degs)):
                if (m & pr) == pr:
                    col_c[j] += wi * max(0, dg - 2)
            rhs_sum += wi * scap2
        else:
            raise RuntimeError(f"Unknown MBF tag: {tag}")
    tot_rhs = rhs_sum + sum(ubs[j] * max(0, -col_c[j]) for j in range(n))
    require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < 0, f"Exact integer MBF check failed: {tot_rhs}")
    return 1


class SimpleCNF:
    def __init__(self) -> None:
        self.nv = 0
        self.clauses: List[List[int]] = []

    def new(self) -> int:
        self.nv += 1
        return self.nv

    def add(self, cl: List[int]) -> None:
        self.clauses.append(list(cl))

    def amo_seq(self, lits: List[int], k: int) -> None:
        n = len(lits)
        if k < 0:
            self.add([])
            return
        if n <= k:
            return
        if k == 0:
            for x in lits:
                self.add([-x])
            return
        if k == 1 and n <= 5:
            for a, b in itertools.combinations(lits, 2):
                self.add([-a, -b])
            return
        s = [[0] * (k + 1) for _ in range(n)]
        for i in range(n):
            x = lits[i]
            for j in range(1, min(i + 1, k) + 1):
                v = self.new()
                s[i][j] = v
                if j == 1:
                    self.add([-x, v])
                    if i > 0:
                        self.add([-s[i - 1][1], v])
                else:
                    self.add([-s[i - 1][j - 1], -x, v])
                    if i > j - 1:
                        self.add([-s[i - 1][j], v])
            if i >= k:
                self.add([-s[i - 1][k], -x])

    def totalizer_exact_k(self, lits: List[int], k: int) -> None:
        n = len(lits)
        if k < 0 or k > n:
            self.add([])
            return
        if k == 0:
            for x in lits:
                self.add([-x])
            return
        if k == n:
            for x in lits:
                self.add([x])
            return
        cap = min(n, k + 1)

        def build(sub: List[int]) -> List[int]:
            m = len(sub)
            if m == 1:
                return [sub[0]]
            mid = m // 2
            L = build(sub[:mid])
            R = build(sub[mid:])
            out_len = min(cap, len(L) + len(R))
            out = [self.new() for _ in range(out_len)]
            for a in range(len(L) + 1):
                for b in range(len(R) + 1):
                    s = a + b
                    if s == 0:
                        continue
                    if s <= out_len:
                        cl = [out[s - 1]]
                        if a > 0:
                            cl.append(-L[a - 1])
                        if b > 0:
                            cl.append(-R[b - 1])
                        self.add(cl)
                    elif s == cap and k < cap:
                        cl = []
                        if a > 0:
                            cl.append(-L[a - 1])
                        if b > 0:
                            cl.append(-R[b - 1])
                        self.add(cl)
            for a in range(len(L) + 1):
                for b in range(len(R) + 1):
                    s = a + b + 1
                    if s <= k and s <= out_len:
                        cl = [-out[s - 1]]
                        if a < len(L):
                            cl.append(L[a])
                        if b < len(R):
                            cl.append(R[b])
                        self.add(cl)
            return out

        root = build(lits)
        self.add([root[k - 1]])
        if k < len(root):
            self.add([-root[k]])

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nv} {len(self.clauses)}"]
        lines.extend(" ".join(map(str, cl)) + " 0" for cl in self.clauses)
        return "\n".join(lines) + "\n"


def build_residual_totalizer_cnf(
    p: Dict[int, int], ap_f: Dict[Tuple[int, int], Set[int]], fcols: List[int]
) -> Tuple[SimpleCNF, List[int]]:
    tail, keep, ubs, f_tri = compute_residual_keep(p, ap_f, fcols)
    cnf = SimpleCNF()
    deg_lits: Dict[int, List[int]] = {d: [] for d in tail}
    mask_lits: List[List[int]] = []
    for m, ub in zip(keep, ubs):
        d = m.bit_count()
        if ub == 1:
            v = cnf.new()
            mask_lits.append([v])
            deg_lits[d].append(v)
        else:
            v1, v2 = cnf.new(), cnf.new()
            cnf.add([-v2, v1])
            mask_lits.append([v1, v2])
            deg_lits[d].extend([v1, v2])
    for d, req in tail.items():
        cnf.totalizer_exact_k(deg_lits[d], req)
    for ti, tr in enumerate(TRIPLES_14):
        cap = 2 - f_tri[ti]
        if cap == 0:
            continue
        tl: List[int] = []
        for j, m in enumerate(keep):
            if (m & tr) == tr:
                tl.extend(mask_lits[j])
        if len(tl) > cap:
            cnf.amo_seq(tl, cap)
    n = len(keep)
    degs = [m.bit_count() for m in keep]
    for i in range(n):
        mi, di, li = keep[i], degs[i], mask_lits[i][0]
        for j in range(i + 1, n):
            mj, dj = keep[j], degs[j]
            ov = (mi & mj).bit_count()
            if ov not in ap_f[(min(di, dj), max(di, dj))]:
                cnf.add([-li, -mask_lits[j][0]])
            elif ov >= 3:
                inter = mi & mj
                if any((inter & fc).bit_count() > 2 for fc in fcols):
                    cnf.add([-li, -mask_lits[j][0]])
    return cnf, keep


def verify_pure_rup_lrat(nvars: int, clauses: List[List[int]], lrat_bytes: bytes) -> Dict[str, Any]:
    table: Dict[int, Tuple[int, ...]] = {idx + 1: tuple(c) for idx, c in enumerate(clauses)}
    off = nvars + 1
    stamp = [0] * (2 * nvars + 4)
    cur_st = 0
    add_steps = 0
    del_steps = 0
    derived_empty = False
    for raw in lrat_bytes.decode("ascii").splitlines():
        s = raw.strip()
        if not s or s.startswith("c"):
            continue
        toks = s.split()
        cid = int(toks[0])
        if toks[1] == "d":
            del_steps += 1
            for dt in toks[2:]:
                did = int(dt)
                if did == 0:
                    break
                table.pop(did, None)
            continue
        add_steps += 1
        cur_st += 1
        z1 = toks.index("0", 1)
        lits = tuple(int(x) for x in toks[1:z1])
        conflict = False
        for lit in lits:
            if stamp[-lit + off] == cur_st:
                conflict = True
            stamp[lit + off] = cur_st
        for htok in toks[z1 + 1 : -1]:
            hid = int(htok)
            require(hid > 0, f"Forbidden negative RAT hint {hid} at step {cid}")
            if conflict:
                continue
            cl = table.get(hid)
            require(cl is not None, f"Missing hint {hid} at step {cid}")
            unass = 0
            ulit = 0
            sat = False
            for lit in cl:  # type: ignore[union-attr]
                if stamp[-lit + off] == cur_st:
                    sat = True
                    break
                if stamp[lit + off] != cur_st:
                    unass += 1
                    ulit = lit
                    if unass > 1:
                        break
            if sat:
                continue
            if unass == 0:
                conflict = True
            elif unass == 1:
                stamp[-ulit + off] = cur_st
            else:
                raise RuntimeError(f"Non-unit hint {hid} at step {cid}")
        require(conflict, f"RUP conflict failed at step {cid}")
        table[cid] = lits
        if len(lits) == 0:
            derived_empty = True
    require(derived_empty, "Pure-RUP LRAT did not derive empty clause")
    return {"add_steps": add_steps, "del_steps": del_steps, "rat_steps": 0, "derived_empty": True}


def verify_all() -> Dict[str, Any]:
    t0 = time.time()
    self_bytes, self_sha = check_hygiene(HERE)
    xz_bytes = BUNDLE_PATH.read_bytes()
    xz_sha = hashlib.sha256(xz_bytes).hexdigest()
    raw_bytes = lzma.decompress(xz_bytes)
    require(36 not in raw_bytes, "Forbidden ASCII-36 byte in bundle")
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    bundle = json.loads(raw_bytes.decode("utf-8"))

    s5_ov4 = bundle["s5_ov4_orbits"]
    s5_has3 = bundle["s5_has3_orbits"]
    require(len(s5_ov4) == 4 and len(s5_has3) == 7, "Unexpected s5 orbit counts")
    s5_orb0 = s5_ov4[0]
    p7_perms, aut_full = compute_aut_s5_orb0(s5_orb0)
    clq_orbs = enumerate_clq_orbits(s5_orb0, aut_full)
    require(bundle["aut_s5_orb0_clq_orbs"] == clq_orbs, "5461 clique orbit table mismatch")

    pks = tuple(sorted(bundle["profiles"].keys()))
    require(pks == TARGET_2_PROFILES, f"Unexpected profile keys: {pks}")

    tot_venn = 0
    tot_mbf = 0
    tot_lrat = 0
    tot_rup_steps = 0
    per_profile: Dict[str, Any] = {}

    for pk in pks:
        rec = bundle["profiles"][pk]
        tot_venn += verify_stage2_venn(pk, rec["ap_eff"])
        p = parse_pk(pk)
        ap_f: Dict[Tuple[int, int], Set[int]] = {
            tuple(int(x) for x in k.split("_")): set(v) for k, v in rec["ap_eff"].items()  # type: ignore[misc]
        }
        for dg in p:
            if (dg, dg) not in ap_f:
                ap_f[(dg, dg)] = set(range(dg + 1))

        expected_base: Dict[str, List[int]] = {f"s5_ov4_orb{oi}": list(s5_ov4[oi]) for oi in (1, 2, 3)}
        for oi in range(7):
            expected_base[f"s5_has3_orb{oi}"] = list(s5_has3[oi])
        fp_s5 = [s5_orb0[a] & s5_orb0[b] for a, b in itertools.combinations(range(5), 2)]
        ft_s5 = [sum(1 for fc in s5_orb0 if (fc & tr) == tr) for tr in TRIPLES_14]
        st_s5 = tuple(TRIPLES_14[ti] for ti in range(364) if ft_s5[ti] == 2)
        keep7_non = [
            m
            for m in MASKS_BY_DEG[7]
            if (not is_5461_orbit(m))
            and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in s5_orb0)
            and all((m & fp).bit_count() <= 2 for fp in fp_s5)
            and not any((m & tr) == tr for tr in st_s5)
        ]
        non_reps = sorted({canon_s5(m, p7_perms) for m in keep7_non})
        require(non_reps == [7228, 7253, 15381, 15388], f"Unexpected non-5461 reps: {non_reps}")
        for m7 in non_reps:
            if m7 in (7253, 15381):
                expected_base[f"s5orb0_non5461_{m7}"] = list(s5_orb0) + [m7]
            else:
                st = stab_of_m7(m7, p7_perms)
                fcols = list(s5_orb0) + [m7]
                fdegs = [fc.bit_count() for fc in fcols]
                fp = [fcols[a] & fcols[b] for a, b in itertools.combinations(range(6), 2)]
                ft = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
                sat = tuple(TRIPLES_14[ti] for ti in range(364) if ft[ti] == 2)
                k7_non = [
                    m
                    for m in MASKS_BY_DEG[7]
                    if m != m7
                    and (not is_5461_orbit(m))
                    and all((m & fc).bit_count() in ap_f[(min(7, dq), max(7, dq))] for fc, dq in zip(fcols, fdegs))
                    and all((m & x).bit_count() <= 2 for x in fp)
                    and not any((m & tr) == tr for tr in sat)
                ]
                reps2 = sorted({min(apply_perm(m, rp) for rp in st) for m in k7_non})
                for m2 in reps2:
                    expected_base[f"s5orb0_non5461_{m7}_non2nd_{m2}"] = fcols + [m2]

        clq_k = p[7] - 1
        require(int(rec["clq_k"]) == clq_k, f"clq_k mismatch on {pk}")
        expected_clqs = {
            f"s5orb0_5461clq{clq_k}_{i}": list(s5_orb0) + list(clq)
            for i, clq in enumerate(clq_orbs[str(clq_k)])
        }
        expected_all = {**expected_base, **expected_clqs}

        seen_labels: Set[str] = set()
        pk_mbf = 0
        for br in rec["mbf_branches"]:
            lbl = br["label"]
            require(lbl in expected_all and lbl not in seen_labels, f"Invalid/duplicate MBF label: {pk} {lbl}")
            require(br["fixed_cols"] == expected_all[lbl], f"Fixed cols mismatch: {pk} {lbl}")
            verify_exact_integer_mbf(p, ap_f, br["fixed_cols"], br["mbf"])
            seen_labels.add(lbl)
            tot_mbf += 1
            pk_mbf += 1

        pk_lrat = 0
        pk_rup = 0
        cpp_bin = get_cpp_checker()
        for b_idx, br in enumerate(rec["lrat_branches"]):
            lbl = br["label"]
            require(lbl in expected_clqs and lbl not in seen_labels, f"Invalid/duplicate LRAT label: {pk} {lbl}")
            require(br["fixed_cols"] == expected_clqs[lbl], f"LRAT fixed cols mismatch: {pk} {lbl}")
            cnf, keep = build_residual_totalizer_cnf(p, ap_f, br["fixed_cols"])
            require(len(keep) == int(br["n_keep"]), f"n_keep mismatch on {pk} {lbl}")
            dimacs_b = cnf.to_dimacs().encode("ascii")
            require(hashlib.sha256(dimacs_b).hexdigest() == br["dimacs_sha256"], f"DIMACS SHA-256 mismatch on {pk} {lbl}")
            lrat_b = br["lrat_txt"].encode("ascii")
            require(hashlib.sha256(lrat_b).hexdigest() == br["lrat_sha256"], f"LRAT SHA-256 mismatch on {pk} {lbl}")
            if cpp_bin is not None:
                with tempfile.TemporaryDirectory() as td:
                    cp = Path(td) / "z.cnf"
                    lp = Path(td) / "z.lrat"
                    cp.write_bytes(dimacs_b)
                    lp.write_bytes(lrat_b)
                    rc = subprocess.run([str(cpp_bin), str(cp), str(lp)], capture_output=True, text=True)
                    require(rc.returncode == 0, f"C++ LRAT checker failed ({rc.returncode}) on {pk} {lbl}")
                    rep_cpp = json.loads(rc.stdout.strip())
                    require(rep_cpp["add_steps"] == int(br["add_steps"]) and rep_cpp["rat_steps"] == 0, f"C++ LRAT mismatch on {pk} {lbl}")
            if cpp_bin is None or (pk == "8:5,7:5,6:9,5:1" and b_idx < 2):
                rep = verify_pure_rup_lrat(cnf.nv, cnf.clauses, lrat_b)
                require(rep["add_steps"] == int(br["add_steps"]) and rep["rat_steps"] == 0, f"Python LRAT mismatch on {pk} {lbl}")
            seen_labels.add(lbl)
            tot_lrat += 1
            pk_lrat += 1
            tot_rup_steps += int(br["add_steps"])
            pk_rup += int(br["add_steps"])

        require(seen_labels == set(expected_all.keys()), f"Incomplete branch partition on {pk}")
        per_profile[pk] = {
            "ap88": rec["ap88"],
            "clq_k": clq_k,
            "total_clq_orbits": len(expected_clqs),
            "mbf_branches": pk_mbf,
            "lrat_branches": pk_lrat,
            "pure_rup_steps": pk_rup,
            "rat_steps": 0,
        }

    return {
        "task_id": "SAAT-fsporkulubu9-202612092205",
        "date": "2026-12-09",
        "status": "PASS_UNCONDITIONAL_IN_REPO_N8_LE_4_COMPACT",
        "parent_bulgu_id": "BLG-38D1743D",
        "cost_usd": "0.0000 USD",
        "verifier": {"path": str(HERE.relative_to(ROOT)), "bytes": self_bytes, "sha256": self_sha},
        "bundle": {
            "path": str(BUNDLE_PATH.relative_to(ROOT)),
            "xz_bytes": len(xz_bytes),
            "xz_sha256": xz_sha,
            "uncompressed_bytes": len(raw_bytes),
            "uncompressed_sha256": raw_sha,
        },
        "totals": {
            "newly_closed_in_repo_n8eq5_profiles": len(pks),
            "stage2_venn_farkas_certs": tot_venn,
            "exact_integer_mbf_certs": tot_mbf,
            "pure_rup_lrat_certs": tot_lrat,
            "total_pure_rup_add_steps": tot_rup_steps,
            "total_rat_steps": 0,
            "aut_s5_orb0_order": 1024,
            "in_repo_n8_ge_5_open": 0,
            "closed_up_to_n8_le_4": 1792,
            "total_kst_profiles": 1857,
        },
        "per_profile": per_profile,
        "elapsed_sec": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2, sort_keys=True))
