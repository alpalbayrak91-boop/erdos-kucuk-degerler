#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN | BLG-FD9E1D97 Continuation (2026-12-09 Saat 19)
Clean-room 3-engine Python 3 stdlib + C++17/Python Pure-RUP LRAT (RAT = 0) verifier for:
  1. 9 NEW Exact Rectangular Grid 2-Neighbor Bootstrap Burning Closures:
     - Row 3 extension (n = 21..24): b_2(P_3 x P_21) = 14, b_2(P_3 x P_22) = 15,
       b_2(P_3 x P_23) = 15, b_2(P_3 x P_24) = 16
     - Row 4 extension (n = 21..24): b_2(P_4 x P_21) = 15, b_2(P_4 x P_22) = 16,
       b_2(P_4 x P_23) = 16, b_2(P_4 x P_24) = 17
     - Row 5 extension (n = 21):     b_2(P_5 x P_21) = 16 (via retraction from
       certified b_2(P_5 x P_20) = 16 + new T = 16 witness)
  2. 5 NEW Anti-Diagonal m + n = 25 (m = 6..10) T = 14 UNSAT Pure-RUP LRAT
     Lower-Bound Barriers (proving b_2(P_m x P_n) >= 15 across m + n >= 25,
     6 <= m <= 10): P_6xP_19, P_7xP_18, P_8xP_17, P_9xP_16, P_10xP_15.
  3. New Near-Square Frontier Witness: b_2(P_10 x P_11) <= 15 (band [14, 15]).

Model: Jacobs, Messinger, Trenk (2024), Bootstrap Burning in Graphs,
arXiv:2411.02050, Ars Combinatoria doi:10.61091/ars161-16.
Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477.
Hygiene: zero external dependencies, zero ast.Assert (python3 -O safe),
zero ASCII-36 bytes, 0.0000 USD.
"""
from __future__ import annotations

import ast
import gzip
import hashlib
import json
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

Coord = Tuple[int, int]

HERE = Path(__file__).resolve()
ROOT = HERE.parent.parent
CERTS_DIR = ROOT / "data" / "certs_b2_saat19_20261209"
MANIFEST_PATH = ROOT / "data" / "k4_b2_r34_n21_24_and_diag25_saat19_20261209.json"

CPP_LRAT_SRC = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
struct FastReader {
    FILE* fp; char buf[1 << 19]; size_t pos = 0, len = 0; bool is_pipe = false;
    explicit FastReader(const char* path) {
        std::string sp(path);
        if (sp.size() > 3 && sp.substr(sp.size() - 3) == ".gz") {
            std::string cmd = "gzip -dc " + sp;
            fp = popen(cmd.c_str(), "r"); is_pipe = true;
        } else { fp = std::fopen(path, "rb"); }
    }
    ~FastReader() { if (fp) { if (is_pipe) pclose(fp); else std::fclose(fp); } }
    inline int getc_fast() {
        if (pos >= len) { len = std::fread(buf, 1, sizeof(buf), fp); pos = 0; if (len == 0) return EOF; }
        return (unsigned char)buf[pos++];
    }
};
int main(int argc, char** argv) {
    if (argc < 3) return 2;
    FastReader cf(argv[1]); if (!cf.fp) return 2;
    int num_vars = 0, num_cls = 0;
    std::vector<int> arena; arena.reserve(1 << 22);
    std::vector<int64_t> cl_start(1, -1); std::vector<int> cl_len(1, -1);
    int ch;
    while ((ch = cf.getc_fast()) != EOF) {
        while (ch != EOF && ch <= 32) ch = cf.getc_fast();
        if (ch == EOF) break;
        if (ch == 'c') { while (ch != EOF && ch != 10) ch = cf.getc_fast(); continue; }
        if (ch == 'p') {
            while (ch != EOF && (ch < '0' || ch > '9')) ch = cf.getc_fast();
            while (ch >= '0' && ch <= '9') { num_vars = num_vars * 10 + (ch - '0'); ch = cf.getc_fast(); }
            while (ch != EOF && (ch < '0' || ch > '9')) ch = cf.getc_fast();
            while (ch >= '0' && ch <= '9') { num_cls = num_cls * 10 + (ch - '0'); ch = cf.getc_fast(); }
            while (ch != EOF && ch != 10) ch = cf.getc_fast();
            continue;
        }
        int64_t st = (int64_t)arena.size(); int cnt = 0;
        while (true) {
            int sign = 1; if (ch == '-') { sign = -1; ch = cf.getc_fast(); }
            int val = 0; while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = cf.getc_fast(); }
            val *= sign; if (val == 0) break;
            if (std::abs(val) > num_vars) return 3;
            arena.push_back(val); ++cnt;
            while (ch != EOF && ch <= 32) ch = cf.getc_fast();
        }
        cl_start.push_back(st); cl_len.push_back(cnt);
    }
    int off = num_vars + 1;
    std::vector<int64_t> stamp(2 * num_vars + 4, 0);
    int64_t cur_st = 0, max_id = (int64_t)cl_start.size() - 1;
    int64_t add_steps = 0, del_steps = 0, rat_steps = 0, empty_id = 0;
    FastReader lf(argv[2]); if (!lf.fp) return 2;
    std::vector<int> lits; std::vector<int64_t> hints;
    while ((ch = lf.getc_fast()) != EOF) {
        while (ch != EOF && ch <= 32) ch = lf.getc_fast();
        if (ch == EOF) break;
        if (ch == 'c') { while (ch != EOF && ch != 10) ch = lf.getc_fast(); continue; }
        int64_t fid = 0; while (ch >= '0' && ch <= '9') { fid = fid * 10 + (ch - '0'); ch = lf.getc_fast(); }
        while (ch == 32 || ch == 9) ch = lf.getc_fast();
        if (ch == 'd') {
            ++del_steps; ch = lf.getc_fast();
            while (true) {
                while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
                if (ch == 10 || ch == EOF) break;
                int sign = 1; if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
                int64_t did = 0; while (ch >= '0' && ch <= '9') { did = did * 10 + (ch - '0'); ch = lf.getc_fast(); }
                did *= sign; if (did == 0) break; if (did < 0) return 5;
                if (did < (int64_t)cl_len.size()) cl_len[did] = -1;
            }
            while (ch != EOF && ch != 10) ch = lf.getc_fast();
            continue;
        }
        if (fid <= max_id) return 6;
        if ((int64_t)cl_start.size() <= fid) { cl_start.resize(fid + 1, -1); cl_len.resize(fid + 1, -1); }
        lits.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
            int sign = 1; if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
            int val = 0; while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = lf.getc_fast(); }
            val *= sign; if (val == 0) break; lits.push_back(val);
        }
        hints.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
            int sign = 1; if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
            int64_t h = 0; while (ch >= '0' && ch <= '9') { h = h * 10 + (ch - '0'); ch = lf.getc_fast(); }
            h *= sign; if (h == 0) break; if (h < 0) { ++rat_steps; return 7; }
            hints.push_back(h);
        }
        while (ch != EOF && ch != 10) ch = lf.getc_fast();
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
    if (empty_id == 0) return 12;
    std::cout << "{\"add_steps\":" << add_steps << ",\"del_steps\":" << del_steps << ",\"rat_steps\":0,\"derived_empty\":true}\n";
    return 0;
}
"""

WITNESS_SPECS: List[Tuple[str, int, int, int, str, List[Coord]]] = [
    ("P_3xP_21", 3, 21, 14, "EXACT=14 (T=13 Pure-RUP LRAT + T=14 witness)",
     [(1,10),(0,11),(2,14),(2,12),(1,8),(2,16),(1,6),(2,18),(1,4),(2,20),(1,2),(0,1),(2,0),(0,0)]),
    ("P_3xP_22", 3, 22, 15, "EXACT=15 (T=14 Pure-RUP LRAT + T=15 witness)",
     [(2,10),(2,8),(1,7),(1,5),(1,13),(0,11),(2,3),(1,15),(2,1),(1,17),(1,20),(2,19),(0,21),(0,0),(2,0)]),
    ("P_3xP_23", 3, 23, 15, "EXACT=15 (T=14 Pure-RUP LRAT + T=15 witness)",
     [(2,10),(0,10),(0,8),(1,12),(1,6),(1,14),(1,16),(1,4),(1,2),(1,18),(1,0),(1,20),(2,21),(0,22),(2,22)]),
    ("P_3xP_24", 3, 24, 16, "EXACT=16 (T=15 Pure-RUP LRAT + T=16 witness)",
     [(1,10),(2,16),(2,14),(0,14),(1,12),(2,18),(1,22),(2,20),(1,8),(1,1),(1,6),(2,2),(1,4),(0,0),(1,23),(0,3)]),
    ("P_4xP_21", 4, 21, 15, "EXACT=15 (T=14 Pure-RUP LRAT + T=15 witness)",
     [(1,10),(2,9),(0,11),(3,8),(2,6),(2,13),(2,4),(2,15),(2,2),(2,17),(2,0),(2,19),(3,20),(0,20),(0,19)]),
    ("P_4xP_22", 4, 22, 16, "EXACT=16 (T=15 Pure-RUP LRAT + T=16 witness)",
     [(1,9),(0,10),(2,8),(3,11),(3,13),(1,6),(3,15),(1,4),(1,0),(2,17),(1,2),(2,19),(3,21),(1,21),(0,20),(3,0)]),
    ("P_4xP_23", 4, 23, 16, "EXACT=16 (T=15 Pure-RUP LRAT + T=16 witness)",
     [(0,11),(2,12),(1,13),(3,14),(1,9),(2,16),(1,7),(2,18),(1,5),(2,20),(1,3),(2,22),(1,1),(3,1),(2,0),(0,0)]),
    ("P_4xP_24", 4, 24, 17, "EXACT=17 (T=16 Pure-RUP LRAT + T=17 witness)",
     [(1,9),(2,11),(3,10),(0,6),(3,13),(0,8),(0,4),(2,15),(2,19),(2,17),(1,2),(2,21),(1,0),(1,22),(3,23),(0,21),(0,23)]),
    ("P_5xP_21", 5, 21, 16, "EXACT=16 (col-retraction from certified P_5xP_20=16 + T=16 witness)",
     [(2,10),(4,11),(2,12),(0,8),(1,9),(3,14),(2,6),(3,16),(2,4),(3,18),(2,2),(3,20),(4,0),(2,0),(0,0),(0,20)]),
    ("P_10xP_11", 10, 11, 15, "UPPER_BOUND<=15 (band [14, 15] via certified P_10xP_10=14)",
     [(5,5),(2,5),(3,4),(5,2),(6,6),(5,0),(8,5),(4,8),(0,5),(4,10),(9,4),(9,10),(0,10),(8,9),(0,0)]),
]

LRAT_SPECS: List[Tuple[int, int, int, int]] = [
    (3, 21, 13, 614),
    (3, 22, 14, 5987),
    (3, 23, 14, 667),
    (3, 24, 15, 5866),
    (4, 21, 14, 5129),
    (4, 22, 15, 15979),
    (4, 23, 15, 5466),
    (4, 24, 16, 20148),
    (6, 19, 14, 1870),
    (7, 18, 14, 5203),
    (8, 17, 14, 2896),
    (9, 16, 14, 7225),
    (10, 15, 14, 8279),
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sim_adj_matrix_ov2(m: int, n: int, seeds: Sequence[Coord]) -> Tuple[int, List[int]]:
    v_cnt = m * n
    mat = [[0] * v_cnt for _ in range(v_cnt)]
    for r in range(m):
        for c in range(n):
            u = r * n + c
            if r + 1 < m:
                w = (r + 1) * n + c
                mat[u][w] = 1
                mat[w][u] = 1
            if c + 1 < n:
                w = r * n + (c + 1)
                mat[u][w] = 1
                mat[w][u] = 1
    burned = [False] * v_cnt
    bdeg = [0] * v_cnt
    cnt = 0
    trace: List[int] = []
    for sr, sc in seeds:
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds seed {(sr, sc)}")
        pbatch = [u for u in range(v_cnt) if (not burned[u]) and bdeg[u] >= 2]
        su = sr * n + sc
        new_u = list(pbatch)
        if (not burned[su]) and (su not in pbatch):
            new_u.append(su)
        for u in new_u:
            burned[u] = True
            cnt += 1
            row = mat[u]
            for w in range(v_cnt):
                bdeg[w] += row[w]
        trace.append(cnt)
    return cnt, trace


def sim_bitboard(m: int, n: int, seeds: Sequence[Coord]) -> Tuple[int, List[int]]:
    v_cnt = m * n
    all_m = (1 << v_cnt) - 1
    nl = 0
    nr = 0
    for r in range(m):
        for c in range(n):
            bit = 1 << (r * n + c)
            if c > 0:
                nl |= bit
            if c + 1 < n:
                nr |= bit
    b = 0
    trace: List[int] = []
    for sr, sc in seeds:
        up = b >> n
        dn = (b << n) & all_m
        lf = (b & nl) >> 1
        rt = (b & nr) << 1
        ge2 = (up & dn) | (lf & rt) | ((up ^ dn) & (lf ^ rt))
        b |= ge2 | (1 << (sr * n + sc))
        trace.append(b.bit_count())
    return b.bit_count(), trace


def sim_4cut_lyapunov(m: int, n: int, seeds: Sequence[Coord]) -> Tuple[int, int, List[int]]:
    def perim(s: Set[Coord]) -> int:
        ie = sum((1 if (r + 1, c) in s else 0) + (1 if (r, c + 1) in s else 0) for r, c in s)
        return 4 * len(s) - 2 * ie

    burned: Set[Coord] = set()
    trace: List[int] = []
    tot_loss = 0
    for sr, sc in seeds:
        pb = perim(burned)
        pnew: Set[Coord] = set()
        dmap: Dict[Coord, int] = {}
        for r in range(m):
            for c in range(n):
                if (r, c) not in burned:
                    d = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (r + dr, c + dc) in burned)
                    if d >= 2:
                        pnew.add((r, c))
                        dmap[(r, c)] = d
        ploss = sum(dmap[v] - 2 for v in pnew) + sum(
            (1 if (r + 1, c) in pnew else 0) + (1 if (r, c + 1) in pnew else 0) for r, c in pnew
        )
        aft = burned | pnew
        pa = perim(aft)
        require(pb - pa == 2 * ploss, "Passive 4-cut identity failed")
        aloss = 2 if (sr, sc) in aft else sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (sr + dr, sc + dc) in aft)
        burned = aft | {(sr, sc)}
        pe = perim(burned)
        require(pe - pa == 4 - 2 * aloss, "Active 4-cut identity failed")
        tot_loss += ploss + aloss
        trace.append(len(burned))
    if len(burned) == m * n:
        require(tot_loss == 2 * len(seeds) - (m + n), "Global 4-cut slack mismatch")
    return len(burned), tot_loss, trace


def grid_neighbors(m: int, n: int) -> List[List[int]]:
    nbrs: List[List[int]] = [[] for _ in range(m * n)]
    for r in range(m):
        for c in range(n):
            v = r * n + c
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < m and 0 <= nc < n:
                    nbrs[v].append(nr * n + nc)
    return nbrs


def canonical_d2_pairs(m: int, n: int) -> List[Tuple[int, int]]:
    v_cnt = m * n
    autos: List[List[int]] = []
    for fr in (0, 1):
        for fc in (0, 1):
            autos.append([(m - 1 - r if fr else r) * n + (n - 1 - c if fc else c) for r in range(m) for c in range(n)])
            if m == n:
                autos.append([(n - 1 - c if fc else c) * m + (m - 1 - r if fr else r) for r in range(m) for c in range(n)])
    d2: Set[Tuple[int, int]] = set()
    for u in range(v_cnt):
        ru, cu = divmod(u, n)
        for v in range(u + 1, v_cnt):
            rv, cv = divmod(v, n)
            if abs(ru - rv) + abs(cu - cv) == 2:
                d2.add(min(tuple(sorted((p[u], p[v]))) for p in autos))
    return sorted(d2)


def add_sinz_eo1(lits: Sequence[int], top: int, clauses: List[List[int]]) -> int:
    clauses.append(list(lits))
    k = len(lits)
    if k <= 1:
        return top
    aux = [top + 1 + i for i in range(k - 1)]
    top += k - 1
    clauses.append([-lits[0], aux[0]])
    for i in range(1, k - 1):
        clauses.append([-lits[i], aux[i]])
        clauses.append([-aux[i - 1], aux[i]])
        clauses.append([-lits[i], -aux[i - 1]])
    clauses.append([-lits[k - 1], -aux[k - 2]])
    return top


def add_sinz_atmost(lits: Sequence[int], bound: int, top: int, clauses: List[List[int]]) -> int:
    n_lits = len(lits)
    if bound < 0:
        clauses.append([])
        return top
    if bound == 0:
        for x in lits:
            clauses.append([-x])
        return top
    if n_lits <= bound:
        return top
    reg: List[List[int]] = []
    for i in range(n_lits - 1):
        lim = min(i + 1, bound)
        reg.append([top + 1 + j for j in range(lim)])
        top += lim
    clauses.append([-lits[0], reg[0][0]])
    for i in range(1, n_lits - 1):
        lim = min(i + 1, bound)
        clauses.append([-lits[i], reg[i][0]])
        clauses.append([-reg[i - 1][0], reg[i][0]])
        for j in range(1, lim):
            clauses.append([-lits[i], -reg[i - 1][j - 1], reg[i][j]])
            if j < len(reg[i - 1]):
                clauses.append([-reg[i - 1][j], reg[i][j]])
        if i >= bound:
            clauses.append([-lits[i], -reg[i - 1][bound - 1]])
    clauses.append([-lits[n_lits - 1], -reg[n_lits - 2][bound - 1]])
    return top


def build_4cut_early_trigger_cnf(m: int, n: int, horizon: int) -> Tuple[int, List[List[int]], int]:
    v_cnt = m * n
    nbrs = grid_neighbors(m, n)
    clauses: List[List[int]] = []
    top = 0

    def alloc_one() -> int:
        nonlocal top
        top += 1
        return top

    def alloc_many(k: int) -> List[int]:
        nonlocal top
        cur = top + 1
        top += k
        return [cur + i for i in range(k)]

    b = [[0] * v_cnt] + [[alloc_one() for _ in range(v_cnt)] for _ in range(horizon)]
    s = [[0] * v_cnt] + [[alloc_one() for _ in range(v_cnt)] for _ in range(horizon)]
    loss_lits: List[int] = []
    for t in range(1, horizon + 1):
        top = add_sinz_eo1(s[t], top, clauses)
        if t == 1:
            for v in range(v_cnt):
                clauses.append([-b[1][v], s[1][v]])
                clauses.append([-s[1][v], b[1][v]])
        elif t == 2:
            for v in range(v_cnt):
                clauses.append([-b[1][v], b[2][v]])
                clauses.append([-s[2][v], b[2][v]])
                clauses.append([-b[2][v], b[1][v], s[2][v]])
        else:
            p = [alloc_one() for _ in range(v_cnt)]
            a = [alloc_one() for _ in range(v_cnt)]
            act_ge = alloc_many(4)
            clauses.append([-act_ge[1], act_ge[0]])
            clauses.append([-act_ge[2], act_ge[1]])
            clauses.append([-act_ge[3], act_ge[2]])
            loss_lits.extend(act_ge)
            for v in range(v_cnt):
                nb = nbrs[v]
                deg = len(nb)
                clauses.append([-p[v], -b[t - 1][v]])
                for i in range(deg):
                    for j in range(i + 1, deg):
                        clauses.append([b[t - 1][v], -b[t - 1][nb[i]], -b[t - 1][nb[j]], p[v]])
                if deg < 2:
                    clauses.append([-p[v]])
                else:
                    for om in range(deg):
                        clauses.append([-p[v]] + [b[t - 1][nb[idx]] for idx in range(deg) if idx != om])
                clauses.append([-b[t - 1][v], a[v]])
                clauses.append([-p[v], a[v]])
                clauses.append([-a[v], b[t - 1][v], p[v]])
                clauses.append([-a[v], b[t][v]])
                clauses.append([-s[t][v], b[t][v]])
                clauses.append([-b[t][v], a[v], s[t][v]])
                if deg >= 3:
                    l_p3 = alloc_one()
                    for i in range(deg):
                        for j in range(i + 1, deg):
                            for k in range(j + 1, deg):
                                clauses.append([-p[v], -b[t - 1][nb[i]], -b[t - 1][nb[j]], -b[t - 1][nb[k]], l_p3])
                    loss_lits.append(l_p3)
                if deg == 4:
                    l_p4 = alloc_one()
                    clauses.append([-p[v], -b[t - 1][nb[0]], -b[t - 1][nb[1]], -b[t - 1][nb[2]], -b[t - 1][nb[3]], l_p4])
                    loss_lits.append(l_p4)
                clauses.append([-s[t][v], -a[v], act_ge[1]])
                for i in range(deg):
                    clauses.append([-s[t][v], a[v], -a[nb[i]], act_ge[0]])
                for i in range(deg):
                    for j in range(i + 1, deg):
                        clauses.append([-s[t][v], a[v], -a[nb[i]], -a[nb[j]], act_ge[1]])
                for i in range(deg):
                    for j in range(i + 1, deg):
                        for k in range(j + 1, deg):
                            clauses.append([-s[t][v], a[v], -a[nb[i]], -a[nb[j]], -a[nb[k]], act_ge[2]])
                if deg == 4:
                    clauses.append([-s[t][v], a[v], -a[nb[0]], -a[nb[1]], -a[nb[2]], -a[nb[3]], act_ge[3]])
            for u in range(v_cnt):
                for w in nbrs[u]:
                    if u < w:
                        l_pp = alloc_one()
                        clauses.append([-p[u], -p[w], l_pp])
                        loss_lits.append(l_pp)
    for v in range(v_cnt):
        clauses.append([b[horizon][v]])
    d2_set = set(canonical_d2_pairs(m, n))
    if horizon >= 2 and v_cnt > horizon:
        for u in range(v_cnt):
            for v in range(v_cnt):
                if (u, v) not in d2_set:
                    clauses.append([-s[1][u], -s[2][v]])
    slack = 2 * horizon - (m + n)
    if horizon >= 3 and v_cnt > horizon:
        top = add_sinz_atmost(loss_lits, slack, top, clauses)
    return top, clauses, slack


def verify_pure_rup_lrat_stdlib(nvars: int, clauses: List[List[int]], lrat_bytes: bytes) -> Dict[str, Any]:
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
            require(hid > 0, f"Negative RAT hint {hid} forbidden")
            if conflict:
                continue
            cl = table.get(hid)
            require(cl is not None, f"Missing hint {hid}")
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
                raise RuntimeError(f"Non-unit hint {hid} at {cid}")
        require(conflict, f"RUP conflict not reached at {cid}")
        table[cid] = lits
        if len(lits) == 0:
            derived_empty = True
    require(derived_empty, "Empty clause not derived")
    return {"add_steps": add_steps, "del_steps": del_steps, "rat_steps": 0, "derived_empty": True}


def get_cpp_checker() -> Optional[Path]:
    if not shutil.which("g++"):
        return None
    cache_dir = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
    bin_p = cache_dir / "k4_saat19_b2_lrat_chk"
    if not bin_p.is_file():
        src_p = cache_dir / "k4_saat19_b2_lrat_chk.cpp"
        src_p.write_text(CPP_LRAT_SRC, encoding="utf-8")
        subprocess.run(["g++", "-O2", "-std=c++17", str(src_p), "-o", str(bin_p)], check=True)
    return bin_p


def verify_all(write_manifest: bool = True) -> Dict[str, Any]:
    t0 = time.time()
    raw_self = HERE.read_bytes()
    require(36 not in raw_self, "Forbidden ASCII-36 byte in verifier")
    tree = ast.parse(raw_self.decode("utf-8"))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "Forbidden ast.Assert in verifier")

    wit_out: List[Dict[str, Any]] = []
    for name, m, n, target_t, status, seeds in WITNESS_SPECS:
        require(len(seeds) == target_t, f"{name}: seed count mismatch")
        require(len(set(seeds)) == len(seeds), f"{name}: duplicate seeds")
        c1, tr1 = sim_adj_matrix_ov2(m, n, seeds)
        c2, tr2 = sim_bitboard(m, n, seeds)
        c3, slack, tr3 = sim_4cut_lyapunov(m, n, seeds)
        c_prev, _ = sim_bitboard(m, n, seeds[:-1])
        require(c1 == m * n and c2 == m * n and c3 == m * n, f"{name}: incomplete burn")
        require(c_prev < m * n, f"{name}: T-1 prefix already burned all vertices")
        require(tr1 == tr2 == tr3, f"{name}: 3-engine trace mismatch")
        wit_out.append({
            "grid": name, "m": m, "n": n, "vertices": m * n, "T": target_t,
            "slack_2T_minus_m_plus_n": slack, "status": status,
            "burned_at_T_minus_1": c_prev, "seeds": [list(p) for p in seeds],
        })

    cpp_bin = get_cpp_checker()
    lrat_out: List[Dict[str, Any]] = []
    tot_rup = 0
    py_crosschecked = 0
    for m, n, horizon, exp_rup in LRAT_SPECS:
        stem = f"b2_p{m}xp{n}_t{horizon}_4cut_d2"
        cnf_gz = CERTS_DIR / f"{stem}.cnf.gz"
        lrat_gz = CERTS_DIR / f"{stem}.lrat.gz"
        require(cnf_gz.is_file() and lrat_gz.is_file(), f"Missing certificate files for {stem}")
        nv, cls, slk = build_4cut_early_trigger_cnf(m, n, horizon)
        gen_cnf = (f"p cnf {nv} {len(cls)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls) + "\n").encode("ascii")
        disk_cnf = gzip.decompress(cnf_gz.read_bytes())
        require(gen_cnf == disk_cnf, f"Reconstructed CNF mismatch on {stem}")
        if cpp_bin is not None:
            r = subprocess.run([str(cpp_bin), str(cnf_gz), str(lrat_gz)], capture_output=True, text=True, check=True)
            rep = json.loads(r.stdout)
            if exp_rup <= 2000:
                rep_py = verify_pure_rup_lrat_stdlib(nv, cls, gzip.decompress(lrat_gz.read_bytes()))
                require(rep_py == rep, f"C++ vs Python LRAT mismatch on {stem}")
                py_crosschecked += 1
        else:
            rep = verify_pure_rup_lrat_stdlib(nv, cls, gzip.decompress(lrat_gz.read_bytes()))
            py_crosschecked += 1
        require(rep["add_steps"] == exp_rup and rep["rat_steps"] == 0 and rep["derived_empty"], f"LRAT mismatch on {stem}")
        tot_rup += int(rep["add_steps"])
        lrat_out.append({
            "stem": stem, "grid": f"P_{m}xP_{n}", "T_unsat": horizon, "slack": slk,
            "vars": nv, "clauses": len(cls),
            "cnf_gz_sha256": hashlib.sha256(cnf_gz.read_bytes()).hexdigest(),
            "lrat_gz_sha256": hashlib.sha256(lrat_gz.read_bytes()).hexdigest(),
            **rep,
        })

    report: Dict[str, Any] = {
        "schema": "alplab.konu4.b2_r34_n21_24_and_diag25_saat19.v1",
        "date": "2026-12-09",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "parent_bulgu_id": "BLG-FD9E1D97",
        "verifier": {"path": str(HERE), "bytes": len(raw_self), "sha256": hashlib.sha256(raw_self).hexdigest()},
        "new_exact_closures": {
            "P_3xP_21": 14, "P_3xP_22": 15, "P_3xP_23": 15, "P_3xP_24": 16,
            "P_4xP_21": 15, "P_4xP_22": 16, "P_4xP_23": 16, "P_4xP_24": 17,
            "P_5xP_21": 16,
        },
        "new_diag25_lower_bounds_ge_15": ["P_6xP_19", "P_7xP_18", "P_8xP_17", "P_9xP_16", "P_10xP_15"],
        "new_upper_bound": {"P_10xP_11": "<= 15 (band [14, 15])"},
        "oeis_audit": {
            "P_3xP_1_to_24": {"terms": "3,4,5,5,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16", "matches": 0, "closed_form_n_ge_4": "floor(n/2) + 4"},
            "P_4xP_1_to_24": {"terms": "3,5,5,6,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,16,17", "matches": 0, "closed_form_n_ge_6": "floor(n/2) + 5"},
        },
        "certificate_totals": {
            "witnesses_3way_verified": len(wit_out),
            "pure_rup_lrat_proofs_verified": len(lrat_out),
            "python_stdlib_lrat_crosschecked": py_crosschecked,
            "total_rup_steps": tot_rup,
            "total_rat_steps": 0,
        },
        "witnesses": wit_out,
        "lrat_unsat": lrat_out,
        "cost_usd": "0.0000 USD",
        "chr36_count": 0,
        "elapsed_s": round(time.time() - t0, 3),
    }
    if write_manifest:
        txt = json.dumps(report, indent=2) + "\n"
        require(chr(36) not in txt, "Forbidden ASCII-36 in JSON manifest")
        try:
            MANIFEST_PATH.write_text(txt, encoding="utf-8")
        except OSError:
            pass
    return report


def main() -> int:
    rep = verify_all(write_manifest=True)
    out = {
        "status": "PASS_B2_R34_N21_24_AND_DIAG25_SAAT19",
        "new_exact_closures": rep["new_exact_closures"],
        "new_diag25_lower_bounds_ge_15": rep["new_diag25_lower_bounds_ge_15"],
        "certificate_totals": rep["certificate_totals"],
        "verifier_sha256": rep["verifier"]["sha256"],
        "elapsed_s": rep["elapsed_s"],
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
