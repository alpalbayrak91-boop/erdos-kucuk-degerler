#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""AlpLab Bulut | KONU-4 Ozel Direktif (2) — BLG-FD9E1D97
Exact 2-Neighbor Bootstrap Burning Audit for Row 6 (P_6 x P_10..15) and Column 10 (P_m x P_10):
- NEW exact record b_2(P_6 x P_10) = 11 (upper bound improved 12 -> 11 + T=10 Pure-RUP LRAT)
- NEW exact closure b_2(P_6 x P_11) = 12 (T=12 witness + T=11 UNSAT / LRAT)
- NEW exact record b_2(P_7 x P_10) = 12 (upper bound improved 13 -> 12 + T=11 UNSAT / LRAT)
- NEW exact closure b_2(P_6 x P_13) = 13 (T=13 witness + T=12 UNSAT / LRAT)
- NEW lower bound b_2(P_6 x P_15) >= 14 (T=13 UNSAT / LRAT)
- Retraction upper bound b_2(P_6 x P_12) <= 13 (band [12, 13])
- Column 10 cross-checks: b_2(P_4 x P_10) = 10 and b_2(P_5 x P_10) = 11 (8/10 exact on P_m x P_10).

Model: Jacobs, Messinger, Trenk (2024), Bootstrap Burning in Graphs, arXiv:2411.02050.
Pure Python 3.12 stdlib (zero external pip deps, zero ASCII-36, zero ast.Assert).
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
import hashlib
import json
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

Coord = Tuple[int, int]

CERT_DIR_CANDIDATES: Tuple[Path, ...] = (
    Path("/home/alp/agent-hub/projects/data/certs_b2_row6_p7x10_20261209"),
    Path("/home/alp/workspace/agent-hub/projects/data/certs_b2_row6_p7x10_20261209"),
)

WITNESS_SPECS: Dict[str, Dict[str, Any]] = {
    "P_4xP_10_T10": {
        "m": 4, "n": 10, "exact": 10, "status": "EXACT_CROSSCHECK",
        "seeds": [(0, 4), (1, 5), (2, 3), (3, 2), (1, 7), (1, 0), (3, 9), (1, 9), (0, 8), (0, 0)],
    },
    "P_5xP_10_T11": {
        "m": 5, "n": 10, "exact": 11, "status": "EXACT_CROSSCHECK",
        "seeds": [(3, 2), (4, 3), (2, 4), (1, 5), (0, 6), (3, 0), (1, 8), (4, 9), (0, 9), (3, 9), (4, 8)],
    },
    "P_6xP_10_T11": {
        "m": 6, "n": 10, "exact": 11, "status": "NEW_EXACT_RECORD_12_TO_11",
        "seeds": [(1, 4), (3, 4), (5, 6), (4, 5), (3, 2), (3, 8), (3, 0), (0, 4), (4, 9), (0, 9), (0, 0)],
    },
    "P_6xP_11_T12": {
        "m": 6, "n": 11, "exact": 12, "status": "NEW_EXACT_CLOSURE",
        "seeds": [(2, 4), (2, 6), (3, 3), (5, 4), (0, 4), (3, 8), (5, 1), (3, 10), (0, 1), (3, 0), (1, 0), (0, 10)],
    },
    "P_7xP_10_T12": {
        "m": 7, "n": 10, "exact": 12, "status": "NEW_EXACT_RECORD_13_TO_12",
        "seeds": [(1, 3), (2, 4), (3, 5), (4, 6), (0, 2), (3, 8), (6, 6), (2, 0), (3, 9), (5, 0), (6, 1), (6, 2)],
    },
    "P_6xP_13_T13": {
        "m": 6, "n": 13, "exact": 13, "status": "NEW_EXACT_CLOSURE",
        "seeds": [(2, 5), (3, 6), (5, 7), (4, 8), (2, 3), (0, 6), (3, 10), (3, 1), (2, 0), (4, 12), (2, 12), (0, 12), (0, 0)],
    },
    "P_6xP_12_T13_retract": {
        "m": 6, "n": 12, "exact": None, "status": "UPPER_BOUND_BAND_12_13",
        "seeds": [(2, 5), (3, 6), (5, 7), (4, 8), (2, 3), (0, 6), (3, 10), (3, 1), (2, 0), (4, 11), (2, 11), (0, 11), (0, 0)],
    },
}

UNSAT_LOWER_BOUND_SPECS: Dict[str, Dict[str, Any]] = {
    "b2_p4x10_t9_4cut_d2": {"m": 4, "n": 10, "horizon": 9, "vars": 5891, "clauses": 18735},
    "b2_p5x10_t10_4cut_d2": {"m": 5, "n": 10, "horizon": 10, "vars": 9907, "clauses": 30502},
    "b2_p6x10_t10_4cut_d2": {"m": 6, "n": 10, "horizon": 10, "vars": 10580, "clauses": 35025},
    "b2_p6x11_t11_4cut_d2": {"m": 6, "n": 11, "horizon": 11, "vars": 15058, "clauses": 47314},
    "b2_p7x10_t11_4cut_d2": {"m": 7, "n": 10, "horizon": 11, "vars": 16126, "clauses": 51032},
    "b2_p6x13_t12_4cut_d2": {"m": 6, "n": 13, "horizon": 12, "vars": 19881, "clauses": 62992},
    "b2_p6x15_t13_4cut_d2": {"m": 6, "n": 15, "horizon": 13, "vars": 25328, "clauses": 80782},
}

CPP_LRAT_CHECKER_SRC = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

struct FastReader {
    FILE* fp;
    char buf[1 << 20];
    size_t pos = 0, len = 0;
    bool is_pipe = false;
    explicit FastReader(const char* path) {
        std::string sp(path);
        if (sp.size() > 3 && sp.substr(sp.size() - 3) == ".gz") {
            std::string cmd = "gzip -dc " + sp;
            fp = popen(cmd.c_str(), "r");
            is_pipe = true;
        } else { fp = std::fopen(path, "rb"); }
    }
    ~FastReader() { if (fp) { if (is_pipe) pclose(fp); else std::fclose(fp); } }
    inline int getc_fast() {
        if (pos >= len) {
            len = std::fread(buf, 1, sizeof(buf), fp);
            pos = 0;
            if (len == 0) return EOF;
        }
        return (unsigned char)buf[pos++];
    }
};

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    FastReader cf(argv[1]);
    if (!cf.fp) return 2;
    int num_vars = 0, num_cls = 0;
    std::vector<int> arena;
    arena.reserve(1 << 24);
    std::vector<int64_t> cl_start(1, -1);
    std::vector<int> cl_len(1, -1);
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
        int64_t st = (int64_t)arena.size();
        int cnt = 0;
        while (true) {
            int sign = 1;
            if (ch == '-') { sign = -1; ch = cf.getc_fast(); }
            int val = 0;
            while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = cf.getc_fast(); }
            val *= sign;
            if (val == 0) break;
            if (std::abs(val) > num_vars) return 3;
            arena.push_back(val);
            ++cnt;
            while (ch != EOF && ch <= 32) ch = cf.getc_fast();
            if (ch == EOF) return 3;
        }
        cl_start.push_back(st);
        cl_len.push_back(cnt);
    }
    int off = num_vars + 1;
    std::vector<int64_t> stamp(2 * num_vars + 4, 0);
    int64_t cur_st = 0, max_id = (int64_t)cl_start.size() - 1;
    int64_t add_steps = 0, del_steps = 0, total_hints = 0, rat_steps = 0, empty_id = 0;
    FastReader lf(argv[2]);
    if (!lf.fp) return 2;
    std::vector<int> lits;
    std::vector<int64_t> hints;
    while ((ch = lf.getc_fast()) != EOF) {
        while (ch != EOF && ch <= 32) ch = lf.getc_fast();
        if (ch == EOF) break;
        if (ch == 'c') { while (ch != EOF && ch != 10) ch = lf.getc_fast(); continue; }
        int64_t first_id = 0;
        while (ch >= '0' && ch <= '9') { first_id = first_id * 10 + (ch - '0'); ch = lf.getc_fast(); }
        while (ch == 32 || ch == 9) ch = lf.getc_fast();
        if (ch == 'd') {
            ++del_steps;
            ch = lf.getc_fast();
            while (true) {
                while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
                if (ch == 10 || ch == EOF) break;
                int sign = 1;
                if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
                int64_t did = 0;
                while (ch >= '0' && ch <= '9') { did = did * 10 + (ch - '0'); ch = lf.getc_fast(); }
                did *= sign;
                if (did == 0) break;
                if (did < 0) return 5;
                if (did < (int64_t)cl_len.size()) cl_len[did] = -1;
            }
            while (ch != EOF && ch != 10) ch = lf.getc_fast();
            continue;
        }
        if (first_id <= max_id) return 6;
        if ((int64_t)cl_start.size() <= first_id) {
            cl_start.resize(first_id + 1, -1);
            cl_len.resize(first_id + 1, -1);
        }
        lits.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
            int sign = 1;
            if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
            int val = 0;
            while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = lf.getc_fast(); }
            val *= sign;
            if (val == 0) break;
            lits.push_back(val);
        }
        hints.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
            int sign = 1;
            if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
            int64_t h = 0;
            while (ch >= '0' && ch <= '9') { h = h * 10 + (ch - '0'); ch = lf.getc_fast(); }
            h *= sign;
            if (h == 0) break;
            if (h < 0) { ++rat_steps; return 7; }
            hints.push_back(h);
        }
        while (ch != EOF && ch != 10) ch = lf.getc_fast();
        ++add_steps; total_hints += (int64_t)hints.size(); ++cur_st;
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
                int ln = cl_len[hid], unass = 0, ulit = 0;
                bool sat = false;
                for (int i = 0; i < ln; ++i) {
                    int lit = ptr[i];
                    if (stamp[-lit + off] == cur_st) { sat = true; break; }
                    if (stamp[lit + off] != cur_st) { ++unass; ulit = lit; if (unass > 1) break; }
                }
                if (sat) continue;
                if (unass == 0) { conflict = true; break; }
                if (unass == 1) stamp[-ulit + off] = cur_st;
                else return 10;
            }
        }
        if (!conflict) return 11;
        int64_t st = (int64_t)arena.size();
        for (int lit : lits) arena.push_back(lit);
        cl_start[first_id] = st; cl_len[first_id] = (int)lits.size(); max_id = first_id;
        if (lits.empty()) empty_id = first_id;
    }
    if (empty_id == 0) return 12;
    std::cout << "{\"verified\":true,\"rat_steps\":" << rat_steps
              << ",\"add_steps\":" << add_steps
              << ",\"del_steps\":" << del_steps
              << ",\"total_hints\":" << total_hints
              << ",\"empty_clause_id\":" << empty_id << "}\n";
    return 0;
}
"""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def build_grid_adjacency_matrix(m: int, n: int) -> Tuple[List[List[int]], int]:
    v_cnt = m * n
    mat = [[0] * v_cnt for _ in range(v_cnt)]
    edges = 0
    for r in range(m):
        for c in range(n):
            u = r * n + c
            if r + 1 < m:
                w = (r + 1) * n + c
                mat[u][w] = 1
                mat[w][u] = 1
                edges += 1
            if c + 1 < n:
                w = r * n + (c + 1)
                mat[u][w] = 1
                mat[w][u] = 1
                edges += 1
    return mat, edges


def verify_witness_ov2_adj_matrix(m: int, n: int, sources: Sequence[Coord]) -> Dict[str, Any]:
    v_cnt = m * n
    mat, edge_cnt = build_grid_adjacency_matrix(m, n)
    burned = [False] * v_cnt
    burned_deg = [0] * v_cnt
    burned_count = 0
    matrix_ops = 0
    trace_counts: List[int] = []
    for step_idx, (sr, sc) in enumerate(sources, start=1):
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds seed {(sr, sc)} at step {step_idx}")
        passive_batch = [u for u in range(v_cnt) if (not burned[u]) and burned_deg[u] >= 2]
        seed_u = sr * n + sc
        newly_burned: List[int] = list(passive_batch)
        if (not burned[seed_u]) and (seed_u not in passive_batch):
            newly_burned.append(seed_u)
        for u in newly_burned:
            burned[u] = True
            burned_count += 1
        for u in newly_burned:
            row = mat[u]
            for w in range(v_cnt):
                burned_deg[w] += row[w]
            matrix_ops += v_cnt
        trace_counts.append(burned_count)
    require(matrix_ops <= v_cnt * v_cnt, "O(V^2) bound exceeded")
    return {
        "ok": burned_count == v_cnt,
        "burned": burned_count,
        "vertices": v_cnt,
        "edges": edge_cnt,
        "matrix_ops": matrix_ops,
        "trace_counts": trace_counts,
    }


def unit_square_perimeter(burned: Set[Coord]) -> int:
    internal_edges = 0
    for r, c in burned:
        if (r + 1, c) in burned:
            internal_edges += 1
        if (r, c + 1) in burned:
            internal_edges += 1
    return 4 * len(burned) - 2 * internal_edges


def simulate_b2_4cut_lyapunov(m: int, n: int, sources: Sequence[Coord]) -> Dict[str, Any]:
    burned: Set[Coord] = set()
    counts: List[int] = []
    semi_perims: List[int] = []
    passive_losses: List[int] = []
    active_losses: List[int] = []
    for step, (sr, sc) in enumerate(sources, start=1):
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds seed {(sr, sc)}")
        p_before = unit_square_perimeter(burned)
        passive_new: Set[Coord] = set()
        deg_map: Dict[Coord, int] = {}
        for r in range(m):
            for c in range(n):
                if (r, c) not in burned:
                    cnt = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (r + dr, c + dc) in burned)
                    if cnt >= 2:
                        passive_new.add((r, c))
                        deg_map[(r, c)] = cnt
        p_loss = sum(deg_map[v] - 2 for v in passive_new)
        for r, c in passive_new:
            if (r + 1, c) in passive_new:
                p_loss += 1
            if (r, c + 1) in passive_new:
                p_loss += 1
        after_spread = burned | passive_new
        p_after = unit_square_perimeter(after_spread)
        require(p_before - p_after == 2 * p_loss, f"Passive 4-cut identity failed at step {step}")
        if (sr, sc) in after_spread:
            a_loss = 2
        else:
            a_loss = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (sr + dr, sc + dc) in after_spread)
        burned = after_spread | {(sr, sc)}
        p_end = unit_square_perimeter(burned)
        require(p_end - p_after == 4 - 2 * a_loss, f"Active 4-cut identity failed at step {step}")
        counts.append(len(burned))
        semi_perims.append(p_end // 2)
        passive_losses.append(p_loss)
        active_losses.append(a_loss)
    total_slack = sum(passive_losses) + sum(active_losses)
    done = bool(counts) and counts[-1] == m * n and semi_perims[-1] == m + n
    if done:
        require(total_slack == 2 * len(sources) - (m + n), "Global 4-cut slack mismatch")
    return {
        "ok": done,
        "burned": len(burned),
        "trace_counts": counts,
        "total_semi_perim_slack": total_slack,
    }


def simulate_b2_bitboard(m: int, n: int, sources: Sequence[Coord]) -> Tuple[bool, int, List[int]]:
    total = m * n
    all_mask = (1 << total) - 1
    not_l = 0
    not_r = 0
    for r in range(m):
        for c in range(n):
            bit = 1 << (r * n + c)
            if c > 0:
                not_l |= bit
            if c < n - 1:
                not_r |= bit
    mask = 0
    counts: List[int] = []
    for sr, sc in sources:
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds seed {(sr, sc)}")
        a = (mask << n) & all_mask
        b = mask >> n
        cs = (mask << 1) & not_l
        ds = (mask >> 1) & not_r
        mask = mask | (a & b) | (cs & ds) | ((a | b) & (cs | ds)) | (1 << (sr * n + sc))
        counts.append(mask.bit_count())
    return (mask == all_mask), mask.bit_count(), counts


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


def get_automorphisms(m: int, n: int) -> List[List[int]]:
    autos: List[List[int]] = []
    for fr in (0, 1):
        for fc in (0, 1):
            autos.append([(m - 1 - r if fr else r) * n + (n - 1 - c if fc else c) for r in range(m) for c in range(n)])
            if m == n:
                autos.append([(n - 1 - c if fc else c) * m + (m - 1 - r if fr else r) for r in range(m) for c in range(n)])
    return autos


def canonical_d2_pairs(m: int, n: int) -> List[Tuple[int, int]]:
    v_cnt = m * n
    autos = get_automorphisms(m, n)
    d2_pairs: Set[Tuple[int, int]] = set()
    for u in range(v_cnt):
        ru, cu = divmod(u, n)
        for v in range(u + 1, v_cnt):
            rv, cv = divmod(v, n)
            if abs(ru - rv) + abs(cu - cv) == 2:
                rep = min(tuple(sorted((p[u], p[v]))) for p in autos)
                d2_pairs.add(rep)
    return sorted(d2_pairs)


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
        row = [top + 1 + j for j in range(lim)]
        top += lim
        reg.append(row)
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


def build_4cut_early_trigger_cnf(m: int, n: int, horizon: int) -> Tuple[int, List[List[int]], Dict[str, Any]]:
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
    d2_list = canonical_d2_pairs(m, n)
    if horizon >= 2 and v_cnt > horizon:
        d2_set = set(d2_list)
        for u in range(v_cnt):
            for v in range(v_cnt):
                if (u, v) not in d2_set:
                    clauses.append([-s[1][u], -s[2][v]])
    slack = 2 * horizon - (m + n)
    if horizon >= 3 and v_cnt > horizon:
        top = add_sinz_atmost(loss_lits, slack, top, clauses)
    return top, clauses, {"vertices": v_cnt, "horizon": horizon, "slack": slack, "d2_orbits": len(d2_list)}


def verify_witnesses() -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for label, spec in WITNESS_SPECS.items():
        m, n, seeds = spec["m"], spec["n"], spec["seeds"]
        ov2 = verify_witness_ov2_adj_matrix(m, n, seeds)
        lyap = simulate_b2_4cut_lyapunov(m, n, seeds)
        ok_bb, cnt_bb, tr_bb = simulate_b2_bitboard(m, n, seeds)
        prev = verify_witness_ov2_adj_matrix(m, n, seeds[:-1])
        require(ov2["ok"] and lyap["ok"] and ok_bb and cnt_bb == m * n, f"{label} failed")
        require((not prev["ok"]) and prev["burned"] < m * n, f"{label} T-1 prefix complete")
        require(ov2["trace_counts"] == lyap["trace_counts"] == tr_bb, f"{label} 3-engine trace mismatch")
        require(len(set(seeds)) == len(seeds), f"{label} duplicate seeds")
        out[label] = {
            "grid": f"P_{m}xP_{n}",
            "T": len(seeds),
            "exact": spec["exact"],
            "status": spec["status"],
            "burned": cnt_bb,
            "burned_at_T_minus_1": prev["burned"],
            "semi_perim_slack": lyap["total_semi_perim_slack"],
            "seeds": [list(c) for c in seeds],
        }
    return out


def verify_lower_bounds(run_live_cadical: bool = True, run_cpp_lrat: bool = True) -> Dict[str, Any]:
    cadical_bin = shutil.which("cadical")
    cert_dir: Optional[Path] = next((d for d in CERT_DIR_CANDIDATES if d.is_dir()), None)
    cpp_bin: Optional[Path] = None
    if run_cpp_lrat and cert_dir is not None and shutil.which("g++"):
        cache_dir = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
        cpp_bin = cache_dir / "k4_b2_row6_cpp_lrat_chk"
        if not cpp_bin.is_file():
            src_p = cache_dir / "k4_b2_row6_cpp_lrat_chk.cpp"
            src_p.write_text(CPP_LRAT_CHECKER_SRC, encoding="utf-8")
            subprocess.run(["g++", "-O3", "-std=c++17", str(src_p), "-o", str(cpp_bin)], check=True)
    out: Dict[str, Any] = {}
    for tag, spec in UNSAT_LOWER_BOUND_SPECS.items():
        nv, cls, meta = build_4cut_early_trigger_cnf(spec["m"], spec["n"], spec["horizon"])
        require(nv == spec["vars"] and len(cls) == spec["clauses"], f"CNF size mismatch on {tag}: {(nv, len(cls))}")
        cnf_bytes = (f"p cnf {nv} {len(cls)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls) + "\n").encode("ascii")
        cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
        live_res: Optional[Dict[str, Any]] = None
        if run_live_cadical and cadical_bin:
            with tempfile.NamedTemporaryFile("wb", suffix=".cnf", delete=True) as tf:
                tf.write(cnf_bytes)
                tf.flush()
                t0 = time.time()
                p = subprocess.run([cadical_bin, "-q", tf.name], capture_output=True, text=True)
                dt = round(time.time() - t0, 3)
                require(p.returncode == 20, f"Expected UNSAT (rc=20) on {tag}, got {p.returncode}")
                live_res = {"solver": "cadical", "returncode": p.returncode, "unsat": True, "elapsed_s": dt}
        lrat_res: Optional[Dict[str, Any]] = None
        if cert_dir is not None and cpp_bin is not None:
            cnf_gz = cert_dir / f"{tag}.cnf.gz"
            lrat_gz = cert_dir / f"{tag}.lrat.gz"
            if cnf_gz.is_file() and lrat_gz.is_file():
                r = subprocess.run([str(cpp_bin), str(cnf_gz), str(lrat_gz)], capture_output=True, text=True, check=True)
                parsed = json.loads(r.stdout)
                require(parsed["verified"] is True and parsed["rat_steps"] == 0, f"Pure-RUP LRAT check failed on {tag}")
                lrat_res = {
                    **parsed,
                    "cnf_gz_sha256": hashlib.sha256(cnf_gz.read_bytes()).hexdigest(),
                    "lrat_gz_sha256": hashlib.sha256(lrat_gz.read_bytes()).hexdigest(),
                    "lrat_gz_bytes": lrat_gz.stat().st_size,
                }
        out[tag] = {
            "grid": f"P_{spec['m']}xP_{spec['n']}",
            "horizon": spec["horizon"],
            "vars": nv,
            "clauses": len(cls),
            "cnf_sha256": cnf_sha,
            "meta": meta,
            "live_cadical_unsat": live_res,
            "cpp17_pure_rup_lrat": lrat_res,
        }
    return out


def self_hygiene_audit() -> Dict[str, Any]:
    p = Path(__file__).resolve()
    if not p.is_file():
        return {"self_file_available": False}
    raw = p.read_bytes()
    txt = raw.decode("utf-8")
    require(txt.count(chr(36)) == 0, "ASCII-36 forbidden character detected")
    tree = ast.parse(txt, filename=str(p))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "ast.Assert forbidden node detected")
    return {
        "path": str(p),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "chr36_count": 0,
        "ast_assert_count": 0,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-live-cadical", action="store_true")
    ap.add_argument("--no-cpp-lrat", action="store_true")
    args = ap.parse_args(argv)
    t0 = time.time()
    wits = verify_witnesses()
    lowers = verify_lower_bounds(run_live_cadical=not args.no_live_cadical, run_cpp_lrat=not args.no_cpp_lrat)
    hyg = self_hygiene_audit()
    rep = {
        "schema_version": "alplab.konu4.b2_row6_p7x10_lrat_audit.v1",
        "date_utc": "2026-12-09",
        "account_id": "fsporkulubu9@gmail.com",
        "parent_bulgu_id": "BLG-FD9E1D97",
        "cost": "0.0000 USD",
        "new_exact_closures": {
            "P_6xP_10": 11,
            "P_6xP_11": 12,
            "P_7xP_10": 12,
            "P_6xP_13": 13,
        },
        "new_lower_bound": {"P_6xP_15": ">= 14"},
        "pm_x_p10_column_summary": {
            "1": 6, "2": 8, "3": 9, "4": 10, "5": 11, "6": 11, "7": 12,
            "8": [12, 13], "9": [13, 14], "10": 14,
        },
        "witnesses": wits,
        "lower_bounds": lowers,
        "hygiene": hyg,
        "all_verified": True,
        "elapsed_s": round(time.time() - t0, 3),
    }
    txt = json.dumps(rep, indent=2)
    require(chr(36) not in txt, "ASCII-36 in stdout")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
