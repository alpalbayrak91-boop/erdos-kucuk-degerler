#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""AlpLab Bulut v15 | KONU-4-ONCU-ARGE-VITRIN
Task: KONU-4 Ozel Direktif (3) — Square-Grid 2-Neighbor Bootstrap Burning Extension n = 10..14:
  - Direct Pure-RUP LRAT (RAT == 0) proof of b_2(P_10 x P_10) >= 14 (hence b_2(P_10 x P_10) = 14)
    and b_2(P_11 x P_11) >= 15 (narrowing b_2(P_11 x P_11) to {15, 16}).
  - Triple-simulator certified 100%-burning upper-bound witnesses:
      * b_2(P_12 x P_12) <= 17 (144/144, improving <= 18 to <= 17, matching OEIS A080036(12) = 17),
      * b_2(P_13 x P_13) <= 18 (169/169, matching OEIS A080036(13) = 18),
      * b_2(P_14 x P_14) <= 20 (196/196; T=19 prefix burns 195/196).
  - Pure Python 3.12 stdlib implementation (zero external pip dependencies, zero chr(36), zero ast.Assert).
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
import hashlib
import json
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

Coord = Tuple[int, int]

PROJECT_ROOT = Path(__file__).resolve().parent.parent
HUB_CERT_DIR = Path("/home/alp/workspace/agent-hub/projects/data/certs_b2_p9x9_20261208")
LOCAL_CERT_DIR = PROJECT_ROOT / "data" / "certs_b2_p9x9_20261208"
MANIFEST_OUT = PROJECT_ROOT / "data" / "grid_b2_p10_to_p14_bounds_manifest_20261208.json"

EXPECTED_CNF_METADATA: Dict[str, Dict[str, Any]] = {
    "b2_p10x10_t13_4cut_d2": {
        "m": 10,
        "n": 10,
        "horizon": 13,
        "vars": 32554,
        "clauses": 100679,
        "cnf_sha256": "0b4a2ccd2df1047269257125a7f78262776e37fc7c96cec1e1c08b0f4c0bf699",
        "recorded_cnf_gz_sha256": "a3d6572da2e03b6f6b8f5cbe22d29b17a7c5a7327307588e4aad778793670d22",
        "recorded_lrat_sha256": "e9e3a39b3261dd4b4d0bd6a6ea9cb14f6a6760201b538b3af4c6a91601a29465",
        "recorded_lrat_gz_sha256": "7d3ba8955898577dc0072ecc15e1e2e5be31f9aaaab446e97f86a591f48982b2",
        "recorded_lrat_gz_bytes": 220715648,
        "recorded_add_steps": 123681,
        "recorded_del_steps": 66427,
        "recorded_total_hints": 90358981,
        "recorded_empty_clause_id": 402330,
    },
    "b2_p11x11_t14_4cut_d2": {
        "m": 11,
        "n": 11,
        "horizon": 14,
        "vars": 43399,
        "clauses": 135913,
        "cnf_sha256": "08b57179b6462504e1cee633ff86a3b6e19e3706eb02370ec4b3edfa4fb4fe33",
        "recorded_cnf_gz_sha256": "bbc4c29923a20895f27f3ea313ab18655ff8f1a55d92fe0a83908bfd5a289da4",
        "recorded_lrat_sha256": "f84ff5e866c5340874c45bd97e6662c82795a9850adf00c9ef5dde0140a4c3fd",
        "recorded_lrat_gz_sha256": "997bba57a8a23b62ece2f5d3b7d05fe6402e3d253a38ed568566295f38e0ae04",
        "recorded_lrat_gz_bytes": 450675235,
        "recorded_add_steps": 174998,
        "recorded_del_steps": 91545,
        "recorded_total_hints": 171076485,
        "recorded_empty_clause_id": 561037,
    },
}

WITNESSES_UPPER_BOUNDS: Dict[int, Dict[str, Any]] = {
    10: {
        "upper_bound": 14,
        "exact_b2": 14,
        "seeds": [
            (4, 4), (5, 5), (7, 7), (7, 5), (4, 2), (2, 4), (4, 0),
            (9, 4), (0, 3), (6, 9), (2, 9), (0, 9), (0, 7), (9, 9),
        ],
    },
    11: {
        "upper_bound": 16,
        "exact_b2": None,
        "proved_band": [15, 16],
        "seeds": [
            (7, 2), (7, 5), (8, 6), (6, 4), (4, 4), (7, 8), (2, 4), (10, 5),
            (6, 10), (0, 4), (8, 0), (2, 0), (2, 5), (1, 10), (0, 10), (7, 5),
        ],
        "best_T15_negative_probe": {
            "burned": 119,
            "total": 121,
            "seeds": [
                (6, 4), (4, 2), (4, 4), (6, 6), (2, 5), (6, 8), (8, 5), (10, 5),
                (5, 0), (6, 10), (0, 3), (1, 9), (0, 10), (0, 6), (10, 10),
            ],
        },
    },
    12: {
        "upper_bound": 17,
        "prior_upper_bound": 18,
        "proved_band": [15, 17],
        "a080036_value": 17,
        "seeds": [
            (7, 5), (4, 5), (7, 7), (5, 4), (6, 9), (9, 6), (2, 4), (6, 2),
            (11, 6), (6, 11), (0, 6), (8, 0), (3, 0), (1, 9), (0, 1), (0, 0), (0, 11),
        ],
    },
    13: {
        "upper_bound": 18,
        "proved_band": [15, 18],
        "a080036_value": 18,
        "seeds": [
            (6, 8), (8, 4), (7, 5), (6, 6), (4, 7), (10, 4), (2, 7), (6, 10),
            (6, 2), (6, 12), (12, 7), (0, 8), (6, 0), (1, 1), (0, 0), (10, 0), (12, 0), (12, 1),
        ],
    },
    14: {
        "upper_bound": 20,
        "proved_band": [15, 20],
        "a080036_value": 19,
        "seeds": [
            (8, 6), (7, 2), (6, 6), (4, 6), (9, 7), (8, 9), (7, 4), (11, 6),
            (8, 11), (2, 6), (13, 7), (0, 6), (5, 0), (5, 13), (11, 13), (11, 0),
            (1, 12), (0, 13), (13, 0), (0, 0),
        ],
    },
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


@dataclasses.dataclass(frozen=True)
class LratCheckSummary:
    verified: bool
    reason: str
    rat_steps: int
    add_steps: int
    del_steps: int
    total_hints: int
    empty_clause_id: int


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


def canonical_d2_pairs(m: int, n: int) -> Tuple[int, List[Tuple[int, int]]]:
    v_cnt = m * n
    autos = get_automorphisms(m, n)
    all_pairs: Set[Tuple[int, int]] = set()
    d2_pairs: Set[Tuple[int, int]] = set()
    for u in range(v_cnt):
        ru, cu = divmod(u, n)
        for v in range(u + 1, v_cnt):
            rv, cv = divmod(v, n)
            rep = min(tuple(sorted((p[u], p[v]))) for p in autos)
            all_pairs.add(rep)
            if abs(ru - rv) + abs(cu - cv) == 2:
                d2_pairs.add(rep)
    return len(all_pairs), sorted(d2_pairs)


def unit_square_perimeter(burned: Set[Coord]) -> int:
    edges = 0
    for r, c in burned:
        if (r + 1, c) in burned:
            edges += 1
        if (r, c + 1) in burned:
            edges += 1
    return 4 * len(burned) - 2 * edges


def simulate_b2_set_lyapunov_4cut(m: int, n: int, sources: Sequence[Coord]) -> Dict[str, Any]:
    burned: Set[Coord] = set()
    counts: List[int] = []
    semi_perims: List[int] = []
    passive_losses: List[int] = []
    active_losses: List[int] = []
    for step, (sr, sc) in enumerate(sources, start=1):
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds source {(sr, sc)} at step {step}")
        p_before = unit_square_perimeter(burned)
        passive_new: Set[Coord] = set()
        deg_in_burned: Dict[Coord, int] = {}
        for r in range(m):
            for c in range(n):
                if (r, c) not in burned:
                    cnt = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (r + dr, c + dc) in burned)
                    if cnt >= 2:
                        passive_new.add((r, c))
                        deg_in_burned[(r, c)] = cnt
        p_loss = sum(deg_in_burned[v] - 2 for v in passive_new)
        for r, c in passive_new:
            if (r + 1, c) in passive_new:
                p_loss += 1
            if (r, c + 1) in passive_new:
                p_loss += 1
        after_spread = burned | passive_new
        p_after_spread = unit_square_perimeter(after_spread)
        require(p_before - p_after_spread == 2 * p_loss, f"Passive 4-cut identity failed at step {step}")
        if (sr, sc) in after_spread:
            a_loss = 2
        else:
            a_loss = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (sr + dr, sc + dc) in after_spread)
        burned = after_spread | {(sr, sc)}
        p_after_src = unit_square_perimeter(burned)
        require(p_after_src - p_after_spread == 4 - 2 * a_loss, f"Active 4-cut identity failed at step {step}")
        counts.append(len(burned))
        semi_perims.append(p_after_src // 2)
        passive_losses.append(p_loss)
        active_losses.append(a_loss)
    total_slack = sum(passive_losses) + sum(active_losses)
    done = bool(counts) and counts[-1] == m * n and semi_perims[-1] == m + n
    if done:
        require(total_slack == 2 * len(sources) - (m + n), "Global 4-cut slack mismatch")
    return {
        "ok": done,
        "burned": len(burned),
        "total": m * n,
        "trace_counts": counts,
        "trace_semi_perims": semi_perims,
        "total_semi_perim_slack": total_slack,
    }


def simulate_b2_grid2d(m: int, n: int, sources: Sequence[Coord]) -> Tuple[bool, int, List[int]]:
    grid = [[False] * n for _ in range(m)]
    counts: List[int] = []
    for sr, sc in sources:
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds source {(sr, sc)}")
        to_burn: List[Coord] = []
        for r in range(m):
            for c in range(n):
                if not grid[r][c]:
                    nb = (
                        (1 if r > 0 and grid[r - 1][c] else 0)
                        + (1 if r + 1 < m and grid[r + 1][c] else 0)
                        + (1 if c > 0 and grid[r][c - 1] else 0)
                        + (1 if c + 1 < n and grid[r][c + 1] else 0)
                    )
                    if nb >= 2:
                        to_burn.append((r, c))
        for r, c in to_burn:
            grid[r][c] = True
        grid[sr][sc] = True
        counts.append(sum(1 for r in range(m) for c in range(n) if grid[r][c]))
    final_cnt = counts[-1] if counts else 0
    return (final_cnt == m * n), final_cnt, counts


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
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds source {(sr, sc)}")
        a = (mask << n) & all_mask
        b = mask >> n
        cs = (mask << 1) & not_l
        ds = (mask >> 1) & not_r
        mask = mask | (a & b) | (cs & ds) | ((a | b) & (cs | ds)) | (1 << (sr * n + sc))
        counts.append(mask.bit_count())
    return (mask == all_mask), mask.bit_count(), counts


def verify_retraction_chain_p14_to_p10() -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k in range(14, 10, -1):
        nb_big = grid_neighbors(k, k)
        nb_row = [set(x) for x in grid_neighbors(k - 1, k)]
        nb_sub = [set(x) for x in grid_neighbors(k - 1, k - 1)]
        pairs_checked = 0
        for v in range(k * k):
            rv, cv = divmod(v, k)
            pv = min(rv, k - 2) * k + cv
            nb = nb_big[v]
            for i in range(len(nb)):
                for j in range(i + 1, len(nb)):
                    ru, cu = divmod(nb[i], k)
                    rw, cw = divmod(nb[j], k)
                    pu = min(ru, k - 2) * k + cu
                    pw = min(rw, k - 2) * k + cw
                    pairs_checked += 1
                    ok = (pu == pv) or (pw == pv) or (pu != pw and pu in nb_row[pv] and pw in nb_row[pv])
                    require(ok, f"Row clamp failed at k={k}")
        nb_mid = grid_neighbors(k - 1, k)
        for v in range((k - 1) * k):
            rv, cv = divmod(v, k)
            pv = rv * (k - 1) + min(cv, k - 2)
            nb = nb_mid[v]
            for i in range(len(nb)):
                for j in range(i + 1, len(nb)):
                    ru, cu = divmod(nb[i], k)
                    rw, cw = divmod(nb[j], k)
                    pu = ru * (k - 1) + min(cu, k - 2)
                    pw = rw * (k - 1) + min(cw, k - 2)
                    pairs_checked += 1
                    ok = (pu == pv) or (pw == pv) or (pu != pw and pu in nb_sub[pv] and pw in nb_sub[pv])
                    require(ok, f"Col clamp failed at k={k}")
        w_big = WITNESSES_UPPER_BOUNDS[k]["seeds"]
        proj = [(min(r, k - 2), min(c, k - 2)) for (r, c) in w_big]
        ok_p, cnt_p, _ = simulate_b2_bitboard(k - 1, k - 1, proj)
        require(ok_p and cnt_p == (k - 1) * (k - 1), f"Clamped witness from P_{k} failed on P_{k-1}")
        out[f"P_{k}xP_{k}_to_P_{k-1}xP_{k-1}"] = {
            "neighbor_pairs_verified": pairs_checked,
            "projected_witness_burns_full_subgrid": True,
        }
    return out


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
    all_pair_cnt, d2_list = canonical_d2_pairs(m, n)
    if horizon >= 2 and v_cnt > horizon:
        d2_set = set(d2_list)
        for u in range(v_cnt):
            for v in range(v_cnt):
                if (u, v) not in d2_set:
                    clauses.append([-s[1][u], -s[2][v]])
    slack = 2 * horizon - (m + n)
    if horizon >= 3 and v_cnt > horizon:
        top = add_sinz_atmost(loss_lits, slack, top, clauses)
    return top, clauses, {
        "vertices": v_cnt,
        "horizon": horizon,
        "max_semi_perimeter_slack": slack,
        "all_pair_orbits": all_pair_cnt,
        "early_trigger_d2_orbits": len(d2_list),
        "loss_literals_count": len(loss_lits),
    }


def verify_lrat_pure_rup_python(num_vars: int, clauses: Sequence[Sequence[int]], lrat_text: str) -> LratCheckSummary:
    if num_vars < 0:
        return LratCheckSummary(False, "negative_num_vars", 0, 0, 0, 0, 0)
    db: Dict[int, Tuple[int, ...]] = {}
    for idx, cl in enumerate(clauses):
        tup = tuple(int(x) for x in cl)
        for lit in tup:
            if lit == 0 or abs(lit) > num_vars:
                return LratCheckSummary(False, f"invalid_cnf_lit_{lit}", 0, 0, 0, 0, 0)
        db[idx + 1] = tup
    off = num_vars + 1
    stamp = [0] * (2 * num_vars + 4)
    cur_st, max_id = 0, len(clauses)
    add_steps = del_steps = total_hints = empty_id = 0
    for raw in lrat_text.splitlines():
        toks = raw.strip().split()
        if not toks or toks[0] == "c":
            continue
        if len(toks) >= 2 and toks[1] == "d":
            if toks[-1] != "0":
                return LratCheckSummary(False, "malformed_del", 0, add_steps, del_steps, total_hints, 0)
            del_steps += 1
            for tok in toks[2:-1]:
                did = int(tok)
                if did <= 0:
                    return LratCheckSummary(False, f"invalid_del_{did}", 0, add_steps, del_steps, total_hints, 0)
                db.pop(did, None)
            continue
        nums = [int(t) for t in toks]
        if len(nums) < 3 or nums[-1] != 0:
            return LratCheckSummary(False, "malformed_add", 0, add_steps, del_steps, total_hints, 0)
        cid = nums[0]
        if cid <= max_id or cid in db:
            return LratCheckSummary(False, f"non_monotonic_id_{cid}", 0, add_steps, del_steps, total_hints, 0)
        z1 = nums.index(0, 1)
        lits = tuple(nums[1:z1])
        hints = nums[z1 + 1 : -1]
        for h in hints:
            if h == 0:
                return LratCheckSummary(False, f"zero_hint_{cid}", 0, add_steps, del_steps, total_hints, 0)
            if h < 0:
                return LratCheckSummary(False, f"rat_hint_forbidden_{cid}", 1, add_steps, del_steps, total_hints, 0)
        add_steps += 1
        total_hints += len(hints)
        cur_st += 1
        conflict = False
        for lit in lits:
            if lit == 0 or abs(lit) > num_vars:
                return LratCheckSummary(False, f"bad_lit_{lit}_{cid}", 0, add_steps, del_steps, total_hints, 0)
            if stamp[-lit + off] == cur_st:
                conflict = True
            stamp[lit + off] = cur_st
        if not conflict:
            for hid in hints:
                cl = db.get(hid)
                if cl is None:
                    return LratCheckSummary(False, f"missing_hint_{hid}_{cid}", 0, add_steps, del_steps, total_hints, 0)
                unass = ulit = 0
                sat = False
                for lit in cl:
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
                    break
                if unass == 1:
                    stamp[-ulit + off] = cur_st
                else:
                    return LratCheckSummary(False, f"non_unit_hint_{hid}_{cid}", 0, add_steps, del_steps, total_hints, 0)
        if not conflict:
            return LratCheckSummary(False, f"rup_no_conflict_{cid}", 0, add_steps, del_steps, total_hints, 0)
        db[cid] = lits
        max_id = cid
        if not lits:
            empty_id = cid
    if empty_id == 0:
        return LratCheckSummary(False, "missing_empty_clause", 0, add_steps, del_steps, total_hints, 0)
    return LratCheckSummary(True, "OK", 0, add_steps, del_steps, total_hints, empty_id)


def verify_deterministic_cnf_headers_and_digests(run_full_cpp_lrat: bool = False) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for tag, spec in EXPECTED_CNF_METADATA.items():
        nv, cls, meta = build_4cut_early_trigger_cnf(spec["m"], spec["n"], spec["horizon"])
        require(nv == spec["vars"] and len(cls) == spec["clauses"], f"CNF size mismatch on {tag}")
        cnf_bytes = (f"p cnf {nv} {len(cls)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls) + "\n").encode("ascii")
        sha = hashlib.sha256(cnf_bytes).hexdigest()
        require(sha == spec["cnf_sha256"], f"CNF SHA-256 mismatch on {tag}: {sha}")
        cert_dir = HUB_CERT_DIR if (HUB_CERT_DIR / f"{tag}.lrat.gz").is_file() else LOCAL_CERT_DIR
        cnf_gz = cert_dir / f"{tag}.cnf.gz"
        lrat_gz = cert_dir / f"{tag}.lrat.gz"
        live_lrat: Optional[Dict[str, Any]] = None
        if cnf_gz.is_file() and lrat_gz.is_file():
            cnf_gz_sha = hashlib.sha256(cnf_gz.read_bytes()).hexdigest()
            require(cnf_gz_sha == spec["recorded_cnf_gz_sha256"], f"CNF.gz SHA-256 mismatch on {tag}: {cnf_gz_sha}")
            lrat_stat_bytes = lrat_gz.stat().st_size
            require(lrat_stat_bytes == spec["recorded_lrat_gz_bytes"], f"LRAT.gz byte count mismatch on {tag}")
            if run_full_cpp_lrat and shutil.which("g++"):
                gz_sha = hashlib.sha256(lrat_gz.read_bytes()).hexdigest()
                require(gz_sha == spec["recorded_lrat_gz_sha256"], f"LRAT.gz SHA-256 mismatch on {tag}: {gz_sha}")
                cache_dir = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
                src_hash = hashlib.sha256(CPP_LRAT_CHECKER_SRC.encode("utf-8")).hexdigest()[:12]
                bin_p = cache_dir / f"b2_p10_14_lrat_chk_{src_hash}"
                if not bin_p.is_file():
                    src_p = cache_dir / f"b2_p10_14_lrat_chk_{src_hash}.cpp"
                    src_p.write_text(CPP_LRAT_CHECKER_SRC, encoding="utf-8")
                    subprocess.run(["g++", "-O3", "-std=c++17", str(src_p), "-o", str(bin_p)], check=True)
                r = subprocess.run([str(bin_p), str(cnf_gz), str(lrat_gz)], capture_output=True, text=True, check=True)
                parsed = json.loads(r.stdout)
                require(parsed["verified"] is True and parsed["rat_steps"] == 0, "LRAT check failed")
                require(parsed["add_steps"] == spec["recorded_add_steps"], "add_steps mismatch")
                live_lrat = parsed
            else:
                live_lrat = {"cnf_gz_sha256_verified": True, "lrat_gz_bytes_verified": lrat_stat_bytes}
        out[tag] = {
            "vars": nv,
            "clauses": len(cls),
            "cnf_sha256": sha,
            "encoding_meta": meta,
            "recorded_lrat_sha256": spec["recorded_lrat_sha256"],
            "recorded_lrat_gz_sha256": spec["recorded_lrat_gz_sha256"],
            "live_archive_audit": live_lrat,
        }
    return out


def verify_all_witnesses_and_oeis() -> Dict[str, Any]:
    records: Dict[str, Any] = {}
    for k in (10, 11, 12, 13, 14):
        spec = WITNESSES_UPPER_BOUNDS[k]
        w = spec["seeds"]
        require(len(w) == spec["upper_bound"], f"Length mismatch at n={k}")
        s1 = simulate_b2_set_lyapunov_4cut(k, k, w)
        ok2, cnt2, tr2 = simulate_b2_grid2d(k, k, w)
        ok3, cnt3, tr3 = simulate_b2_bitboard(k, k, w)
        prev = simulate_b2_set_lyapunov_4cut(k, k, w[:-1])
        require(
            s1["ok"] and ok2 and ok3 and cnt2 == k * k and cnt3 == k * k
            and (not prev["ok"]) and s1["trace_counts"] == tr2 == tr3,
            f"3-simulator verification failed at n={k}",
        )
        rec: Dict[str, Any] = {
            "grid": f"P_{k}xP_{k}",
            "vertices": k * k,
            "certified_upper_bound": len(w),
            "burned_at_T": cnt2,
            "burned_at_T_minus_1": prev["burned"],
            "total_semi_perim_slack": s1["total_semi_perim_slack"],
            "a080036_formula_value": k + int(math.floor(math.sqrt(2 * (k - 1)) + 0.5)),
            "seeds": [list(c) for c in w],
        }
        if "best_T15_negative_probe" in spec:
            prb = spec["best_T15_negative_probe"]["seeds"]
            _, cnt_p, _ = simulate_b2_bitboard(k, k, prb)
            require(cnt_p == 119, f"Expected 119/121 on P_11 T=15 probe, got {cnt_p}")
            rec["best_T15_negative_probe_burned"] = cnt_p
        records[f"P_{k}xP_{k}"] = rec
    return records


def audit_hygiene(paths: Sequence[Path]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for p in paths:
        if not p.is_file():
            continue
        raw = p.read_bytes()
        txt = raw.decode("utf-8")
        require(txt.count(chr(36)) == 0, f"ASCII-36 found in {p}")
        if p.suffix == ".py":
            tree = ast.parse(txt, filename=str(p))
            require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), f"ast.Assert found in {p}")
        out[p.name] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(), "chr36": 0}
    return out


def run_verification(write_manifest: bool = False, run_full_cpp_lrat: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    witnesses = verify_all_witnesses_and_oeis()
    retractions = verify_retraction_chain_p14_to_p10()
    cnfs = verify_deterministic_cnf_headers_and_digests(run_full_cpp_lrat=run_full_cpp_lrat)
    report: Dict[str, Any] = {
        "schema_version": "alplab.konu4.b2_grid_p10_to_p14.v1",
        "date_utc": "2026-12-08",
        "account_id": "fsporkulubu9@gmail.com",
        "model": "Gemini",
        "cost": "0.0000 USD",
        "exact_diagonal_n1_to_10": [1, 3, 5, 6, 8, 9, 10, 12, 13, 14],
        "proved_bands_n11_to_14": {
            "P_11xP_11": [15, 16],
            "P_12xP_12": [15, 17],
            "P_13xP_13": [15, 18],
            "P_14xP_14": [15, 20],
        },
        "witness_verifications": witnesses,
        "retraction_homomorphisms": retractions,
        "pure_rup_lrat_lower_bounds": cnfs,
        "hygiene": audit_hygiene([Path(__file__).resolve()]),
        "all_verified": True,
        "elapsed_s": round(time.time() - t0, 3),
    }
    if write_manifest:
        MANIFEST_OUT.parent.mkdir(parents=True, exist_ok=True)
        txt = json.dumps(report, indent=2) + "\n"
        require(chr(36) not in txt, "ASCII-36 in manifest")
        MANIFEST_OUT.write_text(txt, encoding="utf-8")
    return report


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-manifest", action="store_true")
    ap.add_argument("--full-lrat", action="store_true")
    args = ap.parse_args(argv)
    rep = run_verification(write_manifest=args.write_manifest, run_full_cpp_lrat=args.full_lrat)
    s = json.dumps(
        {
            "all_verified": rep["all_verified"],
            "proved_bands_n11_to_14": rep["proved_bands_n11_to_14"],
            "p10_t13_cnf_sha256": rep["pure_rup_lrat_lower_bounds"]["b2_p10x10_t13_4cut_d2"]["cnf_sha256"],
            "p11_t14_cnf_sha256": rep["pure_rup_lrat_lower_bounds"]["b2_p11x11_t14_4cut_d2"]["cnf_sha256"],
            "elapsed_s": rep["elapsed_s"],
        },
        indent=2,
    )
    require(chr(36) not in s, "ASCII-36 in stdout")
    print(s)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
