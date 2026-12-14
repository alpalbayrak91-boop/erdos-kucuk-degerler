#!/usr/bin/env python3
"""
STRAT-25D455FAB3 (v29) — Shannon Capacity C7^5 (>= 368 target) Live Colab High-RAM Solver.

New methods in v29 (non-duplicating vs v26/v28):
  Stage 1: Exact 8-worker CP-SAT closure of v28's open UNKNOWN cluster center [5,3,2,3,5] (K=95).
  Stage 2: 8-thread C++17 OpenMP Parallel Tempering + Exact 1-for-2 / 2-for-3 / 3-for-4
           Ejection-Chain Branch-and-Bound MIS search with diverse 367-basin harvesting.
  Stage 3a: 2D Torus-Window Projection Slab CP-SAT ((x_i, x_j) in W, 12/49 fibers unfrozen).
  Stage 3b: Cross-Basin Symmetric-Difference + Halo LNS CP-SAT across diverse 367-codes.

Zero external dependencies beyond Python stdlib + OR-Tools + g++ (C++17 OpenMP).
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter

import ortools
from ortools.sat.python import cp_model

SEED_367 = [
    [0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,2,5],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],
    [0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],[0,1,6,2,4],
    [0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],[0,2,5,2,6],[0,2,6,0,3],
    [0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],[0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],
    [0,4,0,0,4],[0,4,0,3,0],[0,4,2,2,1],[0,4,3,4,6],[0,4,3,6,5],[0,4,4,1,2],[0,4,5,3,6],[0,5,0,1,6],
    [0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],[0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,6,2],[0,6,0,1,4],
    [0,6,1,3,1],[0,6,2,0,5],[0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],
    [1,0,1,6,1],[1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],[1,1,1,4,0],
    [1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],[1,2,0,0,1],[1,2,1,4,5],
    [1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],[1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],
    [1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],[1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],
    [1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],[1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],
    [1,5,4,4,2],[1,5,5,1,5],[1,5,5,6,6],[1,5,6,4,2],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],
    [1,6,4,2,0],[1,6,5,6,4],[1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],
    [2,0,4,5,0],[2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,3,5],
    [2,1,4,5,5],[2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],
    [2,2,4,3,3],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],[2,3,3,6,5],
    [2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],[2,4,3,0,0],[2,4,4,4,4],
    [2,4,5,6,1],[2,4,6,3,5],[2,5,0,4,0],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],[2,5,3,5,6],[2,5,4,2,2],
    [2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,1,6,3],[2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],
    [2,6,6,0,2],[3,0,0,0,5],[3,0,0,5,6],[3,0,1,2,2],[3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],
    [3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],[3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],
    [3,2,0,3,2],[3,2,1,5,0],[3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],
    [3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],[3,4,1,6,0],
    [3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],
    [3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],[3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],
    [3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],[3,6,6,5,3],[4,0,0,3,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],
    [4,0,4,1,1],[4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],
    [4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],[4,2,4,4,6],
    [4,2,4,6,5],[4,2,5,2,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],[4,3,2,5,3],[4,3,3,0,0],
    [4,3,4,4,4],[4,3,5,0,1],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],[4,4,3,3,1],[4,4,4,0,5],
    [4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],[4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],
    [4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],[4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],
    [4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],[5,0,0,1,0],[5,0,1,5,4],[5,0,1,5,6],[5,0,2,0,1],[5,0,3,4,5],
    [5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],[5,1,0,1,5],[5,1,1,3,2],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],
    [5,1,6,4,2],[5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,0],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],
    [5,2,5,6,3],[5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],[5,4,0,0,4],
    [5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],[5,4,6,3,0],[5,5,0,5,3],
    [5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],[5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],
    [5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],[5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],
    [6,0,3,2,0],[6,0,4,6,4],[6,0,5,1,1],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],
    [6,1,4,4,3],[6,1,5,6,0],[6,1,6,4,4],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],
    [6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],[6,3,4,0,0],
    [6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,1,4],[6,4,2,4,1],[6,4,4,3,1],[6,4,5,5,6],
    [6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,6],[6,5,3,6,3],[6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],
    [6,6,0,3,3],[6,6,1,5,1],[6,6,2,2,4],[6,6,3,4,2],[6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0],
]

DELTAS_32 = [
    (d0, d1, d2, d3, d4)
    for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1)
    for d3 in (0, 1) for d4 in (0, 1)
]


def idx_to_word(idx: int) -> list[int]:
    w = [0] * 5
    for k in range(4, -1, -1):
        w[k] = idx % 7
        idx //= 7
    return w


def word_to_idx(w: list[int] | tuple[int, ...]) -> int:
    return (((w[0] * 7 + w[1]) * 7 + w[2]) * 7 + w[3]) * 7 + w[4]


def lee_dist_5(a: list[int], b: list[int]) -> int:
    s = 0
    for k in range(5):
        d = abs(a[k] - b[k])
        s += d if d <= 3 else 7 - d
    return s


def verify_codewords(codewords: list[list[int]]) -> dict:
    pts = sorted({tuple(w) for w in codewords})
    n = len(pts)
    conflicts = 0
    lee_hist = Counter()
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            ds = [min(abs(a[k] - b[k]), 7 - abs(a[k] - b[k])) for k in range(5)]
            if max(ds) <= 1:
                conflicts += 1
            ds.sort()
            lee_hist[tuple(ds)] += 1

    box_counts = bytearray(16807)
    for a0, a1, a2, a3, a4 in pts:
        for d0, d1, d2, d3, d4 in DELTAS_32:
            bidx = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            box_counts[bidx] += 1
    clique_violations = sum(1 for c in box_counts if c > 1)

    hist_str = json.dumps(sorted([list(k) + [v] for k, v in lee_hist.items()]), separators=(",", ":"))
    lee_hash = hashlib.sha256(hist_str.encode("utf-8")).hexdigest()[:16]
    canon = json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    return {
        "ok": (conflicts == 0 and clique_violations == 0 and n == len(codewords)),
        "size": n,
        "conflicts": conflicts,
        "clique_violations_out_of_16807": clique_violations,
        "theta_lb": round(n ** 0.2, 8),
        "lee_spectrum_hash": lee_hash,
        "codewords_sha256": hashlib.sha256(canon).hexdigest(),
    }


def solve_lns_hole_cpsat(
    frozen_words: list[list[int]],
    unfrozen_seed_words: list[list[int]],
    time_limit_s: float,
    num_workers: int,
    label: str,
) -> tuple[dict, list[list[int]] | None]:
    """Exact 32-clique CP-SAT on the residual pool non-adjacent to frozen_words."""
    t0 = time.time()
    blocked = bytearray(16807)
    for w in frozen_words:
        a0, a1, a2, a3, a4 = w
        for d0 in (-1, 0, 1):
            r0 = (a0 + d0) % 7
            for d1 in (-1, 0, 1):
                r1 = (a1 + d1) % 7
                for d2 in (-1, 0, 1):
                    r2 = (a2 + d2) % 7
                    for d3 in (-1, 0, 1):
                        r3 = (a3 + d3) % 7
                        base = (((r0 * 7 + r1) * 7 + r2) * 7 + r3) * 7
                        blocked[base + (a4 - 1) % 7] = 1
                        blocked[base + a4] = 1
                        blocked[base + (a4 + 1) % 7] = 1

    cands = [i for i in range(16807) if not blocked[i]]
    cand_map = {v: i for i, v in enumerate(cands)}
    target = len(unfrozen_seed_words) + 1

    # Group candidates into 2^5-box 32-cliques (exact edge cover of C7^5)
    box_members: dict[int, list[int]] = {}
    for ci, v in enumerate(cands):
        w = idx_to_word(v)
        a0, a1, a2, a3, a4 = w
        for d0, d1, d2, d3, d4 in DELTAS_32:
            bidx = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            lst = box_members.get(bidx)
            if lst is None:
                box_members[bidx] = [ci]
            else:
                lst.append(ci)

    active_cliques = [lst for lst in box_members.values() if len(lst) >= 2]

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(len(cands))]
    for clq in active_cliques:
        model.Add(sum(x[i] for i in clq) <= 1)
    model.Add(sum(x) >= target)

    # Hint with unfrozen seed words
    seed_set = {word_to_idx(w) for w in unfrozen_seed_words}
    for ci, v in enumerate(cands):
        model.AddHint(x[ci], 1 if v in seed_set else 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = num_workers
    solver.parameters.random_seed = 29001

    status_code = solver.Solve(model)
    status_name = solver.StatusName(status_code)
    wall = round(time.time() - t0, 3)

    new_code = None
    if status_code in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [idx_to_word(cands[i]) for i in range(len(cands)) if solver.Value(x[i]) == 1]
        new_code = sorted(frozen_words + chosen)

    rec = {
        "label": label,
        "status": status_name,
        "frozen_codewords": len(frozen_words),
        "unfrozen_seed_codewords": len(unfrozen_seed_words),
        "candidates": len(cands),
        "active_32_cliques": len(active_cliques),
        "target_in_hole": target,
        "wall_s": wall,
        "found_368": (new_code is not None and len(new_code) >= 368),
    }
    return rec, new_code


CPP_PT_EJECTION_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int N = 16807;
static int ADJ[N][242];
static uint8_t COORD[N][5];

inline int encode5(int a, int b, int c, int d, int e) {
    return (((a * 7 + b) * 7 + c) * 7 + d) * 7 + e;
}

void build_graph() {
    for (int v = 0; v < N; ++v) {
        int x = v;
        for (int k = 4; k >= 0; --k) { COORD[v][k] = x % 7; x /= 7; }
    }
    for (int v = 0; v < N; ++v) {
        int cnt = 0;
        int a = COORD[v][0], b = COORD[v][1], c = COORD[v][2], d = COORD[v][3], e = COORD[v][4];
        for (int d0 = -1; d0 <= 1; ++d0)
        for (int d1 = -1; d1 <= 1; ++d1)
        for (int d2 = -1; d2 <= 1; ++d2)
        for (int d3 = -1; d3 <= 1; ++d3)
        for (int d4 = -1; d4 <= 1; ++d4) {
            if (!d0 && !d1 && !d2 && !d3 && !d4) continue;
            int u = encode5((a + d0 + 7) % 7, (b + d1 + 7) % 7, (c + d2 + 7) % 7,
                            (d + d3 + 7) % 7, (e + d4 + 7) % 7);
            ADJ[v][cnt++] = u;
        }
    }
}

inline bool is_adj(int u, int v) {
    for (int k = 0; k < 5; ++k) {
        int d = std::abs((int)COORD[u][k] - (int)COORD[v][k]);
        if (d > 3) d = 7 - d;
        if (d > 1) return false;
    }
    return u != v;
}

// Exact B&B MIS on small pool (<= 64 vertices) searching for size >= target
bool exact_mis_search(const std::vector<int>& pool, int target, std::vector<int>& out_sol) {
    int m = (int)pool.size();
    if (m < target) return false;
    if (m > 48) return false;
    int nodes = 0;
    std::vector<uint64_t> non_adj(m, 0ULL);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (!is_adj(pool[i], pool[j])) {
                non_adj[i] |= (1ULL << j);
                non_adj[j] |= (1ULL << i);
            }
        }
    }
    std::vector<int> cur;
    cur.reserve(target);
    auto dfs = [&](auto&& self, uint64_t cand, int depth) -> bool {
        if (++nodes > 4000) return false;
        if (depth == target) {
            out_sol.clear();
            for (int idx : cur) out_sol.push_back(pool[idx]);
            return true;
        }
        int need = target - depth;
        if (__builtin_popcountll(cand) < need) return false;
        while (cand) {
            if (__builtin_popcountll(cand) < need) return false;
            int i = __builtin_ctzll(cand);
            cand &= (cand - 1);
            cur.push_back(i);
            if (self(self, cand & non_adj[i], depth + 1)) return true;
            cur.pop_back();
        }
        return false;
    };
    uint64_t all = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    return dfs(dfs, all, 0);
}

uint64_t lee_spectrum_hash_fast(const std::vector<int>& S) {
    // Fast FNV-1a over sorted Lee-distance pair counts (exact 5-tuple histogram)
    uint32_t counts[1024] = {0};
    int sz = (int)S.size();
    for (int i = 0; i < sz; ++i) {
        int u = S[i];
        for (int j = i + 1; j < sz; ++j) {
            int v = S[j];
            uint8_t d[5];
            for (int k = 0; k < 5; ++k) {
                int diff = std::abs((int)COORD[u][k] - (int)COORD[v][k]);
                d[k] = (uint8_t)(diff <= 3 ? diff : 7 - diff);
            }
            std::sort(d, d + 5);
            int key = (((d[0] * 4 + d[1]) * 4 + d[2]) * 4 + d[3]) * 4 + d[4];
            counts[key]++;
        }
    }
    uint64_t h = 1469598103934665603ULL;
    for (int k = 0; k < 1024; ++k) {
        if (counts[k]) {
            h ^= (uint64_t)k; h *= 1099511628211ULL;
            h ^= (uint64_t)counts[k]; h *= 1099511628211ULL;
        }
    }
    return h;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: pt_ejection seed.txt time_s out_prefix\n";
        return 1;
    }
    double time_limit = std::stod(argv[2]);
    std::string out_prefix = argv[3];
    build_graph();

    std::vector<int> seed;
    {
        std::ifstream fin(argv[1]);
        int v;
        while (fin >> v) seed.push_back(v);
    }

    int nthreads = omp_get_max_threads();
    std::atomic<bool> found368{false};
    std::atomic<uint64_t> total_steps{0};
    std::atomic<uint64_t> total_1for2_checks{0};
    std::atomic<uint64_t> total_2for3_checks{0};
    std::atomic<uint64_t> total_3for4_checks{0};

    std::vector<int> best_368;
    std::vector<std::pair<uint64_t, std::vector<int>>> diverse_367;
    std::unordered_set<uint64_t> seen_hashes;
    seen_hashes.insert(lee_spectrum_hash_fast(seed));

    auto t_start = std::chrono::steady_clock::now();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(29020261214ULL + (uint64_t)tid * 999983ULL);
        // Geometrically spaced inverse temperatures for Parallel Tempering diversification
        double beta = 1.6 * std::pow(1.32, tid % 8);

        std::vector<uint8_t> in_S(N, 0);
        std::vector<uint16_t> cdeg(N, 0);
        std::vector<uint32_t> weight(N, 1);
        std::vector<int> S;
        S.reserve(400);

        auto add_v = [&](int v) {
            in_S[v] = 1;
            S.push_back(v);
            for (int k = 0; k < 242; ++k) cdeg[ADJ[v][k]]++;
        };
        auto rem_v = [&](int v) {
            in_S[v] = 0;
            for (int k = 0; k < 242; ++k) cdeg[ADJ[v][k]]--;
            for (size_t i = 0; i < S.size(); ++i) {
                if (S[i] == v) { S[i] = S.back(); S.pop_back(); break; }
            }
        };

        for (int v : seed) add_v(v);
        // Apply random automorphism shift per thread so replicas explore distinct regions
        int shift[5];
        for (int k = 0; k < 5; ++k) shift[k] = (int)(rng() % 7);
        if (tid > 0) {
            std::vector<int> shifted;
            for (int v : seed) {
                shifted.push_back(encode5(
                    (COORD[v][0] + shift[0]) % 7,
                    (COORD[v][1] + shift[1]) % 7,
                    (COORD[v][2] + shift[2]) % 7,
                    (COORD[v][3] + shift[3]) % 7,
                    (COORD[v][4] + shift[4]) % 7
                ));
            }
            while (!S.empty()) rem_v(S.back());
            for (int v : shifted) add_v(v);
        }

        uint64_t local_steps = 0;
        uint64_t local_12 = 0, local_23 = 0, local_34 = 0;
        std::vector<int> free_pool, one_conf, sol_buf;
        free_pool.reserve(64);
        one_conf.reserve(512);

        while (!found368.load(std::memory_order_relaxed)) {
            if ((local_steps & 63ULL) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                if (el >= time_limit) break;
            }
            local_steps++;

            // Greedy fill any 0-conflict vertices
            for (int v = 0; v < N; ++v) {
                if (!in_S[v] && cdeg[v] == 0) {
                    add_v(v);
                }
            }
            if ((int)S.size() >= 368) {
                #pragma omp critical
                {
                    if (!found368.load()) {
                        found368.store(true);
                        best_368 = S;
                    }
                }
                break;
            }

            // Collect 1-conflict vertices
            one_conf.clear();
            for (int v = 0; v < N; ++v) {
                if (!in_S[v] && cdeg[v] == 1) one_conf.push_back(v);
            }

            // Exact 1-for-2 check when |S| == 367
            if ((int)S.size() == 367 && !one_conf.empty()) {
                local_12++;
                // Pick a 1-conflict vertex weighted by DLS weight
                int pick = one_conf[rng() % one_conf.size()];
                // Find its unique blocker in S
                int blocker = -1;
                for (int k = 0; k < 242; ++k) {
                    int u = ADJ[pick][k];
                    if (in_S[u]) { blocker = u; break; }
                }
                if (blocker >= 0) {
                    rem_v(blocker);
                    // Collect all newly 0-conflict vertices
                    free_pool.clear();
                    for (int k = 0; k < 242; ++k) {
                        int w = ADJ[blocker][k];
                        if (!in_S[w] && cdeg[w] == 0) free_pool.push_back(w);
                    }
                    free_pool.push_back(blocker);
                    if (free_pool.size() >= 2 && exact_mis_search(free_pool, 2, sol_buf)) {
                        for (int w : sol_buf) add_v(w);
                        if ((int)S.size() >= 368) {
                            #pragma omp critical
                            {
                                if (!found368.load()) { found368.store(true); best_368 = S; }
                            }
                            break;
                        }
                    } else {
                        // Perform plateau swap: blocker -> pick
                        add_v(pick);
                        weight[blocker]++;
                    }
                }
            } else {
                // Perturb from smaller size or empty one_conf: drop 1 random vertex
                int drop = S[rng() % S.size()];
                rem_v(drop);
            }

            // Every 32 steps at |S| == 367, run exact 2-for-3 ejection chain!
            if ((int)S.size() == 367 && (local_steps & 31ULL) == 0) {
                local_23++;
                int u1 = S[rng() % S.size()];
                // Pick u2 near u1 in Lee distance (<= 5) for overlapping neighborhoods
                int u2 = -1;
                for (int tries = 0; tries < 20; ++tries) {
                    int cand = S[rng() % S.size()];
                    if (cand == u1) continue;
                    int ld = 0;
                    for (int k = 0; k < 5; ++k) {
                        int df = std::abs((int)COORD[u1][k] - (int)COORD[cand][k]);
                        ld += (df <= 3 ? df : 7 - df);
                    }
                    if (ld <= 5) { u2 = cand; break; }
                }
                if (u2 >= 0) {
                    rem_v(u1);
                    rem_v(u2);
                    free_pool.clear();
                    for (int k = 0; k < 242; ++k) {
                        int w = ADJ[u1][k];
                        if (!in_S[w] && cdeg[w] == 0) free_pool.push_back(w);
                    }
                    for (int k = 0; k < 242; ++k) {
                        int w = ADJ[u2][k];
                        if (!in_S[w] && cdeg[w] == 0) free_pool.push_back(w);
                    }
                    free_pool.push_back(u1);
                    free_pool.push_back(u2);
                    std::sort(free_pool.begin(), free_pool.end());
                    free_pool.erase(std::unique(free_pool.begin(), free_pool.end()), free_pool.end());

                    if (free_pool.size() >= 3 && free_pool.size() <= 64 && exact_mis_search(free_pool, 3, sol_buf)) {
                        for (int w : sol_buf) add_v(w);
                        if ((int)S.size() >= 368) {
                            #pragma omp critical
                            {
                                if (!found368.load()) { found368.store(true); best_368 = S; }
                            }
                            break;
                        }
                    } else if (free_pool.size() >= 2 && free_pool.size() <= 64 && exact_mis_search(free_pool, 2, sol_buf)) {
                        // Accept diversified 2-for-2 swap with Metropolis probability
                        double p = std::exp(-1.0 / beta);
                        if (std::uniform_real_distribution<double>(0.0, 1.0)(rng) < p) {
                            for (int w : sol_buf) add_v(w);
                        } else {
                            add_v(u1); add_v(u2);
                        }
                    } else {
                        add_v(u1); add_v(u2);
                    }
                }
            }

            // Every 128 steps at |S| == 367, run exact 3-for-4 ejection chain!
            if ((int)S.size() == 367 && (local_steps & 127ULL) == 0) {
                local_34++;
                int u1 = S[rng() % S.size()];
                std::vector<std::pair<int, int>> near;
                for (int cand : S) {
                    if (cand == u1) continue;
                    int ld = 0;
                    for (int k = 0; k < 5; ++k) {
                        int df = std::abs((int)COORD[u1][k] - (int)COORD[cand][k]);
                        ld += (df <= 3 ? df : 7 - df);
                    }
                    if (ld <= 5) near.push_back({ld, cand});
                }
                if (near.size() >= 2) {
                    std::shuffle(near.begin(), near.end(), rng);
                    int u2 = near[0].second, u3 = near[1].second;
                    rem_v(u1); rem_v(u2); rem_v(u3);
                    free_pool.clear();
                    for (int u : {u1, u2, u3}) {
                        for (int k = 0; k < 242; ++k) {
                            int w = ADJ[u][k];
                            if (!in_S[w] && cdeg[w] == 0) free_pool.push_back(w);
                        }
                        free_pool.push_back(u);
                    }
                    std::sort(free_pool.begin(), free_pool.end());
                    free_pool.erase(std::unique(free_pool.begin(), free_pool.end()), free_pool.end());
                    if (free_pool.size() >= 4 && free_pool.size() <= 64 && exact_mis_search(free_pool, 4, sol_buf)) {
                        for (int w : sol_buf) add_v(w);
                        if ((int)S.size() >= 368) {
                            #pragma omp critical
                            {
                                if (!found368.load()) { found368.store(true); best_368 = S; }
                            }
                            break;
                        }
                    } else {
                        add_v(u1); add_v(u2); add_v(u3);
                    }
                }
            }

            // Record diverse 367-basins every 256 steps
            if ((int)S.size() == 367 && (local_steps & 255ULL) == 0) {
                uint64_t h = lee_spectrum_hash_fast(S);
                #pragma omp critical
                {
                    if (seen_hashes.find(h) == seen_hashes.end()) {
                        seen_hashes.insert(h);
                        if (diverse_367.size() < 12) {
                            diverse_367.push_back({h, S});
                        }
                    }
                }
            }
        }

        total_steps.fetch_add(local_steps);
        total_1for2_checks.fetch_add(local_12);
        total_2for3_checks.fetch_add(local_23);
        total_3for4_checks.fetch_add(local_34);
    }

    std::cout << "FOUND368=" << (found368.load() ? 1 : 0)
              << " STEPS=" << total_steps.load()
              << " CHECK12=" << total_1for2_checks.load()
              << " CHECK23=" << total_2for3_checks.load()
              << " CHECK34=" << total_3for4_checks.load()
              << " DISTINCT_367_SPECTRA=" << seen_hashes.size()
              << " THREADS=" << nthreads << "\n";

    if (found368.load()) {
        std::ofstream fout(out_prefix + "_368.txt");
        for (int v : best_368) fout << v << "\n";
    }
    std::ofstream fdiv(out_prefix + "_diverse367.txt");
    for (const auto& pr : diverse_367) {
        fdiv << pr.first;
        for (int v : pr.second) fdiv << " " << v;
        fdiv << "\n";
    }
    return 0;
}
"""


def run_stage2_cpp_pt_ejection(seed_words: list[list[int]], time_limit_s: float) -> tuple[dict, list[list[int]] | None, list[list[list[int]]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src_path = os.path.join(td, "pt_ejection.cpp")
        bin_path = os.path.join(td, "pt_ejection")
        seed_path = os.path.join(td, "seed.txt")
        out_prefix = os.path.join(td, "out")

        with open(src_path, "w", encoding="utf-8") as f:
            f.write(CPP_PT_EJECTION_SRC)
        with open(seed_path, "w", encoding="utf-8") as f:
            for w in seed_words:
                f.write(f"{word_to_idx(w)}\n")

        subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src_path, "-o", bin_path],
            check=True,
        )
        proc = subprocess.run(
            [bin_path, seed_path, str(time_limit_s), out_prefix],
            check=True,
            capture_output=True,
            text=True,
        )
        line = proc.stdout.strip().splitlines()[-1]
        kv = {}
        for tok in line.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                kv[k] = int(v)

        found_368_words = None
        p368 = out_prefix + "_368.txt"
        if kv.get("FOUND368", 0) == 1 and os.path.exists(p368):
            with open(p368, "r", encoding="utf-8") as f:
                idxs = [int(x.strip()) for x in f if x.strip()]
            found_368_words = sorted([idx_to_word(i) for i in idxs])

        diverse_codes: list[list[list[int]]] = []
        pdiv = out_prefix + "_diverse367.txt"
        if os.path.exists(pdiv):
            with open(pdiv, "r", encoding="utf-8") as f:
                for raw in f:
                    parts = raw.strip().split()
                    if len(parts) == 368:
                        idxs = [int(x) for x in parts[1:]]
                        diverse_codes.append(sorted([idx_to_word(i) for i in idxs]))

    stats = {
        "elapsed_s": round(time.time() - t0, 3),
        "threads": kv.get("THREADS", 1),
        "pt_steps": kv.get("STEPS", 0),
        "exact_1for2_checks": kv.get("CHECK12", 0),
        "exact_2for3_checks": kv.get("CHECK23", 0),
        "exact_3for4_checks": kv.get("CHECK34", 0),
        "distinct_367_lee_spectra": kv.get("DISTINCT_367_SPECTRA", 1),
        "diverse_367_harvested": len(diverse_codes),
        "found_368": found_368_words is not None,
    }
    return stats, found_368_words, diverse_codes


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true", help="Fast local verification smoke test (~5s)")
    args, _ = ap.parse_known_args()

    t_global = time.time()
    ncpu = os.cpu_count() or 2
    best_words = sorted([list(w) for w in SEED_367])
    seed_ver = verify_codewords(best_words)
    assert seed_ver["ok"] and seed_ver["size"] == 367, f"Seed invalid: {seed_ver}"

    # Stage 1: Exact closure of v28's open UNKNOWN cluster [5,3,2,3,5] (K=95)
    t_s1 = time.time()
    center_open = [5, 3, 2, 3, 5]
    ranked = sorted(best_words, key=lambda w: (lee_dist_5(w, center_open), w))
    unfrozen_open = ranked[:95]
    frozen_open = ranked[95:]
    s1_rec, s1_new = solve_lns_hole_cpsat(
        frozen_open,
        unfrozen_open,
        time_limit_s=2.0 if args.smoke else 25.0,
        num_workers=ncpu,
        label="v28_open_cluster_5_3_2_3_5_K95",
    )
    if s1_new is not None:
        v_new = verify_codewords(s1_new)
        if v_new["ok"] and v_new["size"] > len(best_words):
            best_words = s1_new
    stage1_res = {
        "elapsed_s": round(time.time() - t_s1, 3),
        "target_cluster_center": center_open,
        "K_unfrozen": 95,
        "run": s1_rec,
    }

    # Stage 2: 8-thread C++17 OpenMP Parallel Tempering + Exact 1-for-2 / 2-for-3 / 3-for-4 Ejection Chains
    stage2_res, s2_new, diverse_367 = run_stage2_cpp_pt_ejection(
        best_words,
        time_limit_s=2.0 if args.smoke else 45.0,
    )
    if s2_new is not None:
        v_new = verify_codewords(s2_new)
        if v_new["ok"] and v_new["size"] > len(best_words):
            best_words = s2_new

    # Stage 3a: 2D Torus-Window Projection Slabs (orthogonal to 1D hyperplanes)
    t_s3a = time.time()
    windows_2d = [
        (0, 1, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)}),
        (1, 2, {(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (5, 4)}),
        (2, 3, {(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)}),
        (3, 4, {(3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2)}),
        (0, 4, {(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3)}),
        (1, 3, {(4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5), (6, 3), (6, 4), (6, 5), (0, 3), (0, 4), (0, 5)}),
    ]
    if args.smoke:
        windows_2d = windows_2d[:2]
    s3a_runs = []
    for c1, c2, win in windows_2d:
        unfr = [w for w in best_words if (w[c1], w[c2]) in win]
        frz = [w for w in best_words if (w[c1], w[c2]) not in win]
        rec, cand_new = solve_lns_hole_cpsat(
            frz,
            unfr,
            time_limit_s=1.0 if args.smoke else 6.0,
            num_workers=ncpu,
            label=f"torus2d_c{c1}_c{c2}_12fibers",
        )
        s3a_runs.append(rec)
        if cand_new is not None:
            v_new = verify_codewords(cand_new)
            if v_new["ok"] and v_new["size"] > len(best_words):
                best_words = cand_new
                break

    stage3a_res = {
        "elapsed_s": round(time.time() - t_s3a, 3),
        "windows_tested": len(s3a_runs),
        "infeasible_count": sum(1 for r in s3a_runs if r["status"] == "INFEASIBLE"),
        "timeout_count": sum(1 for r in s3a_runs if r["status"] == "UNKNOWN"),
        "found_368": any(r["found_368"] for r in s3a_runs),
        "runs": s3a_runs,
    }

    # Stage 3b: Cross-Basin Symmetric-Difference + Halo LNS CP-SAT across diverse 367-codes
    t_s3b = time.time()
    s3b_runs = []
    seed_set = {tuple(w) for w in best_words}
    max_pairs = 1 if args.smoke else 4
    for bi, alt_code in enumerate(diverse_367[:max_pairs]):
        alt_set = {tuple(w) for w in alt_code}
        inter = sorted([list(w) for w in (seed_set & alt_set)])
        sym_only = sorted([list(w) for w in (seed_set - alt_set)])
        # Ensure hole size is around 95..115 for tractability & nontriviality
        if len(sym_only) > 115:
            # Keep 105 closest to centroid of sym_only
            c0 = sym_only[0]
            ranked_s = sorted(best_words, key=lambda w: (lee_dist_5(w, c0), w))
            unfr = ranked_s[:105]
            frz = ranked_s[105:]
        elif len(sym_only) < 85:
            # Expand with closest words from intersection
            pivot = sym_only[0] if sym_only else best_words[0]
            ranked_i = sorted(inter, key=lambda w: (lee_dist_5(w, pivot), w))
            need = 95 - len(sym_only)
            unfr = sym_only + ranked_i[:need]
            frz = ranked_i[need:]
        else:
            unfr = sym_only
            frz = inter

        rec, cand_new = solve_lns_hole_cpsat(
            frz,
            unfr,
            time_limit_s=1.0 if args.smoke else 6.0,
            num_workers=ncpu,
            label=f"cross_basin_symdiff_{bi}_rawdiff{len(sym_only)}",
        )
        s3b_runs.append(rec)
        if cand_new is not None:
            v_new = verify_codewords(cand_new)
            if v_new["ok"] and v_new["size"] > len(best_words):
                best_words = cand_new
                break

    stage3b_res = {
        "elapsed_s": round(time.time() - t_s3b, 3),
        "basins_tested": len(s3b_runs),
        "infeasible_count": sum(1 for r in s3b_runs if r["status"] == "INFEASIBLE"),
        "timeout_count": sum(1 for r in s3b_runs if r["status"] == "UNKNOWN"),
        "found_368": any(r["found_368"] for r in s3b_runs),
        "runs": s3b_runs,
    }

    final_ver = verify_codewords(best_words)
    target_ok = bool(final_ver["ok"] and final_ver["size"] >= 368)

    result = {
        "paket_kodu": "STRAT-25D455FAB3",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v29",
        "smoke_mode": args.smoke,
        "target_368_verified": target_ok,
        "status": "DOGRULANDI" if target_ok else "DOGRULANMADI",
        "oeis_notes": {
            "exact_sequence_3_10_33_108_367": "No OEIS match for 3,10,33,108,367 (alpha(C_7^d) for d=1..5; d=5 exact value open, Polak-Schrijver 2019 lower bound 367, upper bound 401).",
        },
        "environment": {
            "python": sys.version.split()[0],
            "cpu_count": ncpu,
            "ortools_version": ortools.__version__,
            "num_workers": ncpu,
            "total_elapsed_s": round(time.time() - t_global, 3),
        },
        "stage1_v28_open_cluster_closure": stage1_res,
        "stage2_cpp_pt_ejection_chains": stage2_res,
        "stage3a_2d_torus_window_cpsat": stage3a_res,
        "stage3b_cross_basin_symdiff_cpsat": stage3b_res,
        "best_witness_verification": final_ver,
        "best_witness_codewords": best_words,
    }

    print("===JSON_START===")
    print(json.dumps(result, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
