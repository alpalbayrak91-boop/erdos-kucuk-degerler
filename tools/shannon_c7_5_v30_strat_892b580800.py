#!/usr/bin/env python3
"""
STRAT-892B580800 (v30): Live Colab Pro/Ultra L4 GPU + C++17 OpenMP + CP-SAT
Search for Shannon Capacity of C_7^{boxtimes 5} (>= 368 codewords).

Novel v30 methods (not tested in v1..v29):
  Stage 1: NVIDIA L4 CUDA Batched 5D-Torus 32-Clique Barrier Gradient Ascent
           (exact 5D cyclic 2^5 box-clique incidence B*x via tensor roll-add,
           256 parallel trajectories on GPU, multi-basin rounding + greedy lift).
  Stage 2: Order-2 Central-Inversion Quotient (x <-> -x mod 7, 8403 pair-orbits)
           targeting EVEN-sized centrally symmetric codes (0 fixed points +
           184 pairs = 368 words, disjoint from odd-sized PS codes) via
           C++17 OpenMP Paired-Ejection Tabu.
  Stage 3: Deep 3-Coordinate Modular Linear-Shell CP-SAT LNS (K=118 unfrozen
           codewords, exact 32-clique box constraints) on v29 seed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Tuple

import numpy as np
import ortools
from ortools.sat.python import cp_model

try:
    import torch
except ImportError:
    torch = None

N_VERT = 7 ** 5  # 16807

SEED_367: List[List[int]] = [[0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,2,5],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],[0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],[0,1,6,2,4],[0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],[0,2,5,2,6],[0,2,6,0,3],[0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],[0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],[0,4,0,0,4],[0,4,0,3,0],[0,4,2,2,1],[0,4,3,4,6],[0,4,3,6,5],[0,4,4,1,2],[0,4,5,3,6],[0,5,0,1,6],[0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],[0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,6,2],[0,6,0,1,4],[0,6,1,3,1],[0,6,2,0,5],[0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],[1,0,1,6,1],[1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],[1,1,1,4,0],[1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],[1,2,0,0,1],[1,2,1,4,5],[1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],[1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],[1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],[1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],[1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],[1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],[1,5,4,4,2],[1,5,5,1,5],[1,5,5,6,6],[1,5,6,4,2],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],[1,6,4,2,0],[1,6,5,6,4],[1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],[2,0,4,5,0],[2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,3,5],[2,1,4,5,5],[2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],[2,2,4,3,3],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],[2,3,3,6,5],[2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],[2,4,3,0,0],[2,4,4,4,4],[2,4,5,6,1],[2,4,6,3,5],[2,5,0,4,0],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],[2,5,3,5,6],[2,5,4,2,2],[2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,1,6,3],[2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],[2,6,6,0,2],[3,0,0,0,5],[3,0,0,5,6],[3,0,1,2,2],[3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],[3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],[3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],[3,2,0,3,2],[3,2,1,5,0],[3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],[3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],[3,4,1,6,0],[3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],[3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],[3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],[3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],[3,6,6,5,3],[4,0,0,3,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],[4,0,4,1,1],[4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],[4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],[4,2,4,4,6],[4,2,4,6,5],[4,2,5,2,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],[4,3,2,5,3],[4,3,3,0,0],[4,3,4,4,4],[4,3,5,0,1],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],[4,4,3,3,1],[4,4,4,0,5],[4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],[4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],[4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],[4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],[4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],[5,0,0,1,0],[5,0,1,5,4],[5,0,1,5,6],[5,0,2,0,1],[5,0,3,4,5],[5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],[5,1,0,1,5],[5,1,1,3,2],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],[5,1,6,4,2],[5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,0],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],[5,2,5,6,3],[5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],[5,4,0,0,4],[5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],[5,4,6,3,0],[5,5,0,5,3],[5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],[5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],[5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],[5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],[6,0,3,2,0],[6,0,4,6,4],[6,0,5,1,1],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],[6,1,4,4,3],[6,1,5,6,0],[6,1,6,4,4],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],[6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],[6,3,4,0,0],[6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,1,4],[6,4,2,4,1],[6,4,4,3,1],[6,4,5,5,6],[6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,6],[6,5,3,6,3],[6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],[6,6,0,3,3],[6,6,1,5,1],[6,6,2,2,4],[6,6,3,4,2],[6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0]]


def idx_to_tuple(idx: int) -> Tuple[int, int, int, int, int]:
    c4 = idx % 7; idx //= 7
    c3 = idx % 7; idx //= 7
    c2 = idx % 7; idx //= 7
    c1 = idx % 7; idx //= 7
    c0 = idx % 7
    return (c0, c1, c2, c3, c4)


def tuple_to_idx(t: Tuple[int, int, int, int, int] | List[int]) -> int:
    return (((t[0] * 7 + t[1]) * 7 + t[2]) * 7 + t[3]) * 7 + t[4]


def verify_codewords(codewords: List[List[int]]) -> Dict[str, Any]:
    pts = sorted({tuple(cw) for cw in codewords})
    n = len(pts)
    conflicts = 0
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            adj = True
            for k in range(5):
                d = abs(a[k] - b[k])
                if d > 3:
                    d = 7 - d
                if d > 1:
                    adj = False
                    break
            if adj:
                conflicts += 1
    box_counts = bytearray(N_VERT)
    deltas = [(d0, d1, d2, d3, d4) for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1) for d3 in (0, 1) for d4 in (0, 1)]
    for a0, a1, a2, a3, a4 in pts:
        for d0, d1, d2, d3, d4 in deltas:
            bidx = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            box_counts[bidx] += 1
    clique_violations = sum(1 for c in box_counts if c > 1)
    hist = [0] * 16
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            s = 0
            for k in range(5):
                d = abs(a[k] - b[k])
                if d > 3:
                    d = 7 - d
                s += d
            hist[s] += 1
    lee_hash = hashlib.sha256(json.dumps(hist).encode()).hexdigest()[:16]
    canon = json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    return {
        "ok": (conflicts == 0 and clique_violations == 0),
        "size": n,
        "conflicts": conflicts,
        "clique_violations_out_of_16807": clique_violations,
        "theta_lb": round(n ** 0.2, 8),
        "lee_spectrum_hash": lee_hash,
        "codewords_sha256": hashlib.sha256(canon).hexdigest(),
    }


def build_neighbor_table() -> np.ndarray:
    offsets = [
        (d0, d1, d2, d3, d4)
        for d0 in (-1, 0, 1) for d1 in (-1, 0, 1) for d2 in (-1, 0, 1)
        for d3 in (-1, 0, 1) for d4 in (-1, 0, 1)
        if not (d0 == 0 and d1 == 0 and d2 == 0 and d3 == 0 and d4 == 0)
    ]
    nbrs = np.empty((N_VERT, 242), dtype=np.int32)
    for idx in range(N_VERT):
        c0, c1, c2, c3, c4 = idx_to_tuple(idx)
        for oi, (d0, d1, d2, d3, d4) in enumerate(offsets):
            nbrs[idx, oi] = (((((c0 + d0) % 7) * 7 + (c1 + d1) % 7) * 7 + (c2 + d2) % 7) * 7 + (c3 + d3) % 7) * 7 + (c4 + d4) % 7
    return nbrs


def stage1_gpu_5d_box_clique_barrier(seed_pts: List[List[int]], nbrs: np.ndarray, smoke: bool) -> Dict[str, Any]:
    t0 = time.time()
    use_cuda = (torch is not None and torch.cuda.is_available())
    device = torch.device("cuda") if use_cuda else (torch.device("cpu") if torch is not None else None)
    gpu_name = torch.cuda.get_device_name(0) if use_cuda else "cpu_fallback"

    if torch is None:
        return {"elapsed_s": 0.0, "cuda_used": False, "gpu_name": "no_torch", "batch_trajectories": 0, "best_rounded_size": len(seed_pts), "best_code_indices": [], "diverse_codes": []}

    batch = 32 if smoke else 256
    steps = 40 if smoke else 600

    seed_mask = np.zeros(N_VERT, dtype=np.float32)
    for cw in seed_pts:
        seed_mask[tuple_to_idx(cw)] = 1.0

    torch.manual_seed(20261216)
    x = torch.rand((batch, 7, 7, 7, 7, 7), device=device, dtype=torch.float32) * 0.05
    seed_t = torch.from_numpy(seed_mask.reshape(7, 7, 7, 7, 7)).to(device)
    half = batch // 2
    keep_prob = torch.linspace(0.45, 0.85, half, device=device).view(half, 1, 1, 1, 1, 1)
    keep_mask = (torch.rand((half, 7, 7, 7, 7, 7), device=device) < keep_prob).float()
    x[:half] = seed_t.unsqueeze(0) * keep_mask * 0.85 + torch.rand((half, 7, 7, 7, 7, 7), device=device) * 0.12

    def box_sum(t: torch.Tensor) -> torch.Tensor:
        y = t
        for dim in (1, 2, 3, 4, 5):
            y = y + torch.roll(y, shifts=-1, dims=dim)
        return y

    def box_sum_T(t: torch.Tensor) -> torch.Tensor:
        y = t
        for dim in (1, 2, 3, 4, 5):
            y = y + torch.roll(y, shifts=1, dims=dim)
        return y

    lr = 0.045
    for s in range(steps):
        lam = 1.5 + 10.0 * (s / max(1, steps - 1))
        bx = box_sum(x)
        viol = torch.relu(bx - 1.0)
        grad = 1.0 - lam * box_sum_T(viol) + 0.15 * (2.0 * x - 1.0)
        x = torch.clamp(x + lr * grad, 0.0, 1.0)
        if s % 120 == 60:
            x = torch.clamp(x + torch.randn_like(x) * 0.015, 0.0, 1.0)

    if use_cuda:
        torch.cuda.synchronize()
    gpu_opt_s = time.time() - t0

    x_np = x.detach().cpu().numpy().reshape(batch, N_VERT)
    best_size = 0
    best_code: List[int] = []
    diverse_codes: List[List[int]] = []
    seen_hashes = set()
    eval_limit = min(batch, 16 if smoke else 64)
    order_b = np.argsort(-x_np.sum(axis=1))[:eval_limit]
    for bi in order_b:
        scores = x_np[bi]
        cand_order = np.argsort(-scores)
        blocked = np.zeros(N_VERT, dtype=np.uint8)
        chosen: List[int] = []
        for v in cand_order:
            if blocked[v] == 0:
                chosen.append(int(v))
                blocked[v] = 1
                blocked[nbrs[v]] = 1
        if len(chosen) > best_size:
            best_size = len(chosen)
            best_code = chosen
        if len(chosen) >= 350 and len(diverse_codes) < 8:
            h = hashlib.sha256(json.dumps(sorted(chosen)).encode()).hexdigest()[:12]
            if h not in seen_hashes:
                seen_hashes.add(h)
                diverse_codes.append(sorted(chosen))

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "gpu_opt_s": round(gpu_opt_s, 3),
        "cuda_used": use_cuda,
        "gpu_name": gpu_name,
        "batch_trajectories": batch,
        "gradient_steps": steps,
        "rounded_trajectories": int(eval_limit),
        "best_rounded_size": int(best_size),
        "diverse_codes_350plus": len(diverse_codes),
        "best_code_indices": best_code,
        "diverse_codes": diverse_codes,
    }


CPP_CENTRAL_QUOTIENT = r'''
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int N_VERT = 16807;

static inline int encode5(int a, int b, int c, int d, int e) {
    return (((a * 7 + b) * 7 + c) * 7 + d) * 7 + e;
}
static inline void decode5(int idx, int out[5]) {
    for (int k = 4; k >= 0; --k) { out[k] = idx % 7; idx /= 7; }
}
static inline bool adj5(const int a[5], const int b[5]) {
    for (int k = 0; k < 5; ++k) {
        int d = a[k] - b[k];
        if (d < 0) d = -d;
        if (d > 3) d = 7 - d;
        if (d > 1) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    double budget_sec = (argc > 1) ? std::atof(argv[1]) : 30.0;
    int nthreads = (argc > 2) ? std::atoi(argv[2]) : omp_get_max_threads();
    omp_set_num_threads(nthreads);

    std::vector<int> pair_rep, pair_neg;
    std::vector<int> vert_to_pair(N_VERT, -1);
    int self_conflicting_pairs = 0;

    for (int x = 1; x < N_VERT; ++x) {
        int cx[5], nx[5];
        decode5(x, cx);
        for (int k = 0; k < 5; ++k) nx[k] = (7 - cx[k]) % 7;
        int y = encode5(nx[0], nx[1], nx[2], nx[3], nx[4]);
        if (x < y) {
            if (adj5(cx, nx)) {
                self_conflicting_pairs++;
            } else {
                int pid = (int)pair_rep.size();
                pair_rep.push_back(x);
                pair_neg.push_back(y);
                vert_to_pair[x] = pid;
                vert_to_pair[y] = pid;
            }
        }
    }
    int P = (int)pair_rep.size();

    std::vector<std::vector<int>> padj(P);
    int offsets[242][5];
    int oi = 0;
    for (int d0 = -1; d0 <= 1; ++d0)
      for (int d1 = -1; d1 <= 1; ++d1)
        for (int d2 = -1; d2 <= 1; ++d2)
          for (int d3 = -1; d3 <= 1; ++d3)
            for (int d4 = -1; d4 <= 1; ++d4)
              if (d0 || d1 || d2 || d3 || d4) {
                  offsets[oi][0] = d0; offsets[oi][1] = d1; offsets[oi][2] = d2;
                  offsets[oi][3] = d3; offsets[oi][4] = d4; oi++;
              }

    for (int p = 0; p < P; ++p) {
        int cx[5];
        decode5(pair_rep[p], cx);
        std::vector<int> nb;
        nb.reserve(256);
        for (int k = 0; k < 242; ++k) {
            int u = encode5((cx[0]+offsets[k][0]+7)%7, (cx[1]+offsets[k][1]+7)%7,
                            (cx[2]+offsets[k][2]+7)%7, (cx[3]+offsets[k][3]+7)%7,
                            (cx[4]+offsets[k][4]+7)%7);
            int q = vert_to_pair[u];
            if (q >= 0 && q != p) nb.push_back(q);
        }
        std::sort(nb.begin(), nb.end());
        nb.erase(std::unique(nb.begin(), nb.end()), nb.end());
        padj[p] = std::move(nb);
    }

    std::vector<uint8_t> adj_origin(P, 0);
    int zero5[5] = {0,0,0,0,0};
    for (int p = 0; p < P; ++p) {
        int cx[5]; decode5(pair_rep[p], cx);
        if (adj5(cx, zero5)) adj_origin[p] = 1;
    }

    auto t_start = std::chrono::steady_clock::now();
    std::atomic<int> global_best_words{0};
    std::atomic<long long> total_steps{0};
    std::atomic<long long> total_1for2{0};
    std::vector<int> best_solution_pairs;
    int best_with_origin = 0;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026121601ULL + tid * 1000003ULL);
        bool include_origin = (tid % 2 == 1);

        std::vector<uint8_t> in_set(P, 0);
        std::vector<int> tight(P, 0);
        std::vector<int> sel;
        sel.reserve(200);
        std::vector<int> free_list;
        free_list.reserve(P);
        std::vector<int> tabu_until(P, 0);

        auto add_p = [&](int p) {
            in_set[p] = 1;
            sel.push_back(p);
            for (int q : padj[p]) tight[q]++;
        };
        auto rem_p = [&](int p) {
            in_set[p] = 0;
            for (size_t i = 0; i < sel.size(); ++i) {
                if (sel[i] == p) { sel[i] = sel.back(); sel.pop_back(); break; }
            }
            for (int q : padj[p]) tight[q]--;
        };

        std::vector<int> perm(P);
        for (int i = 0; i < P; ++i) perm[i] = i;
        std::shuffle(perm.begin(), perm.end(), rng);
        for (int p : perm) {
            if (include_origin && adj_origin[p]) continue;
            if (tight[p] == 0) add_p(p);
        }

        int iter = 0;
        int local_best = (int)sel.size();
        std::vector<int> local_best_vec = sel;
        long long steps_local = 0;
        long long swap12_local = 0;

        while (true) {
            if ((iter & 511) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                if (el >= budget_sec) break;
            }
            iter++;
            steps_local++;

            bool improved = false;
            int start_i = (int)(rng() % sel.size());
            for (size_t k = 0; k < std::min<size_t>(sel.size(), 12); ++k) {
                int p = sel[(start_i + k) % sel.size()];
                std::vector<int> cand;
                for (int q : padj[p]) {
                    if (!in_set[q] && tight[q] == 1 && !(include_origin && adj_origin[q]))
                        cand.push_back(q);
                }
                if (cand.size() >= 2) {
                    swap12_local++;
                    for (size_t a = 0; a < cand.size() && !improved; ++a) {
                        for (size_t b = a + 1; b < cand.size(); ++b) {
                            int u = cand[a], v = cand[b];
                            if (!std::binary_search(padj[u].begin(), padj[u].end(), v)) {
                                rem_p(p); add_p(u); add_p(v);
                                improved = true;
                                break;
                            }
                        }
                    }
                }
                if (improved) break;
            }

            if (!improved) {
                if ((iter % 15) == 0) {
                    int kicks = 2 + (int)(rng() % 4);
                    for (int kk = 0; kk < kicks && !sel.empty(); ++kk) {
                        int p = sel[rng() % sel.size()];
                        rem_p(p);
                        tabu_until[p] = iter + 5;
                    }
                } else {
                    int p_out = sel[rng() % sel.size()];
                    std::vector<int> cands;
                    for (int q : padj[p_out]) {
                        if (!in_set[q] && tight[q] == 1 && tabu_until[q] <= iter && !(include_origin && adj_origin[q]))
                            cands.push_back(q);
                    }
                    if (!cands.empty()) {
                        int q_in = cands[rng() % cands.size()];
                        rem_p(p_out);
                        tabu_until[p_out] = iter + 7;
                        add_p(q_in);
                    } else {
                        rem_p(p_out);
                        tabu_until[p_out] = iter + 4;
                    }
                }
                free_list.clear();
                for (int p = 0; p < P; ++p) {
                    if (!in_set[p] && tight[p] == 0 && !(include_origin && adj_origin[p]))
                        free_list.push_back(p);
                }
                std::shuffle(free_list.begin(), free_list.end(), rng);
                for (int p : free_list) {
                    if (tight[p] == 0) add_p(p);
                }
            }

            int sz = (int)sel.size();
            int eff_words = sz * 2 + (include_origin ? 1 : 0);
            if (sz > local_best) {
                local_best = sz;
                local_best_vec = sel;
            }
            if (eff_words > global_best_words.load()) {
                #pragma omp critical
                {
                    if (eff_words > global_best_words.load()) {
                        global_best_words.store(eff_words);
                        best_solution_pairs = sel;
                        best_with_origin = include_origin ? 1 : 0;
                    }
                }
            }
            if ((iter % 4000) == 0 && sz < local_best - 4) {
                std::fill(in_set.begin(), in_set.end(), 0);
                std::fill(tight.begin(), tight.end(), 0);
                sel.clear();
                for (int p : local_best_vec) add_p(p);
            }
        }
        total_steps.fetch_add(steps_local);
        total_1for2.fetch_add(swap12_local);
    }

    std::cout << "PAIR_ORBITS " << P << " SELF_CONFLICT " << self_conflicting_pairs << "\n";
    std::cout << "TOTAL_STEPS " << total_steps.load() << " SWAP12_CHECKS " << total_1for2.load() << "\n";
    std::cout << "BEST_WORDS " << global_best_words.load() << " WITH_ORIGIN " << best_with_origin << " PAIRS " << best_solution_pairs.size() << "\n";
    std::cout << "WORDS_START\n";
    if (best_with_origin) std::cout << "0\n";
    for (int p : best_solution_pairs) {
        std::cout << pair_rep[p] << "\n" << pair_neg[p] << "\n";
    }
    std::cout << "WORDS_END\n";
    return 0;
}
'''


def stage2_central_inversion_quotient(smoke: bool, num_workers: int) -> Dict[str, Any]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = pathlib.Path(td) / "central_quotient.cpp"
        bin_path = pathlib.Path(td) / "central_quotient"
        cpp_path.write_text(CPP_CENTRAL_QUOTIENT, encoding="utf-8")
        subprocess.run(["g++", "-O3", "-fopenmp", "-std=c++17", str(cpp_path), "-o", str(bin_path)], check=True)
        budget = 3.0 if smoke else 35.0
        proc = subprocess.run([str(bin_path), str(budget), str(num_workers)], capture_output=True, text=True, check=True)
        out = proc.stdout

    pair_orbits = self_conflict = total_steps = swap12 = best_words = with_origin = 0
    word_idxs: List[int] = []
    in_words = False
    for line in out.splitlines():
        line = line.strip()
        if line == "WORDS_START":
            in_words = True; continue
        if line == "WORDS_END":
            in_words = False; continue
        if in_words and line:
            word_idxs.append(int(line))
        elif line.startswith("PAIR_ORBITS"):
            parts = line.split()
            pair_orbits = int(parts[1]); self_conflict = int(parts[3])
        elif line.startswith("TOTAL_STEPS"):
            parts = line.split()
            total_steps = int(parts[1]); swap12 = int(parts[3])
        elif line.startswith("BEST_WORDS"):
            parts = line.split()
            best_words = int(parts[1]); with_origin = int(parts[3])

    codewords = [list(idx_to_tuple(i)) for i in word_idxs]
    ver = verify_codewords(codewords) if codewords else {"ok": False, "size": 0}
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "pair_orbits_self_independent": pair_orbits,
        "pair_orbits_self_conflicting": self_conflict,
        "threads": num_workers,
        "tabu_steps": total_steps,
        "exact_1for2_checks": swap12,
        "best_central_symmetric_size": ver["size"],
        "with_origin": bool(with_origin),
        "verified_ok": ver["ok"],
        "found_368": (ver["ok"] and ver["size"] >= 368),
        "codewords": codewords,
    }


def solve_cpsat_lns_hole(seed_pts: List[List[int]], unfrozen_set: set[int], label: str, num_workers: int, time_limit: float) -> Tuple[Dict[str, Any], List[List[int]] | None]:
    t0 = time.time()
    seed_idxs = [tuple_to_idx(p) for p in seed_pts]
    frozen = [i for i in seed_idxs if i not in unfrozen_set]
    unfrozen_seed = [i for i in seed_idxs if i in unfrozen_set]
    target_in_hole = len(unfrozen_seed) + 1

    blocked = bytearray(N_VERT)
    offsets = [
        (d0, d1, d2, d3, d4)
        for d0 in (-1, 0, 1) for d1 in (-1, 0, 1) for d2 in (-1, 0, 1)
        for d3 in (-1, 0, 1) for d4 in (-1, 0, 1)
    ]
    for idx in frozen:
        c0, c1, c2, c3, c4 = idx_to_tuple(idx)
        for d0, d1, d2, d3, d4 in offsets:
            b = (((((c0 + d0) % 7) * 7 + (c1 + d1) % 7) * 7 + (c2 + d2) % 7) * 7 + (c3 + d3) % 7) * 7 + (c4 + d4) % 7
            blocked[b] = 1

    cands = [i for i in range(N_VERT) if blocked[i] == 0]

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(len(cands))]

    deltas = [(d0, d1, d2, d3, d4) for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1) for d3 in (0, 1) for d4 in (0, 1)]
    box_members: Dict[int, List[int]] = {}
    for ci, v in enumerate(cands):
        a0, a1, a2, a3, a4 = idx_to_tuple(v)
        for d0, d1, d2, d3, d4 in deltas:
            bidx = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            box_members.setdefault(bidx, []).append(ci)

    active_cliques = 0
    for members in box_members.values():
        if len(members) >= 2:
            model.Add(sum(x[m] for m in members) <= 1)
            active_cliques += 1

    model.Add(sum(x) >= target_in_hole)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    st_name = solver.StatusName(status)
    found_code = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen_hole = [cands[i] for i in range(len(cands)) if solver.Value(x[i]) == 1]
        found_code = [list(idx_to_tuple(i)) for i in (frozen + chosen_hole)]

    rec = {
        "label": label,
        "status": st_name,
        "frozen_codewords": len(frozen),
        "unfrozen_seed_codewords": len(unfrozen_seed),
        "candidates": len(cands),
        "active_32_cliques": active_cliques,
        "target_in_hole": target_in_hole,
        "wall_s": round(time.time() - t0, 3),
        "found_368": (found_code is not None and len(found_code) >= 368),
    }
    return rec, found_code


def stage3_deep_3coord_cpsat_lns(seed_pts: List[List[int]], smoke: bool, num_workers: int) -> Dict[str, Any]:
    t0 = time.time()
    seed_idxs = [tuple_to_idx(p) for p in seed_pts]
    triples = [(0, 1, 2), (1, 2, 3), (2, 3, 4), (0, 2, 4), (0, 1, 4), (1, 3, 4)]
    if smoke:
        triples = triples[:2]
    runs = []
    infeasible_cnt = 0
    timeout_cnt = 0
    found_368_code = None
    tlim = 3.0 if smoke else 12.0
    for a, b, c in triples:
        unfrozen = set()
        scored = []
        for v in seed_idxs:
            t = idx_to_tuple(v)
            r = (t[a] + 2 * t[b] + 3 * t[c]) % 7
            if r in (0, 1):
                unfrozen.add(v)
            else:
                scored.append((r, v))
        scored.sort()
        target_k = 80 if smoke else 118
        for _, v in scored:
            if len(unfrozen) >= target_k:
                break
            unfrozen.add(v)
        rec, fc = solve_cpsat_lns_hole(
            seed_pts, unfrozen, f"mod3_shell_{a}_{b}_{c}_K{len(unfrozen)}", num_workers, tlim
        )
        runs.append(rec)
        if rec["status"] == "INFEASIBLE":
            infeasible_cnt += 1
        elif rec["status"] == "UNKNOWN":
            timeout_cnt += 1
        if fc is not None:
            ver = verify_codewords(fc)
            if ver["ok"] and ver["size"] >= 368:
                found_368_code = fc
                break
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "shells_tested": len(runs),
        "infeasible_count": infeasible_cnt,
        "timeout_count": timeout_cnt,
        "found_368": (found_368_code is not None),
        "runs": runs,
        "found_368_code": found_368_code,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_known_args()[0]

    t_all = time.time()
    cpu_cnt = os.cpu_count() or 4
    num_workers = min(cpu_cnt, 12)

    nbrs = build_neighbor_table()
    s1 = stage1_gpu_5d_box_clique_barrier(SEED_367, nbrs, args.smoke)
    s2 = stage2_central_inversion_quotient(args.smoke, num_workers)
    s3 = stage3_deep_3coord_cpsat_lns(SEED_367, args.smoke, num_workers)

    best_code = SEED_367
    if s3.get("found_368_code") is not None:
        best_code = s3["found_368_code"]
    elif s2["found_368"]:
        best_code = s2["codewords"]
    elif s1["best_rounded_size"] > len(best_code):
        cand_cw = [list(idx_to_tuple(i)) for i in s1["best_code_indices"]]
        if verify_codewords(cand_cw)["ok"]:
            best_code = cand_cw

    best_ver = verify_codewords(best_code)
    target_ok = bool(best_ver["ok"] and best_ver["size"] >= 368)

    s1_out = {k: v for k, v in s1.items() if k not in ("best_code_indices", "diverse_codes")}
    s2_out = {k: v for k, v in s2.items() if k != "codewords"}
    s3_out = {k: v for k, v in s3.items() if k != "found_368_code"}

    result = {
        "paket_kodu": "STRAT-892B580800",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v30",
        "smoke_mode": bool(args.smoke),
        "target_368_verified": target_ok,
        "status": "DOGRULANDI" if target_ok else "DOGRULANMADI",
        "oeis_notes": {
            "exact_sequence_3_10_33_108_367": "No OEIS match for 3,10,33,108,367 (alpha(C_7^d) for d=1..5; Polak-Schrijver 2019 LB=367, UB=401)."
        },
        "environment": {
            "python": sys.version.split()[0],
            "cpu_count": cpu_cnt,
            "num_workers": num_workers,
            "ortools_version": ortools.__version__,
            "cuda_available": bool(torch is not None and torch.cuda.is_available()),
            "gpu_name": s1_out["gpu_name"],
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_gpu_5d_box_clique_barrier": s1_out,
        "stage2_central_inversion_quotient_tabu": s2_out,
        "stage3_deep_3coord_cpsat_lns": s3_out,
        "best_witness_verification": best_ver,
        "best_witness_codewords": sorted([list(p) for p in best_code]),
    }
    print("===JSON_START===")
    print(json.dumps(result, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
