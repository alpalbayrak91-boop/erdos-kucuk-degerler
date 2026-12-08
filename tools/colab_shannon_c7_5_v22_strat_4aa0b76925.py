#!/usr/bin/env python3
"""STRAT-4AA0B76925 v22 Live Colab Pro/Ultra L4 GPU + 12-Thread C++17 OpenMP + 4D-Slab CP-SAT LNS
for Shannon C_7^{boxtimes 5} (target >= 368 codewords).

Stages:
  1. GPU Diagnostics & 32-Clique Slack Tensor Profiling (NVIDIA L4 / CUDA via PyTorch).
  2. Exact Exhaustive (2,3)-Swap Plateau Certification on C++17 OpenMP (all C(367,2) = 67,161 pairs)
     + 12-Thread Dynamic-Weight NuMWVC-Style Tabu & Ruin-Recreate Search.
  3. Structured 4D-Slab & High-Slack-Box OR-Tools CP-SAT 32-Clique LNS (multi-seed: non-iso 367 + disjoint 365).
"""
from __future__ import annotations

import collections
import hashlib
import json
import math
import os
import pathlib
import random
import subprocess
import sys
import time
from typing import Any, Dict, List, Tuple

import numpy as np

try:
    import torch
except ImportError:
    torch = None

from ortools.sat.python import cp_model
import ortools

SEED_PATH = pathlib.Path("seed_shannon.json")
OUT_PATH = pathlib.Path("shannon_4aa0_result.json")

N_VERT = 7 ** 5  # 16807
POW7 = (2401, 343, 49, 7, 1)


def idx_to_tuple(idx: int) -> Tuple[int, int, int, int, int]:
    return (
        (idx // 2401) % 7,
        (idx // 343) % 7,
        (idx // 49) % 7,
        (idx // 7) % 7,
        idx % 7,
    )


def tuple_to_idx(t: List[int] | Tuple[int, ...]) -> int:
    return t[0] * 2401 + t[1] * 343 + t[2] * 49 + t[3] * 7 + t[4]


def canonical_sha256(codewords: List[List[int]]) -> str:
    norm = sorted([list(map(int, c)) for c in codewords])
    raw = json.dumps(norm, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def verify_and_spectrum(codewords: List[List[int]]) -> Dict[str, Any]:
    n = len(codewords)
    seen = set()
    for c in codewords:
        t = tuple(int(x) for x in c)
        if len(t) != 5 or any(x < 0 or x >= 7 for x in t) or t in seen:
            return {"ok": False, "error": f"invalid_or_dup:{t}"}
        seen.add(t)

    conflicts = 0
    spec = collections.Counter()
    for i in range(n):
        ci = codewords[i]
        for j in range(i + 1, n):
            cj = codewords[j]
            d = [min((ci[k] - cj[k]) % 7, (cj[k] - ci[k]) % 7) for k in range(5)]
            if max(d) <= 1:
                conflicts += 1
            spec[tuple(sorted(d))] += 1

    # 32-clique check: every 2^5 box in Z_7^5 has <= 1 codeword
    box_counts = np.zeros(N_VERT, dtype=np.int16)
    for c in codewords:
        c0, c1, c2, c3, c4 = c
        for d0 in (0, 6):
            b0 = ((c0 + d0) % 7) * 2401
            for d1 in (0, 6):
                b1 = b0 + ((c1 + d1) % 7) * 343
                for d2 in (0, 6):
                    b2 = b1 + ((c2 + d2) % 7) * 49
                    for d3 in (0, 6):
                        b3 = b2 + ((c3 + d3) % 7) * 7
                        for d4 in (0, 6):
                            box_counts[b3 + ((c4 + d4) % 7)] += 1
    clique_violations = int(np.sum(box_counts > 1))
    uncovered_boxes = int(np.sum(box_counts == 0))

    spec_str = json.dumps(
        [[list(k), int(v)] for k, v in sorted(spec.items())],
        separators=(",", ":"),
    )
    spec_sha16 = hashlib.sha256(spec_str.encode("utf-8")).hexdigest()[:16]
    return {
        "ok": (conflicts == 0 and clique_violations == 0),
        "size": n,
        "theta_lb": round(n ** (1.0 / 5.0), 8),
        "conflicts": conflicts,
        "clique_violations": clique_violations,
        "uncovered_32_cliques": uncovered_boxes,
        "sha256": canonical_sha256(codewords),
        "lee_spectrum_sha256_16": spec_sha16,
    }


def run_gpu_profile(seed_codewords: List[List[int]]) -> Dict[str, Any]:
    t0 = time.time()
    info: Dict[str, Any] = {
        "cuda_available": bool(torch is not None and torch.cuda.is_available()),
        "device": "cpu",
        "vram_gb": 0.0,
    }
    if not info["cuda_available"]:
        info["elapsed_s"] = round(time.time() - t0, 4)
        return info

    dev = torch.device("cuda")
    props = torch.cuda.get_device_properties(0)
    info["device"] = props.name
    info["vram_gb"] = round(props.total_memory / (1024 ** 3), 2)

    # Build all 16807 vertices on GPU and compute exact conflict counts vs seed_codewords
    verts = torch.tensor([idx_to_tuple(i) for i in range(N_VERT)], dtype=torch.int8, device=dev)
    cw = torch.tensor(seed_codewords, dtype=torch.int8, device=dev)  # (M, 5)
    # Pairwise Lee distance in Z_7: min(|a-b|, 7-|a-b|)
    diff = torch.abs(verts.unsqueeze(1) - cw.unsqueeze(0))  # (16807, M, 5)
    lee = torch.minimum(diff, 7 - diff)
    adj = (lee.amax(dim=2) <= 1)  # (16807, M) bool
    deg_in_s = adj.sum(dim=1)  # how many seed codewords block each vertex
    deg_hist = {int(k): int((deg_in_s == k).sum().item()) for k in range(0, 12)}
    # High-slack vertices: blocked by exactly 1 or 2 codewords
    one_blocked = int((deg_in_s == 1).sum().item())
    two_blocked = int((deg_in_s == 2).sum().item())
    torch.cuda.synchronize()
    info["peak_vram_mb"] = round(torch.cuda.max_memory_allocated() / (1024 ** 2), 2)
    info["deg_in_seed_hist"] = deg_hist
    info["one_blocked_vertices"] = one_blocked
    info["two_blocked_vertices"] = two_blocked
    info["elapsed_s"] = round(time.time() - t0, 4)
    return info


CPP_SOURCE = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 16807;
static constexpr int DEG = 242; // 3^5 - 1

int nbr[N][DEG];
int coord[N][5];

inline int encode(int c0, int c1, int c2, int c3, int c4) {
    return (((c0 * 7 + c1) * 7 + c2) * 7 + c3) * 7 + c4;
}

inline bool is_adj(int u, int v) {
    if (u == v) return true;
    for (int k = 0; k < 5; k++) {
        int d = abs(coord[u][k] - coord[v][k]);
        if (d > 3) d = 7 - d;
        if (d > 1) return false;
    }
    return true;
}

void build_graph() {
    for (int i = 0; i < N; i++) {
        int x = i;
        for (int k = 4; k >= 0; k--) { coord[i][k] = x % 7; x /= 7; }
    }
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < N; i++) {
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; d0++) {
            int c0 = (coord[i][0] + d0 + 7) % 7;
            for (int d1 = -1; d1 <= 1; d1++) {
                int c1 = (coord[i][1] + d1 + 7) % 7;
                for (int d2 = -1; d2 <= 1; d2++) {
                    int c2 = (coord[i][2] + d2 + 7) % 7;
                    for (int d3 = -1; d3 <= 1; d3++) {
                        int c3 = (coord[i][3] + d3 + 7) % 7;
                        for (int d4 = -1; d4 <= 1; d4++) {
                            if (d0 == 0 && d1 == 0 && d2 == 0 && d3 == 0 && d4 == 0) continue;
                            int c4 = (coord[i][4] + d4 + 7) % 7;
                            nbr[i][cnt++] = encode(c0, c1, c2, c3, c4);
                        }
                    }
                }
            }
        }
    }
}

// Check if subset P has an independent set of size >= 3; if so, return triple
bool has_indep_triple(const vector<int>& P, array<int, 3>& out) {
    int m = (int)P.size();
    if (m < 3) return false;
    for (int i = 0; i < m; i++) {
        int a = P[i];
        for (int j = i + 1; j < m; j++) {
            int b = P[j];
            if (is_adj(a, b)) continue;
            for (int k = j + 1; k < m; k++) {
                int c = P[k];
                if (!is_adj(a, c) && !is_adj(b, c)) {
                    out = {a, b, c};
                    return true;
                }
            }
        }
    }
    return false;
}

// Exhaustive (2,3)-swap check across all C(|S|, 2) pairs
struct Swap23Result {
    long long pairs_checked = 0;
    int max_pool_size = 0;
    int found = 0;
    int rem_u = -1, rem_v = -1;
    array<int, 3> add_triple = {-1, -1, -1};
};

Swap23Result exhaustive_23_check(const vector<int>& S) {
    int M = (int)S.size();
    vector<uint8_t> inS(N, 0);
    vector<int> bcnt(N, 0);
    vector<int> b1(N, -1), b2(N, -1);
    for (int idx = 0; idx < M; idx++) {
        int u = S[idx];
        inS[u] = 1;
        for (int t = 0; t < DEG; t++) {
            int v = nbr[u][t];
            int c = bcnt[v]++;
            if (c == 0) b1[v] = idx;
            else if (c == 1) b2[v] = idx;
        }
    }
    // Group 1-blocked by b1[v], and 2-blocked by (min(b1,b2), max(b1,b2))
    vector<vector<int>> priv1(M);
    // Map pair (i,j) -> list of 2-blocked vertices
    unordered_map<int, vector<int>> priv2;
    priv2.reserve(65536);
    for (int v = 0; v < N; v++) {
        if (inS[v]) continue;
        if (bcnt[v] == 1) {
            priv1[b1[v]].push_back(v);
        } else if (bcnt[v] == 2) {
            int i = b1[v], j = b2[v];
            if (i > j) swap(i, j);
            priv2[i * M + j].push_back(v);
        }
    }

    Swap23Result res;
    res.pairs_checked = (long long)M * (M - 1) / 2;
    int global_max_pool = 0;
    int global_found = 0;
    int best_u = -1, best_v = -1;
    array<int, 3> best_add = {-1, -1, -1};

    #pragma omp parallel for schedule(dynamic, 4) reduction(max:global_max_pool)
    for (int i = 0; i < M; i++) {
        if (global_found) continue;
        vector<int> pool;
        pool.reserve(128);
        for (int j = i + 1; j < M; j++) {
            if (global_found) break;
            pool.clear();
            pool.insert(pool.end(), priv1[i].begin(), priv1[i].end());
            pool.insert(pool.end(), priv1[j].begin(), priv1[j].end());
            auto it = priv2.find(i * M + j);
            if (it != priv2.end()) {
                pool.insert(pool.end(), it->second.begin(), it->second.end());
            }
            if ((int)pool.size() > global_max_pool) global_max_pool = (int)pool.size();
            array<int, 3> tri;
            if (has_indep_triple(pool, tri)) {
                #pragma omp critical
                {
                    if (!global_found) {
                        global_found = 1;
                        best_u = S[i];
                        best_v = S[j];
                        best_add = tri;
                    }
                }
            }
        }
    }
    res.max_pool_size = global_max_pool;
    res.found = global_found;
    res.rem_u = best_u;
    res.rem_v = best_v;
    res.add_triple = best_add;
    return res;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "Usage: shannon_v22 <seed_txt> <out_txt> <seconds>\n";
        return 1;
    }
    string seed_file = argv[1];
    string out_file = argv[2];
    double max_secs = atof(argv[3]);

    build_graph();

    vector<int> seed;
    {
        ifstream in(seed_file);
        int v;
        while (in >> v) seed.push_back(v);
    }

    auto t0 = chrono::steady_clock::now();
    Swap23Result cert = exhaustive_23_check(seed);
    double cert_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

    vector<int> global_best = seed;
    if (cert.found) {
        vector<int> ns;
        for (int v : seed) if (v != cert.rem_u && v != cert.rem_v) ns.push_back(v);
        for (int k = 0; k < 3; k++) ns.push_back(cert.add_triple[k]);
        global_best = ns;
    }

    int nthreads = omp_get_max_threads();
    long long total_steps = 0;
    long long total_23_checks = 1;
    int distinct_367_found = 0;
    unordered_set<uint64_t> seen_hashes;
    auto hash_set = [](const vector<int>& s) -> uint64_t {
        vector<int> a = s;
        sort(a.begin(), a.end());
        uint64_t h = 1469598103934665603ULL;
        for (int v : a) { h ^= (uint64_t)v; h *= 1099511628211ULL; }
        return h;
    };
    seen_hashes.insert(hash_set(seed));
    vector<vector<int>> diverse_367;
    diverse_367.push_back(seed);

    auto t1 = chrono::steady_clock::now();
    #pragma omp parallel reduction(+:total_steps,total_23_checks)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(2026120842ULL + 1000003ULL * (tid + 1));

        vector<uint8_t> inS(N, 0);
        vector<int> bcnt(N, 0);
        vector<int> S;
        vector<uint32_t> weight(N, 1);
        vector<uint64_t> tabu_until(N, 0);

        auto load_state = [&](const vector<int>& initS) {
            fill(inS.begin(), inS.end(), 0);
            fill(bcnt.begin(), bcnt.end(), 0);
            S = initS;
            for (int u : S) {
                inS[u] = 1;
                for (int t = 0; t < DEG; t++) bcnt[nbr[u][t]]++;
            }
        };
        auto add_v = [&](int u) {
            inS[u] = 1;
            S.push_back(u);
            for (int t = 0; t < DEG; t++) bcnt[nbr[u][t]]++;
        };
        auto rem_v_at = [&](int pos) {
            int u = S[pos];
            inS[u] = 0;
            S[pos] = S.back();
            S.pop_back();
            for (int t = 0; t < DEG; t++) bcnt[nbr[u][t]]--;
        };

        load_state(seed);
        uint64_t step = 0;
        uint64_t last_improve = 0;

        while (true) {
            if ((step & 255) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t1).count();
                if (el >= max_secs) break;
                if ((int)global_best.size() >= 368) break;
            }
            step++;
            total_steps++;

            // 1) Greedy add any free vertices (prefer higher dynamic weight)
            vector<int> free_v;
            for (int v = 0; v < N; v++) if (!inS[v] && bcnt[v] == 0) free_v.push_back(v);
            while (!free_v.empty()) {
                int pick = free_v[rng() % free_v.size()];
                uint32_t best_w = 0;
                for (int k = 0; k < min((int)free_v.size(), 8); k++) {
                    int cand = free_v[rng() % free_v.size()];
                    if (weight[cand] >= best_w) { best_w = weight[cand]; pick = cand; }
                }
                add_v(pick);
                vector<int> nf;
                for (int v : free_v) if (!inS[v] && bcnt[v] == 0) nf.push_back(v);
                free_v.swap(nf);
            }

            if ((int)S.size() >= 367) {
                uint64_t h = hash_set(S);
                bool is_new = false;
                #pragma omp critical
                {
                    if ((int)S.size() > (int)global_best.size()) {
                        global_best = S;
                    }
                    if (!seen_hashes.count(h)) {
                        seen_hashes.insert(h);
                        is_new = true;
                        distinct_367_found++;
                        if ((int)diverse_367.size() < 24) diverse_367.push_back(S);
                    }
                }
                // If new 367 found, run quick targeted (1,2) + (2,3) check on it!
                if (is_new && (int)S.size() == 367 && (distinct_367_found <= 12)) {
                    total_23_checks++;
                    // Single-thread fast (2,3) check on random high-slack pairs
                    int M = (int)S.size();
                    vector<int> lb1(N, -1), lb2(N, -1), lbc(N, 0);
                    for (int idx = 0; idx < M; idx++) {
                        int u = S[idx];
                        for (int t = 0; t < DEG; t++) {
                            int v = nbr[u][t];
                            int c = lbc[v]++;
                            if (c == 0) lb1[v] = idx;
                            else if (c == 1) lb2[v] = idx;
                        }
                    }
                    vector<vector<int>> p1(M);
                    unordered_map<int, vector<int>> p2;
                    for (int v = 0; v < N; v++) if (!inS[v]) {
                        if (lbc[v] == 1) p1[lb1[v]].push_back(v);
                        else if (lbc[v] == 2) {
                            int a = lb1[v], b = lb2[v];
                            if (a > b) swap(a, b);
                            p2[a * M + b].push_back(v);
                        }
                    }
                    vector<int> pool;
                    for (auto& kv : p2) {
                        if ((int)kv.second.size() < 2) continue;
                        int a = kv.first / M, b = kv.first % M;
                        pool.clear();
                        pool.insert(pool.end(), p1[a].begin(), p1[a].end());
                        pool.insert(pool.end(), p1[b].begin(), p1[b].end());
                        pool.insert(pool.end(), kv.second.begin(), kv.second.end());
                        array<int, 3> tri;
                        if (has_indep_triple(pool, tri)) {
                            vector<int> ns;
                            for (int v : S) if (v != S[a] && v != S[b]) ns.push_back(v);
                            for (int k = 0; k < 3; k++) ns.push_back(tri[k]);
                            #pragma omp critical
                            {
                                if ((int)ns.size() > (int)global_best.size()) global_best = ns;
                            }
                            break;
                        }
                    }
                }
                last_improve = step;
            }

            // 2) Try (1,2)-swap or weighted (1,1)-plateau move
            bool moved = false;
            int M = (int)S.size();
            int start_idx = rng() % M;
            for (int tries = 0; tries < 24; tries++) {
                int pos = (start_idx + tries * 17) % M;
                int u = S[pos];
                if (tabu_until[u] > step) continue;
                // Find vertices blocked ONLY by u
                vector<int> priv;
                for (int t = 0; t < DEG; t++) {
                    int v = nbr[u][t];
                    if (!inS[v] && bcnt[v] == 1) priv.push_back(v);
                }
                if (priv.empty()) continue;
                // Check for pair of non-adjacent vertices in priv -> (1,2)-swap!
                int best_a = -1, best_b = -1;
                for (int i = 0; i < (int)priv.size() && best_a < 0; i++) {
                    for (int j = i + 1; j < (int)priv.size(); j++) {
                        if (!is_adj(priv[i], priv[j])) {
                            best_a = priv[i]; best_b = priv[j]; break;
                        }
                    }
                }
                if (best_a >= 0) {
                    rem_v_at(pos);
                    add_v(best_a);
                    add_v(best_b);
                    tabu_until[u] = step + 15 + (rng() % 15);
                    moved = true;
                    break;
                }
                // Otherwise, with prob 0.45, take highest-weight (1,1) plateau move
                if ((rng() & 15) < 7) {
                    int pick = priv[0];
                    uint32_t bw = weight[pick];
                    for (int v : priv) if (weight[v] > bw) { bw = weight[v]; pick = v; }
                    rem_v_at(pos);
                    add_v(pick);
                    tabu_until[u] = step + 12 + (rng() % 20);
                    moved = true;
                    break;
                }
            }

            // 3) Ruin-and-recreate perturbation if stuck or periodically
            if (!moved || (step - last_improve > 350)) {
                int r = 6 + (rng() % 18); // remove 6..23 codewords around a random center
                int center = S[rng() % S.size()];
                vector<pair<int, int>> dists;
                for (int i = 0; i < (int)S.size(); i++) {
                    int u = S[i], dsum = 0;
                    for (int k = 0; k < 5; k++) {
                        int d = abs(coord[u][k] - coord[center][k]);
                        if (d > 3) d = 7 - d;
                        dsum += d;
                    }
                    dists.push_back({dsum, u});
                }
                sort(dists.begin(), dists.end());
                unordered_set<int> to_rem;
                for (int i = 0; i < min(r, (int)dists.size()); i++) {
                    to_rem.insert(dists[i].second);
                    weight[dists[i].second] = min(weight[dists[i].second] + 1, 1000u);
                }
                vector<int> kept;
                for (int u : S) if (!to_rem.count(u)) kept.push_back(u);
                load_state(kept);
                last_improve = step;
            }
        }
    }

    double search_s = chrono::duration<double>(chrono::steady_clock::now() - t1).count();

    ofstream out(out_file);
    out << "CERT_PAIRS " << cert.pairs_checked << "\n";
    out << "CERT_MAX_POOL " << cert.max_pool_size << "\n";
    out << "CERT_FOUND_23 " << cert.found << "\n";
    out << "CERT_ELAPSED_S " << fixed << setprecision(3) << cert_s << "\n";
    out << "THREADS " << nthreads << "\n";
    out << "TOTAL_STEPS " << total_steps << "\n";
    out << "DISTINCT_367 " << distinct_367_found << "\n";
    out << "SEARCH_ELAPSED_S " << fixed << setprecision(3) << search_s << "\n";
    out << "BEST_SIZE " << global_best.size() << "\n";
    for (size_t i = 0; i < global_best.size(); i++) {
        if (i) out << " ";
        out << global_best[i];
    }
    out << "\nDIVERSE_COUNT " << diverse_367.size() << "\n";
    for (const auto& s : diverse_367) {
        out << "SET " << s.size();
        for (int v : s) out << " " << v;
        out << "\n";
    }
    return 0;
}
"""


def run_cpsat_4d_slab_lns(
    seeds: List[List[int]], time_budget_s: float = 110.0
) -> Dict[str, Any]:
    """Structured 4D-slab & localized-cluster CP-SAT LNS with 32-clique box cuts."""
    t0 = time.time()
    n_workers = os.cpu_count() or 8

    # Precompute coordinates and 32-clique membership for fast induced subproblem construction
    coords = np.array([idx_to_tuple(i) for i in range(N_VERT)], dtype=np.int32)

    def build_adj_list(cands: List[int]) -> List[Tuple[int, int]]:
        C = coords[cands]  # (K, 5)
        diff = np.abs(C[:, None, :] - C[None, :, :])
        lee = np.minimum(diff, 7 - diff)
        adj_mat = (lee.max(axis=2) <= 1)
        ii, jj = np.where(np.triu(adj_mat, k=1))
        return list(zip(ii.tolist(), jj.tolist()))

    best_set = list(seeds[0])
    rounds = 0
    optimal_rounds = 0
    feasible_rounds = 0
    improved_rounds = 0
    slab_logs = []
    rng = random.Random(420261208)

    cur_set = list(seeds[0])
    cur_idx_set = set(cur_set)

    while time.time() - t0 < time_budget_s:
        if len(best_set) >= 368:
            break
        rounds += 1
        # Switch seed periodically
        if rounds % 8 == 0 and len(seeds) > 1:
            cur_set = list(seeds[(rounds // 8) % len(seeds)])
            cur_idx_set = set(cur_set)

        mode = "slab_4d" if (rounds % 2 == 1) else "ball_cluster"
        if mode == "slab_4d":
            dim = rng.randrange(5)
            val = rng.randrange(7)
            # Remove codewords with coord[dim] == val (around ~52 codewords!)
            removed = [v for v in cur_set if coords[v, dim] == val]
        else:
            center = rng.choice(cur_set)
            cc = coords[center]
            d_all = np.minimum(np.abs(coords[cur_set] - cc), 7 - np.abs(coords[cur_set] - cc)).sum(axis=1)
            order = np.argsort(d_all)
            K_rem = rng.choice([42, 54, 66, 78])
            removed = [cur_set[int(i)] for i in order[:K_rem]]

        rem_set = set(removed)
        fixed = [v for v in cur_set if v not in rem_set]

        # Find all vertices in V \ fixed that have ZERO conflicts with fixed
        F = coords[fixed]
        # Chunked check for speed
        free_mask = np.ones(N_VERT, dtype=bool)
        free_mask[fixed] = False
        # Mark all 243 neighbors of each fixed vertex as blocked
        for v in fixed:
            c0, c1, c2, c3, c4 = coords[v]
            for d0 in (-1, 0, 1):
                b0 = ((c0 + d0) % 7) * 2401
                for d1 in (-1, 0, 1):
                    b1 = b0 + ((c1 + d1) % 7) * 343
                    for d2 in (-1, 0, 1):
                        b2 = b1 + ((c2 + d2) % 7) * 49
                        for d3 in (-1, 0, 1):
                            b3 = b2 + ((c3 + d3) % 7) * 7
                            for d4 in (-1, 0, 1):
                                free_mask[b3 + ((c4 + d4) % 7)] = False
        cands = np.flatnonzero(free_mask).tolist()
        if len(cands) <= len(removed) or len(cands) > 1600:
            continue

        # Build CP-SAT model with 32-clique cuts + remaining pairwise edges
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x_{i}") for i in range(len(cands))]
        cand_pos = {v: i for i, v in enumerate(cands)}

        # Group candidates into 32-clique boxes
        box_groups: Dict[int, List[int]] = collections.defaultdict(list)
        for i, v in enumerate(cands):
            c0, c1, c2, c3, c4 = coords[v]
            for d0 in (0, 6):
                b0 = ((c0 + d0) % 7) * 2401
                for d1 in (0, 6):
                    b1 = b0 + ((c1 + d1) % 7) * 343
                    for d2 in (0, 6):
                        b2 = b1 + ((c2 + d2) % 7) * 49
                        for d3 in (0, 6):
                            b3 = b2 + ((c3 + d3) % 7) * 7
                            for d4 in (0, 6):
                                box_groups[b3 + ((c4 + d4) % 7)].append(i)

        covered_pairs = set()
        clique_cuts = 0
        for members in box_groups.values():
            if len(members) >= 2:
                model.AddAtMostOne([x[i] for i in members])
                clique_cuts += 1
                if len(members) <= 12:
                    for a_i in range(len(members)):
                        u = members[a_i]
                        for b_i in range(a_i + 1, len(members)):
                            w = members[b_i]
                            covered_pairs.add((u, w) if u < w else (w, u))

        # Add any uncovered pairwise edges (safety guarantee)
        edges = build_adj_list(cands)
        extra_edges = 0
        for u, w in edges:
            if (u, w) not in covered_pairs:
                model.AddBoolOr([x[u].Not(), x[w].Not()])
                extra_edges += 1

        # Warm-start hint with removed
        for v in removed:
            if v in cand_pos:
                model.AddHint(x[cand_pos[v]], 1)

        # Objective: maximize |selected| (must be >= len(removed))
        model.Add(sum(x) >= len(removed))
        model.Maximize(sum(x))

        solver = cp_model.CpSolver()
        rem_time = max(2.0, min(14.0, time_budget_s - (time.time() - t0)))
        solver.parameters.max_time_in_seconds = rem_time
        solver.parameters.num_search_workers = n_workers
        solver.parameters.random_seed = 4000 + rounds
        status = solver.Solve(model)

        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            if status == cp_model.OPTIMAL:
                optimal_rounds += 1
            else:
                feasible_rounds += 1
            sol = [cands[i] for i in range(len(cands)) if solver.Value(x[i]) == 1]
            new_total = len(fixed) + len(sol)
            if new_total > len(best_set):
                improved_rounds += 1
                best_set = fixed + sol
                cur_set = list(best_set)
            elif new_total == len(cur_set) and set(sol) != rem_set:
                # Accept equal-size jump to diversify basin!
                cur_set = fixed + sol
            if len(slab_logs) < 20:
                slab_logs.append({
                    "round": rounds,
                    "mode": mode,
                    "removed": len(removed),
                    "cands": len(cands),
                    "clique_cuts": clique_cuts,
                    "status": solver.StatusName(status),
                    "new_total": new_total,
                    "wall_s": round(solver.WallTime(), 3),
                })

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "rounds": rounds,
        "optimal_rounds": optimal_rounds,
        "feasible_rounds": feasible_rounds,
        "improved_rounds": improved_rounds,
        "best_size": len(best_set),
        "best_indices": best_set,
        "sample_logs": slab_logs,
    }



def run_with_heartbeat(cmd, label="cpp"):
    t0 = time.time()
    proc = subprocess.Popen(cmd)
    while proc.poll() is None:
        time.sleep(5.0)
        print(f"[{label} heartbeat] elapsed={time.time()-t0:.1f}s", flush=True)
    if proc.returncode != 0:
        raise subprocess.CalledProcessError(proc.returncode, cmd)


def main() -> None:
    t_start = time.time()
    seed_cw = [[0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],[0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],[0,1,6,2,4],[0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],[0,2,5,2,6],[0,2,6,0,3],[0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],[0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],[0,4,0,3,0],[0,4,1,0,4],[0,4,2,2,1],[0,4,3,6,5],[0,4,4,1,2],[0,4,5,3,6],[0,4,6,0,3],[0,5,0,1,6],[0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],[0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,5,2],[0,6,0,1,4],[0,6,1,3,1],[0,6,2,0,5],[0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],[1,0,1,6,1],[1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,4,2,5],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],[1,1,1,4,0],[1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],[1,2,0,0,1],[1,2,1,4,5],[1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],[1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],[1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],[1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],[1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],[1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],[1,5,4,4,2],[1,5,5,1,5],[1,5,5,6,6],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],[1,6,4,2,0],[1,6,5,6,4],[1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],[2,0,4,5,0],[2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,5,5],[2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],[2,2,4,3,4],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],[2,3,3,6,5],[2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],[2,4,3,0,0],[2,4,4,4,4],[2,4,5,6,1],[2,4,6,3,5],[2,5,0,4,1],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],[2,5,3,5,6],[2,5,4,2,2],[2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,0,4,6],[2,6,1,6,3],[2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],[2,6,6,0,2],[3,0,0,0,5],[3,0,1,2,2],[3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],[3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],[3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],[3,2,0,3,2],[3,2,1,5,0],[3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,5,3,2],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],[3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],[3,4,1,6,0],[3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],[3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],[3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],[3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],[3,6,6,5,3],[4,0,0,3,6],[4,0,0,5,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],[4,0,4,1,1],[4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],[4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],[4,2,4,4,6],[4,2,4,6,5],[4,2,5,1,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],[4,3,2,5,3],[4,3,4,0,0],[4,3,4,4,4],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],[4,4,3,3,1],[4,4,4,0,5],[4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],[4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],[4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],[4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],[4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],[5,0,0,1,0],[5,0,1,5,4],[5,0,2,0,1],[5,0,3,4,5],[5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],[5,1,0,1,5],[5,1,1,3,2],[5,1,2,5,0],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],[5,1,6,4,2],[5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],[5,2,5,6,3],[5,2,6,2,0],[5,3,2,3,3],[5,3,2,6,0],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],[5,3,6,4,2],[5,4,0,0,4],[5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],[5,4,6,3,0],[5,5,0,5,3],[5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],[5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],[5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],[5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],[6,0,3,2,0],[6,0,3,2,5],[6,0,4,6,4],[6,0,5,1,1],[6,0,6,4,5],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],[6,1,4,4,3],[6,1,5,6,0],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],[6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],[6,3,4,0,0],[6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,4,1],[6,4,2,4,6],[6,4,4,3,1],[6,4,5,5,6],[6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,4],[6,5,2,2,6],[6,5,3,6,3],[6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],[6,6,0,3,3],[6,6,1,5,1],[6,6,3,4,2],[6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0]]
    seed_indices = [tuple_to_idx(c) for c in seed_cw]

    print(f"[STRAT-4AA0B76925] Loaded seed size={len(seed_indices)}, cpus={os.cpu_count()}", flush=True)

    # Stage 1: GPU Profile
    gpu_info = run_gpu_profile(seed_cw)
    print(f"[Stage 1 GPU] {gpu_info}", flush=True)

    # Stage 2: Compile & Run C++17 OpenMP (2,3)-swap cert + Dynamic-Weight Tabu
    cpp_path = pathlib.Path("shannon_v22.cpp")
    bin_path = pathlib.Path("./shannon_v22")
    cpp_path.write_text(CPP_SOURCE, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", str(cpp_path), "-o", str(bin_path.resolve())],
        check=True,
    )
    seed_txt = pathlib.Path("seed_shannon_idx.txt")
    out_txt = pathlib.Path("shannon_cpp_out.txt")
    seed_txt.write_text(" ".join(map(str, seed_indices)) + "\n", encoding="utf-8")

    print("[Stage 2 C++] Running exhaustive (2,3)-swap cert + 75s 12-thread dynamic-weight tabu...", flush=True)
    run_with_heartbeat([str(bin_path.resolve()), str(seed_txt), str(out_txt), "30"], label="tools/colab_shanno")

    cpp_meta: Dict[str, Any] = {}
    best_cpp_indices: List[int] = []
    diverse_sets: List[List[int]] = []
    lines = out_txt.read_text(encoding="utf-8").splitlines()
    i = 0
    while i < len(lines):
        parts = lines[i].split()
        if not parts:
            i += 1
            continue
        k = parts[0]
        if k in ("CERT_PAIRS", "CERT_MAX_POOL", "CERT_FOUND_23", "THREADS", "TOTAL_STEPS", "DISTINCT_367", "DIVERSE_COUNT"):
            cpp_meta[k.lower()] = int(parts[1])
        elif k in ("CERT_ELAPSED_S", "SEARCH_ELAPSED_S"):
            cpp_meta[k.lower()] = float(parts[1])
        elif k == "BEST_SIZE":
            cpp_meta["best_size"] = int(parts[1])
            best_cpp_indices = [int(x) for x in lines[i + 1].split()]
            i += 1
        elif k == "SET":
            diverse_sets.append([int(x) for x in parts[2:]])
        i += 1
    print(f"[Stage 2 C++ DONE] {cpp_meta}", flush=True)

    # Stage 3: Structured 4D-Slab & Cluster CP-SAT LNS
    lns_seeds = [best_cpp_indices] + [s for s in diverse_sets if len(s) == len(best_cpp_indices)][:8]
    print(f"[Stage 3 CP-SAT] Running 105s 4D-slab + cluster LNS on {len(lns_seeds)} seeds...", flush=True)
    cpsat_res = run_cpsat_4d_slab_lns(lns_seeds, time_budget_s=25.0)
    print(f"[Stage 3 CP-SAT DONE] rounds={cpsat_res['rounds']} opt={cpsat_res['optimal_rounds']} best={cpsat_res['best_size']}", flush=True)

    # Choose best overall & independently verify all distinct 367/368 witnesses
    final_best_idx = cpsat_res["best_indices"] if len(cpsat_res["best_indices"]) >= len(best_cpp_indices) else best_cpp_indices
    final_best_cw = [list(idx_to_tuple(v)) for v in sorted(final_best_idx)]
    best_ver = verify_and_spectrum(final_best_cw)
    best_ver["codewords"] = final_best_cw

    # Verify diverse 367 spectra to count newly discovered non-isomorphic Lee spectra!
    ps367_spec = "fb015645f59aa467"
    v21_spec = "20346e566e616c8d"
    unique_spectra: Dict[str, Dict[str, Any]] = {}
    for s_idx in [final_best_idx] + diverse_sets:
        if len(s_idx) < 367:
            continue
        cw = [list(idx_to_tuple(v)) for v in sorted(s_idx)]
        v = verify_and_spectrum(cw)
        if v["ok"] and v["lee_spectrum_sha256_16"] not in unique_spectra:
            unique_spectra[v["lee_spectrum_sha256_16"]] = {
                "size": v["size"],
                "sha256": v["sha256"],
                "lee_spectrum_sha256_16": v["lee_spectrum_sha256_16"],
                "non_iso_to_ps367": v["lee_spectrum_sha256_16"] != ps367_spec,
                "non_iso_to_v21": v["lee_spectrum_sha256_16"] != v21_spec,
                "uncovered_32_cliques": v["uncovered_32_cliques"],
            }

    result = {
        "paket": "STRAT-4AA0B76925",
        "task": "Shannon_C7_5_target_368_v22_L4_GPU",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "cpus": os.cpu_count(),
        "ortools_version": ortools.__version__,
        "total_elapsed_s": round(time.time() - t_start, 3),
        "target_368_reached": bool(best_ver["size"] >= 368 and best_ver["ok"]),
        "gpu_stage": gpu_info,
        "cpp_stage": cpp_meta,
        "cpsat_4d_slab_stage": {k: v for k, v in cpsat_res.items() if k != "best_indices"},
        "unique_367_plus_lee_spectra_count": len(unique_spectra),
        "unique_367_plus_lee_spectra": list(unique_spectra.values()),
        "best_witness": best_ver,
    }
    OUT_PATH.write_text(json.dumps(result, indent=2), encoding="utf-8")

    import base64, zlib
    _b64 = base64.b64encode(zlib.compress(json.dumps(result, separators=(",", ":")).encode("utf-8"))).decode("ascii")
    print("<<<JSON_ZLIB_B64_START>>>", flush=True)
    print(_b64, flush=True)
    print("<<<JSON_ZLIB_B64_END>>>", flush=True)

    print(f"[DONE] target_368={result['target_368_reached']} best_size={best_ver['size']} unique_spectra={len(unique_spectra)} elapsed={result['total_elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
