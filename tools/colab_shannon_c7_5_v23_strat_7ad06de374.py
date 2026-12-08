#!/usr/bin/env python3
"""STRAT-7AD06DE374 v23: Shannon C_7^{box 5} (>=368 target) Live Colab Engine.

Novel v23 methodology:
  Stage 1 (C++17 OpenMP): Fixed-k=368 Weighted Conflict-Minimization Breakout
    Local Search (BLS-368) with L1-cache incremental conflict counts, dynamic
    vertex conflict weight bumping (DLS/NuMVC), multi-basin starts (PS-367,
    Non-PS 367 a9a766a557180773, deep 367-plateau random walks, fresh greedy),
    and 1-conflict 368-set + non-isomorphic 367-witness harvesting.
  Stage 2 (OR-Tools CP-SAT): Exact 32-clique surgical Lee-ball hole repair
    centered directly on the single conflicting pair (u*, v*) of harvested
    1-conflict 368-sets (radius m in {16, 22, 28, 36}).
"""
from __future__ import annotations

import argparse
import base64
import collections
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path
from typing import Any, Dict, List, Tuple

EMBEDDED_SEEDS_B64 = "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"

PS367_LEE_SPECTRUM_SHA256_16 = "fb015645f59aa467"
NONPS367_1681_LEE_SPECTRUM_SHA256_16 = "20346e566e616c8d"


def ensure_ortools() -> str:
    try:
        import ortools
        return getattr(ortools, "__version__", "unknown")
    except ImportError:
        subprocess.run(
            [sys.executable, "-m", "pip", "install", "-q", "ortools"],
            check=True,
        )
        import ortools
        return getattr(ortools, "__version__", "unknown")


def load_seeds(seeds_path: str | None) -> Dict[str, Any]:
    if seeds_path and Path(seeds_path).exists():
        return json.loads(Path(seeds_path).read_text(encoding="utf-8"))
    if EMBEDDED_SEEDS_B64 and not EMBEDDED_SEEDS_B64.startswith("__EMBEDDED"):
        raw = zlib.decompress(base64.b64decode(EMBEDDED_SEEDS_B64))
        return json.loads(raw.decode("utf-8"))
    # Fallback minimal synthetic test seed if run locally without seeds
    raise FileNotFoundError("No seeds file provided and no embedded seeds found.")


def cw_to_id(c: List[int]) -> int:
    v = 0
    for x in c:
        v = v * 7 + int(x)
    return v


def id_to_cw(idx: int) -> List[int]:
    c = [0] * 5
    for i in range(4, -1, -1):
        c[i] = idx % 7
        idx //= 7
    return c


def verify_shannon_codewords(codewords: List[List[int]]) -> Dict[str, Any]:
    n = len(codewords)
    seen = set()
    for c in codewords:
        if len(c) != 5 or any((not isinstance(x, int)) or x < 0 or x >= 7 for x in c):
            raise AssertionError(f"Invalid codeword: {c}")
        t = tuple(c)
        if t in seen:
            raise AssertionError(f"Duplicate codeword: {t}")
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

    clique_violations = 0
    for a0 in range(7):
        for a1 in range(7):
            for a2 in range(7):
                for a3 in range(7):
                    for a4 in range(7):
                        cnt = 0
                        for b in range(32):
                            v = (
                                (a0 + (b & 1)) % 7,
                                (a1 + ((b >> 1) & 1)) % 7,
                                (a2 + ((b >> 2) & 1)) % 7,
                                (a3 + ((b >> 3) & 1)) % 7,
                                (a4 + ((b >> 4) & 1)) % 7,
                            )
                            if v in seen:
                                cnt += 1
                                if cnt > 1:
                                    clique_violations += 1
                                    break

    canon = sorted([int(x) for x in c] for c in codewords)
    sha = hashlib.sha256(
        json.dumps(canon, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    spec_sha16 = hashlib.sha256(
        json.dumps(sorted(spec.items())).encode("utf-8")
    ).hexdigest()[:16]
    z2_unpaired = sum(1 for c in seen if tuple((-x) % 7 for x in c) not in seen)
    return {
        "size": n,
        "conflicts": conflicts,
        "clique_violations": clique_violations,
        "ok": (conflicts == 0 and clique_violations == 0),
        "sha256": sha,
        "lee_spectrum_sha256_16": spec_sha16,
        "non_isomorphic_to_ps367": spec_sha16 != PS367_LEE_SPECTRUM_SHA256_16,
        "non_isomorphic_to_1681_367": spec_sha16 != NONPS367_1681_LEE_SPECTRUM_SHA256_16,
        "z2_unpaired": z2_unpaired,
        "theta_lb": round(n ** 0.2, 8),
    }


CPP_SOURCE = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int N = 16807;
static constexpr int DEG = 242;
static uint16_t NBR[N][DEG];
static uint8_t COORD[N][5];

static inline int coord_to_id(const int c[5]) {
    return (((c[0] * 7 + c[1]) * 7 + c[2]) * 7 + c[3]) * 7 + c[4];
}

static inline bool is_adj(int u, int v) {
    if (u == v) return false;
    for (int k = 0; k < 5; ++k) {
        int d = int(COORD[u][k]) - int(COORD[v][k]);
        if (d < 0) d = -d;
        if (d > 3) d = 7 - d;
        if (d > 1) return false;
    }
    return true;
}

static void build_graph() {
    for (int id = 0; id < N; ++id) {
        int t = id;
        for (int k = 4; k >= 0; --k) {
            COORD[id][k] = uint8_t(t % 7);
            t /= 7;
        }
    }
    for (int id = 0; id < N; ++id) {
        int idx = 0;
        int c[5];
        for (int d0 = -1; d0 <= 1; ++d0)
        for (int d1 = -1; d1 <= 1; ++d1)
        for (int d2 = -1; d2 <= 1; ++d2)
        for (int d3 = -1; d3 <= 1; ++d3)
        for (int d4 = -1; d4 <= 1; ++d4) {
            if (d0 == 0 && d1 == 0 && d2 == 0 && d3 == 0 && d4 == 0) continue;
            c[0] = (COORD[id][0] + d0 + 7) % 7;
            c[1] = (COORD[id][1] + d1 + 7) % 7;
            c[2] = (COORD[id][2] + d2 + 7) % 7;
            c[3] = (COORD[id][3] + d3 + 7) % 7;
            c[4] = (COORD[id][4] + d4 + 7) % 7;
            NBR[id][idx++] = uint16_t(coord_to_id(c));
        }
    }
}

struct OneConfState {
    std::vector<int> S;
    int u, v;
    uint64_t sig;
};

static uint64_t set_signature(const std::vector<int>& S) {
    uint64_t h = 1469598103934665603ULL;
    std::vector<int> tmp = S;
    std::sort(tmp.begin(), tmp.end());
    for (int x : tmp) {
        h ^= uint64_t(x + 1);
        h *= 1099511628211ULL;
    }
    return h;
}

struct SolverState {
    std::vector<int> S;
    std::vector<uint8_t> inS;
    std::vector<uint8_t> conf;
    std::vector<uint32_t> weight;
    std::vector<int> tabu_until;
    int total_conf = 0;

    SolverState() : inS(N, 0), conf(N, 0), weight(N, 1), tabu_until(N, 0) {}

    void init_from(const std::vector<int>& initS) {
        S = initS;
        std::fill(inS.begin(), inS.end(), 0);
        std::fill(conf.begin(), conf.end(), 0);
        std::fill(weight.begin(), weight.end(), 1);
        std::fill(tabu_until.begin(), tabu_until.end(), 0);
        for (int u : S) {
            inS[u] = 1;
            const uint16_t* nb = NBR[u];
            for (int i = 0; i < DEG; ++i) conf[nb[i]]++;
        }
        int c2 = 0;
        for (int u : S) c2 += conf[u];
        total_conf = c2 / 2;
    }

    inline void add_vertex(int v) {
        inS[v] = 1;
        S.push_back(v);
        total_conf += conf[v];
        const uint16_t* nb = NBR[v];
        for (int i = 0; i < DEG; ++i) conf[nb[i]]++;
    }

    inline void remove_vertex_at(int pos) {
        int u = S[pos];
        inS[u] = 0;
        S[pos] = S.back();
        S.pop_back();
        const uint16_t* nb = NBR[u];
        for (int i = 0; i < DEG; ++i) conf[nb[i]]--;
        total_conf -= conf[u];
    }

    void random_plateau_walk(int steps, std::mt19937_64& rng) {
        for (int s = 0; s < steps; ++s) {
            int pos = int(rng() % S.size());
            int u = S[pos];
            // Temporarily remove u and pick a random conf==0 vertex != u
            remove_vertex_at(pos);
            int best_cand = u;
            int seen = 0;
            for (int v = 0; v < N; ++v) {
                if (!inS[v] && conf[v] == 0 && v != u) {
                    seen++;
                    if (rng() % seen == 0) best_cand = v;
                }
            }
            add_vertex(best_cand);
        }
    }

    void lift_to_k(int target_k, std::mt19937_64& rng) {
        while ((int)S.size() < target_k) {
            int best_c = 999;
            int best_v = -1;
            int ties = 0;
            for (int v = 0; v < N; ++v) {
                if (inS[v]) continue;
                int c = conf[v];
                if (c < best_c) {
                    best_c = c;
                    best_v = v;
                    ties = 1;
                } else if (c == best_c) {
                    ties++;
                    if (rng() % ties == 0) best_v = v;
                }
            }
            add_vertex(best_v);
        }
    }
};

static std::vector<int> read_id_list(const std::string& path) {
    std::ifstream f(path);
    std::vector<int> out;
    int x;
    while (f >> x) out.push_back(x);
    return out;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: shannon_bls <ps367.txt> <nonps367.txt> <seconds> <out_json>\n";
        return 1;
    }
    std::vector<int> ps367 = read_id_list(argv[1]);
    std::vector<int> nonps367 = read_id_list(argv[2]);
    double budget_s = std::atof(argv[3]);
    std::string out_path = argv[4];

    build_graph();
    auto t0 = std::chrono::steady_clock::now();
    int nthreads = omp_get_max_threads();

    std::atomic<bool> found_368{false};
    std::atomic<uint64_t> total_steps{0};
    std::atomic<uint64_t> one_conf_hits{0};
    std::mutex mtx;

    std::vector<int> best_368_witness;
    std::vector<OneConfState> one_conf_pool;
    std::unordered_set<uint64_t> seen_1conf_sigs;
    std::vector<std::vector<int>> distinct_367_pool;
    std::unordered_set<uint64_t> seen_367_sigs;
    seen_367_sigs.insert(set_signature(ps367));
    seen_367_sigs.insert(set_signature(nonps367));

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026120877ULL + uint64_t(tid) * 1000003ULL);
        SolverState st;

        auto reset_basin = [&](int restart_idx) {
            if (tid % 4 == 0) {
                st.init_from(nonps367);
                if (restart_idx > 0) st.random_plateau_walk(30 + (restart_idx % 5) * 40, rng);
            } else if (tid % 4 == 1) {
                st.init_from(ps367);
                if (restart_idx > 0) st.random_plateau_walk(30 + (restart_idx % 5) * 40, rng);
            } else if (tid % 4 == 2) {
                st.init_from((restart_idx % 2 == 0) ? nonps367 : ps367);
                st.random_plateau_walk(120 + int(rng() % 180), rng);
            } else {
                // Deep perturbed 367: remove 12 random codewords and greedily refill
                st.init_from((restart_idx % 2 == 0) ? ps367 : nonps367);
                for (int r = 0; r < 12; ++r) {
                    int pos = int(rng() % st.S.size());
                    st.remove_vertex_at(pos);
                }
                // Greedy maximal independent set refill
                std::vector<int> order(N);
                for (int i = 0; i < N; ++i) order[i] = i;
                std::shuffle(order.begin(), order.end(), rng);
                for (int v : order) {
                    if (!st.inS[v] && st.conf[v] == 0) st.add_vertex(v);
                }
            }
            st.lift_to_k(368, rng);
        };

        int restart_idx = 0;
        reset_basin(restart_idx);
        int iter = 0;
        int stag = 0;
        int local_best_conf = st.total_conf;
        uint64_t local_steps = 0;

        while (true) {
            if ((iter & 255) == 0) {
                double el = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || found_368.load(std::memory_order_relaxed)) break;
            }
            iter++;
            local_steps++;

            if (st.total_conf == 0 && (int)st.S.size() >= 368) {
                std::lock_guard<std::mutex> lk(mtx);
                if (best_368_witness.empty()) {
                    best_368_witness = st.S;
                    found_368.store(true);
                }
                break;
            }

            if (st.total_conf == 1 && (int)st.S.size() == 368) {
                one_conf_hits.fetch_add(1, std::memory_order_relaxed);
                int cu = -1, cv = -1;
                for (int x : st.S) {
                    if (st.conf[x] > 0) {
                        if (cu < 0) cu = x;
                        else { cv = x; break; }
                    }
                }
                if (cu >= 0 && cv >= 0) {
                    uint64_t sig = set_signature(st.S);
                    std::lock_guard<std::mutex> lk(mtx);
                    if (one_conf_pool.size() < 48 && seen_1conf_sigs.insert(sig).second) {
                        one_conf_pool.push_back({st.S, cu, cv, sig});
                    }
                    if (distinct_367_pool.size() < 24) {
                        std::vector<int> s367;
                        s367.reserve(367);
                        for (int x : st.S) if (x != cu) s367.push_back(x);
                        uint64_t sig367 = set_signature(s367);
                        if (seen_367_sigs.insert(sig367).second) {
                            distinct_367_pool.push_back(std::move(s367));
                        }
                    }
                }
            }

            // Collect conflicting positions in S
            int conf_pos[64];
            int nconf = 0;
            for (int i = 0; i < (int)st.S.size(); ++i) {
                if (st.conf[st.S[i]] > 0) {
                    if (nconf < 64) conf_pos[nconf++] = i;
                }
            }
            if (nconf == 0) continue;

            // Pick a conflicting vertex u to remove (biased toward higher weight*conf)
            int pick_pos = conf_pos[rng() % nconf];
            if (nconf > 1 && (rng() % 3 != 0)) {
                uint64_t best_sc = 0;
                for (int k = 0; k < nconf; ++k) {
                    int u = st.S[conf_pos[k]];
                    uint64_t sc = uint64_t(st.conf[u]) * uint64_t(st.weight[u]);
                    if (sc > best_sc) {
                        best_sc = sc;
                        pick_pos = conf_pos[k];
                    }
                }
            }
            int u = st.S[pick_pos];

            // Remove u temporarily
            st.remove_vertex_at(pick_pos);
            int conf_after_rem = st.total_conf;

            // Scan all non-S vertices for best replacement v
            int best_v = -1;
            int64_t best_score = (1LL << 60);
            int ties = 0;
            for (int v = 0; v < N; ++v) {
                if (st.inS[v] || v == u) continue;
                int c = st.conf[v];
                int new_total = conf_after_rem + c;
                bool is_tabu = (st.tabu_until[v] > iter);
                if (is_tabu && new_total >= local_best_conf && new_total > 0) continue;
                // Score combines conflict count with vertex weight
                int64_t sc = int64_t(c) * 1000LL + int64_t(st.weight[v]);
                if (sc < best_score) {
                    best_score = sc;
                    best_v = v;
                    ties = 1;
                } else if (sc == best_score) {
                    ties++;
                    if (rng() % ties == 0) best_v = v;
                }
            }
            if (best_v < 0) best_v = u;

            st.add_vertex(best_v);
            st.tabu_until[u] = iter + 7 + int(rng() % 19);

            if (st.total_conf < local_best_conf) {
                local_best_conf = st.total_conf;
                stag = 0;
            } else {
                stag++;
            }

            // Dynamic vertex weight bump + directed kick on stagnation
            if (stag >= 180) {
                for (int x : st.S) {
                    if (st.conf[x] > 0) st.weight[x] += 2;
                }
                // Directed kick: swap 2 random vertices near conflicts
                for (int k = 0; k < 2; ++k) {
                    int pos = int(rng() % st.S.size());
                    int ru = st.S[pos];
                    st.remove_vertex_at(pos);
                    int best_c = 999, cand_v = ru, tcnt = 0;
                    for (int s = 0; s < 512; ++s) {
                        int v = int(rng() % N);
                        if (st.inS[v] || v == ru) continue;
                        if (st.conf[v] < best_c) {
                            best_c = st.conf[v];
                            cand_v = v;
                            tcnt = 1;
                        } else if (st.conf[v] == best_c) {
                            tcnt++;
                            if (rng() % tcnt == 0) cand_v = v;
                        }
                    }
                    st.add_vertex(cand_v);
                }
                stag = 0;
                if (iter % 3600 == 0) {
                    restart_idx++;
                    reset_basin(restart_idx);
                    local_best_conf = st.total_conf;
                }
            }
        }
        total_steps.fetch_add(local_steps, std::memory_order_relaxed);
    }

    double elapsed_s = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();

    std::ofstream out(out_path);
    out << "{\n";
    out << "  \"threads\": " << nthreads << ",\n";
    out << "  \"elapsed_s\": " << elapsed_s << ",\n";
    out << "  \"total_steps\": " << total_steps.load() << ",\n";
    out << "  \"one_conf_hits\": " << one_conf_hits.load() << ",\n";
    out << "  \"found_368\": " << (best_368_witness.empty() ? "false" : "true") << ",\n";
    out << "  \"witness_368\": [";
    for (size_t i = 0; i < best_368_witness.size(); ++i) {
        if (i) out << ",";
        out << best_368_witness[i];
    }
    out << "],\n";
    out << "  \"one_conf_pool\": [\n";
    for (size_t i = 0; i < one_conf_pool.size(); ++i) {
        out << "    {\"u\": " << one_conf_pool[i].u
            << ", \"v\": " << one_conf_pool[i].v
            << ", \"S\": [";
        for (size_t j = 0; j < one_conf_pool[i].S.size(); ++j) {
            if (j) out << ",";
            out << one_conf_pool[i].S[j];
        }
        out << "]}" << (i + 1 < one_conf_pool.size() ? "," : "") << "\n";
    }
    out << "  ],\n";
    out << "  \"distinct_367_pool\": [\n";
    for (size_t i = 0; i < distinct_367_pool.size(); ++i) {
        out << "    [";
        for (size_t j = 0; j < distinct_367_pool[i].size(); ++j) {
            if (j) out << ",";
            out << distinct_367_pool[i][j];
        }
        out << "]" << (i + 1 < distinct_367_pool.size() ? "," : "") << "\n";
    }
    out << "  ]\n";
    out << "}\n";
    return 0;
}
"""


def lee_l1(a: List[int], b: List[int]) -> int:
    return sum(min((a[k] - b[k]) % 7, (b[k] - a[k]) % 7) for k in range(5))


def run_cpsat_surgical_hole_repair(
    one_conf_pool: List[Dict[str, Any]],
    budget_s: float,
    num_workers: int,
) -> Dict[str, Any]:
    from ortools.sat.python import cp_model

    t0 = time.time()
    # Precompute coords
    coords = [id_to_cw(i) for i in range(16807)]

    # Precompute adjacency list for fast candidate filtering
    def get_neighbors(idx: int) -> List[int]:
        c = coords[idx]
        res = []
        for d0 in (-1, 0, 1):
            x0 = (c[0] + d0) % 7
            for d1 in (-1, 0, 1):
                x1 = (c[1] + d1) % 7
                for d2 in (-1, 0, 1):
                    x2 = (c[2] + d2) % 7
                    for d3 in (-1, 0, 1):
                        x3 = (c[3] + d3) % 7
                        for d4 in (-1, 0, 1):
                            if d0 == d1 == d2 == d3 == d4 == 0:
                                continue
                            x4 = (c[4] + d4) % 7
                            res.append((((x0 * 7 + x1) * 7 + x2) * 7 + x3) * 7 + x4)
        return res

    logs = []
    found_368 = None
    infeasible_holes = 0
    optimal_367_holes = 0
    best_size = 367

    radii = [16, 22, 28, 36]
    idx_pool = 0
    for m_extra in radii:
        for item in one_conf_pool:
            if time.time() - t0 >= budget_s:
                break
            S_ids = item["S"]
            u, v = item["u"], item["v"]
            cu, cv = coords[u], coords[v]
            others = [x for x in S_ids if x != u and x != v]
            others.sort(key=lambda x: min(lee_l1(coords[x], cu), lee_l1(coords[x], cv)))
            hole_removed = set(others[:m_extra]) | {u, v}
            fixed = [x for x in S_ids if x not in hole_removed]
            target_in_hole = 368 - len(fixed)  # == m_extra + 2

            blocked = bytearray(16807)
            for fx in fixed:
                blocked[fx] = 1
                for nb in get_neighbors(fx):
                    blocked[nb] = 1
            U = [i for i in range(16807) if not blocked[i]]
            if len(U) < target_in_hole:
                infeasible_holes += 1
                logs.append({
                    "pool_idx": idx_pool,
                    "m_extra": m_extra,
                    "U_size": len(U),
                    "target_in_hole": target_in_hole,
                    "status": "TRIVIAL_INFEASIBLE",
                })
                idx_pool += 1
                continue

            u_to_local = {gid: i for i, gid in enumerate(U)}
            # Build active 32-cliques touching U
            cliques_map: Dict[int, List[int]] = collections.defaultdict(list)
            for gid in U:
                c = coords[gid]
                li = u_to_local[gid]
                for b in range(32):
                    a0 = (c[0] - (b & 1)) % 7
                    a1 = (c[1] - ((b >> 1) & 1)) % 7
                    a2 = (c[2] - ((b >> 2) & 1)) % 7
                    a3 = (c[3] - ((b >> 3) & 1)) % 7
                    a4 = (c[4] - ((b >> 4) & 1)) % 7
                    box_id = (((a0 * 7 + a1) * 7 + a2) * 7 + a3) * 7 + a4
                    cliques_map[box_id].append(li)

            model = cp_model.CpModel()
            xs = [model.NewBoolVar(f"x_{i}") for i in range(len(U))]
            clique_count = 0
            for members in cliques_map.values():
                if len(members) >= 2:
                    model.Add(sum(xs[i] for i in members) <= 1)
                    clique_count += 1
            model.Add(sum(xs) >= target_in_hole)

            solver = cp_model.CpSolver()
            rem_time = max(1.0, min(6.0, budget_s - (time.time() - t0)))
            solver.parameters.max_time_in_seconds = rem_time
            solver.parameters.num_search_workers = num_workers
            status = solver.Solve(model)
            st_name = solver.StatusName(status)

            entry = {
                "pool_idx": idx_pool,
                "m_extra": m_extra,
                "fixed_size": len(fixed),
                "U_size": len(U),
                "cliques": clique_count,
                "target_in_hole": target_in_hole,
                "status": st_name,
                "wall_s": round(solver.WallTime(), 3),
            }
            logs.append(entry)
            idx_pool += 1

            if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                chosen = [U[i] for i in range(len(U)) if solver.Value(xs[i]) == 1]
                full = fixed + chosen
                if len(full) >= 368:
                    best_size = len(full)
                    found_368 = [coords[i] for i in full]
                    break
            elif status == cp_model.INFEASIBLE:
                infeasible_holes += 1
                optimal_367_holes += 1
        if found_368 is not None or (time.time() - t0 >= budget_s):
            break

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "holes_tested": len(logs),
        "infeasible_368_holes": infeasible_holes,
        "optimal_367_certified_holes": optimal_367_holes,
        "best_size": best_size,
        "found_368": found_368 is not None,
        "witness_368": found_368,
        "logs_sample": logs[:25],
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", default=None)
    ap.add_argument("--cpp-seconds", type=float, default=110.0)
    ap.add_argument("--cpsat-seconds", type=float, default=85.0)
    ap.add_argument("--out", default="shannon_v23_live_results.json")
    args = ap.parse_args()

    t_start = time.time()
    ortools_ver = ensure_ortools()
    seeds = load_seeds(args.seeds)
    ps367_cw = seeds["ps_367_codewords"]
    nonps367_cw = seeds.get("nonps_367_codewords", ps367_cw)

    ps367_ids = [cw_to_id(c) for c in ps367_cw]
    nonps367_ids = [cw_to_id(c) for c in nonps367_cw]

    cpus = os.cpu_count() or 2
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "ps367.txt").write_text("\n".join(map(str, ps367_ids)), encoding="utf-8")
        (tdp / "nonps367.txt").write_text("\n".join(map(str, nonps367_ids)), encoding="utf-8")
        cpp_file = tdp / "shannon_bls368.cpp"
        bin_file = tdp / "shannon_bls368"
        cpp_out = tdp / "cpp_out.json"
        cpp_file.write_text(CPP_SOURCE, encoding="utf-8")

        subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", str(cpp_file), "-o", str(bin_file)],
            check=True,
        )
        subprocess.run(
            [str(bin_file), str(tdp / "ps367.txt"), str(tdp / "nonps367.txt"), str(args.cpp_seconds), str(cpp_out)],
            check=True,
        )
        cpp_res = json.loads(cpp_out.read_text(encoding="utf-8"))

    # Verify any 368 witness or distinct non-isomorphic 367 witnesses
    verified_368 = None
    if cpp_res["found_368"] and cpp_res["witness_368"]:
        cw368 = [id_to_cw(i) for i in cpp_res["witness_368"]]
        v368 = verify_shannon_codewords(cw368)
        if v368["ok"] and v368["size"] >= 368:
            verified_368 = {**v368, "codewords": cw368}

    # Check harvested distinct 367 witnesses for NEW Lee-distance spectra
    new_noniso_367 = []
    seen_spectra = {PS367_LEE_SPECTRUM_SHA256_16, NONPS367_1681_LEE_SPECTRUM_SHA256_16}
    ps_set = {tuple(c) for c in ps367_cw}
    for ids367 in cpp_res["distinct_367_pool"]:
        cw = [id_to_cw(i) for i in ids367]
        info = verify_shannon_codewords(cw)
        if info["ok"] and info["size"] == 367 and info["lee_spectrum_sha256_16"] not in seen_spectra:
            seen_spectra.add(info["lee_spectrum_sha256_16"])
            diff_ps = len({tuple(c) for c in cw} - ps_set)
            new_noniso_367.append({
                **info,
                "diff_vs_ps367": diff_ps,
                "codewords": cw,
            })

    # Stage 2: CP-SAT 32-clique surgical hole repair on harvested 1-conflict 368-sets
    cpsat_res = None
    if verified_368 is None and cpp_res["one_conf_pool"]:
        cpsat_res = run_cpsat_surgical_hole_repair(
            cpp_res["one_conf_pool"],
            budget_s=args.cpsat_seconds,
            num_workers=min(8, cpus),
        )
        if cpsat_res["found_368"] and cpsat_res["witness_368"]:
            v368 = verify_shannon_codewords(cpsat_res["witness_368"])
            if v368["ok"] and v368["size"] >= 368:
                verified_368 = {**v368, "codewords": cpsat_res["witness_368"]}
    else:
        cpsat_res = {
            "elapsed_s": 0.0,
            "holes_tested": 0,
            "infeasible_368_holes": 0,
            "optimal_367_certified_holes": 0,
            "best_size": 368 if verified_368 else 367,
            "found_368": verified_368 is not None,
            "logs_sample": [],
        }

    # Best witness summary
    best_367 = new_noniso_367[0] if new_noniso_367 else {
        **verify_shannon_codewords(nonps367_cw),
        "diff_vs_ps367": len({tuple(c) for c in nonps367_cw} - ps_set),
        "codewords": nonps367_cw,
    }

    result = {
        "paket": "STRAT-7AD06DE374",
        "task": "Shannon_C7_5_target_368_v23_BLS368_and_SurgicalHoleCPSAT",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "host": platform.node(),
        "cpus": cpus,
        "ortools_version": ortools_ver,
        "total_elapsed_s": round(time.time() - t_start, 3),
        "target_368_reached": verified_368 is not None,
        "cpp_stage_bls368": {
            "threads": cpp_res["threads"],
            "elapsed_s": round(cpp_res["elapsed_s"], 3),
            "total_steps": cpp_res["total_steps"],
            "one_conf_368_hits": cpp_res["one_conf_hits"],
            "unique_one_conf_368_pooled": len(cpp_res["one_conf_pool"]),
            "distinct_367_pooled": len(cpp_res["distinct_367_pool"]),
            "new_non_isomorphic_367_spectra_count": len(new_noniso_367),
            "new_non_isomorphic_367_spectra": [
                {
                    "sha256": x["sha256"],
                    "lee_spectrum_sha256_16": x["lee_spectrum_sha256_16"],
                    "diff_vs_ps367": x["diff_vs_ps367"],
                    "z2_unpaired": x["z2_unpaired"],
                }
                for x in new_noniso_367
            ],
        },
        "cpsat_stage_surgical_hole": {
            k: v for k, v in cpsat_res.items() if k != "witness_368"
        },
        "witnesses": {
            "best_overall": verified_368 if verified_368 else best_367,
            "new_non_isomorphic_367_top3": new_noniso_367[:3],
        },
    }

    out_text = json.dumps(result, indent=2, sort_keys=True)
    Path(args.out).write_text(out_text, encoding="utf-8")
    print("===JSON_RESULT_START===")
    print(out_text)
    print("===JSON_RESULT_END===")


if __name__ == "__main__":
    main()
