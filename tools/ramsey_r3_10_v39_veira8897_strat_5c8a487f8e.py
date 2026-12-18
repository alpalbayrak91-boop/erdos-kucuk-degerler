#!/usr/bin/env python3
"""
STRAT-5C8A487F8E (v39, veira8897) -- Ramsey R(3, 10) on n = 40 vertices (triangle-free, I_10 = 0)
Colab Pro/Ultra Engine.

New methods (zero overlap with v31..v38):
  Stage 1: C++17 OpenMP 100% Exhaustive Non-Abelian & Elementary-Abelian Cayley-40 Scan (4 <= deg <= 9):
           - ALL triangle-free Q_8 x Z_5 (non-abelian, 20 inverse orbits) Cayley graphs
           - ALL triangle-free Z_10 x Z_2 x Z_2 (23 inverse orbits) Cayley graphs
           with exact min I_10 = 4 * I_9(V \ N[0]) certification + brute-force full-graph cross-check.
  Stage 2: Six NEW Pure-Feasibility Hard-CEGAR CP-SAT Neighborhoods around the best n=40 deg-9
           near-witness (I_10=20) with mandatory 4 <= deg(u) <= 9 window:
           - Four 5-vertex rank windows (5..9, 6..10, 7..11, 8..12)
           - Two 6-vertex rank windows (0..5, 1..6)
  Stage 3: C++17 OpenMP Multi-Start Tabu + Double-Swap Search (20s, deterministic seed 2026121839)
           with 100-step incremental triangle-counter self-test.

Rules compliance: zero assert, zero ASCII 36, deterministic seed, explicit error log
(ACIK_HATA_KAYDI instead of RAPORDA_KALDI), independent verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import resource
import subprocess
import tempfile
import time
from typing import Dict, List, Sequence, Tuple

from ortools.sat.python import cp_model

N = 40
SEED = 2026121839

SEED_DEG9_MASKS = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330,
]

SEED_UNRESTR_MASKS = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
]


def verify_ramsey40(masks: Sequence[int]) -> Tuple[Dict[str, object], List[int]]:
    if len(masks) != N:
        raise ValueError(f"Expected 40 masks, got {len(masks)}")
    full = (1 << N) - 1
    degs = []
    edges = 0
    tri = 0
    for i in range(N):
        mi = int(masks[i])
        if (mi >> i) & 1:
            raise ValueError(f"Self-loop at {i}")
        degs.append(mi.bit_count())
        edges += mi.bit_count()
        for j in range(i + 1, N):
            if ((mi >> j) & 1) != ((int(masks[j]) >> i) & 1):
                raise ValueError(f"Asymmetric mask at ({i}, {j})")
            if (mi >> j) & 1:
                tri += (mi & int(masks[j])).bit_count()
    edges //= 2
    tri //= 3

    non_adj = [full ^ int(masks[i]) ^ (1 << i) for i in range(N)]
    i10_sets: List[int] = []

    def enum_i10(cand: int, need: int, cur: int) -> None:
        if need == 0:
            i10_sets.append(cur)
            return
        rem = cand
        while rem.bit_count() >= need:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            nxt = rem & non_adj[v]
            if nxt.bit_count() >= need - 1:
                enum_i10(nxt, need - 1, cur | lsb)

    enum_i10(full, 10, 0)
    adj_sha = hashlib.sha256(
        json.dumps([int(m) for m in masks], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    info = {
        "ok": (tri == 0),
        "n": N,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": tri,
        "exact_I10": len(i10_sets),
        "is_r3_10_witness": (tri == 0 and len(i10_sets) == 0),
        "adj_sha256": adj_sha,
    }
    return info, i10_sets


CPP_EXHAUSTIVE_CAYLEY40_V39_SRC = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

static inline int popc64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }

static uint64_t count_k(uint64_t cand, int need, const uint64_t non_adj[40]) {
    if (need == 0) return 1;
    int pc = popc64(cand);
    if (pc < need) return 0;
    if (need == 1) return (uint64_t)pc;
    uint64_t tot = 0;
    uint64_t rem = cand;
    while (popc64(rem) >= need) {
        int v = ctz64(rem);
        rem &= (rem - 1);
        uint64_t nxt = rem & non_adj[v];
        if (popc64(nxt) >= need - 1) tot += count_k(nxt, need - 1, non_adj);
    }
    return tot;
}

static int count_tri_full(const uint64_t adj[40]) {
    int tri = 0;
    for (int i = 0; i < 40; ++i) {
        uint64_t mi = adj[i] >> (i + 1);
        int base = i + 1;
        while (mi) {
            int off = ctz64(mi);
            int j = base + off;
            mi &= (mi - 1);
            tri += popc64(adj[i] & adj[j]);
        }
    }
    return tri / 3;
}

struct FamilyResult {
    std::string name;
    int orbits_count = 0;
    uint64_t total_tf_graphs = 0;
    uint64_t min_i10 = (1ULL << 60);
    int best_deg = 0;
    uint64_t best_gen_mask = 0;
    uint64_t best_bruteforce_i10 = 0;
    int best_tri = -1;
    double elapsed_s = 0.0;
};

// Generic exact Cayley-40 exhaustive scanner given multiplication table gmul[40][40] and inverse ginv[40]
static FamilyResult run_generic_cayley40(
    const std::string& name,
    const int gmul[40][40],
    const int ginv[40],
    int threads
) {
    auto t0 = std::chrono::steady_clock::now();
    struct Orb { int elems[2]; int sz; };
    std::vector<Orb> orbs;
    int elem_to_orb[40];
    for (int i = 0; i < 40; ++i) elem_to_orb[i] = -1;
    for (int x = 1; x < 40; ++x) {
        if (elem_to_orb[x] != -1) continue;
        int ix = ginv[x];
        int oid = (int)orbs.size();
        if (ix == x) {
            orbs.push_back({{x, x}, 1});
            elem_to_orb[x] = oid;
        } else {
            orbs.push_back({{x, ix}, 2});
            elem_to_orb[x] = oid;
            elem_to_orb[ix] = oid;
        }
    }
    int n_orbs = (int)orbs.size();

    // Self-conflict: an orbit cannot be chosen if e1*e2 lies in the same orbit (forms triangle)
    std::vector<bool> self_ok(n_orbs, true);
    for (int o = 0; o < n_orbs; ++o) {
        for (int i = 0; i < orbs[o].sz; ++i)
            for (int j = 0; j < orbs[o].sz; ++j) {
                int p = gmul[orbs[o].elems[i]][orbs[o].elems[j]];
                if (p != 0 && elem_to_orb[p] == o) self_ok[o] = false;
            }
    }

    std::vector<std::pair<uint32_t, int>> valid;
    auto bt = [&](auto&& self, int o, uint32_t mask, int deg) -> void {
        if (deg > 9) return;
        if (o == n_orbs) {
            if (deg >= 4) valid.push_back({mask, deg});
            return;
        }
        self(self, o + 1, mask, deg);
        int add_d = orbs[o].sz;
        if (self_ok[o] && deg + add_d <= 9) {
            bool ok = true;
            // Check e1*e2 in existing mask
            for (int i = 0; i < orbs[o].sz && ok; ++i)
                for (int j = 0; j < orbs[o].sz && ok; ++j) {
                    int p = gmul[orbs[o].elems[i]][orbs[o].elems[j]];
                    if (p != 0 && ((mask >> elem_to_orb[p]) & 1u)) ok = false;
                }
            // Check prev*e and e*prev in (mask | {o})
            uint32_t next_mask = mask | (1u << o);
            for (int prev = 0; prev < o && ok; ++prev) {
                if (!((mask >> prev) & 1u)) continue;
                for (int i = 0; i < orbs[prev].sz && ok; ++i)
                    for (int j = 0; j < orbs[o].sz && ok; ++j) {
                        int p1 = gmul[orbs[prev].elems[i]][orbs[o].elems[j]];
                        if (p1 != 0 && ((next_mask >> elem_to_orb[p1]) & 1u)) ok = false;
                        int p2 = gmul[orbs[o].elems[j]][orbs[prev].elems[i]];
                        if (p2 != 0 && ((next_mask >> elem_to_orb[p2]) & 1u)) ok = false;
                    }
            }
            if (ok) self(self, o + 1, next_mask, deg + add_d);
        }
    };
    bt(bt, 0, 0u, 0);

    uint64_t full = (1ULL << 40) - 1;
    uint64_t best_i10 = (1ULL << 60);
    uint32_t best_mask = 0;
    int best_deg = 0;

    omp_set_num_threads(threads);
    #pragma omp parallel
    {
        uint64_t loc_min = (1ULL << 60);
        uint32_t loc_mask = 0;
        int loc_deg = 0;
        #pragma omp for schedule(dynamic, 16)
        for (size_t idx = 0; idx < valid.size(); ++idx) {
            uint32_t m = valid[idx].first;
            int dg = valid[idx].second;
            std::vector<int> steps;
            for (int o = 0; o < n_orbs; ++o) {
                if ((m >> o) & 1u) {
                    for (int k = 0; k < orbs[o].sz; ++k) steps.push_back(orbs[o].elems[k]);
                }
            }
            uint64_t non_adj[40];
            for (int u = 0; u < 40; ++u) {
                uint64_t am = 0;
                for (int s : steps) am |= (1ULL << gmul[u][s]);
                non_adj[u] = full ^ am ^ (1ULL << u);
            }
            uint64_t c9 = count_k(non_adj[0], 9, non_adj);
            uint64_t i10 = 4ULL * c9;
            if (i10 < loc_min) {
                loc_min = i10;
                loc_mask = m;
                loc_deg = dg;
            }
        }
        #pragma omp critical
        {
            if (loc_min < best_i10) {
                best_i10 = loc_min;
                best_mask = loc_mask;
                best_deg = loc_deg;
            }
        }
    }

    // Full-graph brute-force I10 and triangle verification on best_mask
    std::vector<int> steps;
    for (int o = 0; o < n_orbs; ++o) {
        if ((best_mask >> o) & 1u) {
            for (int k = 0; k < orbs[o].sz; ++k) steps.push_back(orbs[o].elems[k]);
        }
    }
    uint64_t adj[40], non_adj[40];
    for (int u = 0; u < 40; ++u) {
        uint64_t am = 0;
        for (int s : steps) am |= (1ULL << gmul[u][s]);
        adj[u] = am;
        non_adj[u] = full ^ am ^ (1ULL << u);
    }
    uint64_t bf_i10 = count_k(full, 10, non_adj);
    int btri = count_tri_full(adj);

    FamilyResult fr;
    fr.name = name;
    fr.orbits_count = n_orbs;
    fr.total_tf_graphs = valid.size();
    fr.min_i10 = best_i10;
    fr.best_deg = best_deg;
    fr.best_gen_mask = best_mask;
    fr.best_bruteforce_i10 = bf_i10;
    fr.best_tri = btri;
    fr.elapsed_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return fr;
}

int main(int argc, char** argv) {
    int threads = (argc > 1) ? std::atoi(argv[1]) : 8;

    // 1) Non-abelian Q_8 x Z_5
    // Q_8: 0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k
    const int qbase[4][4] = {
        {0, 2, 4, 6},
        {2, 1, 6, 5},
        {4, 7, 1, 2},
        {6, 4, 3, 1}
    };
    int qmul[8][8];
    for (int a = 0; a < 8; ++a) {
        for (int b = 0; b < 8; ++b) {
            int sa = a & 1, sb = b & 1;
            int res = qbase[a >> 1][b >> 1];
            if (sa ^ sb) res ^= 1;
            qmul[a][b] = res;
        }
    }
    const int qinv[8] = {0, 1, 3, 2, 5, 4, 7, 6};
    int mul_q8z5[40][40], inv_q8z5[40];
    for (int x = 0; x < 40; ++x) {
        int qx = x / 5, ax = x % 5;
        inv_q8z5[x] = 5 * qinv[qx] + ((5 - ax) % 5);
        for (int y = 0; y < 40; ++y) {
            int qy = y / 5, ay = y % 5;
            mul_q8z5[x][y] = 5 * qmul[qx][qy] + ((ax + ay) % 5);
        }
    }
    auto r1 = run_generic_cayley40("Q8xZ5_nonabelian_cayley", mul_q8z5, inv_q8z5, threads);

    // 2) Elementary-abelian-2 product Z_10 x Z_2 x Z_2
    int mul_z10z2z2[40][40], inv_z10z2z2[40];
    for (int x = 0; x < 40; ++x) {
        int ax = x % 10, bx = (x / 10) % 2, cx = x / 20;
        inv_z10z2z2[x] = 20 * cx + 10 * bx + ((10 - ax) % 10);
        for (int y = 0; y < 40; ++y) {
            int ay = y % 10, by = (y / 10) % 2, cy = y / 20;
            mul_z10z2z2[x][y] = 20 * (cx ^ cy) + 10 * (bx ^ by) + ((ax + ay) % 10);
        }
    }
    auto r2 = run_generic_cayley40("Z10xZ2xZ2_cayley", mul_z10z2z2, inv_z10z2z2, threads);

    for (const auto& r : {r1, r2}) {
        std::cout << "FAM " << r.name << " " << r.orbits_count << " " << r.total_tf_graphs << " "
                  << r.min_i10 << " " << r.best_bruteforce_i10 << " " << r.best_deg << " "
                  << r.best_gen_mask << " " << r.best_tri << " " << r.elapsed_s << "\n";
    }
    return 0;
}
"""


def run_stage1_exhaustive_cayley40_v39(threads: int = 8) -> Dict[str, object]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "cayley40_v39.cpp")
        exe = os.path.join(td, "cayley40_v39")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_EXHAUSTIVE_CAYLEY40_V39_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"Cayley40 v39 C++ compile failed: {cproc.stderr}")
        rproc = subprocess.run([exe, str(threads)], capture_output=True, text=True, timeout=240)
        if rproc.returncode != 0:
            raise RuntimeError(f"Cayley40 v39 C++ run failed: {rproc.stderr}")
        families = []
        for ln in rproc.stdout.strip().splitlines():
            if not ln.startswith("FAM "):
                continue
            toks = ln.split()
            name = toks[1]
            orbits_cnt = int(toks[2])
            total_tf = int(toks[3])
            min_i10 = int(toks[4])
            bf_i10 = int(toks[5])
            best_deg = int(toks[6])
            best_mask = int(toks[7])
            btri = int(toks[8])
            el = round(float(toks[9]), 3)
            if min_i10 != bf_i10 or btri != 0:
                raise RuntimeError(f"Verification mismatch on {name}: min_i10={min_i10}, bf={bf_i10}, tri={btri}")
            families.append({
                "family": name,
                "inverse_orbits": orbits_cnt,
                "total_triangle_free_deg4_to_9": total_tf,
                "exact_min_I10": min_i10,
                "bruteforce_verified_min_I10": bf_i10,
                "best_regular_degree": best_deg,
                "best_generator_mask": best_mask,
                "best_triangles": btri,
                "r3_10_40_excluded": (min_i10 > 0),
                "claim_status": "KANITLI" if min_i10 > 0 else "WITNESS_FOUND",
                "elapsed_s": el,
            })
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "threads": threads,
        "families_exhausted": len(families),
        "all_excluded": all(f["r3_10_40_excluded"] for f in families),
        "families": families,
    }


def run_stage2_5v6v_hard_cegar_cpsat(
    base_masks: Sequence[int],
    i10_sets: Sequence[int],
    num_workers: int,
    time_per_case: float = 8.0,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    t0 = time.time()
    part = [0] * N
    for s in i10_sets:
        for v in range(N):
            if (s >> v) & 1:
                part[v] += 1
    ranked = sorted(range(N), key=lambda v: (-part[v], v))

    configs = [
        ("cegar_5v_rank5_9_deg4_9", ranked[5:10]),
        ("cegar_5v_rank6_10_deg4_9", ranked[6:11]),
        ("cegar_5v_rank7_11_deg4_9", ranked[7:12]),
        ("cegar_5v_rank8_12_deg4_9", ranked[8:13]),
        ("cegar_6v_rank0_5_deg4_9", ranked[0:6]),
        ("cegar_6v_rank1_6_deg4_9", ranked[1:7]),
    ]

    runs = []
    error_logs: List[Dict[str, object]] = []
    witness_found = False
    witness_masks: List[int] = []

    for label, free_vs in configs:
        tc = time.time()
        free_set = set(free_vs)
        fixed_edges = set()
        for u in range(N):
            if u in free_set:
                continue
            for v in range(u + 1, N):
                if v in free_set:
                    continue
                if (base_masks[u] >> v) & 1:
                    fixed_edges.add((u, v))

        var_pairs: List[Tuple[int, int]] = []
        for u in range(N):
            for v in range(u + 1, N):
                if (u in free_set) or (v in free_set):
                    var_pairs.append((u, v))

        model = cp_model.CpModel()
        evar: Dict[Tuple[int, int], cp_model.IntVar] = {}
        for u, v in var_pairs:
            evar[(u, v)] = model.NewBoolVar(f"e_{u}_{v}")

        def get_edge(a: int, b: int):
            if a > b:
                a, b = b, a
            if (a, b) in evar:
                return evar[(a, b)]
            return 1 if (a, b) in fixed_edges else 0

        tri_cons = 0
        for u in range(N):
            for v in range(u + 1, N):
                for w in range(v + 1, N):
                    if not (u in free_set or v in free_set or w in free_set):
                        continue
                    e1, e2, e3 = get_edge(u, v), get_edge(u, w), get_edge(v, w)
                    if (isinstance(e1, int) and e1 == 0) or (isinstance(e2, int) and e2 == 0) or (isinstance(e3, int) and e3 == 0):
                        continue
                    model.Add(e1 + e2 + e3 <= 2)
                    tri_cons += 1

        for u in range(N):
            terms = [get_edge(u, v) for v in range(N) if v != u]
            model.Add(sum(terms) >= 4)
            model.Add(sum(terms) <= 9)

        total_cuts = 0
        seen_cuts = set()
        for s in i10_sets:
            verts = [v for v in range(N) if (s >> v) & 1]
            c_terms = []
            already_hit = False
            for i in range(10):
                for j in range(i + 1, 10):
                    val = get_edge(verts[i], verts[j])
                    if isinstance(val, int):
                        if val == 1:
                            already_hit = True
                            break
                    else:
                        c_terms.append(val)
                if already_hit:
                    break
            if not already_hit:
                model.Add(sum(c_terms) >= 1)
                seen_cuts.add(s)
                total_cuts += 1

        rounds = 0
        best_i10_seen = len(i10_sets)
        final_status = "UNKNOWN"
        while True:
            rem_t = time_per_case - (time.time() - tc)
            if rem_t <= 0.15:
                final_status = "TIMEOUT"
                break
            rounds += 1
            solver = cp_model.CpSolver()
            solver.parameters.num_search_workers = num_workers
            solver.parameters.max_time_in_seconds = rem_t
            solver.parameters.random_seed = SEED + rounds
            st = solver.Solve(model)
            if st == cp_model.INFEASIBLE:
                final_status = "INFEASIBLE_CERTIFIED"
                break
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                final_status = "TIMEOUT"
                break
            cand_masks = [0] * N
            for u in range(N):
                for v in range(u + 1, N):
                    val = get_edge(u, v)
                    is_e = (val == 1) if isinstance(val, int) else (solver.Value(val) == 1)
                    if is_e:
                        cand_masks[u] |= (1 << v)
                        cand_masks[v] |= (1 << u)
            vinfo, new_i10s = verify_ramsey40(cand_masks)
            if vinfo["exact_I10"] < best_i10_seen:
                best_i10_seen = int(vinfo["exact_I10"])
            if vinfo["is_r3_10_witness"]:
                final_status = "WITNESS_FOUND"
                witness_found = True
                witness_masks = cand_masks
                break
            added = 0
            for s in new_i10s:
                if s in seen_cuts:
                    continue
                verts = [v for v in range(N) if (s >> v) & 1]
                c_terms = []
                for i in range(10):
                    for j in range(i + 1, 10):
                        val = get_edge(verts[i], verts[j])
                        if not isinstance(val, int):
                            c_terms.append(val)
                model.Add(sum(c_terms) >= 1)
                seen_cuts.add(s)
                total_cuts += 1
                added += 1
                if added >= 300:
                    break
            if added == 0:
                final_status = "TIMEOUT"
                break

        wall_s = round(time.time() - tc, 3)
        claim_status = "KANITLI" if final_status in ("INFEASIBLE_CERTIFIED", "WITNESS_FOUND") else "ACIK_HATA_KAYDI"
        if claim_status != "KANITLI":
            error_logs.append({
                "component": "ramsey_stage2_cegar",
                "label": label,
                "error_type": "TIMEOUT_CEGAR",
                "status": final_status,
                "rounds": rounds,
                "total_hard_cuts": total_cuts,
                "best_i10_seen": best_i10_seen,
                "time_limit_s": time_per_case,
                "wall_s": wall_s,
                "reason": f"CEGAR {label} reached {final_status} after {rounds} rounds in {wall_s}s.",
            })

        runs.append({
            "label": label,
            "free_vertices": list(free_vs),
            "free_edge_vars": len(var_pairs),
            "triangle_constraints": tri_cons,
            "status": final_status,
            "claim_status": claim_status,
            "rounds": rounds,
            "total_hard_cuts": total_cuts,
            "best_i10_seen": best_i10_seen,
            "time_limit_s": time_per_case,
            "elapsed_s": wall_s,
        })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cases_tested": len(runs),
            "infeasible_certified_count": sum(1 for r in runs if r["status"] == "INFEASIBLE_CERTIFIED"),
            "timeout_count": sum(1 for r in runs if r["status"] == "TIMEOUT"),
            "witness_found": witness_found,
            "witness_masks": witness_masks,
            "runs": runs,
        },
        error_logs,
    )


CPP_RAMSEY_TABU_V39_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int N = 40;
static constexpr uint64_t FULL = (1ULL << 40) - 1;

static inline int popc64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }

static int count_tri_full(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t mi = adj[i] >> (i + 1);
        int base = i + 1;
        while (mi) {
            int off = ctz64(mi);
            int j = base + off;
            mi &= (mi - 1);
            tri += popc64(adj[i] & adj[j]);
        }
    }
    return tri / 3;
}

static uint64_t count_i10(const uint64_t adj[N], uint64_t cap) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = FULL ^ adj[i] ^ (1ULL << i);
    uint64_t tot = 0;
    auto rec = [&](auto&& self, uint64_t cand, int need) -> void {
        if (tot >= cap) return;
        if (need == 0) { tot++; return; }
        int pc = popc64(cand);
        if (pc < need) return;
        if (need == 1) { tot += (uint64_t)pc; return; }
        uint64_t rem = cand;
        while (popc64(rem) >= need && tot < cap) {
            int v = ctz64(rem);
            rem &= (rem - 1);
            uint64_t nxt = rem & non_adj[v];
            if (popc64(nxt) >= need - 1) self(self, nxt, need - 1);
        }
    };
    rec(rec, FULL, 10);
    return tot;
}

static bool self_test_100(const uint64_t init_adj[N], uint64_t seed) {
    uint64_t adj[N];
    for (int i = 0; i < N; ++i) adj[i] = init_adj[i];
    int cur_tri = count_tri_full(adj);
    std::mt19937_64 rng(seed);
    for (int step = 0; step < 100; ++step) {
        int u = rng() % N, v = rng() % N;
        if (u == v) continue;
        int common = popc64(adj[u] & adj[v]);
        if ((adj[u] >> v) & 1ULL) {
            adj[u] ^= (1ULL << v);
            adj[v] ^= (1ULL << u);
            cur_tri -= common;
        } else {
            adj[u] ^= (1ULL << v);
            adj[v] ^= (1ULL << u);
            cur_tri += common;
        }
        if (cur_tri != count_tri_full(adj)) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 20.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026121839ULL;

    uint64_t seed_deg9[N], seed_unr[N];
    for (int i = 0; i < N; ++i) std::cin >> seed_deg9[i];
    for (int i = 0; i < N; ++i) std::cin >> seed_unr[i];

    bool st_ok = self_test_100(seed_deg9, base_seed ^ 0x5A5AULL);
    if (!st_ok) {
        std::cerr << "SELF_TEST_FAILED\n";
        return 2;
    }

    uint64_t best_deg9_i10 = count_i10(seed_deg9, 1000000ULL);
    uint64_t best_unr_i10 = count_i10(seed_unr, 1000000ULL);
    uint64_t best_deg9_adj[N], best_unr_adj[N];
    for (int i = 0; i < N; ++i) { best_deg9_adj[i] = seed_deg9[i]; best_unr_adj[i] = seed_unr[i]; }

    std::atomic<bool> zero_found(false);
    uint64_t total_evals = 0;
    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        bool enforce_deg9 = (tid % 2 == 0);
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000081ULL);
        uint64_t adj[N];
        for (int i = 0; i < N; ++i) adj[i] = enforce_deg9 ? seed_deg9[i] : seed_unr[i];
        int deg[N];
        for (int i = 0; i < N; ++i) deg[i] = popc64(adj[i]);
        uint64_t cur_i10 = count_i10(adj, 1000000ULL);
        uint64_t loc_best_i10 = cur_i10;
        uint64_t loc_best_adj[N];
        for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];

        int tabu[N][N] = {{0}};
        uint64_t loc_evals = 0;
        int iter = 0;

        while (true) {
            if ((iter & 31) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || zero_found.load()) break;
            }
            iter++;
            uint64_t best_cand_i10 = (1ULL << 60);
            int best_type = -1, bu1 = -1, bv1 = -1, bu2 = -1, bv2 = -1;

            for (int tr = 0; tr < 28; ++tr) {
                int mv = rng() % 3;
                if (mv == 0) {
                    int u = rng() % N, v = rng() % N;
                    if (u >= v) continue;
                    if ((adj[u] >> v) & 1ULL) continue;
                    if ((adj[u] & adj[v]) != 0) continue;
                    if (enforce_deg9 && (deg[u] >= 9 || deg[v] >= 9)) continue;
                    if (tabu[u][v] > iter && cur_i10 > 0) continue;
                    adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                    uint64_t val = count_i10(adj, best_cand_i10 + 1);
                    loc_evals++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    if (val < best_cand_i10) {
                        best_cand_i10 = val; best_type = 0; bu1 = u; bv1 = v;
                    }
                } else if (mv == 1) {
                    int u1 = rng() % N;
                    if (adj[u1] == 0) continue;
                    int k = rng() % deg[u1];
                    uint64_t tmp = adj[u1];
                    int v1 = -1;
                    for (int c = 0; c <= k; ++c) { v1 = ctz64(tmp); tmp &= (tmp - 1); }
                    if (enforce_deg9 && (deg[u1] <= 4 || deg[v1] <= 4)) continue;
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1);
                    deg[u1]--; deg[v1]--;

                    int u2 = rng() % N, v2 = rng() % N;
                    bool ok2 = (u2 < v2) && !((adj[u2] >> v2) & 1ULL) && ((adj[u2] & adj[v2]) == 0);
                    if (ok2 && enforce_deg9 && (deg[u2] >= 9 || deg[v2] >= 9)) ok2 = false;
                    if (ok2 && tabu[u2][v2] <= iter) {
                        adj[u2] |= (1ULL << v2); adj[v2] |= (1ULL << u2);
                        uint64_t val = count_i10(adj, best_cand_i10 + 1);
                        loc_evals++;
                        adj[u2] ^= (1ULL << v2); adj[v2] ^= (1ULL << u2);
                        if (val < best_cand_i10) {
                            best_cand_i10 = val; best_type = 1; bu1 = u1; bv1 = v1; bu2 = u2; bv2 = v2;
                        }
                    }
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1);
                    deg[u1]++; deg[v1]++;
                } else {
                    int u = rng() % N;
                    if (adj[u] == 0) continue;
                    int k = rng() % deg[u];
                    uint64_t tmp = adj[u];
                    int v = -1;
                    for (int c = 0; c <= k; ++c) { v = ctz64(tmp); tmp &= (tmp - 1); }
                    if (enforce_deg9 && (deg[u] <= 4 || deg[v] <= 4)) continue;
                    if (tabu[std::min(u, v)][std::max(u, v)] > iter) continue;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    uint64_t val = count_i10(adj, best_cand_i10 + 1);
                    loc_evals++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    if (val < best_cand_i10) {
                        best_cand_i10 = val; best_type = 2; bu1 = u; bv1 = v;
                    }
                }
            }

            if (best_type == 0) {
                adj[bu1] |= (1ULL << bv1); adj[bv1] |= (1ULL << bu1);
                deg[bu1]++; deg[bv1]++;
                tabu[bu1][bv1] = iter + 11;
                cur_i10 = best_cand_i10;
            } else if (best_type == 1) {
                adj[bu1] ^= (1ULL << bv1); adj[bv1] ^= (1ULL << bu1);
                deg[bu1]--; deg[bv1]--;
                adj[bu2] |= (1ULL << bv2); adj[bv2] |= (1ULL << bu2);
                deg[bu2]++; deg[bv2]++;
                tabu[std::min(bu1, bv1)][std::max(bu1, bv1)] = iter + 9;
                tabu[bu2][bv2] = iter + 9;
                cur_i10 = best_cand_i10;
            } else if (best_type == 2) {
                adj[bu1] ^= (1ULL << bv1); adj[bv1] ^= (1ULL << bu1);
                deg[bu1]--; deg[bv1]--;
                tabu[std::min(bu1, bv1)][std::max(bu1, bv1)] = iter + 11;
                cur_i10 = best_cand_i10;
            }

            if (cur_i10 < loc_best_i10) {
                loc_best_i10 = cur_i10;
                for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];
                if (cur_i10 == 0) zero_found.store(true);
            }
            if (cur_i10 > loc_best_i10 + 40) {
                for (int i = 0; i < N; ++i) { adj[i] = loc_best_adj[i]; deg[i] = popc64(adj[i]); }
                cur_i10 = loc_best_i10;
            }
        }

        #pragma omp critical
        {
            total_evals += loc_evals;
            if (enforce_deg9) {
                if (loc_best_i10 < best_deg9_i10) {
                    best_deg9_i10 = loc_best_i10;
                    for (int i = 0; i < N; ++i) best_deg9_adj[i] = loc_best_adj[i];
                }
            } else {
                if (loc_best_i10 < best_unr_i10) {
                    best_unr_i10 = loc_best_i10;
                    for (int i = 0; i < N; ++i) best_unr_adj[i] = loc_best_adj[i];
                }
            }
        }
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "STATS " << (st_ok ? 1 : 0) << " " << total_evals << " "
              << best_deg9_i10 << " " << best_unr_i10 << " " << el << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_deg9_adj[i];
    std::cout << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_unr_adj[i];
    std::cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_tabu(
    deg9_masks: Sequence[int],
    unr_masks: Sequence[int],
    budget_s: float = 20.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ramsey_tabu_v39.cpp")
        exe = os.path.join(td, "ramsey_tabu_v39")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_RAMSEY_TABU_V39_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"Ramsey Tabu v39 C++ compile failed: {cproc.stderr}")
        inp = (
            " ".join(str(x) for x in deg9_masks) + "\n"
            + " ".join(str(x) for x in unr_masks) + "\n"
        )
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads), str(SEED)],
            input=inp,
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"Ramsey Tabu v39 C++ run failed: {rproc.stderr}")
        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        p = lines[0].split()
        out_deg9 = [int(t) for t in lines[1].split()]
        out_unr = [int(t) for t in lines[2].split()]
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cpp_elapsed_s": round(float(p[5]), 3),
            "time_limit_s": budget_s,
            "seed": SEED,
            "threads": threads,
            "self_test_100_passed": (int(p[1]) == 1),
            "evaluations": int(p[2]),
            "best_deg9_i10": int(p[3]),
            "best_unrestricted_i10": int(p[4]),
        },
        out_deg9,
        out_unr,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_known_args()[0]

    t_all = time.time()
    smoke = bool(args.smoke)
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    base_deg9_info, base_deg9_i10s = verify_ramsey40(SEED_DEG9_MASKS)
    base_unr_info, _ = verify_ramsey40(SEED_UNRESTR_MASKS)
    if not base_deg9_info["ok"] or not base_unr_info["ok"]:
        raise RuntimeError("Base n=40 seed graphs failed verification")

    s1 = run_stage1_exhaustive_cayley40_v39(threads=workers)
    s2, err2 = run_stage2_5v6v_hard_cegar_cpsat(
        SEED_DEG9_MASKS,
        base_deg9_i10s,
        num_workers=workers,
        time_per_case=2.0 if smoke else 8.0,
    )
    s3, best_deg9_masks, best_unr_masks = run_stage3_cpp_tabu(
        SEED_DEG9_MASKS,
        SEED_UNRESTR_MASKS,
        budget_s=2.0 if smoke else 20.0,
        threads=workers,
    )

    if s2["witness_found"] and len(s2["witness_masks"]) == N:
        best_deg9_masks = s2["witness_masks"]

    v_deg9, _ = verify_ramsey40(best_deg9_masks)
    v_unr, _ = verify_ramsey40(best_unr_masks)
    target_ok = bool(v_deg9["is_r3_10_witness"] or v_unr["is_r3_10_witness"])

    acik_hata_kayitlari = list(err2)
    if not target_ok:
        acik_hata_kayitlari.append({
            "component": "ramsey_r3_10_40_global_target",
            "error_type": "TARGET_NOT_REACHED",
            "target": "n=40 triangle-free with I_10=0",
            "best_deg9_I10": int(v_deg9["exact_I10"]),
            "best_unrestricted_I10": int(v_unr["exact_I10"]),
            "seed": SEED,
            "reason": "No 40-vertex R(3,10) witness (I_10=0) was found within the bounded Colab v39 CP-SAT/Tabu run.",
        })

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-5C8A487F8E",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v39_veira8897",
        "hesap": "veira8897",
        "seed": SEED,
        "smoke_mode": smoke,
        "target_r3_10_40_verified": target_ok,
        "target_r3_10_40_status": "KANITLI" if target_ok else "ACIK_HATA_KAYDI",
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "max_rss_mb": max_rss_mb,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_exhaustive_cayley40_v39": s1,
        "stage2_5v6v_hard_cegar_cpsat": {k: v for k, v in s2.items() if k != "witness_masks"},
        "stage3_cpp_multistart_tabu": s3,
        "best_deg9_verification": v_deg9,
        "best_deg9_adj_masks": best_deg9_masks,
        "best_unrestricted_verification": v_unr,
        "best_unrestricted_adj_masks": best_unr_masks,
        "acik_hata_kayitlari": acik_hata_kayitlari,
    }
    blob = json.dumps(result, indent=2)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    main()
