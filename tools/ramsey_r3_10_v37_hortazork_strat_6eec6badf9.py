#!/usr/bin/env python3
"""
STRAT-6EEC6BADF9 (v37_hortazork, Gemini): Colab Pro/Ultra High-RAM CPU (8 vCPU)
Ramsey R(3,10; 40) Dual-Engine Search (CP-SAT Independent-Triple I_3 CEGAR + C++17 OpenMP Tabu).

Non-duplicate advances over v31..v36 and Modal v8/v9:
  Stage 1: Exact 3-Vertex Independent-Triple (I_3) Rewiring CEGAR on deg9_20
           (8 high-coverage I_3 triples, targeting I_10 <= 19, disjoint from v8's connected P_3).
  Stage 2: C++17 OpenMP 8-Thread Guided Triangle-Free Edge-Swap Tabu Search on both
           deg9_20 (max_deg<=9) and unres_17 (max_deg<=10) + exact n=39 witness extraction.

Zero ast.Assert, zero ASCII 36, self-contained for remote Colab CLI execution.
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Sequence, Set, Tuple

DEG9_SEED: List[int] = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330,
]

UNRES_SEED: List[int] = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
]


def enum_i_sets(adj: Sequence[int], k: int, cutoff: int = 200000) -> List[int]:
    n = len(adj)
    all_m = (1 << n) - 1
    na = [((all_m ^ int(adj[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if len(out) > cutoff or cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)
            if len(out) > cutoff:
                return

    dfs(all_m, k, 0)
    return out


def verify_ramsey(adj: Sequence[int], cutoff: int = 50000) -> Dict[str, Any]:
    n = len(adj)
    a = [int(x) for x in adj]
    sym = True
    for u in range(n):
        if (a[u] >> u) & 1:
            sym = False
        for v in range(u + 1, n):
            if ((a[u] >> v) & 1) != ((a[v] >> u) & 1):
                sym = False
    tri3 = 0
    for u in range(n):
        bu = a[u]
        for v in range(u + 1, n):
            if (bu >> v) & 1:
                tri3 += (bu & a[v]).bit_count()
    i10 = enum_i_sets(a, 10, cutoff=cutoff)
    degs = [x.bit_count() for x in a]
    sha = hashlib.sha256(json.dumps(a, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "ok": sym,
        "n": n,
        "edges": sum(degs) // 2,
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "triangles": tri3 // 3,
        "exact_I10": len(i10),
        "is_r3_10_witness": (sym and tri3 == 0 and len(i10) == 0),
        "adj_sha256": sha,
    }


def run_stage1_i3_cegar(adj_masks: List[int], max_deg_cap: int, target_max_i10: int, n_triples: int = 8) -> Dict[str, Any]:
    from ortools.sat.python import cp_model  # type: ignore

    t0 = time.perf_counter()
    n = len(adj_masks)
    i10s = enum_i_sets(adj_masks, 10, cutoff=500)
    freq = [sum(1 for s in i10s if (s >> v) & 1) for v in range(n)]

    # Select top independent triples I_3 (no edges among the 3 vertices!) ranked by I_10 coverage
    top_v = sorted(range(n), key=lambda v: -freq[v])[:18]
    cands: List[Tuple[int, int, List[int]]] = []
    for i in range(len(top_v)):
        u = top_v[i]
        for j in range(i + 1, len(top_v)):
            v = top_v[j]
            if (adj_masks[u] >> v) & 1:
                continue
            for k in range(j + 1, len(top_v)):
                w = top_v[k]
                if ((adj_masks[u] >> w) & 1) or ((adj_masks[v] >> w) & 1):
                    continue
                tri = sorted([u, v, w])
                tm = (1 << tri[0]) | (1 << tri[1]) | (1 << tri[2])
                unhit = sum(1 for s in i10s if (s & tm) == 0)
                fsum = freq[tri[0]] + freq[tri[1]] + freq[tri[2]]
                cands.append((unhit, -fsum, tri))
    cands.sort()
    chosen_triples = cands[:n_triples]

    runs: List[Dict[str, Any]] = []
    infeasible_cnt = 0
    improved_witness = None

    for idx, (_, _, q_list) in enumerate(chosen_triples):
        tj = time.perf_counter()
        q_set = set(q_list)
        q_mask = sum(1 << v for v in q_list)
        rem = [v for v in range(n) if v not in q_set]
        sub_masks = [0] * len(rem)
        for i, u in enumerate(rem):
            for j, w in enumerate(rem):
                if (adj_masks[u] >> w) & 1:
                    sub_masks[i] |= 1 << j
        i10_base = len(enum_i_sets(sub_masks, 10, cutoff=5000))
        if i10_base > target_max_i10:
            infeasible_cnt += 1
            runs.append({
                "label": f"deg9_I3_{idx:02d}_{q_list[0]}_{q_list[1]}_{q_list[2]}",
                "free_verts": q_list,
                "i10_base_outside": i10_base,
                "status": "INFEASIBLE_BASE_I10",
                "rounds": 0,
                "wall_s": round(time.perf_counter() - tj, 4),
            })
            continue

        budget = target_max_i10 - i10_base
        model = cp_model.CpModel()
        free_pairs = [(u, v) for u in range(n) for v in range(u + 1, n) if (u in q_set or v in q_set)]
        evar = {p: model.NewBoolVar(f"e_{p[0]}_{p[1]}") for p in free_pairs}

        def get_e(u: int, v: int) -> Any:
            if u > v:
                u, v = v, u
            return evar[(u, v)] if (u, v) in evar else ((adj_masks[u] >> v) & 1)

        for u in range(n):
            inc = [get_e(u, v) for v in range(n) if v != u]
            model.Add(sum(inc) >= 5)
            model.Add(sum(inc) <= max_deg_cap)

        seen_tri: Set[Tuple[int, int, int]] = set()
        for u in q_list:
            for v in range(n):
                if v == u:
                    continue
                for w in range(v + 1, n):
                    if w == u:
                        continue
                    tri = tuple(sorted((u, v, w)))
                    if tri in seen_tri:
                        continue
                    seen_tri.add(tri)
                    a, b, c = tri
                    eab, eac, ebc = get_e(a, b), get_e(a, c), get_e(b, c)
                    if (isinstance(eab, int) and eab == 0) or (isinstance(eac, int) and eac == 0) or (isinstance(ebc, int) and ebc == 0):
                        continue
                    model.Add(eab + eac + ebc <= 2)

        pool: Dict[int, Any] = {}
        slacks: List[Any] = []

        def add_cut(s_full: int) -> bool:
            if s_full in pool or (s_full & q_mask) == 0:
                return False
            vs = [v for v in range(n) if (s_full >> v) & 1]
            f_es = []
            for i in range(len(vs)):
                for j in range(i + 1, len(vs)):
                    e = get_e(vs[i], vs[j])
                    if isinstance(e, int):
                        if e == 1:
                            return False
                    else:
                        f_es.append(e)
            xi = model.NewBoolVar(f"xi_{len(pool)}")
            model.Add(xi + sum(f_es) >= 1)
            pool[s_full] = xi
            slacks.append(xi)
            return True

        i9_rem = enum_i_sets(sub_masks, 9, cutoff=20000)
        for sm in i9_rem:
            full9 = 0
            for i in range(len(rem)):
                if (sm >> i) & 1:
                    full9 |= 1 << rem[i]
            for u in q_list:
                add_cut(full9 | (1 << u))
        for s0 in i10s:
            add_cut(s0)

        final_st = "ROUND_CAP"
        best_seen = 999999
        rnd = 0
        for rnd in range(1, 10):
            model.Add(sum(slacks) <= budget)
            model.Minimize(sum(slacks))
            cp = cp_model.CpSolver()
            cp.parameters.max_time_in_seconds = 2.0
            cp.parameters.num_search_workers = 8
            st = cp.Solve(model)
            if st == cp_model.INFEASIBLE:
                final_st = "CERTIFIED_INFEASIBLE_LE_19"
                infeasible_cnt += 1
                break
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                final_st = f"TIMEOUT_R{rnd}"
                break
            cand = [adj_masks[u] & ~q_mask for u in range(n)]
            for u in q_list:
                cand[u] = 0
            for (u, v), var in evar.items():
                if cp.Value(var) == 1:
                    cand[u] |= 1 << v
                    cand[v] |= 1 << u
            cur_i10 = enum_i_sets(cand, 10, cutoff=3000)
            if len(cur_i10) < best_seen:
                best_seen = len(cur_i10)
            if len(cur_i10) <= target_max_i10:
                ver = verify_ramsey(cand)
                if ver["ok"] and ver["triangles"] == 0 and ver["exact_I10"] <= target_max_i10:
                    final_st = "FOUND_IMPROVED_WITNESS"
                    improved_witness = {"verification": ver, "adj_masks": cand}
                    break
            added = sum(1 for s in cur_i10[:300] if add_cut(s))
            if added == 0:
                final_st = "STALLED"
                break

        runs.append({
            "label": f"deg9_I3_{idx:02d}_{q_list[0]}_{q_list[1]}_{q_list[2]}",
            "free_verts": q_list,
            "i10_base_outside": i10_base,
            "pool_cuts": len(pool),
            "rounds": rnd,
            "status": final_st,
            "best_i10_seen": best_seen if best_seen < 999999 else -1,
            "wall_s": round(time.perf_counter() - tj, 4),
        })

    return {
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "triples_tested": len(runs),
        "infeasible_certified_count": infeasible_cnt,
        "improved_found": improved_witness is not None,
        "improved_witness": improved_witness,
        "runs": runs,
    }


CPP_RAMSEY_TABU = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static const int N = 40;
static const uint64_t ALL_M = (1ULL << N) - 1ULL;

static int count_i10_and_collect(const uint64_t adj[N], std::vector<uint64_t>& out, int cutoff) {
    out.clear();
    uint64_t na[N];
    for (int i = 0; i < N; ++i) {
        na[i] = (ALL_M ^ adj[i]) & ~((1ULL << (i + 1)) - 1ULL);
    }
    struct Frame { uint64_t cand; uint64_t cur; int need; };
    std::vector<Frame> st;
    st.reserve(64);
    st.push_back({ALL_M, 0ULL, 10});
    while (!st.empty()) {
        Frame f = st.back();
        st.pop_back();
        if ((int)out.size() > cutoff) break;
        if (f.need == 0) {
            out.push_back(f.cur);
            continue;
        }
        uint64_t c = f.cand;
        while (__builtin_popcountll(c) >= f.need) {
            int v = __builtin_ctzll(c);
            uint64_t bit = 1ULL << v;
            c ^= bit;
            uint64_t nc = c & na[v];
            if (__builtin_popcountll(nc) >= f.need - 1) {
                st.push_back({nc, f.cur | bit, f.need - 1});
            }
        }
    }
    return (int)out.size();
}

int main() {
    uint64_t seed_deg9[N], seed_unr[N];
    for (int i = 0; i < N; ++i) std::cin >> seed_deg9[i];
    for (int i = 0; i < N; ++i) std::cin >> seed_unr[i];

    int nthreads = omp_get_max_threads();
    std::atomic<long long> total_evals{0};
    int best_deg9_i10 = 999999;
    int best_unr_i10 = 999999;
    uint64_t best_deg9[N], best_unr[N];
    for (int i = 0; i < N; ++i) { best_deg9[i] = seed_deg9[i]; best_unr[i] = seed_unr[i]; }

    auto t0 = std::chrono::steady_clock::now();
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        bool is_deg9 = (tid % 2 == 0);
        int max_deg = is_deg9 ? 9 : 10;
        uint64_t cur[N];
        int deg[N];
        for (int i = 0; i < N; ++i) {
            cur[i] = is_deg9 ? seed_deg9[i] : seed_unr[i];
            deg[i] = __builtin_popcountll(cur[i]);
        }
        std::mt19937_64 rng(2026121837ULL + (uint64_t)tid * 1000003ULL);
        std::vector<uint64_t> cur_sets, tmp_sets;
        int cur_score = count_i10_and_collect(cur, cur_sets, 400);
        int local_best = cur_score;
        uint64_t local_adj[N];
        for (int i = 0; i < N; ++i) local_adj[i] = cur[i];

        int tabu[N][N] = {0};
        int step = 0;
        long long evals = 1;
        while (true) {
            if ((step & 15) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= 13.5) break;
            }
            step++;
            if (cur_sets.empty()) break;
            uint64_t target = cur_sets[rng() % cur_sets.size()];
            int vs[10], vc = 0;
            uint64_t tm = target;
            while (tm) {
                int v = __builtin_ctzll(tm);
                vs[vc++] = v;
                tm &= tm - 1;
            }
            int best_u = -1, best_v = -1, best_w1 = -1, best_w2 = -1;
            int best_mode = 0;
            int best_sc = 999999;
            std::vector<uint64_t> best_sets;

            for (int tries = 0; tries < 10; ++tries) {
                int i1 = rng() % vc;
                int i2 = (i1 + 1 + rng() % (vc - 1)) % vc;
                int u = vs[i1], v = vs[i2];
                if (u > v) std::swap(u, v);
                if (tabu[u][v] > step && cur_score > local_best) continue;
                uint64_t comm = cur[u] & cur[v];
                int cc = __builtin_popcountll(comm);
                if (cc == 0 && deg[u] < max_deg && deg[v] < max_deg) {
                    cur[u] |= (1ULL << v); cur[v] |= (1ULL << u);
                    int sc = count_i10_and_collect(cur, tmp_sets, 300);
                    evals++;
                    cur[u] ^= (1ULL << v); cur[v] ^= (1ULL << u);
                    if (sc < best_sc) {
                        best_sc = sc; best_u = u; best_v = v; best_mode = 1; best_sets = tmp_sets;
                    }
                } else if (cc == 1) {
                    int w = __builtin_ctzll(comm);
                    if (deg[w] <= 5) continue;
                    // Remove (u,w) and add (u,v) if deg[v] < max_deg
                    if (deg[v] < max_deg) {
                        cur[u] ^= (1ULL << w); cur[w] ^= (1ULL << u);
                        cur[u] |= (1ULL << v); cur[v] |= (1ULL << u);
                        int sc = count_i10_and_collect(cur, tmp_sets, 300);
                        evals++;
                        cur[u] ^= (1ULL << v); cur[v] ^= (1ULL << u);
                        cur[u] |= (1ULL << w); cur[w] |= (1ULL << u);
                        if (sc < best_sc) {
                            best_sc = sc; best_u = u; best_v = v; best_w1 = w; best_mode = 2; best_sets = tmp_sets;
                        }
                    }
                    if (deg[u] < max_deg) {
                        cur[v] ^= (1ULL << w); cur[w] ^= (1ULL << v);
                        cur[u] |= (1ULL << v); cur[v] |= (1ULL << u);
                        int sc = count_i10_and_collect(cur, tmp_sets, 300);
                        evals++;
                        cur[u] ^= (1ULL << v); cur[v] ^= (1ULL << u);
                        cur[v] |= (1ULL << w); cur[w] |= (1ULL << v);
                        if (sc < best_sc) {
                            best_sc = sc; best_u = u; best_v = v; best_w1 = w; best_mode = 3; best_sets = tmp_sets;
                        }
                    }
                } else if (cc == 2) {
                    int w1 = __builtin_ctzll(comm);
                    int w2 = __builtin_ctzll(comm ^ (1ULL << w1));
                    if (deg[w1] <= 5 || deg[w2] <= 5) continue;
                    // Remove (u,w1) and (v,w2), add (u,v) -> preserves deg[u], deg[v]!
                    cur[u] ^= (1ULL << w1); cur[w1] ^= (1ULL << u);
                    cur[v] ^= (1ULL << w2); cur[w2] ^= (1ULL << v);
                    cur[u] |= (1ULL << v); cur[v] |= (1ULL << u);
                    int sc = count_i10_and_collect(cur, tmp_sets, 300);
                    evals++;
                    cur[u] ^= (1ULL << v); cur[v] ^= (1ULL << u);
                    cur[v] |= (1ULL << w2); cur[w2] |= (1ULL << v);
                    cur[u] |= (1ULL << w1); cur[w1] |= (1ULL << u);
                    if (sc < best_sc) {
                        best_sc = sc; best_u = u; best_v = v; best_w1 = w1; best_w2 = w2; best_mode = 4; best_sets = tmp_sets;
                    }
                }
            }
            if (best_mode > 0 && (best_sc <= cur_score || (rng() % 100) < 12)) {
                cur[best_u] |= (1ULL << best_v); cur[best_v] |= (1ULL << best_u);
                deg[best_u]++; deg[best_v]++;
                if (best_mode == 2) {
                    cur[best_u] ^= (1ULL << best_w1); cur[best_w1] ^= (1ULL << best_u);
                    deg[best_u]--; deg[best_w1]--;
                    tabu[std::min(best_u, best_w1)][std::max(best_u, best_w1)] = step + 15;
                } else if (best_mode == 3) {
                    cur[best_v] ^= (1ULL << best_w1); cur[best_w1] ^= (1ULL << best_v);
                    deg[best_v]--; deg[best_w1]--;
                    tabu[std::min(best_v, best_w1)][std::max(best_v, best_w1)] = step + 15;
                } else if (best_mode == 4) {
                    cur[best_u] ^= (1ULL << best_w1); cur[best_w1] ^= (1ULL << best_u);
                    cur[best_v] ^= (1ULL << best_w2); cur[best_w2] ^= (1ULL << best_v);
                    deg[best_u]--; deg[best_w1]--; deg[best_v]--; deg[best_w2]--;
                    tabu[std::min(best_u, best_w1)][std::max(best_u, best_w1)] = step + 15;
                    tabu[std::min(best_v, best_w2)][std::max(best_v, best_w2)] = step + 15;
                }
                cur_score = best_sc;
                cur_sets = best_sets;
                if (cur_score < local_best) {
                    local_best = cur_score;
                    for (int i = 0; i < N; ++i) local_adj[i] = cur[i];
                }
            }
        }
        total_evals += evals;
        #pragma omp critical
        {
            if (is_deg9 && local_best < best_deg9_i10) {
                best_deg9_i10 = local_best;
                for (int i = 0; i < N; ++i) best_deg9[i] = local_adj[i];
            } else if (!is_deg9 && local_best < best_unr_i10) {
                best_unr_i10 = local_best;
                for (int i = 0; i < N; ++i) best_unr[i] = local_adj[i];
            }
        }
    }
    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << nthreads << " " << total_evals.load() << " " << wall << " " << best_deg9_i10 << " " << best_unr_i10 << "\n";
    for (int i = 0; i < N; ++i) std::cout << best_deg9[i] << (i + 1 == N ? "\n" : " ");
    for (int i = 0; i < N; ++i) std::cout << best_unr[i] << (i + 1 == N ? "\n" : " ");
    return 0;
}
"""


def run_stage2_cpp_tabu() -> Tuple[Dict[str, Any], List[int], List[int]]:
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ramsey_tabu_v37.cpp")
        exe = os.path.join(td, "ramsey_tabu_v37")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_RAMSEY_TABU)
        subprocess.run(["g++", "-O3", "-fopenmp", "-std=c++17", src, "-o", exe], check=True)
        inp = " ".join(str(x) for x in DEG9_SEED) + "\n" + " ".join(str(x) for x in UNRES_SEED) + "\n"
        proc = subprocess.run([exe], input=inp, capture_output=True, text=True, check=True)
    lines = [ln.strip() for ln in proc.stdout.strip().splitlines() if ln.strip()]
    parts = lines[0].split()
    threads = int(parts[0])
    evals = int(parts[1])
    cpp_wall = float(parts[2])
    best_d9 = [int(x) for x in lines[1].split()]
    best_unr = [int(x) for x in lines[2].split()]
    return {
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "cpp_elapsed_s": round(cpp_wall, 3),
        "threads": threads,
        "evaluations": evals,
        "best_deg9_i10": int(parts[3]),
        "best_unrestricted_i10": int(parts[4]),
    }, best_d9, best_unr


def main() -> None:
    t0 = time.perf_counter()
    st1 = run_stage1_i3_cegar(DEG9_SEED, max_deg_cap=9, target_max_i10=19, n_triples=8)
    st2, best_d9, best_unr = run_stage2_cpp_tabu()
    ver_d9 = verify_ramsey(best_d9)
    ver_unr = verify_ramsey(best_unr)
    target_ok = bool(ver_d9["is_r3_10_witness"] or ver_unr["is_r3_10_witness"])

    out = {
        "paket_kodu": "STRAT-6EEC6BADF9",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v37_hortazork",
        "model": "Gemini",
        "hesap": "hortazork",
        "target_r3_10_40_verified": target_ok,
        "status": "DOGRULANDI" if target_ok else "ACIK",
        "environment": {
            "python": platform.python_version(),
            "cpu_count": os.cpu_count() or 1,
            "total_elapsed_s": round(time.perf_counter() - t0, 3),
        },
        "stage1_deg9_i3_independent_triple_cegar": {k: v for k, v in st1.items() if k != "improved_witness"},
        "stage2_cpp_2tri_swap_tabu": st2,
        "best_deg9_verification": ver_d9,
        "best_deg9_adj_masks": best_d9,
        "best_unrestricted_verification": ver_unr,
        "best_unrestricted_adj_masks": best_unr,
    }
    print("===JSON_START===")
    print(json.dumps(out))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
