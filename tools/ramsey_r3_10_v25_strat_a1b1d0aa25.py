#!/usr/bin/env python3
"""
STRAT-A1B1D0AA25 (v25): Ramsey R(3,10; 40) Parallel Search on Colab Pro/Ultra
New methods vs v1..v24:
  Stage 0: Exact Incremental Delta-I10 Self-Test (100/100 random flips vs full bitmask I10)
  Stage 1: 8-Thread C++17 OpenMP I10-Guided Tabu + Exact Compound Triangle-Repair + Parallel Tempering:
           - Seeds from v24 records: V24_DEG9_I10_20 (exact_I10=20, max_deg=9) & V24_ANY_I10_17 (exact_I10=17, max_deg=10)
           - Explicitly enumerates current I10 sets (<0.1ms) and scores every non-edge (u,v) by hit_count[u][v]
           - Performs exact compound triangle-repair moves: add I10-hitting non-edge (u,v) and delete
             1..2 common-neighbor edges (u,w)/(v,w) to remain strictly triangle-free while smashing I10
           - Enforces edge Tabu tenure + dynamic restarts with targeted vertex-rewire
  Stage 2: Boundary-Free Star-Core Hamming-Ball CEGAR CP-SAT (OR-Tools):
           - Frees ALL edges incident to the top-k hottest I10 vertices (internal + boundary edges,
             fixing v24's core-only infeasibility), subject to triangle-free, 4<=deg<=9, Hamming budget d_max.
Outputs verified JSON between ===JSON_START=== and ===JSON_END===.
"""

import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import time

T0 = time.time()

try:
    import ortools
    from ortools.sat.python import cp_model
except ImportError:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "ortools"])
    import ortools
    from ortools.sat.python import cp_model

SMOKE = ("--smoke" in sys.argv)
BUDGET_CPP = 3.0 if SMOKE else 85.0
BUDGET_CPSAT = 2.0 if SMOKE else 40.0

# v24 best max_deg<=9 record (exact_I10=20, edges=176, triangles=0)
SEED_V24_DEG9_20 = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330
]

# v24 best unrestricted record (exact_I10=17, edges=175, max_deg=10, triangles=0)
SEED_V24_ANY_17 = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330
]


def verify_ramsey_40(adj_masks):
    n = len(adj_masks)
    assert n == 40
    for i in range(n):
        if (adj_masks[i] >> i) & 1:
            return {"ok": False, "reason": "self_loop"}
        for j in range(i + 1, n):
            if ((adj_masks[i] >> j) & 1) != ((adj_masks[j] >> i) & 1):
                return {"ok": False, "reason": "asymmetric"}
    degs = [m.bit_count() for m in adj_masks]
    edges = sum(degs) // 2
    tri = 0
    for i in range(n):
        mi = adj_masks[i]
        m = mi >> (i + 1)
        j = i + 1
        while m:
            lsb = m & -m
            jj = j + lsb.bit_length() - 1
            tri += ((mi & adj_masks[jj]) >> (jj + 1)).bit_count()
            m ^= lsb
    all_mask = (1 << n) - 1
    non_adj = [((~adj_masks[i]) & all_mask) & ~(1 << i) for i in range(n)]
    i10_list = []

    def dfs(cand, chosen):
        need = 10 - len(chosen)
        if need == 0:
            i10_list.append(tuple(chosen))
            return
        if cand.bit_count() < need:
            return
        m = cand
        while m:
            if m.bit_count() < need:
                break
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            chosen.append(v)
            dfs(m & non_adj[v], chosen)
            chosen.pop()

    dfs(all_mask, [])
    deg_hist = {}
    for d in degs:
        deg_hist[str(d)] = deg_hist.get(str(d), 0) + 1
    sha = hashlib.sha256(json.dumps(adj_masks, separators=(",", ":")).encode()).hexdigest()
    return {
        "ok": True,
        "n": n,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "deg_hist": dict(sorted(deg_hist.items(), key=lambda kv: int(kv[0]))),
        "triangles": tri,
        "exact_I10": len(i10_list),
        "deg_valid_4_9": (min(degs) >= 4 and max(degs) <= 9),
        "is_ramsey_witness": (tri == 0 and len(i10_list) == 0),
        "sha256": sha,
        "adj_masks": adj_masks,
        "i10_sets": i10_list,
    }


CPP_CODE = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 40;
static constexpr uint64_t ALL_MASK = (1ULL << N) - 1ULL;

struct XorShift64 {
    uint64_t s;
    XorShift64(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        return s = x;
    }
    inline int randint(int lo, int hi) { return lo + (int)(next() % (uint64_t)(hi - lo + 1)); }
    inline double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

inline int popcnt(uint64_t x) { return __builtin_popcountll(x); }
inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

int count_ik(const uint64_t non_adj[N], uint64_t cand, int k) {
    if (k == 0) return 1;
    int pc = popcnt(cand);
    if (pc < k) return 0;
    if (k == 1) return pc;
    if (k == 2) {
        int tot = 0;
        uint64_t m = cand;
        while (m) {
            int v = ctz(m);
            m &= m - 1;
            tot += popcnt(m & non_adj[v]);
        }
        return tot;
    }
    int tot = 0;
    uint64_t m = cand;
    while (m) {
        if (popcnt(m) < k) break;
        int v = ctz(m);
        m &= m - 1;
        tot += count_ik(non_adj, m & non_adj[v], k - 1);
    }
    return tot;
}

void collect_i10(const uint64_t non_adj[N], uint64_t cand, int k, uint64_t cur_mask,
                 vector<uint64_t>& out, int limit) {
    if ((int)out.size() >= limit) return;
    if (k == 0) { out.push_back(cur_mask); return; }
    if (popcnt(cand) < k) return;
    uint64_t m = cand;
    while (m) {
        if (popcnt(m) < k || (int)out.size() >= limit) break;
        int v = ctz(m);
        m &= m - 1;
        collect_i10(non_adj, m & non_adj[v], k - 1, cur_mask | (1ULL << v), out, limit);
    }
}

int count_all_i10(const uint64_t adj[N]) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
    return count_ik(non_adj, ALL_MASK, 10);
}

int count_triangles(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t m = adj[i] >> (i + 1);
        while (m) {
            int j = i + 1 + ctz(m);
            m &= m - 1;
            tri += popcnt((adj[i] & adj[j]) >> (j + 1));
        }
    }
    return tri;
}

inline int delta_i10_toggle(const uint64_t adj[N], const uint64_t non_adj[N], int u, int v) {
    uint64_t closed_uv = adj[u] | adj[v] | (1ULL << u) | (1ULL << v);
    uint64_t rem = ALL_MASK & ~closed_uv;
    int c8 = count_ik(non_adj, rem, 8);
    bool has_e = (adj[u] >> v) & 1ULL;
    return has_e ? c8 : -c8;
}

int main(int argc, char** argv) {
    double budget_sec = atof(argv[1]);
    string seed_file = argv[2];
    string out_file = argv[3];

    uint64_t seed_deg9[N], seed_any17[N];
    {
        ifstream fin(seed_file);
        for (int i = 0; i < N; ++i) fin >> seed_deg9[i];
        for (int i = 0; i < N; ++i) fin >> seed_any17[i];
    }

    // Stage 0: 100-flip exact delta_i10 self-test
    bool self_test_ok = true;
    {
        uint64_t a[N], na[N];
        memcpy(a, seed_deg9, sizeof(a));
        for (int i = 0; i < N; ++i) na[i] = ((~a[i]) & ALL_MASK) & ~(1ULL << i);
        int cur_i10 = count_all_i10(a);
        XorShift64 rng(909090ULL);
        for (int t = 0; t < 100; ++t) {
            int u = rng.randint(0, N - 1);
            int v = rng.randint(0, N - 1);
            if (u == v) { t--; continue; }
            int d_pred = delta_i10_toggle(a, na, u, v);
            a[u] ^= (1ULL << v); a[v] ^= (1ULL << u);
            na[u] ^= (1ULL << v); na[v] ^= (1ULL << u);
            int exact_after = count_all_i10(a);
            if (cur_i10 + d_pred != exact_after) {
                self_test_ok = false;
                break;
            }
            cur_i10 = exact_after;
        }
    }

    int nthreads = omp_get_max_threads();
    double t_start = omp_get_wtime();

    int best_deg9_i10 = count_all_i10(seed_deg9);
    uint64_t best_deg9_adj[N];
    memcpy(best_deg9_adj, seed_deg9, sizeof(best_deg9_adj));

    int best_any_i10 = count_all_i10(seed_any17);
    uint64_t best_any_adj[N];
    memcpy(best_any_adj, seed_any17, sizeof(best_any_adj));

    long long total_evals = 0;
    long long total_moves = 0;
    long long total_compound_moves = 0;
    long long total_deg9_hits = 0;
    int found_ramsey = 0;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        XorShift64 rng(0xBADC0FFEE0DDF00DULL ^ (uint64_t)(tid + 1) * 1442695040888963407ULL);

        uint64_t adj[N], non_adj[N];
        int deg[N];
        int tabu[N][N];
        memset(tabu, 0, sizeof(tabu));

        auto load_state = [&](const uint64_t src[N]) {
            memcpy(adj, src, sizeof(adj));
            for (int i = 0; i < N; ++i) {
                non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
                deg[i] = popcnt(adj[i]);
            }
        };

        // 0,1,2: strict deg<=9 I10-guided compound tabu
        // 3,4,5: repair from any17 toward deg<=9 with I10-guided compound tabu
        // 6,7:   unrestricted / soft-triangle tunneling parallel tempering
        int role = tid % 8;
        bool strict_deg9 = (role < 3);
        bool repair_mode = (role >= 3 && role < 6);
        load_state(strict_deg9 ? seed_deg9 : seed_any17);

        int cur_tri = count_triangles(adj);
        int cur_i10 = count_all_i10(adj);
        int cur_deg_ov = 0;
        for (int i = 0; i < N; ++i) if (deg[i] > 9) cur_deg_ov += (deg[i] - 9);

        double T_base = strict_deg9 ? (0.25 + 0.30 * role)
                       : (repair_mode ? (0.35 + 0.35 * (role - 3)) : (0.60 + 0.70 * (role - 6)));
        double w_tri = (role >= 6) ? 14.0 : 28.0;
        double w_deg = strict_deg9 ? 35.0 : (repair_mode ? 6.0 : 1.5);

        auto energy = [&](int i10, int tri, int dov) -> double {
            return (double)i10 + w_tri * (double)tri + w_deg * (double)dov;
        };

        auto toggle_raw = [&](int u, int v) {
            bool had = (adj[u] >> v) & 1ULL;
            if (had) {
                if (deg[u] > 9) cur_deg_ov--;
                if (deg[v] > 9) cur_deg_ov--;
                deg[u]--; deg[v]--;
            } else {
                deg[u]++; deg[v]++;
                if (deg[u] > 9) cur_deg_ov++;
                if (deg[v] > 9) cur_deg_ov++;
            }
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            non_adj[u] ^= (1ULL << v); non_adj[v] ^= (1ULL << u);
        };

        long long loc_evals = 0, loc_moves = 0, loc_compound = 0, loc_deg9_hits = 0;
        int step = 0, stag = 0;
        vector<uint64_t> i10_cache;
        i10_cache.reserve(64);
        int hit_cnt[N][N];

        while (omp_get_wtime() - t_start < budget_sec && !found_ramsey) {
            step++;
            double cur_E = energy(cur_i10, cur_tri, cur_deg_ov);

            if (cur_tri == 0 && cur_i10 > 0 && cur_i10 <= 60 && (rng.randint(0, 9) < 8)) {
                // I10-GUIDED COMPOUND TRIANGLE-REPAIR TABU MOVE
                i10_cache.clear();
                collect_i10(non_adj, ALL_MASK, 10, 0ULL, i10_cache, 60);
                memset(hit_cnt, 0, sizeof(hit_cnt));
                for (uint64_t mask : i10_cache) {
                    int verts[10], vc = 0;
                    uint64_t m = mask;
                    while (m) { verts[vc++] = ctz(m); m &= m - 1; }
                    for (int a = 0; a < vc; ++a)
                        for (int b = a + 1; b < vc; ++b)
                            hit_cnt[verts[a]][verts[b]]++;
                }

                // Gather candidate non-edges that hit >=1 I10 and have <=2 common neighbors
                struct Cand { int u, v, hits, cn; };
                vector<Cand> cands;
                cands.reserve(128);
                for (int u = 0; u < N; ++u) {
                    uint64_t nm = non_adj[u] >> (u + 1);
                    while (nm) {
                        int v = u + 1 + ctz(nm);
                        nm &= nm - 1;
                        int h = hit_cnt[u][v];
                        if (h == 0) continue;
                        int cn = popcnt(adj[u] & adj[v]);
                        if (cn <= ((rng.randint(0,9) < 7) ? 1 : 2)) cands.push_back({u, v, h, cn});
                    }
                }

                if (!cands.empty()) {
                    // Shuffle and inspect up to 24 top-hitting candidates
                    sort(cands.begin(), cands.end(), [&](const Cand& a, const Cand& b) {
                        return (a.hits * 4 - a.cn * 3) > (b.hits * 4 - b.cn * 3);
                    });
                    int lim = min((int)cands.size(), 10);

                    double best_E = 1e18;
                    int best_u = -1, best_v = -1;
                    vector<pair<int,int>> best_dels;
                    int best_new_i10 = cur_i10;

                    for (int ci = 0; ci < lim; ++ci) {
                        int u = cands[ci].u, v = cands[ci].v;
                        bool is_tabu = (tabu[u][v] > step);
                        uint64_t common = adj[u] & adj[v];
                        int cn_v[2], cnc = 0;
                        while (common) { cn_v[cnc++] = ctz(common); common &= common - 1; }

                        // Add (u,v)
                        int di_add = delta_i10_toggle(adj, non_adj, u, v);
                        loc_evals++;
                        toggle_raw(u, v);
                        int tmp_i10 = cur_i10 + di_add;

                        if (cnc == 0) {
                            double cand_E = energy(tmp_i10, 0, cur_deg_ov);
                            bool asp = (tmp_i10 < best_any_i10) || (cur_deg_ov == 0 && tmp_i10 < best_deg9_i10);
                            if ((!is_tabu || asp) && cand_E < best_E) {
                                best_E = cand_E; best_u = u; best_v = v;
                                best_dels.clear(); best_new_i10 = tmp_i10;
                            }
                        } else if (cnc == 1) {
                            int w = cn_v[0];
                            // Try deleting (u,w) or (v,w)
                            for (int side = 0; side < 2; ++side) {
                                int a = (side == 0) ? u : v;
                                if (tabu[min(a,w)][max(a,w)] > step && tmp_i10 >= best_any_i10) continue;
                                int di_del = delta_i10_toggle(adj, non_adj, a, w);
                                loc_evals++;
                                toggle_raw(a, w);
                                int fin_i10 = tmp_i10 + di_del;
                                double cand_E = energy(fin_i10, 0, cur_deg_ov);
                                bool asp = (fin_i10 < best_any_i10) || (cur_deg_ov == 0 && fin_i10 < best_deg9_i10);
                                if ((!is_tabu || asp) && cand_E < best_E) {
                                    best_E = cand_E; best_u = u; best_v = v;
                                    best_dels = {{a, w}}; best_new_i10 = fin_i10;
                                }
                                toggle_raw(a, w);
                            }
                        } else if (cnc == 2) {
                            int w0 = cn_v[0], w1 = cn_v[1];
                            for (int s0 = 0; s0 < 2; ++s0) {
                                int a0 = (s0 == 0) ? u : v;
                                int di0 = delta_i10_toggle(adj, non_adj, a0, w0);
                                loc_evals++;
                                toggle_raw(a0, w0);
                                for (int s1 = 0; s1 < 2; ++s1) {
                                    int a1 = (s1 == 0) ? u : v;
                                    int di1 = delta_i10_toggle(adj, non_adj, a1, w1);
                                    loc_evals++;
                                    toggle_raw(a1, w1);
                                    int fin_i10 = tmp_i10 + di0 + di1;
                                    double cand_E = energy(fin_i10, 0, cur_deg_ov);
                                    bool asp = (fin_i10 < best_any_i10) || (cur_deg_ov == 0 && fin_i10 < best_deg9_i10);
                                    if ((!is_tabu || asp) && cand_E < best_E) {
                                        best_E = cand_E; best_u = u; best_v = v;
                                        best_dels = {{a0, w0}, {a1, w1}}; best_new_i10 = fin_i10;
                                    }
                                    toggle_raw(a1, w1);
                                }
                                toggle_raw(a0, w0);
                            }
                        }
                        // Revert (u,v)
                        toggle_raw(u, v);
                    }

                    if (best_u >= 0 && (best_E <= cur_E || rng.uniform() < exp(-(best_E - cur_E) / T_base))) {
                        toggle_raw(best_u, best_v);
                        tabu[min(best_u, best_v)][max(best_u, best_v)] = step + rng.randint(5, 14);
                        for (auto& e : best_dels) {
                            toggle_raw(e.first, e.second);
                            tabu[min(e.first, e.second)][max(e.first, e.second)] = step + rng.randint(5, 14);
                        }
                        cur_i10 = best_new_i10;
                        cur_tri = 0;
                        loc_moves++;
                        loc_compound++;
                        stag = (best_E < cur_E) ? 0 : stag + 1;
                    } else {
                        stag++;
                    }
                } else {
                    stag++;
                }
            } else {
                // Soft-triangle / general single-edge move (especially for degree repair & barrier crossing)
                int best_u = -1, best_v = -1, best_di = 0, best_dt = 0;
                double best_dE = 1e18;
                for (int k = 0; k < 16; ++k) {
                    int u = rng.randint(0, N - 1);
                    int v = rng.randint(0, N - 1);
                    if (u == v) continue;
                    bool had = (adj[u] >> v) & 1ULL;
                    int d_tri = popcnt(adj[u] & adj[v]);
                    if (had) d_tri = -d_tri;
                    if (cur_tri + d_tri > 2) continue;
                    int d_dov = 0;
                    if (had) {
                        if (deg[u] > 9) d_dov--;
                        if (deg[v] > 9) d_dov--;
                    } else {
                        if (deg[u] >= 9) d_dov++;
                        if (deg[v] >= 9) d_dov++;
                    }
                    if (strict_deg9 && cur_deg_ov + d_dov > 1) continue;
                    int d_i10 = delta_i10_toggle(adj, non_adj, u, v);
                    loc_evals++;
                    double cand_E = energy(cur_i10 + d_i10, cur_tri + d_tri, cur_deg_ov + d_dov);
                    double dE = cand_E - cur_E;
                    if (dE < best_dE) {
                        best_dE = dE; best_u = u; best_v = v; best_di = d_i10; best_dt = d_tri;
                    }
                }
                if (best_u >= 0 && (best_dE <= 0.0 || rng.uniform() < exp(-best_dE / T_base))) {
                    toggle_raw(best_u, best_v);
                    cur_i10 += best_di;
                    cur_tri += best_dt;
                    tabu[min(best_u, best_v)][max(best_u, best_v)] = step + rng.randint(4, 11);
                    loc_moves++;
                    stag = (best_dE < 0.0) ? 0 : stag + 1;
                } else {
                    stag++;
                }
            }

            if (cur_tri == 0) {
                if (cur_deg_ov == 0) {
                    loc_deg9_hits++;
                    if (cur_i10 < best_deg9_i10) {
                        #pragma omp critical
                        {
                            if (cur_i10 < best_deg9_i10) {
                                best_deg9_i10 = cur_i10;
                                memcpy(best_deg9_adj, adj, sizeof(adj));
                                if (cur_i10 == 0) found_ramsey = 1;
                            }
                        }
                    }
                }
                if (cur_i10 < best_any_i10) {
                    #pragma omp critical
                    {
                        if (cur_i10 < best_any_i10) {
                            best_any_i10 = cur_i10;
                            memcpy(best_any_adj, adj, sizeof(adj));
                            if (cur_i10 == 0) found_ramsey = 1;
                        }
                    }
                }
            }

            if (stag > 2500) {
                #pragma omp critical
                {
                    if (strict_deg9) load_state(best_deg9_adj);
                    else load_state((rng.next() & 1) ? best_any_adj : best_deg9_adj);
                }
                // Targeted perturbation: wipe 1 or 2 vertices and greedily rewire triangle-free
                int wipes = (rng.next() & 1) ? 1 : 2;
                for (int ww = 0; ww < wipes; ++ww) {
                    int wv = rng.randint(0, N - 1);
                    uint64_t nw = adj[wv];
                    while (nw) {
                        int nb = ctz(nw); nw &= nw - 1;
                        toggle_raw(wv, nb);
                    }
                    vector<int> cands;
                    for (int u = 0; u < N; ++u) if (u != wv && deg[u] < 9) cands.push_back(u);
                    for (int i = (int)cands.size() - 1; i > 0; --i) swap(cands[i], cands[rng.randint(0, i)]);
                    for (int u : cands) {
                        if (deg[wv] >= 9) break;
                        if ((adj[wv] & adj[u]) == 0ULL) toggle_raw(wv, u);
                    }
                }
                cur_tri = count_triangles(adj);
                cur_i10 = count_all_i10(adj);
                cur_deg_ov = 0;
                for (int i = 0; i < N; ++i) if (deg[i] > 9) cur_deg_ov += (deg[i] - 9);
                memset(tabu, 0, sizeof(tabu));
                stag = 0;
            }
        }

        #pragma omp critical
        {
            total_evals += loc_evals;
            total_moves += loc_moves;
            total_compound_moves += loc_compound;
            total_deg9_hits += loc_deg9_hits;
        }
    }
    double elapsed_s = omp_get_wtime() - t_start;

    ofstream fout(out_file);
    fout << "{\n";
    fout << "  \"self_test_100_passed\": " << (self_test_ok ? "true" : "false") << ",\n";
    fout << "  \"threads\": " << nthreads << ",\n";
    fout << "  \"elapsed_s\": " << elapsed_s << ",\n";
    fout << "  \"total_evals\": " << total_evals << ",\n";
    fout << "  \"total_moves\": " << total_moves << ",\n";
    fout << "  \"total_compound_moves\": " << total_compound_moves << ",\n";
    fout << "  \"total_deg9_hits\": " << total_deg9_hits << ",\n";
    fout << "  \"best_deg9_i10\": " << best_deg9_i10 << ",\n";
    fout << "  \"best_any_i10\": " << best_any_i10 << ",\n";
    fout << "  \"best_deg9_adj\": [";
    for (int i = 0; i < N; ++i) fout << (i?",":"") << best_deg9_adj[i];
    fout << "],\n";
    fout << "  \"best_any_adj\": [";
    for (int i = 0; i < N; ++i) fout << (i?",":"") << best_any_adj[i];
    fout << "]\n}\n";
    return 0;
}
"""


def run_boundary_star_cegar_cpsat(base_adj, budget_s, workers):
    """
    Boundary-Free Star-Core Hamming-Ball CEGAR CP-SAT:
    Frees ALL edges incident to a hot vertex set S (both internal edges in S and
    boundary edges between S and V\\S), bounded by Hamming distance d_max from base_adj.
    """
    t_start = time.time()
    best_ver = verify_ramsey_40(base_adj)
    best_adj = list(base_adj)
    best_i10 = best_ver["exact_I10"]
    i10_sets = best_ver["i10_sets"]

    freq = [0]*40
    for s in i10_sets:
        for v in s:
            freq[v] += 1
    ranked = sorted(range(40), key=lambda v: (-freq[v], v))

    configs = [(5, 10), (6, 12), (7, 14), (8, 16)] if not SMOKE else [(4, 8)]
    logs = []
    total_solves = 0
    total_cuts = 0

    for core_k, d_max in configs:
        if time.time() - t_start >= budget_s or best_i10 == 0:
            break
        S = set(ranked[:core_k])
        # Free ALL edges incident to S (internal + boundary)
        var_pairs = [(u, v) for u in range(40) for v in range(u + 1, 40) if (u in S or v in S)]
        model = cp_model.CpModel()
        x = {(u, v): model.NewBoolVar(f"e_{u}_{v}") for (u, v) in var_pairs}

        def edge_expr(u, v):
            if u > v:
                u, v = v, u
            if (u, v) in x:
                return x[(u, v)]
            return 1 if ((best_adj[u] >> v) & 1) else 0

        # Triangle-free constraints for all triples touching S
        for u in range(40):
            for v in range(u + 1, 40):
                for w in range(v + 1, 40):
                    if not (u in S or v in S or w in S):
                        continue
                    e1 = edge_expr(u, v)
                    e2 = edge_expr(u, w)
                    e3 = edge_expr(v, w)
                    n_int = int(isinstance(e1, int)) + int(isinstance(e2, int)) + int(isinstance(e3, int))
                    if n_int == 3:
                        continue
                    if n_int == 2:
                        # Only 1 variable; if both constants are 1, force var == 0
                        vals = [e for e in (e1, e2, e3) if isinstance(e, int)]
                        var = [e for e in (e1, e2, e3) if not isinstance(e, int)][0]
                        if vals[0] == 1 and vals[1] == 1:
                            model.Add(var == 0)
                    else:
                        model.Add(e1 + e2 + e3 <= 2)

        # Degree constraints for all 40 vertices
        for u in range(40):
            terms = [edge_expr(u, w) for w in range(40) if w != u]
            c_sum = sum(t for t in terms if isinstance(t, int))
            v_terms = [t for t in terms if not isinstance(t, int)]
            if v_terms:
                model.Add(c_sum + sum(v_terms) <= 9)
                model.Add(c_sum + sum(v_terms) >= 4)

        # Hamming distance budget from base_adj
        diff_terms = []
        for (u, v), var in x.items():
            base_val = (best_adj[u] >> v) & 1
            diff_terms.append((1 - var) if base_val else var)
        model.Add(sum(diff_terms) <= d_max)

        # Initial I10 hitting-set cuts
        seen_cuts = set()
        for iset in i10_sets:
            key = tuple(iset)
            if key in seen_cuts:
                continue
            seen_cuts.add(key)
            terms = [edge_expr(iset[a], iset[b]) for a in range(10) for b in range(a + 1, 10)]
            if any(isinstance(t, int) and t == 1 for t in terms):
                continue
            vterms = [t for t in terms if not isinstance(t, int)]
            if vterms:
                model.Add(sum(vterms) >= 1)
                total_cuts += 1

        model.Maximize(sum(x.values()))

        max_rounds = 2 if SMOKE else 12
        for rnd in range(max_rounds):
            if time.time() - t_start >= budget_s or best_i10 == 0:
                break
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = max(1.0, min(4.0, budget_s - (time.time() - t_start)))
            solver.parameters.num_search_workers = workers
            ts = time.time()
            status = solver.Solve(model)
            total_solves += 1
            sname = solver.StatusName(status)
            if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                logs.append({"core_k": core_k, "d_max": d_max, "round": rnd, "status": sname, "wall_s": round(time.time()-ts, 3)})
                break
            cand_adj = list(best_adj)
            for (u, v), var in x.items():
                if solver.Value(var):
                    cand_adj[u] |= (1 << v)
                    cand_adj[v] |= (1 << u)
                else:
                    cand_adj[u] &= ~(1 << v)
                    cand_adj[v] &= ~(1 << u)
            vr = verify_ramsey_40(cand_adj)
            new_i10 = vr["exact_I10"]
            if vr["triangles"] == 0 and vr["deg_valid_4_9"] and new_i10 < best_i10:
                best_i10 = new_i10
                best_adj = cand_adj
                best_ver = vr
            added = 0
            for iset in vr["i10_sets"][:50]:
                key = tuple(iset)
                if key in seen_cuts:
                    continue
                seen_cuts.add(key)
                terms = [edge_expr(iset[a], iset[b]) for a in range(10) for b in range(a + 1, 10)]
                vterms = [t for t in terms if not isinstance(t, int)]
                if vterms:
                    model.Add(sum(vterms) >= 1)
                    added += 1
                    total_cuts += 1
            logs.append({
                "core_k": core_k, "d_max": d_max, "round": rnd, "status": sname,
                "cand_I10": new_i10, "best_I10": best_i10, "added_cuts": added,
                "wall_s": round(time.time()-ts, 3)
            })
            if new_i10 == 0 or added == 0:
                break

    return {
        "elapsed_s": round(time.time() - t_start, 3),
        "total_solves": total_solves,
        "total_cuts": total_cuts,
        "best_deg9_i10_after": best_i10,
        "best_deg9_adj": best_adj,
        "logs_sample": logs[:25],
    }


def main():
    cpus = os.cpu_count() or 2
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as tmpd:
        cpp_path = os.path.join(tmpd, "ramsey_v25.cpp")
        bin_path = os.path.join(tmpd, "ramsey_v25")
        seed_path = os.path.join(tmpd, "seeds.txt")
        out_path = os.path.join(tmpd, "cpp_out.json")

        with open(cpp_path, "w") as f:
            f.write(CPP_CODE)
        with open(seed_path, "w") as f:
            for m in SEED_V24_DEG9_20:
                f.write(f"{m}\n")
            for m in SEED_V24_ANY_17:
                f.write(f"{m}\n")

        subprocess.check_call(["g++", "-O3", "-fopenmp", "-std=c++17", cpp_path, "-o", bin_path])
        subprocess.check_call([bin_path, str(BUDGET_CPP), seed_path, out_path])

        with open(out_path) as f:
            cpp_res = json.load(f)

    cegar_res = run_boundary_star_cegar_cpsat(cpp_res["best_deg9_adj"], BUDGET_CPSAT, min(cpus, 8))

    final_deg9 = verify_ramsey_40(cegar_res["best_deg9_adj"])
    final_any = verify_ramsey_40(cpp_res["best_any_adj"])
    if final_deg9["exact_I10"] < final_any["exact_I10"]:
        final_any = final_deg9

    final_deg9_clean = {k: v for k, v in final_deg9.items() if k != "i10_sets"}
    final_any_clean = {k: v for k, v in final_any.items() if k != "i10_sets"}

    witness_found = bool(final_deg9_clean["is_ramsey_witness"] or final_any_clean["is_ramsey_witness"])
    payload = {
        "paket": "STRAT-A1B1D0AA25",
        "task": "Ramsey_R3_10_40_v25_I10GuidedCompoundRepairTabu_BoundaryStarCEGAR",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "host": platform.node(),
        "cpus": cpus,
        "ortools_version": ortools.__version__,
        "smoke_mode": SMOKE,
        "total_elapsed_s": round(time.time() - T0, 3),
        "ramsey_r3_10_40_witness_found": witness_found,
        "target_status": "DOGRULANDI" if witness_found else "DOGRULANMADI",
        "improved_over_v24_deg9_20": bool(final_deg9_clean["triangles"] == 0 and final_deg9_clean["deg_valid_4_9"] and final_deg9_clean["exact_I10"] < 20),
        "improved_over_v24_any_17": bool(final_any_clean["triangles"] == 0 and final_any_clean["exact_I10"] < 17),
        "stage1_cpp_i10_guided_tabu": {k: v for k, v in cpp_res.items() if k not in ("best_deg9_adj", "best_any_adj")},
        "stage2_boundary_star_cegar_cpsat": {k: v for k, v in cegar_res.items() if k != "best_deg9_adj"},
        "best_deg9_witness": final_deg9_clean,
        "best_unrestricted_witness": final_any_clean,
    }
    print("===JSON_START===")
    print(json.dumps(payload, separators=(",", ":")))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
