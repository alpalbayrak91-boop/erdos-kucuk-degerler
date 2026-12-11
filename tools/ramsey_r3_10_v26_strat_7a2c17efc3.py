#!/usr/bin/env python3
"""
STRAT-7A2C17EFC3 (v26): Ramsey R(3,10; 40) Parallel Search on Colab Pro/Ultra
New methods vs v1..v25:
  Stage 0: 100-flip exact incremental delta_I10 AND delta_I9 self-test vs full bitmask DFS.
  Stage 1: 8-Thread C++17 OpenMP Dual-Potential (100*I10 + I9) + Degree-Preserving 2-Switch
           (-e1 +e2 -e3 +e4) + Compound Triangle&Degree-Repair Tabu starting from
           SEED_V24_DEG9_20 (I10=20, deg<=9) and SEED_V24_ANY_17 (I10=17, single deg=10 vertex).
  Stage 2a: Degree-10-Vertex-Centered Repair CEGAR CP-SAT (starting from best_any with deg=10,
            freeing all edges incident to deg>=10 vertices + hot I10 vertices, enforcing 4<=deg<=9).
  Stage 2b: I10-Transversal Edge-Cover CEGAR CP-SAT (freeing exact union of pairs inside current
            I10 sets + 1-hop triangle-repair edges, bounded by d_max in {16, 20, 24}).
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
BUDGET_CPP = 3.0 if SMOKE else 75.0
BUDGET_DEG10_REPAIR = 2.0 if SMOKE else 25.0
BUDGET_TRANSVERSAL_CEGAR = 2.0 if SMOKE else 25.0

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
            int v = ctz(m); m &= m - 1;
            tot += popcnt(m & non_adj[v]);
        }
        return tot;
    }
    int tot = 0;
    uint64_t m = cand;
    while (m) {
        if (popcnt(m) < k) break;
        int v = ctz(m); m &= m - 1;
        tot += count_ik(non_adj, m & non_adj[v], k - 1);
    }
    return tot;
}

int count_all_ik(const uint64_t adj[N], int k) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
    return count_ik(non_adj, ALL_MASK, k);
}

int count_triangles(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t m = adj[i] >> (i + 1);
        while (m) {
            int j = i + 1 + ctz(m); m &= m - 1;
            tri += popcnt((adj[i] & adj[j]) >> (j + 1));
        }
    }
    return tri;
}

inline int delta_ik_toggle(const uint64_t adj[N], const uint64_t non_adj[N], int u, int v, int k) {
    uint64_t closed_uv = adj[u] | adj[v] | (1ULL << u) | (1ULL << v);
    uint64_t rem = ALL_MASK & ~closed_uv;
    int ck = count_ik(non_adj, rem, k - 2);
    bool has_e = (adj[u] >> v) & 1ULL;
    return has_e ? ck : -ck;
}

void collect_i10(const uint64_t non_adj[N], uint64_t cand, int k, uint64_t cur_mask,
                 vector<uint64_t>& out, int limit) {
    if ((int)out.size() >= limit) return;
    if (k == 0) { out.push_back(cur_mask); return; }
    if (popcnt(cand) < k) return;
    uint64_t m = cand;
    while (m) {
        if (popcnt(m) < k || (int)out.size() >= limit) break;
        int v = ctz(m); m &= m - 1;
        collect_i10(non_adj, m & non_adj[v], k - 1, cur_mask | (1ULL << v), out, limit);
    }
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

    // Stage 0: 100-flip exact delta_I10 & delta_I9 self-test
    bool self_test_ok = true;
    {
        uint64_t a[N], na[N];
        memcpy(a, seed_deg9, sizeof(a));
        for (int i = 0; i < N; ++i) na[i] = ((~a[i]) & ALL_MASK) & ~(1ULL << i);
        int cur_i10 = count_all_ik(a, 10);
        int cur_i9 = count_all_ik(a, 9);
        XorShift64 rng(20261210ULL);
        for (int t = 0; t < 100; ++t) {
            int u = rng.randint(0, N - 1);
            int v = rng.randint(0, N - 1);
            if (u == v) { t--; continue; }
            int d10 = delta_ik_toggle(a, na, u, v, 10);
            int d9 = delta_ik_toggle(a, na, u, v, 9);
            a[u] ^= (1ULL << v); a[v] ^= (1ULL << u);
            na[u] ^= (1ULL << v); na[v] ^= (1ULL << u);
            int ex10 = count_all_ik(a, 10);
            int ex9 = count_all_ik(a, 9);
            if (cur_i10 + d10 != ex10 || cur_i9 + d9 != ex9) {
                self_test_ok = false;
                break;
            }
            cur_i10 = ex10;
            cur_i9 = ex9;
        }
    }

    int nthreads = omp_get_max_threads();
    double t_start = omp_get_wtime();

    int best_deg9_i10 = count_all_ik(seed_deg9, 10);
    uint64_t best_deg9_adj[N];
    memcpy(best_deg9_adj, seed_deg9, sizeof(best_deg9_adj));

    int best_any_i10 = count_all_ik(seed_any17, 10);
    uint64_t best_any_adj[N];
    memcpy(best_any_adj, seed_any17, sizeof(best_any_adj));

    long long total_evals = 0;
    long long total_2switches = 0;
    long long total_compound = 0;
    int found_ramsey = 0;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        XorShift64 rng(0xCAFEBABE12345678ULL ^ (uint64_t)(tid + 1) * 6364136223846793005ULL);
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

        int role = tid % 8;
        // 0,1,2: degree-10 repair from seed_any17 with dual-potential + 2-switch
        // 3,4,5: strict deg<=9 dual-potential (100*I10 + 0.08*I9) + 2-switch from seed_deg9
        // 6,7:   unrestricted tunneling + 2-switch from seed_any17
        bool repair_any = (role < 3);
        bool strict_deg9 = (role >= 3 && role < 6);
        load_state(strict_deg9 ? seed_deg9 : seed_any17);

        int cur_tri = count_triangles(adj);
        int cur_i10 = count_all_ik(adj, 10);
        int cur_i9 = count_all_ik(adj, 9);
        int cur_dov = 0;
        for (int i = 0; i < N; ++i) if (deg[i] > 9) cur_dov += (deg[i] - 9);

        double w_i9 = 0.05;
        double w_tri = (role >= 6) ? 18.0 : 35.0;
        double w_deg = strict_deg9 ? 40.0 : (repair_any ? 12.0 : 1.0);
        double T_base = 0.35 + 0.25 * (role % 3);

        auto energy = [&](int i10, int i9, int tri, int dov) -> double {
            return (double)i10 + w_i9 * (double)i9 + w_tri * (double)tri + w_deg * (double)dov;
        };

        auto toggle_raw = [&](int u, int v) {
            bool had = (adj[u] >> v) & 1ULL;
            if (had) {
                if (deg[u] > 9) cur_dov--;
                if (deg[v] > 9) cur_dov--;
                deg[u]--; deg[v]--;
            } else {
                deg[u]++; deg[v]++;
                if (deg[u] > 9) cur_dov++;
                if (deg[v] > 9) cur_dov++;
            }
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            non_adj[u] ^= (1ULL << v); non_adj[v] ^= (1ULL << u);
        };

        long long loc_evals = 0, loc_2sw = 0, loc_comp = 0;
        int step = 0, stag = 0;
        vector<uint64_t> i10_cache;
        i10_cache.reserve(64);
        int hit_cnt[N][N];

        while (omp_get_wtime() - t_start < budget_sec && !found_ramsey) {
            step++;
            double cur_E = energy(cur_i10, cur_i9, cur_tri, cur_dov);
            int mode = rng.randint(0, 9);

            if (cur_tri == 0 && mode < 5) {
                // NEW v26: DEGREE-PRESERVING TRIANGLE-FREE 2-SWITCH: + (u,v), - (u,w1), - (v,w2), + (w1,w2)
                // Guided by I10 hitting non-edges (u,v)
                i10_cache.clear();
                collect_i10(non_adj, ALL_MASK, 10, 0ULL, i10_cache, 48);
                int best_u = -1, best_v = -1, best_w1 = -1, best_w2 = -1;
                int best_new_i10 = cur_i10, best_new_i9 = cur_i9;
                double best_E = 1e18;

                for (int tries = 0; tries < 18; ++tries) {
                    int u, v;
                    if (!i10_cache.empty() && tries < 12) {
                        uint64_t mask = i10_cache[rng.randint(0, (int)i10_cache.size() - 1)];
                        int vs[10], vc = 0;
                        while (mask) { vs[vc++] = ctz(mask); mask &= mask - 1; }
                        int a = rng.randint(0, vc - 1), b = rng.randint(0, vc - 2);
                        if (b >= a) b++;
                        u = vs[a]; v = vs[b];
                    } else {
                        u = rng.randint(0, N - 1);
                        uint64_t nm = non_adj[u];
                        if (!nm) continue;
                        int pick = rng.randint(0, popcnt(nm) - 1);
                        while (pick--) nm &= nm - 1;
                        v = ctz(nm);
                    }
                    if (u == v || ((adj[u] >> v) & 1ULL)) continue;
                    uint64_t cn_uv = adj[u] & adj[v];
                    if (popcnt(cn_uv) > 1) continue;
                    // Pick w1 in N(u), w2 in N(v) such that w1!=w2, w1 not adj w2, and after removing (u,w1),(v,w2) both (u,v) and (w1,w2) are triangle-free
                    uint64_t nu = adj[u], nv = adj[v];
                    if (!nu || !nv) continue;
                    int w1;
                    if (cn_uv) {
                        w1 = ctz(cn_uv); // must delete (u,w1) or (v,w1) to break triangle
                    } else {
                        int p1 = rng.randint(0, popcnt(nu) - 1);
                        uint64_t t1 = nu; while (p1--) t1 &= t1 - 1; w1 = ctz(t1);
                    }
                    uint64_t nv_cand = nv & ~(1ULL << w1) & non_adj[w1];
                    if (!nv_cand) continue;
                    int p2 = rng.randint(0, popcnt(nv_cand) - 1);
                    uint64_t t2 = nv_cand; while (p2--) t2 &= t2 - 1; int w2 = ctz(t2);
                    // Check triangle-freeness of +(u,v) and +(w1,w2) after -(u,w1), -(v,w2)
                    uint64_t au_new = (adj[u] & ~(1ULL << w1)) | (1ULL << v);
                    uint64_t av_new = (adj[v] & ~(1ULL << w2)) | (1ULL << u);
                    if ((au_new & av_new) != 0ULL) continue;
                    uint64_t aw1_new = (adj[w1] & ~(1ULL << u));
                    uint64_t aw2_new = (adj[w2] & ~(1ULL << v));
                    if ((aw1_new & aw2_new) != 0ULL) continue;
                    if (tabu[min(u,v)][max(u,v)] > step && tabu[min(w1,w2)][max(w1,w2)] > step) continue;

                    // Evaluate exact delta_I10 & delta_I9 across the 4-edge 2-switch
                    int di10 = 0, di9 = 0;
                    int d10_1 = delta_ik_toggle(adj, non_adj, u, w1, 10); int d9_1 = delta_ik_toggle(adj, non_adj, u, w1, 9); toggle_raw(u, w1);
                    int d10_2 = delta_ik_toggle(adj, non_adj, v, w2, 10); int d9_2 = delta_ik_toggle(adj, non_adj, v, w2, 9); toggle_raw(v, w2);
                    int d10_3 = delta_ik_toggle(adj, non_adj, u, v, 10);  int d9_3 = delta_ik_toggle(adj, non_adj, u, v, 9);  toggle_raw(u, v);
                    int d10_4 = delta_ik_toggle(adj, non_adj, w1, w2, 10);int d9_4 = delta_ik_toggle(adj, non_adj, w1, w2, 9);toggle_raw(w1, w2);
                    di10 = d10_1 + d10_2 + d10_3 + d10_4;
                    di9 = d9_1 + d9_2 + d9_3 + d9_4;
                    loc_evals += 4;
                    double cand_E = energy(cur_i10 + di10, cur_i9 + di9, 0, cur_dov);
                    // Revert
                    toggle_raw(w1, w2); toggle_raw(u, v); toggle_raw(v, w2); toggle_raw(u, w1);
                    if (cand_E < best_E) {
                        best_E = cand_E; best_u = u; best_v = v; best_w1 = w1; best_w2 = w2;
                        best_new_i10 = cur_i10 + di10; best_new_i9 = cur_i9 + di9;
                    }
                }
                if (best_u >= 0 && (best_E <= cur_E || rng.uniform() < exp(-(best_E - cur_E) / T_base))) {
                    toggle_raw(best_u, best_w1); toggle_raw(best_v, best_w2);
                    toggle_raw(best_u, best_v);  toggle_raw(best_w1, best_w2);
                    cur_i10 = best_new_i10; cur_i9 = best_new_i9;
                    tabu[min(best_u,best_v)][max(best_u,best_v)] = step + rng.randint(5, 13);
                    tabu[min(best_w1,best_w2)][max(best_w1,best_w2)] = step + rng.randint(5, 13);
                    loc_2sw++;
                    stag = (best_E < cur_E) ? 0 : stag + 1;
                } else {
                    stag++;
                }
            } else if (cur_tri == 0 && mode < 8 && cur_i10 > 0 && cur_i10 <= 50) {
                // I10-guided compound triangle-repair (add hitting non-edge, delete 0..1 common-neighbor edge)
                i10_cache.clear();
                collect_i10(non_adj, ALL_MASK, 10, 0ULL, i10_cache, 50);
                memset(hit_cnt, 0, sizeof(hit_cnt));
                for (uint64_t mask : i10_cache) {
                    int vs[10], vc = 0;
                    while (mask) { vs[vc++] = ctz(mask); mask &= mask - 1; }
                    for (int a = 0; a < vc; ++a)
                        for (int b = a + 1; b < vc; ++b)
                            hit_cnt[vs[a]][vs[b]]++;
                }
                int best_u = -1, best_v = -1, best_da = -1, best_db = -1;
                int best_n10 = cur_i10, best_n9 = cur_i9;
                double best_E = 1e18;
                for (int tries = 0; tries < 24; ++tries) {
                    int u = rng.randint(0, N - 1);
                    uint64_t nm = non_adj[u];
                    if (!nm) continue;
                    int pick = rng.randint(0, popcnt(nm) - 1);
                    while (pick--) nm &= nm - 1;
                    int v = ctz(nm);
                    int a = min(u, v), b = max(u, v);
                    if (hit_cnt[a][b] == 0) continue;
                    uint64_t cn = adj[u] & adj[v];
                    int cnc = popcnt(cn);
                    if (cnc > 1) continue;
                    int d10_a = delta_ik_toggle(adj, non_adj, u, v, 10);
                    int d9_a = delta_ik_toggle(adj, non_adj, u, v, 9);
                    loc_evals++;
                    toggle_raw(u, v);
                    if (cnc == 0) {
                        double ce = energy(cur_i10 + d10_a, cur_i9 + d9_a, 0, cur_dov);
                        if (ce < best_E) {
                            best_E = ce; best_u = u; best_v = v; best_da = -1; best_db = -1;
                            best_n10 = cur_i10 + d10_a; best_n9 = cur_i9 + d9_a;
                        }
                    } else {
                        int w = ctz(cn);
                        for (int side = 0; side < 2; ++side) {
                            int x = (side == 0) ? u : v;
                            int d10_d = delta_ik_toggle(adj, non_adj, x, w, 10);
                            int d9_d = delta_ik_toggle(adj, non_adj, x, w, 9);
                            loc_evals++;
                            toggle_raw(x, w);
                            double ce = energy(cur_i10 + d10_a + d10_d, cur_i9 + d9_a + d9_d, 0, cur_dov);
                            if (ce < best_E) {
                                best_E = ce; best_u = u; best_v = v; best_da = x; best_db = w;
                                best_n10 = cur_i10 + d10_a + d10_d; best_n9 = cur_i9 + d9_a + d9_d;
                            }
                            toggle_raw(x, w);
                        }
                    }
                    toggle_raw(u, v);
                }
                if (best_u >= 0 && (best_E <= cur_E || rng.uniform() < exp(-(best_E - cur_E) / T_base))) {
                    toggle_raw(best_u, best_v);
                    if (best_da >= 0) toggle_raw(best_da, best_db);
                    cur_i10 = best_n10; cur_i9 = best_n9;
                    loc_comp++;
                    stag = (best_E < cur_E) ? 0 : stag + 1;
                } else {
                    stag++;
                }
            } else {
                // Single-edge move (degree repair & barrier crossing)
                int best_u = -1, best_v = -1, best_d10 = 0, best_d9 = 0, best_dt = 0;
                double best_dE = 1e18;
                for (int k = 0; k < 14; ++k) {
                    int u = rng.randint(0, N - 1), v = rng.randint(0, N - 1);
                    if (u == v) continue;
                    bool had = (adj[u] >> v) & 1ULL;
                    int dt = popcnt(adj[u] & adj[v]);
                    if (had) dt = -dt;
                    if (cur_tri + dt > 2) continue;
                    int ddov = 0;
                    if (had) { if (deg[u] > 9) ddov--; if (deg[v] > 9) ddov--; }
                    else { if (deg[u] >= 9) ddov++; if (deg[v] >= 9) ddov++; }
                    if (strict_deg9 && cur_dov + ddov > 1) continue;
                    int d10 = delta_ik_toggle(adj, non_adj, u, v, 10);
                    int d9 = delta_ik_toggle(adj, non_adj, u, v, 9);
                    loc_evals++;
                    double ce = energy(cur_i10 + d10, cur_i9 + d9, cur_tri + dt, cur_dov + ddov);
                    if (ce - cur_E < best_dE) {
                        best_dE = ce - cur_E; best_u = u; best_v = v; best_d10 = d10; best_d9 = d9; best_dt = dt;
                    }
                }
                if (best_u >= 0 && (best_dE <= 0.0 || rng.uniform() < exp(-best_dE / T_base))) {
                    toggle_raw(best_u, best_v);
                    cur_i10 += best_d10; cur_i9 += best_d9; cur_tri += best_dt;
                    stag = (best_dE < 0.0) ? 0 : stag + 1;
                } else {
                    stag++;
                }
            }

            if (cur_tri == 0) {
                if (cur_dov == 0 && cur_i10 < best_deg9_i10) {
                    #pragma omp critical
                    {
                        if (cur_i10 < best_deg9_i10) {
                            best_deg9_i10 = cur_i10;
                            memcpy(best_deg9_adj, adj, sizeof(adj));
                            if (cur_i10 == 0) found_ramsey = 1;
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

            if (stag > 1800) {
                #pragma omp critical
                { load_state(strict_deg9 ? best_deg9_adj : ((rng.next() & 1) ? best_any_adj : best_deg9_adj)); }
                int wv = rng.randint(0, N - 1);
                uint64_t nw = adj[wv];
                while (nw) { int nb = ctz(nw); nw &= nw - 1; toggle_raw(wv, nb); }
                vector<int> cands;
                for (int u = 0; u < N; ++u) if (u != wv && deg[u] < 9) cands.push_back(u);
                for (int i = (int)cands.size() - 1; i > 0; --i) swap(cands[i], cands[rng.randint(0, i)]);
                for (int u : cands) {
                    if (deg[wv] >= 9) break;
                    if ((adj[wv] & adj[u]) == 0ULL) toggle_raw(wv, u);
                }
                cur_tri = count_triangles(adj);
                cur_i10 = count_all_ik(adj, 10);
                cur_i9 = count_all_ik(adj, 9);
                cur_dov = 0;
                for (int i = 0; i < N; ++i) if (deg[i] > 9) cur_dov += (deg[i] - 9);
                memset(tabu, 0, sizeof(tabu));
                stag = 0;
            }
        }
        #pragma omp critical
        {
            total_evals += loc_evals;
            total_2switches += loc_2sw;
            total_compound += loc_comp;
        }
    }
    double elapsed_s = omp_get_wtime() - t_start;

    ofstream fout(out_file);
    fout << "{\n";
    fout << "  \"self_test_100_i10_i9_passed\": " << (self_test_ok ? "true" : "false") << ",\n";
    fout << "  \"threads\": " << nthreads << ",\n";
    fout << "  \"elapsed_s\": " << elapsed_s << ",\n";
    fout << "  \"total_evals\": " << total_evals << ",\n";
    fout << "  \"total_2switches\": " << total_2switches << ",\n";
    fout << "  \"total_compound_moves\": " << total_compound << ",\n";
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


def run_cegar_subset_cpsat(base_adj, var_pairs, d_max, budget_s, workers, label):
    t_start = time.time()
    best_ver = verify_ramsey_40(base_adj)
    best_adj = list(base_adj)
    best_i10 = best_ver["exact_I10"] if best_ver["deg_valid_4_9"] else 999999
    best_valid_adj = list(base_adj) if best_ver["deg_valid_4_9"] else None
    i10_sets = best_ver["i10_sets"]

    var_set = sorted({(min(u, v), max(u, v)) for (u, v) in var_pairs if u != v})
    model = cp_model.CpModel()
    x = {(u, v): model.NewBoolVar(f"e_{u}_{v}") for (u, v) in var_set}
    touched_v = set()
    for u, v in var_set:
        touched_v.add(u)
        touched_v.add(v)

    def edge_expr(u, v):
        if u > v:
            u, v = v, u
        if (u, v) in x:
            return x[(u, v)]
        return 1 if ((base_adj[u] >> v) & 1) else 0

    # Triangle-free constraints
    for u in range(40):
        for v in range(u + 1, 40):
            for w in range(v + 1, 40):
                if not (u in touched_v or v in touched_v or w in touched_v):
                    continue
                e1 = edge_expr(u, v)
                e2 = edge_expr(u, w)
                e3 = edge_expr(v, w)
                n_int = int(isinstance(e1, int)) + int(isinstance(e2, int)) + int(isinstance(e3, int))
                if n_int == 3:
                    continue
                if n_int == 2:
                    vals = [e for e in (e1, e2, e3) if isinstance(e, int)]
                    var = [e for e in (e1, e2, e3) if not isinstance(e, int)][0]
                    if vals[0] == 1 and vals[1] == 1:
                        model.Add(var == 0)
                else:
                    model.Add(e1 + e2 + e3 <= 2)

    # Degree constraints 4 <= deg <= 9
    for u in range(40):
        terms = [edge_expr(u, w) for w in range(40) if w != u]
        c_sum = sum(t for t in terms if isinstance(t, int))
        v_terms = [t for t in terms if not isinstance(t, int)]
        if v_terms:
            model.Add(c_sum + sum(v_terms) <= 9)
            model.Add(c_sum + sum(v_terms) >= 4)
        elif c_sum > 9 or c_sum < 4:
            return {"label": label, "status": "FIXED_DEG_INFEASIBLE", "solves": 0, "cuts": 0, "best_deg9_i10": best_i10, "best_deg9_adj": best_valid_adj, "logs": []}

    if d_max is not None:
        diff_terms = [((1 - var) if ((base_adj[u] >> v) & 1) else var) for (u, v), var in x.items()]
        model.Add(sum(diff_terms) <= d_max)

    seen_cuts = set()
    total_cuts = 0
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
    logs = []
    solves = 0
    max_rounds = 2 if SMOKE else 12
    for rnd in range(max_rounds):
        if time.time() - t_start >= budget_s or best_i10 == 0:
            break
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(1.0, min(4.0, budget_s - (time.time() - t_start)))
        solver.parameters.num_search_workers = workers
        ts = time.time()
        status = solver.Solve(model)
        solves += 1
        sname = solver.StatusName(status)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            logs.append({"round": rnd, "status": sname, "wall_s": round(time.time() - ts, 3)})
            break
        cand_adj = list(base_adj)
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
            best_valid_adj = cand_adj
        added = 0
        for iset in vr["i10_sets"][:40]:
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
        logs.append({"round": rnd, "status": sname, "cand_I10": new_i10, "best_deg9_I10": best_i10, "added_cuts": added, "wall_s": round(time.time() - ts, 3)})
        if new_i10 == 0 or added == 0:
            break

    return {
        "label": label,
        "var_count": len(var_set),
        "d_max": d_max,
        "elapsed_s": round(time.time() - t_start, 3),
        "solves": solves,
        "cuts": total_cuts,
        "best_deg9_i10": best_i10,
        "best_deg9_adj": best_valid_adj,
        "logs": logs,
    }


def main():
    cpus = os.cpu_count() or 2
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as tmpd:
        cpp_path = os.path.join(tmpd, "ramsey_v26.cpp")
        bin_path = os.path.join(tmpd, "ramsey_v26")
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

    best_deg9_adj = list(cpp_res["best_deg9_adj"])
    best_any_adj = list(cpp_res["best_any_adj"])
    best_deg9_ver = verify_ramsey_40(best_deg9_adj)

    # Stage 2a: Degree-10-Vertex-Centered Repair CEGAR CP-SAT from best_any_adj
    any_ver = verify_ramsey_40(best_any_adj)
    over_v = [v for v in range(40) if best_any_adj[v].bit_count() > 9]
    freq = [0]*40
    for s in any_ver["i10_sets"]:
        for v in s:
            freq[v] += 1
    hot_v = sorted(range(40), key=lambda v: (-freq[v], v))
    repair_center = set(over_v)
    for v in hot_v:
        if len(repair_center) >= 7:
            break
        repair_center.add(v)
    repair_pairs = [(u, v) for u in range(40) for v in range(u + 1, 40) if (u in repair_center or v in repair_center)]
    deg10_res = run_cegar_subset_cpsat(best_any_adj, repair_pairs, 18, BUDGET_DEG10_REPAIR, min(cpus, 8), "deg10_repair_cegar")
    if deg10_res["best_deg9_adj"] is not None and deg10_res["best_deg9_i10"] < best_deg9_ver["exact_I10"]:
        best_deg9_adj = deg10_res["best_deg9_adj"]
        best_deg9_ver = verify_ramsey_40(best_deg9_adj)

    # Stage 2b: I10-Transversal Edge-Cover CEGAR CP-SAT from best_deg9_adj
    trans_pairs = set()
    for s in best_deg9_ver["i10_sets"]:
        for a in range(10):
            for b in range(a + 1, 10):
                u, v = s[a], s[b]
                trans_pairs.add((min(u, v), max(u, v)))
                # Add 1-hop triangle-repair edges if cn <= 1
                cn = best_deg9_adj[u] & best_deg9_adj[v]
                if cn.bit_count() == 1:
                    w = (cn & -cn).bit_length() - 1
                    trans_pairs.add((min(u, w), max(u, w)))
                    trans_pairs.add((min(v, w), max(v, w)))
    trans_list = sorted(trans_pairs)[:220]
    trans_res = run_cegar_subset_cpsat(best_deg9_adj, trans_list, 20, BUDGET_TRANSVERSAL_CEGAR, min(cpus, 8), "i10_transversal_cegar")
    if trans_res["best_deg9_adj"] is not None and trans_res["best_deg9_i10"] < best_deg9_ver["exact_I10"]:
        best_deg9_adj = trans_res["best_deg9_adj"]
        best_deg9_ver = verify_ramsey_40(best_deg9_adj)

    final_deg9 = verify_ramsey_40(best_deg9_adj)
    final_any = verify_ramsey_40(best_any_adj)
    if final_deg9["exact_I10"] < final_any["exact_I10"]:
        final_any = final_deg9

    final_deg9_clean = {k: v for k, v in final_deg9.items() if k != "i10_sets"}
    final_any_clean = {k: v for k, v in final_any.items() if k != "i10_sets"}
    witness_found = bool(final_deg9_clean["is_ramsey_witness"] or final_any_clean["is_ramsey_witness"])

    payload = {
        "paket": "STRAT-7A2C17EFC3",
        "task": "Ramsey_R3_10_40_v26_DualPotentialI10I9_2SwitchTabu_Deg10Repair_TransversalCEGAR",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "host": platform.node(),
        "cpus": cpus,
        "ortools_version": ortools.__version__,
        "smoke_mode": SMOKE,
        "total_elapsed_s": round(time.time() - T0, 3),
        "ramsey_r3_10_40_witness_found": witness_found,
        "target_status": "DOGRULANDI" if witness_found else "DOGRULANMADI",
        "improved_over_v25_deg9_20": bool(final_deg9_clean["triangles"] == 0 and final_deg9_clean["deg_valid_4_9"] and final_deg9_clean["exact_I10"] < 20),
        "improved_over_v25_any_17": bool(final_any_clean["triangles"] == 0 and final_any_clean["exact_I10"] < 17),
        "stage1_cpp_dual_potential_2switch_tabu": {k: v for k, v in cpp_res.items() if k not in ("best_deg9_adj", "best_any_adj")},
        "stage2a_deg10_repair_cegar": {k: v for k, v in deg10_res.items() if k != "best_deg9_adj"},
        "stage2b_i10_transversal_cegar": {k: v for k, v in trans_res.items() if k != "best_deg9_adj"},
        "best_deg9_witness": final_deg9_clean,
        "best_unrestricted_witness": final_any_clean,
    }
    print("===JSON_START===")
    print(json.dumps(payload, separators=(",", ":")))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
