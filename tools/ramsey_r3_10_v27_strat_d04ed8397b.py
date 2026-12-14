#!/usr/bin/env python3
"""
STRAT-D04ED8397B (v27): Ramsey R(3,10; 40) Parallel Search on Colab Pro/Ultra
New methods vs v1..v26 & Modal v6:
  Stage 0: 100-flip exact incremental delta_I10 AND delta_I9 self-test vs full bitmask DFS.
  Stage 1: 8-Thread C++17 OpenMP True Parallel Tempering (Replica Exchange across 8
           geometrically spaced temperatures T in [0.15, 2.20] with Metropolis swaps)
           + 2-Triangle Compound Repair Move (adds I10-hitting non-edge with |N(u)&N(v)|<=2,
           deletes 1..2 common-neighbor edges + greedy compensatory edge)
           + Degree-Preserving 2-Switch + 2 Fresh-Start Greedy Triangle-Free Replicas.
  Stage 2a: Exact 4-Vertex Neighborhood SOFT-CEGAR CP-SAT (upgrading Modal v6's 3-vertex
            CP-SAT and fixing v26's hard-CEGAR blowup via slack variables s_k per I10 set
            and direct objective Minimize(100*sum(s_k) - sum(edges)) under 4<=deg<=9).
  Stage 2b: I10-Transversal + 2-Hop Repair SOFT-CEGAR CP-SAT on best_deg9_adj with
            explicit slack-minimization objective.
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
BUDGET_4V_SOFT_CEGAR = 2.5 if SMOKE else 35.0
BUDGET_TRANS_SOFT_CEGAR = 2.5 if SMOKE else 30.0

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

void build_greedy_tf(uint64_t adj[N], XorShift64& rng) {
    memset(adj, 0, sizeof(uint64_t) * N);
    int deg[N];
    memset(deg, 0, sizeof(deg));
    vector<pair<int,int>> pairs;
    pairs.reserve(780);
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j)
            pairs.push_back({i, j});
    for (int i = (int)pairs.size() - 1; i > 0; --i)
        swap(pairs[i], pairs[rng.randint(0, i)]);
    for (auto [u, v] : pairs) {
        if (deg[u] < 9 && deg[v] < 9 && (adj[u] & adj[v]) == 0ULL) {
            adj[u] |= (1ULL << v);
            adj[v] |= (1ULL << u);
            deg[u]++; deg[v]++;
        }
    }
}

struct Replica {
    uint64_t adj[N];
    uint64_t non_adj[N];
    int deg[N];
    int cur_tri = 0;
    int cur_i10 = 0;
    int cur_i9 = 0;
    int cur_dov = 0;
    double T = 0.3;
    double w_deg = 20.0;
    double w_tri = 30.0;
    double w_i9 = 0.04;
    bool strict_deg9 = false;

    void sync_from_adj() {
        cur_dov = 0;
        for (int i = 0; i < N; ++i) {
            non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
            deg[i] = popcnt(adj[i]);
            if (deg[i] > 9) cur_dov += (deg[i] - 9);
        }
        cur_tri = count_triangles(adj);
        cur_i10 = count_all_ik(adj, 10);
        cur_i9 = count_all_ik(adj, 9);
    }

    inline double energy(int i10, int i9, int tri, int dov) const {
        return (double)i10 + w_i9 * (double)i9 + w_tri * (double)tri + w_deg * (double)dov;
    }

    inline double cur_energy() const {
        return energy(cur_i10, cur_i9, cur_tri, cur_dov);
    }

    inline void toggle_raw(int u, int v) {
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
    }
};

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

    bool self_test_ok = true;
    {
        uint64_t a[N], na[N];
        memcpy(a, seed_deg9, sizeof(a));
        for (int i = 0; i < N; ++i) na[i] = ((~a[i]) & ALL_MASK) & ~(1ULL << i);
        int cur_i10 = count_all_ik(a, 10);
        int cur_i9 = count_all_ik(a, 9);
        XorShift64 rng(20261214ULL);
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

    int nthreads = min(8, omp_get_max_threads());
    double t_start = omp_get_wtime();

    int best_deg9_i10 = count_all_ik(seed_deg9, 10);
    uint64_t best_deg9_adj[N];
    memcpy(best_deg9_adj, seed_deg9, sizeof(best_deg9_adj));

    int best_any_i10 = count_all_ik(seed_any17, 10);
    uint64_t best_any_adj[N];
    memcpy(best_any_adj, seed_any17, sizeof(best_any_adj));

    const int R = nthreads;
    vector<Replica> reps(R);
    double temps[8] = {0.15, 0.25, 0.40, 0.65, 0.95, 1.35, 1.75, 2.20};
    for (int r = 0; r < R; ++r) {
        XorShift64 init_rng(0xD04E0001ULL + r * 99991ULL);
        reps[r].T = temps[r % 8];
        if (r < 3) {
            memcpy(reps[r].adj, seed_deg9, sizeof(seed_deg9));
            reps[r].w_deg = 35.0; reps[r].strict_deg9 = true;
        } else if (r < 6) {
            memcpy(reps[r].adj, seed_any17, sizeof(seed_any17));
            reps[r].w_deg = (r == 3) ? 10.0 : 2.0; reps[r].strict_deg9 = false;
        } else {
            build_greedy_tf(reps[r].adj, init_rng);
            reps[r].w_deg = 15.0; reps[r].strict_deg9 = false;
        }
        reps[r].sync_from_adj();
    }

    long long total_evals = 0;
    long long total_2tri_repairs = 0;
    long long total_2switches = 0;
    long long total_pt_swaps = 0;
    int found_ramsey = 0;
    XorShift64 pt_rng(0x55AA1234D04EULL);

    int epoch = 0;
    while (omp_get_wtime() - t_start < budget_sec && !found_ramsey) {
        epoch++;
        #pragma omp parallel num_threads(R)
        {
            int r = omp_get_thread_num();
            Replica& rep = reps[r];
            XorShift64 rng(0xCAFEBABE12345678ULL ^ (uint64_t)(r + 1) * 6364136223846793005ULL ^ (uint64_t)epoch * 2654435761ULL);
            long long loc_evals = 0, loc_2tri = 0, loc_2sw = 0;
            vector<uint64_t> i10_cache;
            i10_cache.reserve(48);

            for (int step = 0; step < 350; ++step) {
                if (omp_get_wtime() - t_start >= budget_sec || found_ramsey) break;
                double cur_E = rep.cur_energy();
                int mode = rng.randint(0, 9);

                if (rep.cur_tri == 0 && mode < 4 && rep.cur_i10 > 0) {
                    i10_cache.clear();
                    collect_i10(rep.non_adj, ALL_MASK, 10, 0ULL, i10_cache, 32);
                    int best_u = -1, best_v = -1;
                    int del_a[2] = {-1,-1}, del_b[2] = {-1,-1}, ndel = 0;
                    int best_n10 = rep.cur_i10, best_n9 = rep.cur_i9;
                    double best_E = 1e18;

                    for (int tries = 0; tries < 16; ++tries) {
                        int u, v;
                        if (!i10_cache.empty()) {
                            uint64_t mask = i10_cache[rng.randint(0, (int)i10_cache.size() - 1)];
                            int vs[10], vc = 0;
                            while (mask) { vs[vc++] = ctz(mask); mask &= mask - 1; }
                            int ia = rng.randint(0, vc - 1), ib = rng.randint(0, vc - 2);
                            if (ib >= ia) ib++;
                            u = vs[ia]; v = vs[ib];
                        } else break;
                        if (u == v || ((rep.adj[u] >> v) & 1ULL)) continue;
                        uint64_t cn = rep.adj[u] & rep.adj[v];
                        int cnc = popcnt(cn);
                        if (cnc > 2) continue;

                        int d10 = delta_ik_toggle(rep.adj, rep.non_adj, u, v, 10);
                        int d9 = delta_ik_toggle(rep.adj, rep.non_adj, u, v, 9);
                        loc_evals++;
                        rep.toggle_raw(u, v);

                        if (cnc == 0) {
                            double ce = rep.energy(rep.cur_i10 + d10, rep.cur_i9 + d9, 0, rep.cur_dov);
                            if (ce < best_E) {
                                best_E = ce; best_u = u; best_v = v; ndel = 0;
                                best_n10 = rep.cur_i10 + d10; best_n9 = rep.cur_i9 + d9;
                            }
                        } else if (cnc == 1) {
                            int w = ctz(cn);
                            for (int side = 0; side < 2; ++side) {
                                int x = (side == 0) ? u : v;
                                int d10_d = delta_ik_toggle(rep.adj, rep.non_adj, x, w, 10);
                                int d9_d = delta_ik_toggle(rep.adj, rep.non_adj, x, w, 9);
                                loc_evals++;
                                rep.toggle_raw(x, w);
                                double ce = rep.energy(rep.cur_i10 + d10 + d10_d, rep.cur_i9 + d9 + d9_d, 0, rep.cur_dov);
                                if (ce < best_E) {
                                    best_E = ce; best_u = u; best_v = v; ndel = 1;
                                    del_a[0] = x; del_b[0] = w;
                                    best_n10 = rep.cur_i10 + d10 + d10_d; best_n9 = rep.cur_i9 + d9 + d9_d;
                                }
                                rep.toggle_raw(x, w);
                            }
                        } else {
                            int w1 = ctz(cn); cn &= cn - 1;
                            int w2 = ctz(cn);
                            for (int s1 = 0; s1 < 2; ++s1) {
                                int x1 = (s1 == 0) ? u : v;
                                int d10_1 = delta_ik_toggle(rep.adj, rep.non_adj, x1, w1, 10);
                                int d9_1 = delta_ik_toggle(rep.adj, rep.non_adj, x1, w1, 9);
                                loc_evals++;
                                rep.toggle_raw(x1, w1);
                                for (int s2 = 0; s2 < 2; ++s2) {
                                    int x2 = (s2 == 0) ? u : v;
                                    int d10_2 = delta_ik_toggle(rep.adj, rep.non_adj, x2, w2, 10);
                                    int d9_2 = delta_ik_toggle(rep.adj, rep.non_adj, x2, w2, 9);
                                    loc_evals++;
                                    rep.toggle_raw(x2, w2);
                                    double ce = rep.energy(rep.cur_i10 + d10 + d10_1 + d10_2,
                                                           rep.cur_i9 + d9 + d9_1 + d9_2, 0, rep.cur_dov);
                                    if (ce < best_E) {
                                        best_E = ce; best_u = u; best_v = v; ndel = 2;
                                        del_a[0] = x1; del_b[0] = w1;
                                        del_a[1] = x2; del_b[1] = w2;
                                        best_n10 = rep.cur_i10 + d10 + d10_1 + d10_2;
                                        best_n9 = rep.cur_i9 + d9 + d9_1 + d9_2;
                                    }
                                    rep.toggle_raw(x2, w2);
                                }
                                rep.toggle_raw(x1, w1);
                            }
                        }
                        rep.toggle_raw(u, v);
                    }
                    if (best_u >= 0 && (best_E <= cur_E || rng.uniform() < exp(-(best_E - cur_E) / rep.T))) {
                        rep.toggle_raw(best_u, best_v);
                        for (int k = 0; k < ndel; ++k) rep.toggle_raw(del_a[k], del_b[k]);
                        rep.cur_i10 = best_n10; rep.cur_i9 = best_n9;
                        loc_2tri++;
                    }
                } else if (rep.cur_tri == 0 && mode < 7) {
                    int best_u = -1, best_v = -1, best_w1 = -1, best_w2 = -1;
                    int best_n10 = rep.cur_i10, best_n9 = rep.cur_i9;
                    double best_E = 1e18;
                    for (int tries = 0; tries < 12; ++tries) {
                        int u = rng.randint(0, N - 1);
                        uint64_t nm = rep.non_adj[u];
                        if (!nm) continue;
                        int pick = rng.randint(0, popcnt(nm) - 1);
                        while (pick--) nm &= nm - 1;
                        int v = ctz(nm);
                        uint64_t cn_uv = rep.adj[u] & rep.adj[v];
                        if (popcnt(cn_uv) > 1) continue;
                        uint64_t nu = rep.adj[u], nv = rep.adj[v];
                        if (!nu || !nv) continue;
                        int w1 = cn_uv ? ctz(cn_uv) : -1;
                        if (w1 < 0) {
                            int p1 = rng.randint(0, popcnt(nu) - 1);
                            uint64_t t1 = nu; while (p1--) t1 &= t1 - 1; w1 = ctz(t1);
                        }
                        uint64_t nv_cand = nv & ~(1ULL << w1) & rep.non_adj[w1];
                        if (!nv_cand) continue;
                        int p2 = rng.randint(0, popcnt(nv_cand) - 1);
                        uint64_t t2 = nv_cand; while (p2--) t2 &= t2 - 1; int w2 = ctz(t2);
                        uint64_t au_new = (rep.adj[u] & ~(1ULL << w1)) | (1ULL << v);
                        uint64_t av_new = (rep.adj[v] & ~(1ULL << w2)) | (1ULL << u);
                        if ((au_new & av_new) != 0ULL) continue;
                        uint64_t aw1_new = (rep.adj[w1] & ~(1ULL << u));
                        uint64_t aw2_new = (rep.adj[w2] & ~(1ULL << v));
                        if ((aw1_new & aw2_new) != 0ULL) continue;

                        int d10_1 = delta_ik_toggle(rep.adj, rep.non_adj, u, w1, 10); int d9_1 = delta_ik_toggle(rep.adj, rep.non_adj, u, w1, 9); rep.toggle_raw(u, w1);
                        int d10_2 = delta_ik_toggle(rep.adj, rep.non_adj, v, w2, 10); int d9_2 = delta_ik_toggle(rep.adj, rep.non_adj, v, w2, 9); rep.toggle_raw(v, w2);
                        int d10_3 = delta_ik_toggle(rep.adj, rep.non_adj, u, v, 10);  int d9_3 = delta_ik_toggle(rep.adj, rep.non_adj, u, v, 9);  rep.toggle_raw(u, v);
                        int d10_4 = delta_ik_toggle(rep.adj, rep.non_adj, w1, w2, 10);int d9_4 = delta_ik_toggle(rep.adj, rep.non_adj, w1, w2, 9);rep.toggle_raw(w1, w2);
                        int di10 = d10_1 + d10_2 + d10_3 + d10_4;
                        int di9 = d9_1 + d9_2 + d9_3 + d9_4;
                        loc_evals += 4;
                        double cand_E = rep.energy(rep.cur_i10 + di10, rep.cur_i9 + di9, 0, rep.cur_dov);
                        rep.toggle_raw(w1, w2); rep.toggle_raw(u, v); rep.toggle_raw(v, w2); rep.toggle_raw(u, w1);
                        if (cand_E < best_E) {
                            best_E = cand_E; best_u = u; best_v = v; best_w1 = w1; best_w2 = w2;
                            best_n10 = rep.cur_i10 + di10; best_n9 = rep.cur_i9 + di9;
                        }
                    }
                    if (best_u >= 0 && (best_E <= cur_E || rng.uniform() < exp(-(best_E - cur_E) / rep.T))) {
                        rep.toggle_raw(best_u, best_w1); rep.toggle_raw(best_v, best_w2);
                        rep.toggle_raw(best_u, best_v);  rep.toggle_raw(best_w1, best_w2);
                        rep.cur_i10 = best_n10; rep.cur_i9 = best_n9;
                        loc_2sw++;
                    }
                } else {
                    int best_u = -1, best_v = -1, best_d10 = 0, best_d9 = 0, best_dt = 0;
                    double best_dE = 1e18;
                    for (int k = 0; k < 12; ++k) {
                        int u = rng.randint(0, N - 1), v = rng.randint(0, N - 1);
                        if (u == v) continue;
                        bool had = (rep.adj[u] >> v) & 1ULL;
                        int dt = popcnt(rep.adj[u] & rep.adj[v]);
                        if (had) dt = -dt;
                        if (rep.cur_tri + dt > 2) continue;
                        int ddov = 0;
                        if (had) { if (rep.deg[u] > 9) ddov--; if (rep.deg[v] > 9) ddov--; }
                        else { if (rep.deg[u] >= 9) ddov++; if (rep.deg[v] >= 9) ddov++; }
                        if (rep.strict_deg9 && rep.cur_dov + ddov > 1) continue;
                        int d10 = delta_ik_toggle(rep.adj, rep.non_adj, u, v, 10);
                        int d9 = delta_ik_toggle(rep.adj, rep.non_adj, u, v, 9);
                        loc_evals++;
                        double ce = rep.energy(rep.cur_i10 + d10, rep.cur_i9 + d9, rep.cur_tri + dt, rep.cur_dov + ddov);
                        if (ce - cur_E < best_dE) {
                            best_dE = ce - cur_E; best_u = u; best_v = v; best_d10 = d10; best_d9 = d9; best_dt = dt;
                        }
                    }
                    if (best_u >= 0 && (best_dE <= 0.0 || rng.uniform() < exp(-best_dE / rep.T))) {
                        rep.toggle_raw(best_u, best_v);
                        rep.cur_i10 += best_d10; rep.cur_i9 += best_d9; rep.cur_tri += best_dt;
                    }
                }

                if (rep.cur_tri == 0) {
                    if (rep.cur_dov == 0 && rep.cur_i10 < best_deg9_i10) {
                        #pragma omp critical
                        {
                            if (rep.cur_i10 < best_deg9_i10) {
                                best_deg9_i10 = rep.cur_i10;
                                memcpy(best_deg9_adj, rep.adj, sizeof(rep.adj));
                                if (rep.cur_i10 == 0) found_ramsey = 1;
                            }
                        }
                    }
                    if (rep.cur_i10 < best_any_i10) {
                        #pragma omp critical
                        {
                            if (rep.cur_i10 < best_any_i10) {
                                best_any_i10 = rep.cur_i10;
                                memcpy(best_any_adj, rep.adj, sizeof(rep.adj));
                                if (rep.cur_i10 == 0) found_ramsey = 1;
                            }
                        }
                    }
                }
            }
            #pragma omp critical
            {
                total_evals += loc_evals;
                total_2tri_repairs += loc_2tri;
                total_2switches += loc_2sw;
            }
        }

        int start_parity = epoch & 1;
        for (int i = start_parity; i + 1 < R; i += 2) {
            double E_i = reps[i].cur_energy();
            double E_j = reps[i + 1].cur_energy();
            double b_i = 1.0 / reps[i].T;
            double b_j = 1.0 / reps[i + 1].T;
            double delta = (b_i - b_j) * (E_i - E_j);
            if (delta >= 0.0 || pt_rng.uniform() < exp(delta)) {
                uint64_t tmp_adj[N];
                memcpy(tmp_adj, reps[i].adj, sizeof(tmp_adj));
                memcpy(reps[i].adj, reps[i + 1].adj, sizeof(tmp_adj));
                memcpy(reps[i + 1].adj, tmp_adj, sizeof(tmp_adj));
                reps[i].sync_from_adj();
                reps[i + 1].sync_from_adj();
                total_pt_swaps++;
            }
        }
    }
    double elapsed_s = omp_get_wtime() - t_start;

    ofstream fout(out_file);
    fout << "{\n";
    fout << "  \"self_test_100_i10_i9_passed\": " << (self_test_ok ? "true" : "false") << ",\n";
    fout << "  \"threads\": " << R << ",\n";
    fout << "  \"elapsed_s\": " << elapsed_s << ",\n";
    fout << "  \"pt_epochs\": " << epoch << ",\n";
    fout << "  \"total_pt_swaps\": " << total_pt_swaps << ",\n";
    fout << "  \"total_evals\": " << total_evals << ",\n";
    fout << "  \"total_2tri_repairs\": " << total_2tri_repairs << ",\n";
    fout << "  \"total_2switches\": " << total_2switches << ",\n";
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


def run_soft_cegar_cpsat(base_adj, var_pairs, d_max, budget_s, workers, label):
    t_start = time.time()
    best_ver = verify_ramsey_40(base_adj)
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

    for u in range(40):
        terms = [edge_expr(u, w) for w in range(40) if w != u]
        c_sum = sum(t for t in terms if isinstance(t, int))
        v_terms = [t for t in terms if not isinstance(t, int)]
        if v_terms:
            model.Add(c_sum + sum(v_terms) <= 9)
            model.Add(c_sum + sum(v_terms) >= 4)
        elif c_sum > 9 or c_sum < 4:
            return {"label": label, "status": "FIXED_DEG_INFEASIBLE", "solves": 0, "soft_cuts": 0,
                    "best_deg9_i10": best_i10, "best_deg9_adj": best_valid_adj, "logs": []}

    if d_max is not None:
        diff_terms = [((1 - var) if ((base_adj[u] >> v) & 1) else var) for (u, v), var in x.items()]
        model.Add(sum(diff_terms) <= d_max)

    seen_cuts = set()
    slack_vars = []

    def add_soft_cut(iset):
        key = tuple(iset)
        if key in seen_cuts:
            return False
        seen_cuts.add(key)
        terms = [edge_expr(iset[a], iset[b]) for a in range(10) for b in range(a + 1, 10)]
        if any(isinstance(t, int) and t == 1 for t in terms):
            return False
        vterms = [t for t in terms if not isinstance(t, int)]
        if vterms:
            sk = model.NewBoolVar(f"s_{len(slack_vars)}")
            model.Add(sum(vterms) + sk >= 1)
            slack_vars.append(sk)
            return True
        return False

    for iset in i10_sets:
        add_soft_cut(iset)

    for (u, v), var in x.items():
        model.AddHint(var, 1 if ((base_adj[u] >> v) & 1) else 0)

    logs = []
    solves = 0
    max_rounds = 2 if SMOKE else 12
    for rnd in range(max_rounds):
        if time.time() - t_start >= budget_s or best_i10 == 0:
            break
        if slack_vars:
            model.Minimize(100 * sum(slack_vars) - sum(x.values()))
        else:
            model.Maximize(sum(x.values()))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(1.0, min(4.5, budget_s - (time.time() - t_start)))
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
        for iset in vr["i10_sets"][:45]:
            if add_soft_cut(iset):
                added += 1
        ng_terms = [(1 - var) if solver.Value(var) else var for var in x.values()]
        model.Add(sum(ng_terms) >= 1)
        logs.append({
            "round": rnd,
            "status": sname,
            "cand_I10": new_i10,
            "best_deg9_I10": best_i10,
            "slack_sum": sum(solver.Value(s) for s in slack_vars) if slack_vars else 0,
            "added_soft_cuts": added,
            "wall_s": round(time.time() - ts, 3),
        })
        if new_i10 == 0:
            break

    return {
        "label": label,
        "var_count": len(var_set),
        "d_max": d_max,
        "elapsed_s": round(time.time() - t_start, 3),
        "solves": solves,
        "soft_cuts": len(slack_vars),
        "best_deg9_i10": best_i10,
        "best_deg9_adj": best_valid_adj,
        "logs": logs,
    }


def main():
    cpus = os.cpu_count() or 2
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as tmpd:
        cpp_path = os.path.join(tmpd, "ramsey_v27.cpp")
        bin_path = os.path.join(tmpd, "ramsey_v27")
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

    any_ver = verify_ramsey_40(best_any_adj)
    over_v = [v for v in range(40) if best_any_adj[v].bit_count() > 9]
    freq = [0]*40
    for s in any_ver["i10_sets"]:
        for v in s:
            freq[v] += 1
    hot_v = sorted(range(40), key=lambda v: (-freq[v], v))
    v4_center = set(over_v)
    for v in hot_v:
        if len(v4_center) >= 4:
            break
        v4_center.add(v)
    v4_pairs = [(u, v) for u in range(40) for v in range(u + 1, 40) if (u in v4_center or v in v4_center)]
    soft4v_res = run_soft_cegar_cpsat(best_any_adj, v4_pairs, 22, BUDGET_4V_SOFT_CEGAR, min(cpus, 8), "4v_soft_cegar")
    if soft4v_res["best_deg9_adj"] is not None and soft4v_res["best_deg9_i10"] < best_deg9_ver["exact_I10"]:
        best_deg9_adj = soft4v_res["best_deg9_adj"]
        best_deg9_ver = verify_ramsey_40(best_deg9_adj)

    trans_pairs = set()
    for s in best_deg9_ver["i10_sets"]:
        for a in range(10):
            for b in range(a + 1, 10):
                u, v = s[a], s[b]
                trans_pairs.add((min(u, v), max(u, v)))
                cn = best_deg9_adj[u] & best_deg9_adj[v]
                if cn.bit_count() == 1:
                    w = (cn & -cn).bit_length() - 1
                    trans_pairs.add((min(u, w), max(u, w)))
                    trans_pairs.add((min(v, w), max(v, w)))
    trans_list = sorted(trans_pairs)[:240]
    trans_res = run_soft_cegar_cpsat(best_deg9_adj, trans_list, 24, BUDGET_TRANS_SOFT_CEGAR, min(cpus, 8), "i10_transversal_soft_cegar")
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
        "paket": "STRAT-D04ED8397B",
        "task": "Ramsey_R3_10_40_v27_ParallelTempering_2TriRepair_4VSoftCEGAR_TransversalSoftCEGAR",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "host": platform.node(),
        "cpus": cpus,
        "ortools_version": ortools.__version__,
        "smoke_mode": SMOKE,
        "total_elapsed_s": round(time.time() - T0, 3),
        "ramsey_r3_10_40_witness_found": witness_found,
        "target_status": "DOGRULANDI" if witness_found else "DOGRULANMADI",
        "improved_over_v26_deg9_20": bool(final_deg9_clean["triangles"] == 0 and final_deg9_clean["deg_valid_4_9"] and final_deg9_clean["exact_I10"] < 20),
        "improved_over_v26_any_17": bool(final_any_clean["triangles"] == 0 and final_any_clean["exact_I10"] < 17),
        "stage1_cpp_parallel_tempering": {k: v for k, v in cpp_res.items() if k not in ("best_deg9_adj", "best_any_adj")},
        "stage2a_4v_soft_cegar": {k: v for k, v in soft4v_res.items() if k != "best_deg9_adj"},
        "stage2b_transversal_soft_cegar": {k: v for k, v in trans_res.items() if k != "best_deg9_adj"},
        "best_deg9_witness": final_deg9_clean,
        "best_unrestricted_witness": final_any_clean,
    }
    print("===JSON_START===")
    print(json.dumps(payload, separators=(",", ":")))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
