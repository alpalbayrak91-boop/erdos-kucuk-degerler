#!/usr/bin/env python3
"""
STRAT-85F9E03B61 (v28): Ramsey R(3,10; 40) Parallel Search on Colab
New methods vs v1..v27 & Modal v6:
  Stage 0: 100-flip exact incremental delta_I10 AND delta_I9 self-test vs full bitmask DFS.
  Stage 1: 8-Thread C++17 OpenMP Breakout Local Search (Dynamic Weighted-I10 Tabu) +
           k-Vertex Guided Ruin-and-Recreate (strips 2..3 highest-I10-frequency vertices
           and greedily re-packs triangle-free edges under deg<=9) across 4 seeded +
           4 fresh circulant/random maximal triangle-free basins.
  Stage 2: Upgraded 6-Vertex Neighborhood SOFT-CEGAR CP-SAT (upgrading v27's 4-vertex
           Soft-CEGAR and fixing v27's LinearExpr slack_sum overflow artifact by summing
           exact integer solver.Value(s) per slack variable) under 4 <= deg <= 9.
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
NUM_WORKERS = min(8, os.cpu_count() or 2)
BUDGET_CPP = 3.0 if SMOKE else 50.0
BUDGET_6V_SOFT_CEGAR = 3.0 if SMOKE else 35.0
MAX_CEGAR_ROUNDS = 4 if SMOKE else 18

SEED_V24_DEG9_20 = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330,
]

SEED_V24_ANY_17 = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
]


def verify_ramsey_40(adj_masks, collect_limit=5000):
    n = len(adj_masks)
    if n != 40:
        return {"ok": False, "reason": "bad_n"}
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
    i10_count = 0

    def dfs(cand, depth, chosen):
        nonlocal i10_count
        need = 10 - depth
        if need == 0:
            i10_count += 1
            if len(i10_list) < collect_limit:
                i10_list.append(tuple(chosen))
            return
        if cand.bit_count() < need:
            return
        c = cand
        while c:
            if c.bit_count() < need:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            chosen.append(v)
            dfs(c & non_adj[v], depth + 1, chosen)
            chosen.pop()

    dfs(all_mask, 0, [])
    canon = json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")
    return {
        "ok": (tri == 0),
        "n": 40,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": tri,
        "exact_I10": i10_count,
        "is_r3_10_40_witness": (tri == 0 and i10_count == 0),
        "adj_sha256": hashlib.sha256(canon).hexdigest(),
        "i10_sample": [list(s) for s in i10_list],
    }


CPP_RAMSEY_SOURCE = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 40;
static constexpr uint64_t ALL_MASK = (1ULL << N) - 1ULL;

inline int popc(uint64_t x) { return __builtin_popcountll(x); }
inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

int count_indep_k(const array<uint64_t, N>& non_adj, uint64_t cand, int need) {
    if (need == 0) return 1;
    int bc = popc(cand);
    if (bc < need) return 0;
    if (need == 1) return bc;
    if (need == 2) {
        int tot = 0;
        uint64_t c = cand;
        while (c) {
            int v = ctz(c);
            c &= c - 1;
            tot += popc(c & non_adj[v]);
        }
        return tot;
    }
    int tot = 0;
    uint64_t c = cand;
    while (c) {
        if (popc(c) < need) break;
        int v = ctz(c);
        c &= c - 1;
        tot += count_indep_k(non_adj, c & non_adj[v], need - 1);
    }
    return tot;
}

void collect_i10_vertex_freq(const array<uint64_t, N>& non_adj, uint64_t cand, int depth,
                             int chosen[10], array<int, N>& vfreq, int& tot_i10, int cap) {
    int need = 10 - depth;
    if (need == 0) {
        tot_i10++;
        for (int i = 0; i < 10; ++i) vfreq[chosen[i]]++;
        return;
    }
    if (tot_i10 >= cap) return;
    if (popc(cand) < need) return;
    uint64_t c = cand;
    while (c) {
        if (popc(c) < need || tot_i10 >= cap) break;
        int v = ctz(c);
        c &= c - 1;
        chosen[depth] = v;
        collect_i10_vertex_freq(non_adj, c & non_adj[v], depth + 1, chosen, vfreq, tot_i10, cap);
    }
}

// Exact incremental delta when toggling edge (u, v) in graph
pair<int, int> edge_toggle_delta_i10_i9(const array<uint64_t, N>& adj, int u, int v) {
    array<uint64_t, N> non_adj;
    for (int i = 0; i < N; ++i) non_adj[i] = (~adj[i] & ALL_MASK) & ~(1ULL << i);
    uint64_t common_non = non_adj[u] & non_adj[v];
    // Independent sets containing BOTH u and v
    int d10 = count_indep_k(non_adj, common_non, 8);
    int d9  = count_indep_k(non_adj, common_non, 7);
    bool has_edge = ((adj[u] >> v) & 1ULL) != 0;
    // If currently has edge, removing it ADDS d10/d9; if no edge, adding it REMOVES d10/d9.
    return has_edge ? make_pair(d10, d9) : make_pair(-d10, -d9);
}

int full_i10(const array<uint64_t, N>& adj) {
    array<uint64_t, N> non_adj;
    for (int i = 0; i < N; ++i) non_adj[i] = (~adj[i] & ALL_MASK) & ~(1ULL << i);
    return count_indep_k(non_adj, ALL_MASK, 10);
}

int full_i9(const array<uint64_t, N>& adj) {
    array<uint64_t, N> non_adj;
    for (int i = 0; i < N; ++i) non_adj[i] = (~adj[i] & ALL_MASK) & ~(1ULL << i);
    return count_indep_k(non_adj, ALL_MASK, 9);
}

bool run_self_test_100(array<uint64_t, N> adj) {
    mt19937_64 rng(850100ULL);
    int cur10 = full_i10(adj);
    int cur9  = full_i9(adj);
    for (int step = 0; step < 100; ++step) {
        int u = (int)(rng() % N);
        int v = (int)(rng() % N);
        if (u == v) { v = (u + 1) % N; }
        auto [d10, d9] = edge_toggle_delta_i10_i9(adj, u, v);
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
        int nx10 = full_i10(adj);
        int nx9  = full_i9(adj);
        if (cur10 + d10 != nx10 || cur9 + d9 != nx9) return false;
        cur10 = nx10;
        cur9 = nx9;
    }
    return true;
}

array<uint64_t, N> make_fresh_tf_seed(mt19937_64& rng, bool circulant_first) {
    array<uint64_t, N> adj{};
    if (circulant_first) {
        // Triangle-free circulant seed on Z_40: e.g. shifts {1, 4, 11, 17} (no a+b=c mod 40)
        vector<int> shifts = {1, 4, 11, 17};
        for (int u = 0; u < N; ++u) {
            for (int s : shifts) {
                int v1 = (u + s) % N;
                int v2 = (u - s + N) % N;
                adj[u] |= (1ULL << v1) | (1ULL << v2);
            }
        }
        // Randomly perturb by deleting 20 edges then greedily re-adding
        for (int k = 0; k < 20; ++k) {
            int u = (int)(rng() % N);
            if (!adj[u]) continue;
            int v = ctz(adj[u]);
            adj[u] &= ~(1ULL << v);
            adj[v] &= ~(1ULL << u);
        }
    }
    vector<pair<int,int>> pairs;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if ((adj[u] >> v) & 1ULL) continue;
        if ((adj[u] & adj[v]) == 0 && popc(adj[u]) < 9 && popc(adj[v]) < 9) {
            adj[u] |= (1ULL << v);
            adj[v] |= (1ULL << u);
        }
    }
    return adj;
}

int main(int argc, char** argv) {
    if (argc < 5) return 1;
    string seed_file = argv[1];
    double budget = atof(argv[2]);
    int n_threads = atoi(argv[3]);
    string out_file = argv[4];

    array<uint64_t, N> seed_deg9{}, seed_any{};
    {
        ifstream fin(seed_file);
        for (int i = 0; i < N; ++i) fin >> seed_deg9[i];
        for (int i = 0; i < N; ++i) fin >> seed_any[i];
    }

    bool st_ok = run_self_test_100(seed_deg9);

    auto t_start = chrono::steady_clock::now();
    atomic<long long> total_evals{0};
    atomic<long long> total_ruins{0};
    atomic<long long> total_repairs{0};

    int best_deg9_i10 = full_i10(seed_deg9);
    array<uint64_t, N> best_deg9_adj = seed_deg9;
    int best_any_i10 = full_i10(seed_any);
    array<uint64_t, N> best_any_adj = seed_any;
    mutex mtx;

    #pragma omp parallel num_threads(n_threads)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(859900ULL + tid * 77773ULL);
        bool enforce_deg9 = (tid % 2 == 0);

        array<uint64_t, N> adj;
        if (tid < 2) adj = seed_deg9;
        else if (tid < 4) adj = seed_any;
        else if (tid < 6) adj = make_fresh_tf_seed(rng, true);
        else adj = make_fresh_tf_seed(rng, false);

        if (enforce_deg9) {
            for (int u = 0; u < N; ++u) {
                while (popc(adj[u]) > 9) {
                    int v = ctz(adj[u]);
                    adj[u] &= ~(1ULL << v);
                    adj[v] &= ~(1ULL << u);
                }
            }
        }

        int cur10 = full_i10(adj);
        int cur9 = full_i9(adj);
        array<array<int, N>, N> tabu{};
        array<int, N> vweight{};
        vweight.fill(1);
        long long evals = 0, ruins = 0, repairs = 0;
        int iter = 0;
        int stale = 0;

        while (true) {
            if ((iter & 15) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                if (el >= budget) break;
            }
            iter++;

            // Compute vertex participation in current I10 sets
            array<uint64_t, N> non_adj;
            for (int i = 0; i < N; ++i) non_adj[i] = (~adj[i] & ALL_MASK) & ~(1ULL << i);
            array<int, N> vfreq{};
            int chosen[10];
            int tot_cap = 0;
            collect_i10_vertex_freq(non_adj, ALL_MASK, 0, chosen, vfreq, tot_cap, 200);

            // Evaluate candidate compound moves:
            // (a) Add a triangle-free non-edge (u,v) that hits I10s
            // (b) Add a 1-triangle non-edge (u,v) by deleting the single triangle edge (u,w) or (v,w)
            // (c) Delete an edge (u,v) with small delta_I10 to open room for better edges
            int best_score = INT_MAX;
            int move_type = 0; // 1=add, 2=del, 3=1tri-swap
            int bu = -1, bv = -1, bw = -1, bside = 0;
            int b_d10 = 0, b_d9 = 0;

            int samples = 90;
            for (int s = 0; s < samples; ++s) {
                int u = (int)(rng() % N);
                int v = (int)(rng() % N);
                if (u == v) continue;
                if (u > v) swap(u, v);
                if (tabu[u][v] > iter) continue;

                bool has_e = ((adj[u] >> v) & 1ULL) != 0;
                if (!has_e) {
                    if (enforce_deg9 && (popc(adj[u]) >= 9 || popc(adj[v]) >= 9)) continue;
                    uint64_t cn = adj[u] & adj[v];
                    int ccnt = popc(cn);
                    if (ccnt == 0) {
                        auto [d10, d9] = edge_toggle_delta_i10_i9(adj, u, v);
                        evals++;
                        int wbonus = (vfreq[u] + vfreq[v]) * (vweight[u] + vweight[v]);
                        int sc = d10 * 1000 + d9 * 2 - wbonus / 4;
                        if (sc < best_score) {
                            best_score = sc; move_type = 1; bu = u; bv = v; b_d10 = d10; b_d9 = d9;
                        }
                    } else if (ccnt == 1) {
                        int w = ctz(cn);
                        // Try deleting (u, w) and adding (u, v), OR deleting (v, w) and adding (u, v)
                        for (int side = 0; side < 2; ++side) {
                            int x = (side == 0) ? u : v;
                            if (tabu[min(x, w)][max(x, w)] > iter) continue;
                            auto [r10, r9] = edge_toggle_delta_i10_i9(adj, x, w);
                            adj[x] &= ~(1ULL << w); adj[w] &= ~(1ULL << x);
                            auto [a10, a9] = edge_toggle_delta_i10_i9(adj, u, v);
                            adj[x] |= (1ULL << w); adj[w] |= (1ULL << x);
                            evals += 2;
                            int d10 = r10 + a10;
                            int d9 = r9 + a9;
                            int sc = d10 * 1000 + d9 * 2 - (vfreq[u] + vfreq[v]);
                            if (sc < best_score) {
                                best_score = sc; move_type = 3; bu = u; bv = v; bw = w; bside = side;
                                b_d10 = d10; b_d9 = d9;
                            }
                        }
                    }
                } else {
                    // Only consider edge deletion occasionally to avoid shrinking too far
                    if ((s & 7) != 0) continue;
                    if (popc(adj[u]) <= 5 || popc(adj[v]) <= 5) continue;
                    auto [d10, d9] = edge_toggle_delta_i10_i9(adj, u, v);
                    evals++;
                    int sc = d10 * 1000 + d9 * 2 + 40;
                    if (sc < best_score) {
                        best_score = sc; move_type = 2; bu = u; bv = v; b_d10 = d10; b_d9 = d9;
                    }
                }
            }

            if (move_type == 1) {
                adj[bu] |= (1ULL << bv); adj[bv] |= (1ULL << bu);
                cur10 += b_d10; cur9 += b_d9;
                tabu[bu][bv] = iter + 6 + (int)(rng() % 7);
            } else if (move_type == 2) {
                adj[bu] &= ~(1ULL << bv); adj[bv] &= ~(1ULL << bu);
                cur10 += b_d10; cur9 += b_d9;
                tabu[bu][bv] = iter + 6 + (int)(rng() % 7);
            } else if (move_type == 3) {
                int x = (bside == 0) ? bu : bv;
                adj[x] &= ~(1ULL << bw); adj[bw] &= ~(1ULL << x);
                adj[bu] |= (1ULL << bv); adj[bv] |= (1ULL << bu);
                cur10 += b_d10; cur9 += b_d9;
                tabu[min(x, bw)][max(x, bw)] = iter + 8;
                tabu[bu][bv] = iter + 6;
                repairs++;
            }

            if (b_d10 < 0) stale = 0;
            else stale++;

            // Record global bests
            int max_d = 0;
            for (int i = 0; i < N; ++i) max_d = max(max_d, popc(adj[i]));
            if (cur10 < best_any_i10 || (max_d <= 9 && cur10 < best_deg9_i10)) {
                lock_guard<mutex> lk(mtx);
                if (cur10 < best_any_i10) {
                    best_any_i10 = cur10;
                    best_any_adj = adj;
                }
                if (max_d <= 9 && cur10 < best_deg9_i10) {
                    best_deg9_i10 = cur10;
                    best_deg9_adj = adj;
                }
            }
            if (cur10 == 0 && max_d <= 9) break;

            // Breakout Local Search: weight bump + k-vertex Guided Ruin-and-Recreate
            if (stale >= 45) {
                stale = 0;
                ruins++;
                vector<int> order(N);
                iota(order.begin(), order.end(), 0);
                sort(order.begin(), order.end(), [&](int a, int b) {
                    return vfreq[a] > vfreq[b];
                });
                int k_ruin = 2 + (int)(rng() % 2); // 2 or 3 highest-I10-frequency vertices
                vector<int> victims;
                for (int r = 0; r < k_ruin; ++r) {
                    int idx = (int)(rng() % min(8, N));
                    int v = order[idx];
                    vweight[v] = min(20, vweight[v] + 1);
                    victims.push_back(v);
                }
                for (int v : victims) {
                    uint64_t m = adj[v];
                    while (m) {
                        int u = ctz(m);
                        m &= m - 1;
                        adj[v] &= ~(1ULL << u);
                        adj[u] &= ~(1ULL << v);
                    }
                }
                // Greedily re-pack incident edges on victims
                for (int v : victims) {
                    vector<int> cands;
                    for (int u = 0; u < N; ++u) {
                        if (u == v) continue;
                        if (((adj[v] >> u) & 1ULL) == 0 && (adj[v] & adj[u]) == 0) {
                            if (!enforce_deg9 || (popc(adj[v]) < 9 && popc(adj[u]) < 9)) {
                                cands.push_back(u);
                            }
                        }
                    }
                    sort(cands.begin(), cands.end(), [&](int a, int b) {
                        return (vfreq[a] + (int)(rng() % 3)) > (vfreq[b] + (int)(rng() % 3));
                    });
                    for (int u : cands) {
                        if ((adj[v] & adj[u]) == 0 && (!enforce_deg9 || (popc(adj[v]) < 9 && popc(adj[u]) < 9))) {
                            adj[v] |= (1ULL << u);
                            adj[u] |= (1ULL << v);
                        }
                    }
                }
                cur10 = full_i10(adj);
                cur9 = full_i9(adj);
            }
        }
        total_evals.fetch_add(evals);
        total_ruins.fetch_add(ruins);
        total_repairs.fetch_add(repairs);
    }

    ofstream fout(out_file);
    fout << (st_ok ? 1 : 0) << " " << total_evals.load() << " "
         << total_ruins.load() << " " << total_repairs.load() << "\n";
    fout << best_deg9_i10 << "\n";
    for (int i = 0; i < N; ++i) fout << best_deg9_adj[i] << (i + 1 == N ? "\n" : " ");
    fout << best_any_i10 << "\n";
    for (int i = 0; i < N; ++i) fout << best_any_adj[i] << (i + 1 == N ? "\n" : " ");
    return 0;
}
"""


def run_stage1_bls_tabu():
    t_s1 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "ramsey_v28.cpp")
        bin_path = os.path.join(td, "ramsey_v28")
        seed_path = os.path.join(td, "seeds.txt")
        out_path = os.path.join(td, "out.txt")
        with open(cpp_path, "w") as f:
            f.write(CPP_RAMSEY_SOURCE)
        with open(seed_path, "w") as f:
            f.write(" ".join(str(x) for x in SEED_V24_DEG9_20) + "\n")
            f.write(" ".join(str(x) for x in SEED_V24_ANY_17) + "\n")
        subprocess.check_call(["g++", "-O3", "-std=c++17", "-fopenmp", cpp_path, "-o", bin_path])
        subprocess.check_call([bin_path, seed_path, str(BUDGET_CPP), str(NUM_WORKERS), out_path])
        lines = open(out_path).read().strip().splitlines()

    hdr = lines[0].split()
    st_ok = (int(hdr[0]) == 1)
    evals = int(hdr[1])
    ruins = int(hdr[2])
    repairs = int(hdr[3])
    deg9_adj = [int(x) for x in lines[2].split()]
    any_adj = [int(x) for x in lines[4].split()]
    return {
        "elapsed_s": round(time.time() - t_s1, 3),
        "self_test_100_i10_i9_passed": st_ok,
        "evaluations": evals,
        "ruin_and_recreate_cycles": ruins,
        "one_triangle_repairs": repairs,
        "best_deg9_adj": deg9_adj,
        "best_any_adj": any_adj,
    }


def run_stage2_6v_soft_cegar(base_adj):
    t_s2 = time.time()
    ver0 = verify_ramsey_40(base_adj, collect_limit=500)
    vfreq = [0] * 40
    for s in ver0["i10_sample"]:
        for v in s:
            vfreq[v] += 1
    free_verts = sorted(range(40), key=lambda v: (-vfreq[v], v))[:6]
    free_set = set(free_verts)

    # Frozen adjacency among vertices outside free_set
    frozen_adj = [0] * 40
    for u in range(40):
        if u in free_set:
            continue
        for v in range(40):
            if v in free_set:
                continue
            if (base_adj[u] >> v) & 1:
                frozen_adj[u] |= (1 << v)

    # Free edge variables: pairs (u, v) with u < v and {u, v} & free_set != empty
    # Pre-filter pairs where u and v already share a frozen common neighbor (would force a triangle!)
    free_pairs = []
    for u in range(40):
        for v in range(u + 1, 40):
            if (u in free_set) or (v in free_set):
                # Cannot have both u, v outside free_set; check if a frozen vertex w is adjacent to both u, v
                # Wait: w outside free_set only has frozen edges to outside vertices, so a pair (u in free, v in free)
                # has NO frozen edges at all. Only (u in free, v outside free) has frozen neighbors on v!
                free_pairs.append((u, v))

    model = cp_model.CpModel()
    evars = {}
    for u, v in free_pairs:
        var = model.NewBoolVar(f"e_{u}_{v}")
        evars[(u, v)] = var
        model.AddHint(var, 1 if ((base_adj[u] >> v) & 1) else 0)

    def edge_var(a, b):
        if a > b:
            a, b = b, a
        return evars.get((a, b))

    # Triangle-free constraints for all triples touching free_set
    tri_constraints = 0
    for a in range(40):
        for b in range(a + 1, 40):
            for c in range(b + 1, 40):
                if (a not in free_set) and (b not in free_set) and (c not in free_set):
                    continue
                vars_in_tri = []
                frozen_in_tri = 0
                for x, y in ((a, b), (a, c), (b, c)):
                    ev = edge_var(x, y)
                    if ev is not None:
                        vars_in_tri.append(ev)
                    elif (frozen_adj[x] >> y) & 1:
                        frozen_in_tri += 1
                if frozen_in_tri == 2 and len(vars_in_tri) == 1:
                    model.Add(vars_in_tri[0] == 0)
                    tri_constraints += 1
                elif frozen_in_tri == 1 and len(vars_in_tri) == 2:
                    model.Add(vars_in_tri[0] + vars_in_tri[1] <= 1)
                    tri_constraints += 1
                elif frozen_in_tri == 0 and len(vars_in_tri) == 3:
                    model.Add(vars_in_tri[0] + vars_in_tri[1] + vars_in_tri[2] <= 2)
                    tri_constraints += 1

    # Degree bounds 4 <= deg(v) <= 9
    for u in range(40):
        f_deg = frozen_adj[u].bit_count()
        inc = [edge_var(u, v) for v in range(40) if v != u and edge_var(u, v) is not None]
        if inc:
            model.Add(sum(inc) + f_deg >= 4)
            model.Add(sum(inc) + f_deg <= 9)

    slacks = []
    seen_cuts = set()
    all_evars = list(evars.values())

    def add_i10_cuts(i10_sets):
        added = 0
        for s in i10_sets:
            key = tuple(sorted(s))
            if key in seen_cuts:
                continue
            # Check if any frozen edge already hits this I10
            hit_frozen = False
            for i in range(10):
                for j in range(i + 1, 10):
                    if (frozen_adj[key[i]] >> key[j]) & 1:
                        hit_frozen = True
                        break
                if hit_frozen:
                    break
            if hit_frozen:
                continue
            lits = []
            for i in range(10):
                for j in range(i + 1, 10):
                    ev = edge_var(key[i], key[j])
                    if ev is not None:
                        lits.append(ev)
            if lits:
                sv = model.NewBoolVar(f"s_{len(slacks)}")
                model.Add(sum(lits) + sv >= 1)
                slacks.append(sv)
                seen_cuts.add(key)
                added += 1
        return added

    add_i10_cuts(ver0["i10_sample"])

    best_adj = list(base_adj)
    best_i10 = ver0["exact_I10"]
    rounds_log = []
    deadline = t_s2 + BUDGET_6V_SOFT_CEGAR

    for rnd in range(1, MAX_CEGAR_ROUNDS + 1):
        rem = deadline - time.time()
        if rem <= 0.5:
            break
        model.Minimize(1000 * sum(slacks) - sum(all_evars))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = min(rem, 3.0 if SMOKE else 6.0)
        solver.parameters.num_search_workers = NUM_WORKERS
        solver.parameters.random_seed = 85500 + rnd
        status = solver.Solve(model)
        st_name = solver.StatusName(status)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            rounds_log.append({"round": rnd, "status": st_name, "cuts_total": len(slacks)})
            break

        # Exact integer slack sum (fixes v27's LinearExpr overflow artifact!)
        exact_slack_sum = sum(int(solver.Value(sv)) for sv in slacks)
        cand_adj = list(frozen_adj)
        for (u, v), ev in evars.items():
            if solver.Value(ev) == 1:
                cand_adj[u] |= (1 << v)
                cand_adj[v] |= (1 << u)
        ver = verify_ramsey_40(cand_adj, collect_limit=300)
        assert ver["ok"], f"Soft-CEGAR produced triangle! {ver}"
        new_cuts = add_i10_cuts(ver["i10_sample"])
        if ver["exact_I10"] < best_i10:
            best_i10 = ver["exact_I10"]
            best_adj = cand_adj
        rounds_log.append({
            "round": rnd,
            "status": st_name,
            "exact_slack_sum": exact_slack_sum,
            "edges": ver["edges"],
            "exact_I10": ver["exact_I10"],
            "new_cuts_added": new_cuts,
            "cuts_total": len(slacks),
            "wall_s": round(solver.WallTime(), 3),
        })
        if ver["exact_I10"] == 0 or new_cuts == 0:
            break

    return {
        "elapsed_s": round(time.time() - t_s2, 3),
        "free_vertices": free_verts,
        "free_edge_vars": len(evars),
        "triangle_constraints": tri_constraints,
        "total_soft_cuts": len(slacks),
        "rounds": rounds_log,
        "best_deg9_i10": best_i10,
        "best_deg9_adj": best_adj,
    }


def main():
    s1 = run_stage1_bls_tabu()
    assert s1["self_test_100_i10_i9_passed"], "Stage 0 100-flip self-test FAILED!"
    s1_deg9_adj = s1.pop("best_deg9_adj")
    s1_any_adj = s1.pop("best_any_adj")

    s2 = run_stage2_6v_soft_cegar(s1_deg9_adj)
    s2_deg9_adj = s2.pop("best_deg9_adj")

    ver_deg9 = verify_ramsey_40(s2_deg9_adj, collect_limit=0)
    ver_any = verify_ramsey_40(s1_any_adj, collect_limit=0)
    if ver_deg9["exact_I10"] < ver_any["exact_I10"]:
        ver_any = ver_deg9
        s1_any_adj = s2_deg9_adj

    target_reached = ver_deg9["is_r3_10_40_witness"] or ver_any["is_r3_10_40_witness"]

    payload = {
        "paket_kodu": "STRAT-85F9E03B61",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v28",
        "smoke_mode": SMOKE,
        "target_r3_10_40_verified": target_reached,
        "status": "DOGRULANDI" if target_reached else "DOGRULANMADI",
        "oeis_notes": {
            "A000791": "Ramsey numbers R(3,n): 1, 3, 6, 9, 14, 18, 23, 28, 36, ... (R(3,10) in [40, 42]; Exoo 1989 gave 39-vertex witness => R(3,10) >= 40; a 40-vertex witness with I10=0 would show R(3,10) >= 41).",
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": os.cpu_count(),
            "ortools_version": ortools.__version__,
            "num_workers": NUM_WORKERS,
            "total_elapsed_s": round(time.time() - T0, 3),
        },
        "stage1_bls_weighted_tabu_ruin": s1,
        "stage2_6vertex_soft_cegar_cpsat": s2,
        "best_deg9_verification": {k: v for k, v in ver_deg9.items() if k != "i10_sample"},
        "best_deg9_adj_masks": s2_deg9_adj,
        "best_unrestricted_verification": {k: v for k, v in ver_any.items() if k != "i10_sample"},
        "best_unrestricted_adj_masks": s1_any_adj,
    }

    print("===JSON_START===")
    print(json.dumps(payload, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
