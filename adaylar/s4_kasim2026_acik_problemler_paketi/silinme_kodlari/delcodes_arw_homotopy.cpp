#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Kernelized Incremental ARW-Tabu + DemonSA Symmetry-Homotopy (V4 -> COMP -> NONE Pocket-MaxIS)
// for Binary Two-Deletion-Correcting Codes (n = 16, 17, 18).
// Uses exact shadow-dominance kernelization + incremental blocker weight tracking + tabu tenure!

static inline uint32_t rev_bits(uint32_t x, int n) {
    uint32_t r = 0;
    for (int i = 0; i < n; ++i) r = (r << 1) | ((x >> i) & 1u);
    return r;
}

static inline vector<uint32_t> d2_shadows(uint32_t x, int n) {
    vector<uint32_t> out;
    out.reserve(n * (n - 1) / 2);
    for (int i = 0; i < n; ++i) {
        uint32_t s1 = (x & ((1u << i) - 1u)) | ((x >> (i + 1)) << i);
        for (int j = i; j < n - 1; ++j) {
            uint32_t s2 = (s1 & ((1u << j) - 1u)) | ((s1 >> (j + 1)) << j);
            out.push_back(s2);
        }
    }
    sort(out.begin(), out.end());
    out.erase(unique(out.begin(), out.end()), out.end());
    return out;
}

static void verify_and_save_json(int n, const vector<uint32_t>& words_in, const string& dir) {
    vector<uint32_t> words = words_in;
    sort(words.begin(), words.end());
    words.erase(unique(words.begin(), words.end()), words.end());
    if (words.size() != words_in.size()) { cerr << "DUP!\n"; exit(1); }
    vector<int> owner(1 << (n - 2), -1);
    for (size_t idx = 0; idx < words.size(); ++idx) {
        for (uint32_t sh : d2_shadows(words[idx], n)) {
            if (owner[sh] != -1) { cerr << "COLLISION!\n"; exit(1); }
            owner[sh] = (int)idx;
        }
    }
    string fname = dir + "/delcode_n" + to_string(n) + "_" + to_string(words.size()) + ".json";
    ofstream f(fname);
    f << "{\n  \"n\": " << n << ",\n  \"codewords\": [\n";
    for (size_t i = 0; i < words.size(); ++i) {
        string bs(n, '0');
        for (int b = 0; b < n; ++b) if ((words[i] >> (n - 1 - b)) & 1u) bs[b] = '1';
        f << "    \"" << bs << "\"" << (i + 1 < words.size() ? "," : "") << "\n";
    }
    f << "  ]\n}\n";
}

struct ExplicitGraph {
    int n, N;
    vector<int> weight;
    vector<vector<uint32_t>> members;
    vector<vector<int>> adj; // explicit conflict adjacency list!
};

// Build explicit CSR-style conflict graph on self-compatible orbits WITH dominance reduction!
// mode: 0 = V4, 1 = COMP
static ExplicitGraph build_explicit_orbit_graph(int n, int mode) {
    uint32_t V = 1u << n, mask_n = V - 1u;
    int n2 = n - 2;
    uint32_t mask_s = (1u << n2) - 1u;
    auto canon_w = [&](uint32_t x) {
        uint32_t cx = x ^ mask_n;
        if (mode == 1) return min(x, cx);
        uint32_t rx = rev_bits(x, n);
        return min({x, cx, rx, rx ^ mask_n});
    };
    auto canon_s = [&](uint32_t s) {
        uint32_t cs = s ^ mask_s;
        if (mode == 1) return min(s, cs);
        uint32_t rs = rev_bits(s, n2);
        return min({s, cs, rs, rs ^ mask_s});
    };

    unordered_map<uint32_t, vector<uint32_t>> groups;
    groups.reserve(V);
    for (uint32_t x = 0; x < V; ++x) groups[canon_w(x)].push_back(x);
    vector<int> sh_id(1 << n2, -1);
    int scnt = 0;
    for (uint32_t s = 0; s < (1u << n2); ++s) {
        uint32_t cs = canon_s(s);
        if (sh_id[cs] == -1) sh_id[cs] = scnt++;
        sh_id[s] = sh_id[cs];
    }

    struct RawOrb { int w; vector<uint32_t> mem; vector<int> sh; };
    vector<RawOrb> raws;
    vector<uint32_t> keys; keys.reserve(groups.size());
    for (auto& kv : groups) keys.push_back(kv.first);
    sort(keys.begin(), keys.end());
    for (uint32_t k : keys) {
        auto& mem = groups[k];
        sort(mem.begin(), mem.end());
        vector<uint32_t> seen;
        for (uint32_t x : mem) for (uint32_t s : d2_shadows(x, n)) seen.push_back(s);
        sort(seen.begin(), seen.end());
        bool ok = true;
        for (size_t i = 1; i < seen.size(); ++i) if (seen[i] == seen[i - 1]) { ok = false; break; }
        if (!ok) continue;
        vector<int> csh; csh.reserve(seen.size());
        for (uint32_t s : seen) csh.push_back(sh_id[s]);
        sort(csh.begin(), csh.end());
        csh.erase(unique(csh.begin(), csh.end()), csh.end());
        raws.push_back({(int)mem.size(), mem, move(csh)});
    }

    // Shadow dominance reduction: if orb A has weight[A] >= weight[B] and sh[A] subseteq sh[B], drop B!
    sort(raws.begin(), raws.end(), [](const RawOrb& a, const RawOrb& b) {
        if (a.sh.size() != b.sh.size()) return a.sh.size() < b.sh.size();
        return a.w > b.w;
    });
    int R = (int)raws.size();
    vector<vector<int>> sh_to_raw(scnt);
    vector<uint8_t> kept(R, 1);
    vector<int> hit_cnt(R, 0), stamp_arr(R, 0);
    int st = 1;
    for (int i = 0; i < R; ++i) {
        // Check if any already-kept j <= i-1 has raws[j].w >= raws[i].w and raws[j].sh subseteq raws[i].sh!
        ++st;
        bool dom = false;
        for (int s : raws[i].sh) {
            for (int j : sh_to_raw[s]) {
                if (stamp_arr[j] != st) { stamp_arr[j] = st; hit_cnt[j] = 1; }
                else hit_cnt[j]++;
                if (hit_cnt[j] == (int)raws[j].sh.size() && raws[j].w >= raws[i].w) {
                    dom = true; break;
                }
            }
            if (dom) break;
        }
        if (dom) kept[i] = 0;
        else {
            for (int s : raws[i].sh) sh_to_raw[s].push_back(i);
        }
    }

    ExplicitGraph G;
    G.n = n;
    vector<vector<int>> sh_orbs(scnt);
    for (int i = 0; i < R; ++i) {
        if (!kept[i]) continue;
        int id = (int)G.weight.size();
        G.weight.push_back(raws[i].w);
        G.members.push_back(move(raws[i].mem));
        for (int s : raws[i].sh) sh_orbs[s].push_back(id);
    }
    G.N = (int)G.weight.size();
    G.adj.resize(G.N);
    // Build explicit adjacency list in parallel!
    #pragma omp parallel for schedule(dynamic, 128)
    for (int u = 0; u < G.N; ++u) {
        vector<int> nbrs;
        // Reconstruct u's canonical shadows via members
        vector<int> ush;
        for (uint32_t x : G.members[u]) for (uint32_t s : d2_shadows(x, n)) ush.push_back(sh_id[s]);
        sort(ush.begin(), ush.end());
        ush.erase(unique(ush.begin(), ush.end()), ush.end());
        for (int s : ush) {
            for (int v : sh_orbs[s]) if (v != u) nbrs.push_back(v);
        }
        sort(nbrs.begin(), nbrs.end());
        nbrs.erase(unique(nbrs.begin(), nbrs.end()), nbrs.end());
        G.adj[u] = move(nbrs);
    }
    return G;
}

// Incremental ARW-Tabu + Demon Annealing on Explicit Weighted Conflict Graph!
// Maintains loss_w[u] = sum of weights of IN-SOLUTION neighbors of u!
// Thus:
//   - loss_w[u] == 0 <=> u is FREE (can be added immediately for +weight[u]!)
//   - loss_w[u] <= weight[u] <=> adding u and removing its neighbors has delta >= 0 (exact plateau / improvement!)
//   - loss_w[u] <= weight[u] + demon <=> bounded-deficit thermal move!
static vector<uint32_t> run_arw_tabu_demon(const ExplicitGraph& G, const vector<uint32_t>& warm_words,
                                           double seconds, uint64_t seed) {
    mt19937_64 rng(seed);
    int N = G.N;
    vector<uint8_t> in_sol(N, 0);
    vector<int> loss_w(N, 0);
    vector<long long> tabu_until(N, 0);
    int cur_w = 0;

    auto add_u = [&](int u) {
        in_sol[u] = 1;
        cur_w += G.weight[u];
        int wu = G.weight[u];
        for (int v : G.adj[u]) loss_w[v] += wu;
    };
    auto rem_u = [&](int u) {
        in_sol[u] = 0;
        cur_w -= G.weight[u];
        int wu = G.weight[u];
        for (int v : G.adj[u]) loss_w[v] -= wu;
    };

    if (!warm_words.empty()) {
        unordered_set<uint32_t> ws(warm_words.begin(), warm_words.end());
        for (int u = 0; u < N; ++u) {
            bool all_in = true;
            for (uint32_t x : G.members[u]) if (!ws.count(x)) { all_in = false; break; }
            if (all_in && loss_w[u] == 0) add_u(u);
        }
    }
    vector<int> order(N);
    iota(order.begin(), order.end(), 0);
    shuffle(order.begin(), order.end(), rng);
    stable_sort(order.begin(), order.end(), [&](int a, int b) {
        return (long long)G.adj[a].size() * G.weight[b] < (long long)G.adj[b].size() * G.weight[a];
    });
    for (int u : order) if (!in_sol[u] && loss_w[u] == 0) add_u(u);

    int best_w = cur_w;
    vector<uint8_t> best_sol = in_sol;

    auto t0 = chrono::steady_clock::now();
    long long step = 0;
    vector<int> cands; cands.reserve(256);
    vector<int> free_cands; free_cands.reserve(64);

    while (true) {
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (el >= seconds) break;
        ++step;

        // 1. Greedily add ANY free vertices (ignoring tabu by aspiration if cur_w + w > best_w!)
        while (true) {
            free_cands.clear();
            for (int u = 0; u < N; ++u) {
                if (!in_sol[u] && loss_w[u] == 0) {
                    if (tabu_until[u] <= step || cur_w + G.weight[u] > best_w) free_cands.push_back(u);
                }
            }
            if (free_cands.empty()) break;
            int pick = free_cands[rng() % free_cands.size()];
            add_u(pick);
        }
        if (cur_w > best_w) {
            best_w = cur_w;
            best_sol = in_sol;
        }

        // 2. Scan for best non-tabu plateau / improving move (loss_w[u] <= weight[u])!
        cands.clear();
        int best_delta = -999999;
        for (int u = 0; u < N; ++u) {
            if (in_sol[u]) continue;
            int delta = G.weight[u] - loss_w[u];
            if (delta < -4) continue;
            if (tabu_until[u] > step && cur_w + delta <= best_w) continue;
            if (delta > best_delta) {
                best_delta = delta;
                cands.clear();
                cands.push_back(u);
            } else if (delta == best_delta) {
                cands.push_back(u);
            }
        }

        // Periodic ILS kick if floor drops too far below best_w or every 1500 steps without improvement!
        if (cands.empty() || cur_w < best_w - 8 || (step % 35000 == 0)) {
            // Restore best_sol and kick 2-3 random solution orbits with medium tabu!
            fill(in_sol.begin(), in_sol.end(), 0);
            fill(loss_w.begin(), loss_w.end(), 0);
            cur_w = 0;
            vector<int> sol_orbs;
            for (int u = 0; u < N; ++u) if (best_sol[u]) { add_u(u); sol_orbs.push_back(u); }
            int kicks = 2 + (int)(rng() % 3);
            shuffle(sol_orbs.begin(), sol_orbs.end(), rng);
            for (int k = 0; k < min(kicks, (int)sol_orbs.size()); ++k) {
                int v = sol_orbs[k];
                rem_u(v);
                tabu_until[v] = step + 12 + (rng() % 15);
            }
            continue;
        }

        int u = cands[rng() % cands.size()];
        // Remove all in_sol neighbors of u and mark them tabu!
        vector<int> to_rem;
        for (int v : G.adj[u]) if (in_sol[v]) to_rem.push_back(v);
        for (int v : to_rem) {
            rem_u(v);
            tabu_until[v] = step + 7 + (rng() % 12);
        }
        add_u(u);
    }

    vector<uint32_t> out;
    for (int u = 0; u < N; ++u) if (best_sol[u]) for (uint32_t x : G.members[u]) out.push_back(x);
    return out;
}

// Stage 3: Unconstrained Parity-Breaking Pocket MaxIS LNS
struct PocketMaxIS {
    int U, words;
    vector<uint64_t> comp_adj;
    vector<int> best_c, cur_c;
    long long nodes = 0, max_nodes = 200000;

    void dfs(const vector<uint64_t>& P) {
        if (++nodes > max_nodes) return;
        int pcnt = 0;
        for (int w = 0; w < words; ++w) pcnt += __builtin_popcountll(P[w]);
        if ((int)cur_c.size() + pcnt < (int)best_c.size()) return;
        if (pcnt == 0) {
            if (cur_c.size() >= best_c.size()) best_c = cur_c;
            return;
        }
        vector<int> verts; verts.reserve(pcnt);
        vector<int> cols; cols.reserve(pcnt);
        vector<uint64_t> rem = P, avail(words);
        int col = 0;
        while (true) {
            int fw = -1;
            for (int w = 0; w < words; ++w) if (rem[w]) { fw = w; break; }
            if (fw == -1) break;
            ++col;
            for (int w = fw; w < words; ++w) avail[w] = rem[w];
            for (int w = fw; w < words; ++w) {
                while (avail[w]) {
                    int b = __builtin_ctzll(avail[w]);
                    int u = (w << 6) + b;
                    verts.push_back(u); cols.push_back(col);
                    uint64_t bit = 1ULL << b;
                    rem[w] &= ~bit; avail[w] &= ~bit;
                    const uint64_t* row = &comp_adj[(size_t)u * words];
                    for (int k = w; k < words; ++k) avail[k] &= ~row[k];
                }
            }
        }
        if ((int)cur_c.size() + col < (int)best_c.size()) return;
        rem = P;
        vector<uint64_t> nxt(words);
        for (int idx = (int)verts.size() - 1; idx >= 0; --idx) {
            if ((int)cur_c.size() + cols[idx] < (int)best_c.size()) break;
            if ((int)cur_c.size() + cols[idx] == (int)best_c.size() && nodes > 12000) break;
            if (nodes > max_nodes) return;
            int u = verts[idx];
            const uint64_t* row = &comp_adj[(size_t)u * words];
            for (int w = 0; w < words; ++w) nxt[w] = rem[w] & row[w];
            rem[u >> 6] &= ~(1ULL << (u & 63));
            cur_c.push_back(u);
            dfs(nxt);
            cur_c.pop_back();
        }
    }
};

static void run_stage3_lns(int n, const vector<vector<uint32_t>>& word_shadows,
                           const vector<uint32_t>& start_words, double seconds, uint64_t seed,
                           const string& out_dir, mutex& io_mtx, atomic<int>& global_best) {
    mt19937_64 rng(seed);
    int V = 1 << n, S = 1 << (n - 2);
    vector<uint8_t> in_sol(V, 0), removed(V, 0);
    vector<int> sh_cov(S, 0);
    for (uint32_t x : start_words) {
        in_sol[x] = 1;
        for (uint32_t s : word_shadows[x]) sh_cov[s]++;
    }
    int cur_sz = (int)start_words.size();
    int best_sz = cur_sz;
    vector<uint8_t> best_sol = in_sol;
    auto t0 = chrono::steady_clock::now();
    vector<int> sol_list;

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < seconds) {
        sol_list.clear();
        for (int x = 0; x < V; ++x) if (in_sol[x]) sol_list.push_back(x);
        int K = 40 + (int)(rng() % 45);
        if (K > (int)sol_list.size()) K = (int)sol_list.size();
        int center = sol_list[rng() % sol_list.size()];
        vector<pair<int, int>> dists;
        dists.reserve(sol_list.size());
        for (int x : sol_list) dists.push_back({__builtin_popcount(x ^ center) * 4 + (int)(rng() & 3), x});
        nth_element(dists.begin(), dists.begin() + K, dists.end());
        vector<int> pocket;
        for (int i = 0; i < K; ++i) {
            int x = dists[i].second;
            pocket.push_back(x); in_sol[x] = 0; removed[x] = 1;
            for (uint32_t s : word_shadows[x]) sh_cov[s]--;
        }
        vector<int> pool;
        for (int x = 0; x < V; ++x) {
            if (in_sol[x]) continue;
            bool ok = true;
            for (uint32_t s : word_shadows[x]) if (sh_cov[s] > 0) { ok = false; break; }
            if (ok) pool.push_back(x);
        }
        shuffle(pool.begin(), pool.end(), rng);
        int U = (int)pool.size();
        if (U > K && U <= 1600) {
            PocketMaxIS solver;
            solver.U = U; solver.words = (U + 63) / 64;
            solver.comp_adj.assign((size_t)U * solver.words, 0ULL);
            vector<vector<int>> sh_loc(S);
            for (int i = 0; i < U; ++i) for (uint32_t s : word_shadows[pool[i]]) sh_loc[s].push_back(i);
            for (int i = 0; i < U; ++i) {
                uint64_t* row = &solver.comp_adj[(size_t)i * solver.words];
                for (int w = 0; w < solver.words; ++w) row[w] = ~0ULL;
                if (U % 64) row[solver.words - 1] = (1ULL << (U % 64)) - 1ULL;
                row[i >> 6] &= ~(1ULL << (i & 63));
            }
            for (int i = 0; i < U; ++i) {
                uint64_t* row = &solver.comp_adj[(size_t)i * solver.words];
                for (uint32_t s : word_shadows[pool[i]]) {
                    for (int j : sh_loc[s]) if (j != i) row[j >> 6] &= ~(1ULL << (j & 63));
                }
            }
            for (int i = 0; i < U; ++i) if (removed[pool[i]]) solver.best_c.push_back(i);
            vector<uint64_t> P0(solver.words, ~0ULL);
            if (U % 64) P0[solver.words - 1] = (1ULL << (U % 64)) - 1ULL;
            solver.dfs(P0);
            for (int idx : solver.best_c) {
                int x = pool[idx]; in_sol[x] = 1;
                for (uint32_t s : word_shadows[x]) sh_cov[s]++;
            }
            cur_sz += (int)solver.best_c.size() - K;
        } else {
            for (int x : pocket) {
                in_sol[x] = 1;
                for (uint32_t s : word_shadows[x]) sh_cov[s]++;
            }
        }
        for (int x : pocket) removed[x] = 0;
        if (cur_sz > best_sz) {
            best_sz = cur_sz; best_sol = in_sol;
            if (best_sz > global_best.load()) {
                lock_guard<mutex> lk(io_mtx);
                if (best_sz > global_best.load()) {
                    global_best.store(best_sz);
                    vector<uint32_t> w;
                    for (int x = 0; x < V; ++x) if (best_sol[x]) w.push_back((uint32_t)x);
                    verify_and_save_json(n, w, out_dir);
                    cout << "  *** [PARITY-BREAK LNS n=" << n << "] NEW VERIFIED SIZE = " << best_sz << " ***\n" << flush;
                }
            }
        }
    }
}

static vector<uint32_t> load_json_words(const string& path, int n) {
    ifstream f(path); if (!f) return {};
    string content((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
    vector<uint32_t> out;
    for (size_t i = 0; i < content.size(); ++i) {
        if (content[i] == '"') {
            size_t j = content.find('"', i + 1);
            if (j != string::npos && (int)(j - i - 1) == n) {
                bool ok = true; uint32_t val = 0;
                for (size_t k = i + 1; k < j; ++k) {
                    if (content[k] == '0') val <<= 1;
                    else if (content[k] == '1') val = (val << 1) | 1u;
                    else { ok = false; break; }
                }
                if (ok) out.push_back(val);
            }
            if (j != string::npos) i = j;
        }
    }
    return out;
}

int main(int argc, char** argv) {
    string out_dir = (argc > 1) ? argv[1] : ".";
    double t_v4 = (argc > 2) ? stod(argv[2]) : 25.0;
    double t_comp = (argc > 3) ? stod(argv[3]) : 25.0;
    double t_lns = (argc > 4) ? stod(argv[4]) : 40.0;
    int threads = omp_get_max_threads();
    cout << "Kernelized ARW-Tabu Homotopy + Stage 3 LNS | threads=" << threads << "\n" << flush;

    for (int n : {17, 18, 16}) {
        auto t0 = chrono::steady_clock::now();
        auto G_v4 = build_explicit_orbit_graph(n, 0);
        auto G_comp = build_explicit_orbit_graph(n, 1);
        double dt_b = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "=== n=" << n << " | Kernelized V4_orbits=" << G_v4.N
             << " | Kernelized COMP_orbits=" << G_comp.N << " (built in " << fixed << setprecision(2) << dt_b << "s) ===\n" << flush;

        vector<vector<uint32_t>> v4_sols(threads);
        #pragma omp parallel for schedule(static, 1)
        for (int tid = 0; tid < threads; ++tid) {
            v4_sols[tid] = run_arw_tabu_demon(G_v4, {}, t_v4, 2026113001ULL + 1009ULL * tid + 37ULL * n);
        }
        sort(v4_sols.begin(), v4_sols.end(), [](const auto& a, const auto& b) { return a.size() > b.size(); });
        cout << "  [Stage 1 Kernelized V4 best n=" << n << "] size = " << v4_sols[0].size() << "\n" << flush;
        verify_and_save_json(n, v4_sols[0], out_dir);

        vector<vector<uint32_t>> comp_sols(threads);
        #pragma omp parallel for schedule(static, 1)
        for (int tid = 0; tid < threads; ++tid) {
            comp_sols[tid] = run_arw_tabu_demon(G_comp, v4_sols[tid % min(4, threads)], t_comp, 999888001ULL + 2027ULL * tid + 53ULL * n);
        }
        sort(comp_sols.begin(), comp_sols.end(), [](const auto& a, const auto& b) { return a.size() > b.size(); });
        cout << "  [Stage 2 Kernelized COMP best n=" << n << "] size = " << comp_sols[0].size() << "\n" << flush;
        verify_and_save_json(n, comp_sols[0], out_dir);

        vector<uint32_t> ext_seed;
        if (n == 16) ext_seed = load_json_words("/home/alp/workspace/alplab-2026-frontier-math/run/best_n16_220.json", 16);
        else if (n == 17) ext_seed = load_json_words("/home/alp/workspace/alplab-2026-frontier-math/run/best_n17_330.json", 17);
        else if (n == 18) ext_seed = load_json_words("/home/alp/workspace/alplab-2026-frontier-math/run/best_n18_543.json", 18);

        int start_max = (int)max(comp_sols[0].size(), ext_seed.size());
        atomic<int> global_best(start_max);
        mutex io_mtx;
        int V = 1 << n;
        vector<vector<uint32_t>> word_sh(V);
        #pragma omp parallel for schedule(static, 256)
        for (int x = 0; x < V; ++x) word_sh[x] = d2_shadows((uint32_t)x, n);

        #pragma omp parallel for schedule(static, 1)
        for (int tid = 0; tid < threads; ++tid) {
            const auto& init_w = (ext_seed.size() > comp_sols[0].size()) ? ext_seed : comp_sols[tid % min(4, threads)];
            run_stage3_lns(n, word_sh, init_w, t_lns, 777333111ULL + 4099ULL * tid + n, out_dir, io_mtx, global_best);
        }
        cout << "  [Stage 3 Final Verified Best n=" << n << "] size = " << global_best.load() << "\n" << flush;
    }
    return 0;
}
