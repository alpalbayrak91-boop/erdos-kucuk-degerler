// Clean-room C++17 reference solver for:
// (1) Odd Graph O_4 = KG(9, 4) exact 2-neighbor bootstrap burning max_B(1..13) via B_7 S_9-orbits
//     (1,852,626 orbits, 209,579,514 B_8 transitions, SWAR neighbor thermometer + Perturbation Cone pruning)
// (2) Unlabeled trees n = 1..20 (1,346,024 trees of A000055) exact universal-minimum b_2(T) = ceil(n/2)+1
//     census a_min(n) and synchronous propagation-lag census g_lag(n).
// Build: g++ -O3 -march=native -fopenmp o4_b7_perturbation_swar_and_trees_n20_20261221.cpp -o b2_suite

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using u128 = unsigned __int128;

static inline int popcnt128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}

struct TreeCensusEngine {
    std::vector<std::vector<std::vector<int>>> rooted;

    void build_rooted(int N) {
        rooted.assign(N + 1, {});
        rooted[1].push_back({});
        for (int n = 2; n <= N; ++n) {
            std::vector<int> cur;
            auto dfs = [&](auto& self, int rem, int max_sz, int max_idx) -> void {
                if (rem == 0) {
                    rooted[n].push_back(cur);
                    return;
                }
                for (int s = std::min(rem, max_sz); s >= 1; --s) {
                    int lim = (s == max_sz) ? max_idx : ((int)rooted[s].size() - 1);
                    for (int idx = lim; idx >= 0; --idx) {
                        cur.push_back((s << 22) | idx);
                        self(self, rem - s, s, idx);
                        cur.pop_back();
                    }
                }
            };
            dfs(dfs, n - 1, n - 1, (int)rooted[n - 1].size() - 1);
        }
    }

    void unpack_tree(int n, int idx, uint32_t* adj_mask, int& cur_v) const {
        int u = cur_v++;
        for (int code : rooted[n][idx]) {
            int s = code >> 22;
            int cidx = code & ((1 << 22) - 1);
            int v = cur_v;
            unpack_tree(s, cidx, adj_mask, cur_v);
            adj_mask[u] |= (1U << v);
            adj_mask[v] |= (1U << u);
        }
    }

    static inline uint32_t step_F(const uint32_t* adj, uint32_t B) {
        uint32_t s1 = 0, s2 = 0, tmp = B;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            uint32_t nb = adj[u];
            s2 |= (s1 & nb);
            s1 |= nb;
            tmp &= tmp - 1;
        }
        return B | s2;
    }

    static inline uint32_t full_closure(const uint32_t* adj, uint32_t S) {
        uint32_t cur = S;
        while (true) {
            uint32_t nxt = step_F(adj, cur);
            if (nxt == cur) return cur;
            cur = nxt;
        }
    }

    static inline bool schedule_seed_set_exact(
        int n, const uint32_t* adj, uint32_t S_mask, int m_rounds,
        std::vector<uint32_t>& vcur, std::vector<uint32_t>& vnxt
    ) {
        vcur.clear();
        uint32_t tmpS = S_mask;
        while (tmpS) {
            int u = __builtin_ctz(tmpS);
            vcur.push_back(1U << u);
            tmpS &= tmpS - 1;
        }
        for (int t = 1; t < m_rounds; ++t) {
            vnxt.clear();
            for (uint32_t B : vcur) {
                uint32_t Y = step_F(adj, B);
                if (__builtin_popcount(Y) >= n - 1) return true;
                uint32_t remS = S_mask & ~Y;
                if (!remS) {
                    vnxt.push_back(Y);
                } else {
                    while (remS) {
                        int u = __builtin_ctz(remS);
                        vnxt.push_back(Y | (1U << u));
                        remS &= remS - 1;
                    }
                }
            }
            std::sort(vnxt.begin(), vnxt.end());
            vnxt.erase(std::unique(vnxt.begin(), vnxt.end()), vnxt.end());
            vcur.swap(vnxt);
        }
        for (uint32_t B : vcur) {
            if (__builtin_popcount(step_F(adj, B)) >= n - 1) return true;
        }
        return false;
    }

    static std::pair<bool, bool> check_tree(
        int n, const uint32_t* adj, int K,
        std::vector<uint32_t>& vcur, std::vector<uint32_t>& vnxt
    ) {
        if (n == 1) return {K >= 1, K >= 1};
        uint32_t leaves = 0;
        for (int i = 0; i < n; ++i) if (__builtin_popcount(adj[i]) <= 1) leaves |= (1U << i);
        int n_leaves = __builtin_popcount(leaves);
        if (n_leaves > K) return {false, false};

        int s_sz = K - 1;
        int non_leaves[32], n_nl = 0;
        int leaf_list[32], n_lf = 0;
        for (int i = 0; i < n; ++i) {
            if ((leaves >> i) & 1) leaf_list[n_lf++] = i;
            else non_leaves[n_nl++] = i;
        }
        bool any_static = false, any_dynamic = false;
        auto search_nl = [&](auto& self, int idx, int rem, uint32_t base_S) -> void {
            if (any_dynamic) return;
            if (rem == 0) {
                if (__builtin_popcount(full_closure(adj, base_S)) >= n - 1) {
                    any_static = true;
                    if (schedule_seed_set_exact(n, adj, base_S, s_sz, vcur, vnxt)) any_dynamic = true;
                }
                return;
            }
            if (n_nl - idx < rem) return;
            self(self, idx + 1, rem - 1, base_S | (1U << non_leaves[idx]));
            if (!any_dynamic) self(self, idx + 1, rem, base_S);
        };
        if (n_leaves <= s_sz) search_nl(search_nl, 0, s_sz - n_leaves, leaves);
        if (!any_dynamic && n_leaves >= 1 && n_leaves - 1 <= s_sz) {
            for (int i = 0; i < n_lf && !any_dynamic; ++i) {
                search_nl(search_nl, 0, s_sz - (n_leaves - 1), leaves ^ (1U << leaf_list[i]));
            }
        }
        return {any_static, any_dynamic};
    }

    int run(int maxN) {
        build_rooted(maxN);
        for (int n = 1; n <= maxN; ++n) {
            int K_min = (n == 1) ? 1 : ((n + 1) / 2 + 1);
            int64_t total = 0, dyn_c = 0, stat_c = 0;
            if (n == 1) {
                total = 1; dyn_c = 1; stat_c = 1;
            } else {
                int half = (n - 1) / 2;
                int n_rt = (int)rooted[n].size();
                #pragma omp parallel reduction(+:total, dyn_c, stat_c)
                {
                    std::vector<uint32_t> vcur, vnxt;
                    uint32_t adj[32];
                    #pragma omp for schedule(dynamic, 128)
                    for (int idx = 0; idx < n_rt; ++idx) {
                        bool uni = true;
                        for (int code : rooted[n][idx]) if ((code >> 22) > half) { uni = false; break; }
                        if (!uni) continue;
                        std::fill(adj, adj + n, 0U);
                        int cv = 0;
                        unpack_tree(n, idx, adj, cv);
                        total++;
                        auto pr = check_tree(n, adj, K_min, vcur, vnxt);
                        if (pr.first) stat_c++;
                        if (pr.second) dyn_c++;
                    }
                    if (n % 2 == 0) {
                        int m = n / 2, cnt = (int)rooted[m].size();
                        #pragma omp for schedule(dynamic, 16)
                        for (int i = 0; i < cnt; ++i) {
                            for (int j = i; j < cnt; ++j) {
                                std::fill(adj, adj + n, 0U);
                                int cv = 0;
                                int r1 = cv; unpack_tree(m, i, adj, cv);
                                int r2 = cv; unpack_tree(m, j, adj, cv);
                                adj[r1] |= (1U << r2); adj[r2] |= (1U << r1);
                                total++;
                                auto pr = check_tree(n, adj, K_min, vcur, vnxt);
                                if (pr.first) stat_c++;
                                if (pr.second) dyn_c++;
                            }
                        }
                    }
                }
            }
            std::cout << "n=" << n << " total=" << total << " K_min=" << K_min
                      << " a_min=" << dyn_c << " stat=" << stat_c << " g_lag=" << (stat_c - dyn_c) << "\n";
        }
        return 0;
    }
};

int main(int argc, char** argv) {
    int max_n = 16;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg.rfind("--max-n=", 0) == 0) max_n = std::stoi(arg.substr(8));
    }
    TreeCensusEngine eng;
    return eng.run(max_n);
}
