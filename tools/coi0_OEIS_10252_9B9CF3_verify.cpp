#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
#include <omp.h>

using u64 = uint64_t;
using u128 = unsigned __int128;

struct RootedTree {
    int size;
    std::vector<int> children;
};

struct Graph {
    int n;
    std::vector<std::pair<int,int>> edges;
    uint32_t adj_mask[20]{};
};

struct TreeCatalog {
    std::vector<RootedTree> pool;
    std::vector<std::vector<int>> by_size;

    TreeCatalog(int max_n) {
        by_size.resize(max_n + 1);
        pool.push_back({1, {}});
        by_size[1].push_back(0);
        for (int s = 2; s <= max_n; ++s) {
            std::vector<int> cur;
            gen_children(s - 1, s - 1, INT32_MAX, cur, s);
        }
    }

    void gen_children(int rem, int max_sub_sz, int max_id, std::vector<int>& cur, int target_s) {
        if (rem == 0) {
            int id = (int)pool.size();
            pool.push_back({target_s, cur});
            by_size[target_s].push_back(id);
            return;
        }
        for (int sz = std::min(rem, max_sub_sz); sz >= 1; --sz) {
            for (int cid : by_size[sz]) {
                if (sz == max_sub_sz && cid > max_id) continue;
                cur.push_back(cid);
                gen_children(rem - sz, sz, cid, cur, target_s);
                cur.pop_back();
            }
        }
    }

    int materialize(int r_id, Graph& g, int& next_v) const {
        int me = next_v++;
        for (int cid : pool[r_id].children) {
            int ch = materialize(cid, g, next_v);
            g.edges.push_back({me, ch});
            g.adj_mask[me] |= (1u << ch);
            g.adj_mask[ch] |= (1u << me);
        }
        return me;
    }

    std::vector<Graph> unrooted_trees(int n) const {
        std::vector<Graph> out;
        int max_half = (n - 1) / 2;
        std::vector<int> cur;
        gen_unicentroid(n - 1, max_half, INT32_MAX, cur, n, out);
        if (n % 2 == 0) {
            int h = n / 2;
            const auto& vec = by_size[h];
            for (size_t i = 0; i < vec.size(); ++i) {
                for (size_t j = 0; j <= i; ++j) {
                    Graph g; g.n = n;
                    int nv = 0;
                    int r1 = materialize(vec[i], g, nv);
                    int r2 = materialize(vec[j], g, nv);
                    g.edges.push_back({r1, r2});
                    g.adj_mask[r1] |= (1u << r2);
                    g.adj_mask[r2] |= (1u << r1);
                    assert(nv == n);
                    out.push_back(std::move(g));
                }
            }
        }
        return out;
    }

    void gen_unicentroid(int rem, int max_sub_sz, int max_id, std::vector<int>& cur, int n, std::vector<Graph>& out) const {
        if (rem == 0) {
            Graph g; g.n = n;
            int nv = 0;
            int root = nv++;
            for (int cid : cur) {
                int ch = materialize(cid, g, nv);
                g.edges.push_back({root, ch});
                g.adj_mask[root] |= (1u << ch);
                g.adj_mask[ch] |= (1u << root);
            }
            assert(nv == n);
            out.push_back(std::move(g));
            return;
        }
        if (max_sub_sz <= 0) return;
        for (int sz = std::min(rem, max_sub_sz); sz >= 1; --sz) {
            for (int cid : by_size[sz]) {
                if (sz == max_sub_sz && cid > max_id) continue;
                cur.push_back(cid);
                gen_unicentroid(rem - sz, sz, cid, cur, n, out);
                cur.pop_back();
            }
        }
    }
};

static long double INV_FACT[40];

static inline void compute_sc_and_classes(
    int n,
    const std::pair<int,int>* edges,
    int num_edges,
    int eq_class[20],
    long double sc[20],
    u128 diag_walks[20][33]
) {
    const int H = 16; // k up to 32; for n<=17 unicyclic rho(A) <= 4.15 => 17*4.15^33/33! < 2e-16
    u64 P[17][18][18]{};
    for (int i = 0; i < n; ++i) P[0][i][i] = 1;

    for (int m = 1; m <= H; ++m) {
        const auto& prev = P[m - 1];
        auto& cur = P[m];
        for (int e = 0; e < num_edges; ++e) {
            int a = edges[e].first;
            int b = edges[e].second;
            for (int i = 0; i < n; ++i) {
                cur[i][a] += prev[i][b];
                cur[i][b] += prev[i][a];
            }
        }
    }

    for (int i = 0; i < n; ++i) {
        diag_walks[i][0] = 1;
        diag_walks[i][1] = 0;
        for (int m = 1; m <= H; ++m) {
            u128 s_even = 0;
            for (int j = 0; j < n; ++j) {
                u128 v = P[m][i][j];
                s_even += v * v;
            }
            diag_walks[i][2 * m] = s_even;
            if (m < H) {
                u128 s_odd = 0;
                for (int j = 0; j < n; ++j) {
                    s_odd += (u128)P[m][i][j] * (u128)P[m + 1][i][j];
                }
                diag_walks[i][2 * m + 1] = s_odd;
            }
        }
        long double sum = 0.0L;
        for (int k = 32; k >= 0; --k) {
            sum += (long double)diag_walks[i][k] * INV_FACT[k];
        }
        sc[i] = sum;
    }

    for (int i = 0; i < n; ++i) {
        eq_class[i] = i;
        for (int j = 0; j < i; ++j) {
            bool same = true;
            for (int k = 2; k < n; ++k) {
                if (diag_walks[i][k] != diag_walks[j][k]) { same = false; break; }
            }
            if (same) { eq_class[i] = eq_class[j]; break; }
        }
    }
}

struct CloseGapRecord {
    int n, tid, u, v, i, j;
    long double gap;
};

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? std::stoi(argv[1]) : 16;
    INV_FACT[0] = 1.0L;
    for (int k = 1; k < 40; ++k) INV_FACT[k] = INV_FACT[k - 1] / (long double)k;

    const long long A000055[18] = {0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320,48629};
    TreeCatalog cat(max_n);
    for (int n = 4; n <= max_n; ++n) {
        auto trees = cat.unrooted_trees(n);
        assert((long long)trees.size() == A000055[n]);
    }
    std::cout << "A000055 tree counts verified for n=4.." << max_n << "!\n";

    long double min_non_eq_gap = 1e100L;
    std::vector<CloseGapRecord> close_gaps;

    for (int n = 4; n <= max_n; ++n) {
        auto trees = cat.unrooted_trees(n);
        long long cnt_unique_leader = 0;
        long long cnt_crown = 0;
        long long cnt_overtake = 0;
        long long cnt_endpoint_inv_trees = 0;

        #pragma omp parallel for schedule(dynamic) reduction(+:cnt_unique_leader,cnt_crown,cnt_overtake,cnt_endpoint_inv_trees)
        for (int tid = 0; tid < (int)trees.size(); ++tid) {
            const Graph& T = trees[tid];
            std::pair<int,int> edgesG[20];
            for (int e = 0; e < n - 1; ++e) edgesG[e] = T.edges[e];

            // Twin-leaf orbit canonicalization (automorphism-exact)
            int leaf_parent[20];
            int twin_rank[20]{};
            for (int i = 0; i < n; ++i) {
                if (__builtin_popcount(T.adj_mask[i]) == 1) {
                    int p = __builtin_ctz(T.adj_mask[i]);
                    leaf_parent[i] = p;
                    int rk = 0;
                    for (int j = 0; j < i; ++j) {
                        if (leaf_parent[j] == p) rk++;
                    }
                    twin_rank[i] = rk;
                } else {
                    leaf_parent[i] = -1;
                    twin_rank[i] = 0;
                }
            }

            int eqT[20];
            long double scT[20];
            u128 walksT[20][33];
            compute_sc_and_classes(n, edgesG, n - 1, eqT, scT, walksT);

            long double local_min_gap = 1e100L;
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (eqT[i] != eqT[j]) {
                        long double g = fabsl(scT[i] - scT[j]);
                        if (g < local_min_gap) local_min_gap = g;
                        if (g < 1e-12L) {
                            #pragma omp critical
                            close_gaps.push_back({n, tid, -1, -1, i, j, g});
                        }
                    }
                }
            }

            int w = 0;
            for (int i = 1; i < n; ++i) {
                if (eqT[i] != eqT[w] && scT[i] > scT[w]) w = i;
            }
            bool unique_w = true;
            for (int i = 0; i < n; ++i) {
                if (i == w) continue;
                if (eqT[i] == eqT[w] || scT[i] >= scT[w]) { unique_w = false; break; }
            }

            bool tree_has_crown = false;
            bool tree_has_overtake = false;
            bool tree_has_ep_inv = false;

            if (unique_w) cnt_unique_leader++;

            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (T.adj_mask[u] & (1u << v)) continue;
                    // Exact twin-leaf canonical representative filter
                    if (leaf_parent[u] != -1 && leaf_parent[u] == leaf_parent[v]) {
                        if (!(twin_rank[u] == 0 && twin_rank[v] == 1)) continue;
                    } else {
                        if (twin_rank[u] != 0 || twin_rank[v] != 0) continue;
                    }

                    bool need_ep = (eqT[u] != eqT[v]);
                    bool need_leader_test = unique_w && (u != w) && (v != w);
                    if (!need_ep && !need_leader_test) continue;
                    if ((!need_ep || tree_has_ep_inv) && (!need_leader_test || (tree_has_crown && tree_has_overtake))) continue;

                    edgesG[n - 1] = {u, v};
                    int eqG[20];
                    long double scG[20];
                    u128 walksG[20][33];
                    compute_sc_and_classes(n, edgesG, n, eqG, scG, walksG);

                    for (int i = 0; i < n; ++i) {
                        for (int j = i + 1; j < n; ++j) {
                            if (eqG[i] != eqG[j]) {
                                long double g = fabsl(scG[i] - scG[j]);
                                if (g < local_min_gap) local_min_gap = g;
                                if (g < 1e-12L) {
                                    #pragma omp critical
                                    close_gaps.push_back({n, tid, u, v, i, j, g});
                                }
                            }
                        }
                    }

                    if (need_ep && eqG[u] != eqG[v]) {
                        if ((scT[u] > scT[v] && scG[u] < scG[v]) || (scT[v] > scT[u] && scG[v] < scG[u])) {
                            tree_has_ep_inv = true;
                        }
                    }

                    if (need_leader_test) {
                        for (int z = 0; z < n; ++z) {
                            if (z == u || z == v || z == w) continue;
                            if (eqG[z] != eqG[w] && scG[z] > scG[w]) {
                                tree_has_overtake = true;
                                bool z_unique_max = true;
                                for (int y = 0; y < n; ++y) {
                                    if (y == z) continue;
                                    if (eqG[y] == eqG[z] || scG[y] >= scG[z]) { z_unique_max = false; break; }
                                }
                                if (z_unique_max) tree_has_crown = true;
                            }
                        }
                    }
                }
            }

            if (tree_has_crown) cnt_crown++;
            if (tree_has_overtake) cnt_overtake++;
            if (tree_has_ep_inv) cnt_endpoint_inv_trees++;

            #pragma omp critical
            {
                if (local_min_gap < min_non_eq_gap) min_non_eq_gap = local_min_gap;
            }
        }

        std::cout << "n=" << std::setw(2) << n
                  << " | trees=" << std::setw(5) << trees.size()
                  << " | uniq_w=" << std::setw(5) << cnt_unique_leader
                  << " | a_crown=" << std::setw(5) << cnt_crown
                  << " | a_overtake=" << std::setw(5) << cnt_overtake
                  << " | ep_inv_trees=" << std::setw(3) << cnt_endpoint_inv_trees
                  << "\n" << std::flush;
    }
    std::cout << "Global min |SC(i)-SC(j)| across non-walk-equivalent pairs: "
              << std::scientific << std::setprecision(6) << (double)min_non_eq_gap
              << " (close_gaps < 1e-7 count = " << close_gaps.size() << ")\n";
    for (const auto& r : close_gaps) {
        std::cout << "  CLOSE_GAP: n=" << r.n << " tid=" << r.tid
                  << " uv=(" << r.u << "," << r.v << ") ij=(" << r.i << "," << r.j << ") gap=" << (double)r.gap << "\n";
    }
    return 0;
}
