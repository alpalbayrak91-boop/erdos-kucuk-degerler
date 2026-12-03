#include <iostream>
#include <vector>
#include <chrono>
#include <atomic>
#include <iomanip>
#include <cstdint>
#include <cassert>
#include <omp.h>
using namespace std;

static vector<uint8_t> build_is_ap(int N) {
    int V = 1 << N;
    vector<uint8_t> is_ap(V, 0);
    for (int m = 1; m < V; ++m) {
        int k = __builtin_popcount(m);
        if (k <= 2) { is_ap[m] = 1; continue; }
        int f = __builtin_ctz(m), s = __builtin_ctz(m & (m - 1)), d = s - f, cur = f;
        bool ok = true;
        for (int i = 1; i < k; ++i) { cur += d; if (cur >= N || !((m >> cur) & 1)) { ok = false; break; } }
        is_ap[m] = ok ? 1 : 0;
    }
    return is_ap;
}

int main() {
    for (int N = 3; N <= 14; ++N) {
        auto t0 = chrono::steady_clock::now();
        auto is_ap = build_is_ap(N);
        int CN2 = N * (N - 1) / 2, target = CN2 + 1;
        atomic<bool> any_sat{false};
        atomic<long long> tot_nodes{0};
        long long tot_q = 0;

        for (int z = 0; z <= (N - 1) / 2; ++z) {
            vector<uint32_t> z_sets;
            for (int m = 1; m < (1 << N); ++m)
                if (((m >> z) & 1) && m != (1 << z)) z_sets.push_back((uint32_t)m);
            int M = (int)z_sets.size(), W = (M + 63) / 64;
            // Build z_sets adjacency ONCE!
            vector<uint64_t> z_adj((size_t)M * W, 0ULL);
            #pragma omp parallel for schedule(dynamic, 64)
            for (int i = 0; i < M; ++i) {
                uint32_t ai = z_sets[i];
                uint64_t* r = &z_adj[(size_t)i * W];
                for (int j = 0; j < M; ++j)
                    if (i != j && is_ap[ai & z_sets[j]]) r[j >> 6] |= (1ULL << (j & 63));
            }
            vector<uint32_t> q_list;
            for (int m = 1; m < (1 << N); ++m) if (!((m >> z) & 1)) q_list.push_back((uint32_t)m);
            tot_q += q_list.size();

            #pragma omp parallel
            {
                vector<vector<uint64_t>> P(target + 2, vector<uint64_t>(W)), work(target + 2, vector<uint64_t>(W)), avail(target + 2, vector<uint64_t>(W));
                vector<int> verts, cols;
                verts.reserve(M); cols.reserve(M);
                auto dfs = [&](auto& self, int depth, long long& nodes) -> bool {
                    ++nodes;
                    int need = target - depth;
                    if (need <= 0) return true;
                    int pcnt = 0;
                    for (int w = 0; w < W; ++w) pcnt += __builtin_popcountll(P[depth][w]);
                    if (pcnt < need) return false;
                    for (int w = 0; w < W; ++w) work[depth][w] = P[depth][w];
                    // Fast BBMC k_min = need - 1 check first!
                    int col = 0;
                    while (col < need - 1) {
                        int fw = -1;
                        for (int w = 0; w < W; ++w) if (work[depth][w]) { fw = w; break; }
                        if (fw == -1) return false; // Colored in <= need-1 colors!
                        ++col;
                        for (int w = fw; w < W; ++w) avail[depth][w] = work[depth][w];
                        for (int w = fw; w < W; ++w) {
                            while (avail[depth][w]) {
                                int b = __builtin_ctzll(avail[depth][w]);
                                int u = (w << 6) + b;
                                uint64_t bit = 1ULL << b;
                                work[depth][w] &= ~bit; avail[depth][w] &= ~bit;
                                const uint64_t* r = &z_adj[(size_t)u * W];
                                for (int k = w; k < W; ++k) avail[depth][k] &= ~r[k];
                            }
                        }
                    }
                    vector<int> bv;
                    for (int w = 0; w < W; ++w) {
                        uint64_t x = work[depth][w];
                        while (x) { int b = __builtin_ctzll(x); x &= x - 1; bv.push_back((w << 6) + b); }
                    }
                    if (bv.empty()) return false;
                    for (int w = 0; w < W; ++w) work[depth][w] = P[depth][w];
                    for (int idx = (int)bv.size() - 1; idx >= 0; --idx) {
                        int u = bv[idx];
                        const uint64_t* r = &z_adj[(size_t)u * W];
                        int sub = 0;
                        for (int w = 0; w < W; ++w) { uint64_t v = work[depth][w] & r[w]; P[depth + 1][w] = v; sub += __builtin_popcountll(v); }
                        work[depth][u >> 6] &= ~(1ULL << (u & 63));
                        if (sub >= need - 1 && self(self, depth + 1, nodes)) return true;
                    }
                    return false;
                };
                #pragma omp for schedule(dynamic, 32)
                for (size_t qi = 0; qi < q_list.size(); ++qi) {
                    if (any_sat.load(memory_order_relaxed)) continue;
                    uint32_t Q = q_list[qi];
                    fill(P[0].begin(), P[0].end(), 0ULL);
                    int cnt = 0;
                    for (int i = 0; i < M; ++i) {
                        if (is_ap[z_sets[i] & Q]) { P[0][i >> 6] |= (1ULL << (i & 63)); ++cnt; }
                    }
                    if (cnt < target) continue;
                    long long ln = 0;
                    if (dfs(dfs, 0, ln)) any_sat.store(true);
                    tot_nodes.fetch_add(ln, memory_order_relaxed);
                }
            }
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "N=" << setw(2) << N << " | C(N,2)=" << setw(2) << CN2 << " | Q-cases=" << setw(5) << tot_q
             << " | nodes=" << setw(7) << tot_nodes.load() << " | time=" << fixed << setprecision(3) << dt
             << "s | " << (any_sat ? "FAIL" : "PROVED |F_z|<=C(N,2)!") << "\n" << flush;
        assert(!any_sat);
    }
    return 0;
}
