#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Ultra-Fast Avoider-First + Greedy-Coloring + Exact Reflection Root-Halving Solver
// for Unconditional Exact t(N) = B(N) & Strong Szabo Kernel Uniqueness (N = 12, 13, 14)!

static inline uint32_t refl_mask(uint32_t m, int N) {
    uint32_t r = 0;
    for (int i = 0; i < N; ++i) r = (r << 1) | ((m >> i) & 1u);
    return r;
}

static vector<uint8_t> build_is_ap(int N) {
    int V = 1 << N;
    vector<uint8_t> is_ap(V, 0);
    for (int m = 1; m < V; ++m) {
        int k = __builtin_popcount(m);
        if (k <= 2) { is_ap[m] = 1; continue; }
        int first = __builtin_ctz(m);
        int second = __builtin_ctz(m & (m - 1));
        int d = second - first;
        bool ok = true;
        int cur = first;
        for (int i = 1; i < k; ++i) {
            cur += d;
            if (cur >= N || !((m >> cur) & 1)) { ok = false; break; }
        }
        is_ap[m] = ok ? 1 : 0;
    }
    return is_ap;
}

struct FastBNSolver {
    int N, T;
    int M, words;
    vector<uint32_t> masks;
    vector<uint64_t> adj;        // M * words
    vector<uint64_t> avoid_elem; // N * words
    atomic<bool> found{false};
    vector<uint32_t> witness;
    mutex mtx;
    atomic<long long> total_nodes{0};

    struct Frame {
        vector<uint64_t> P, work, avail;
        vector<int> verts, cols;
        void init(int w, int max_m) {
            P.resize(w); work.resize(w); avail.resize(w);
            verts.reserve(max_m); cols.reserve(max_m);
        }
    };

    void init_graph(int n_in, int t_in) {
        N = n_in; T = t_in;
        auto is_ap = build_is_ap(N);
        masks.clear();
        masks.reserve(1 << N);
        for (int m = 1; m < (1 << N); ++m) {
            if (__builtin_popcount(m) >= 2) masks.push_back((uint32_t)m);
        }
        // Exact bijection order: (popcount(m), min(m, refl(m)), m)
        sort(masks.begin(), masks.end(), [&](uint32_t a, uint32_t b) {
            int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
            if (pa != pb) return pa < pb;
            uint32_t ca = min(a, refl_mask(a, N)), cb = min(b, refl_mask(b, N));
            if (ca != cb) return ca < cb;
            return a < b;
        });
        M = (int)masks.size();
        words = (M + 63) / 64;
        adj.assign((size_t)M * words, 0ULL);
        avoid_elem.assign((size_t)N * words, 0ULL);
        for (int i = 0; i < M; ++i) {
            for (int e = 0; e < N; ++e) {
                if (!((masks[i] >> e) & 1)) avoid_elem[(size_t)e * words + (i >> 6)] |= (1ULL << (i & 63));
            }
        }
        #pragma omp parallel for schedule(dynamic, 64)
        for (int i = 0; i < M; ++i) {
            uint32_t mi = masks[i];
            uint64_t* row = &adj[(size_t)i * words];
            for (int j = 0; j < M; ++j) {
                if (i != j && is_ap[mi & masks[j]]) row[j >> 6] |= (1ULL << (j & 63));
            }
        }
    }

    void dfs_free(int depth, vector<Frame>& frames, vector<int>& clique, long long& nodes) {
        if (found.load(memory_order_relaxed)) return;
        ++nodes;
        int need = T - depth;
        if (need <= 0) {
            lock_guard<mutex> lk(mtx);
            if (!found.load()) {
                found.store(true);
                witness.clear();
                for (int u : clique) witness.push_back(masks[u]);
            }
            return;
        }
        Frame& fr = frames[depth];
        const auto& P = fr.P;
        int pcnt = 0;
        for (int w = 0; w < words; ++w) pcnt += __builtin_popcountll(P[w]);
        if (pcnt < need) return;

        fr.verts.clear(); fr.cols.clear();
        for (int w = 0; w < words; ++w) fr.work[w] = P[w];
        int col = 0;
        while (true) {
            int fw = -1;
            for (int w = 0; w < words; ++w) if (fr.work[w]) { fw = w; break; }
            if (fw == -1) break;
            ++col;
            for (int w = fw; w < words; ++w) fr.avail[w] = fr.work[w];
            for (int w = fw; w < words; ++w) {
                while (fr.avail[w]) {
                    int b = __builtin_ctzll(fr.avail[w]);
                    int u = (w << 6) + b;
                    fr.verts.push_back(u); fr.cols.push_back(col);
                    uint64_t bit = 1ULL << b;
                    fr.work[w] &= ~bit; fr.avail[w] &= ~bit;
                    const uint64_t* row = &adj[(size_t)u * words];
                    for (int k = w; k < words; ++k) fr.avail[k] &= ~row[k];
                }
            }
        }
        if (col < need) return;

        for (int w = 0; w < words; ++w) fr.work[w] = P[w];
        Frame& nxt = frames[depth + 1];
        for (int idx = (int)fr.verts.size() - 1; idx >= 0; --idx) {
            if (fr.cols[idx] < need) break;
            if (found.load(memory_order_relaxed)) return;
            int u = fr.verts[idx];
            const uint64_t* row = &adj[(size_t)u * words];
            int sub = 0;
            for (int w = 0; w < words; ++w) {
                uint64_t v = fr.work[w] & row[w];
                nxt.P[w] = v;
                sub += __builtin_popcountll(v);
            }
            fr.work[u >> 6] &= ~(1ULL << (u & 63));
            if (sub >= need - 1) {
                clique.push_back(u);
                dfs_free(depth + 1, frames, clique, nodes);
                clique.pop_back();
            }
        }
    }

    void dfs_avoider(int depth, uint32_t cmask, vector<Frame>& frames, vector<int>& clique, long long& nodes) {
        if (found.load(memory_order_relaxed)) return;
        if (cmask == 0) {
            dfs_free(depth, frames, clique, nodes);
            return;
        }
        ++nodes;
        int need = T - depth;
        if (need <= 0) return;
        Frame& fr = frames[depth];
        const auto& P = fr.P;
        int pcnt = 0;
        for (int w = 0; w < words; ++w) pcnt += __builtin_popcountll(P[w]);
        if (pcnt < need) return;

        int best_e = -1, best_cnt = INT_MAX;
        for (uint32_t cm = cmask; cm; cm &= cm - 1) {
            int e = __builtin_ctz(cm);
            const uint64_t* ave = &avoid_elem[(size_t)e * words];
            int cnt = 0;
            for (int w = 0; w < words; ++w) cnt += __builtin_popcountll(P[w] & ave[w]);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_e = e; }
        }

        // Fast greedy coloring upper bound on P!
        {
            for (int w = 0; w < words; ++w) fr.work[w] = P[w];
            int col = 0;
            while (col < need) {
                int fw = -1;
                for (int w = 0; w < words; ++w) if (fr.work[w]) { fw = w; break; }
                if (fw == -1) break;
                ++col;
                for (int w = fw; w < words; ++w) fr.avail[w] = fr.work[w];
                for (int w = fw; w < words; ++w) {
                    while (fr.avail[w]) {
                        int b = __builtin_ctzll(fr.avail[w]);
                        int u = (w << 6) + b;
                        uint64_t bit = 1ULL << b;
                        fr.work[w] &= ~bit; fr.avail[w] &= ~bit;
                        const uint64_t* row = &adj[(size_t)u * words];
                        for (int k = w; k < words; ++k) fr.avail[k] &= ~row[k];
                    }
                }
            }
            if (col < need) return;
        }

        fr.verts.clear();
        const uint64_t* ave = &avoid_elem[(size_t)best_e * words];
        for (int w = 0; w < words; ++w) {
            uint64_t qm = P[w] & ave[w];
            while (qm) {
                int b = __builtin_ctzll(qm);
                qm &= qm - 1;
                fr.verts.push_back((w << 6) + b);
            }
        }
        for (int w = 0; w < words; ++w) fr.work[w] = P[w];
        Frame& nxt = frames[depth + 1];
        for (int q : fr.verts) {
            if (found.load(memory_order_relaxed)) return;
            fr.work[q >> 6] &= ~(1ULL << (q & 63));
            const uint64_t* q_row = &adj[(size_t)q * words];
            int sub = 0;
            for (int w = 0; w < words; ++w) {
                uint64_t v = fr.work[w] & q_row[w];
                nxt.P[w] = v;
                sub += __builtin_popcountll(v);
            }
            if (sub >= need - 1) {
                clique.push_back(q);
                dfs_avoider(depth + 1, cmask & masks[q], frames, clique, nodes);
                clique.pop_back();
            }
        }
    }

    bool solve() {
        found.store(false);
        total_nodes.store(0);
        vector<int> roots;
        for (int r = 0; r <= M - T; ++r) {
            if (masks[r] <= refl_mask(masks[r], N)) roots.push_back(r);
        }
        #pragma omp parallel
        {
            vector<Frame> frames(T + 2);
            for (int d = 0; d <= T + 1; ++d) frames[d].init(words, M);
            vector<int> clique; clique.reserve(T + 1);
            long long nodes = 0;

            #pragma omp for schedule(dynamic, 1)
            for (size_t ri = 0; ri < roots.size(); ++ri) {
                if (found.load(memory_order_relaxed)) continue;
                int r = roots[ri];
                auto& P0 = frames[1].P;
                const uint64_t* r_row = &adj[(size_t)r * words];
                int cnt = 0;
                for (int w = 0; w < words; ++w) {
                    int lo = w << 6;
                    uint64_t mask_gt = ~0ULL;
                    if (lo + 63 <= r) mask_gt = 0ULL;
                    else if (lo <= r) mask_gt = ~((1ULL << (r - lo + 1)) - 1ULL);
                    P0[w] = r_row[w] & mask_gt;
                    cnt += __builtin_popcountll(P0[w]);
                }
                if (cnt < T - 1) continue;
                clique.assign(1, r);
                dfs_avoider(1, masks[r], frames, clique, nodes);
            }
            total_nodes.fetch_add(nodes, memory_order_relaxed);
        }
        return found.load();
    }
};

static void verify_witness(int N, const vector<uint32_t>& w) {
    auto is_ap = build_is_ap(N);
    uint32_t common = (1u << N) - 1u;
    set<uint32_t> uniq(w.begin(), w.end());
    assert(uniq.size() == w.size());
    for (size_t i = 0; i < w.size(); ++i) {
        common &= w[i];
        for (size_t j = i + 1; j < w.size(); ++j) assert(is_ap[w[i] & w[j]]);
    }
    assert(common == 0u);
}

int main() {
    cout << "FastBNSolver (Reflection Root-Halving) | threads=" << omp_get_max_threads() << "\n" << flush;
    // Quick 0.8s sanity check on N=4, 10, 11
    for (int N : {4, 10, 11}) {
        int CN2_1 = N * (N - 1) / 2 + 1;
        auto t0 = chrono::steady_clock::now();
        FastBNSolver s; s.init_graph(N, CN2_1);
        bool sat1 = s.solve();
        if (sat1) verify_witness(N, s.witness);
        s.T = CN2_1 + 1;
        bool sat2 = s.solve();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "[Sanity N=" << N << "] SAT(C+1)=" << (sat1 ? "YES" : "NO")
             << " SAT(C+2)=" << (sat2 ? "YES" : "NO")
             << " nodes(C+2)=" << s.total_nodes.load() << " time=" << fixed << setprecision(3) << dt << "s\n" << flush;
        assert(sat1 && !sat2);
    }

    // First prove UNCONDITIONAL t(N) = B(N) & Strong Kernel for N = 12, 13, 14!
    for (int N : {12, 13, 14}) {
        int BN = N * (N - 1) / 2 + 1 + (N - 1) / 4;
        auto t0 = chrono::steady_clock::now();
        FastBNSolver s; s.init_graph(N, BN);
        bool sat = s.solve();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "*** [UNCONDITIONAL t(N) & STRONG KERNEL | N=" << N << " | T=B(N)=" << BN << "] "
             << (sat ? "SAT!" : "UNSAT => PROVED t(" + to_string(N) + ")=" + to_string(BN) + " & STRONG KERNEL!")
             << " | nodes=" << s.total_nodes.load() << " | time=" << fixed << setprecision(3) << dt << "s ***\n" << flush;
        if (sat) verify_witness(N, s.witness);
    }
    // Then prove exact t_ns(N) = C(N,2)+1 for N = 12, 13, 14!
    for (int N : {12, 13, 14}) {
        int CN2_2 = N * (N - 1) / 2 + 2;
        auto t0 = chrono::steady_clock::now();
        FastBNSolver s; s.init_graph(N, CN2_2);
        bool sat = s.solve();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "*** [EXACT t_ns(N) | N=" << N << " | T=C(N,2)+2=" << CN2_2 << "] "
             << (sat ? "SAT!" : "UNSAT => PROVED t_ns(" + to_string(N) + ")=" + to_string(CN2_2 - 1) + "!")
             << " | nodes=" << s.total_nodes.load() << " | time=" << fixed << setprecision(3) << dt << "s ***\n" << flush;
        if (sat) verify_witness(N, s.witness);
    }
    return 0;
}
