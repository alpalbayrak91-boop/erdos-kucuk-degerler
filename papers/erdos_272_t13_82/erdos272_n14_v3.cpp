#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
#include <atomic>
#include <mutex>
#include <unordered_set>
#include <iomanip>
#include <cstdint>
#include <cassert>
#include <climits>
#include <omp.h>
using namespace std;

// Strict-Subtree Solver v3 for Erdős #272 (N=12, 13, 14)!
// Keeps IDENTICAL Tomita reverse-color branching order after cmask == 0 (1 avoider per element),
// AND enforces Universal Non-Kernel Bound |F_e| <= C(N,2) => picked_av[e] + avail_av_in_P[e] >= req_avoid
// as a pure zero-branch-distortion pruning filter at every node!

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

struct StrictV3Solver {
    int N, T, req_avoid;
    int M, words;
    vector<uint32_t> masks;
    vector<uint64_t> adj;
    vector<uint64_t> avoid_elem;
    atomic<bool> found{false};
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
        req_avoid = max(1, T - N * (N - 1) / 2);
        auto is_ap = build_is_ap(N);
        masks.clear();
        masks.reserve(1 << N);
        for (int m = 1; m < (1 << N); ++m) {
            if (__builtin_popcount(m) >= 2) masks.push_back((uint32_t)m);
        }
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

    inline bool check_req_avoid(const vector<uint64_t>& P, uint32_t sat_mask, const array<uint8_t, 16>& have_av, int need_clique) const {
        for (uint32_t um = sat_mask; um; um &= um - 1) {
            int e = __builtin_ctz(um);
            int rem = req_avoid - have_av[e];
            if (rem > need_clique) return false;
            const uint64_t* ave = &avoid_elem[(size_t)e * words];
            int cnt = 0;
            for (int w = 0; w < words; ++w) {
                uint64_t x = P[w] & ave[w];
                if (x) {
                    cnt += __builtin_popcountll(x);
                    if (cnt >= rem) break;
                }
            }
            if (cnt < rem) return false;
        }
        return true;
    }

    void dfs_free(int depth, uint32_t sat_mask, const array<uint8_t, 16>& have_av,
                  vector<Frame>& frames, long long& nodes) {
        if (found.load(memory_order_relaxed)) return;
        ++nodes;
        int need = T - depth;
        if (need <= 0) { found.store(true); return; }
        Frame& fr = frames[depth];
        const auto& P = fr.P;
        int pcnt = 0;
        for (int w = 0; w < words; ++w) pcnt += __builtin_popcountll(P[w]);
        if (pcnt < need) return;

        if (sat_mask && !check_req_avoid(P, sat_mask, have_av, need)) return;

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
                array<uint8_t, 16> nh = have_av;
                uint32_t ns = sat_mask;
                if (ns) {
                    uint32_t mu = masks[u];
                    for (uint32_t um = ns; um; um &= um - 1) {
                        int e = __builtin_ctz(um);
                        if (!((mu >> e) & 1u)) {
                            if (++nh[e] >= req_avoid) ns &= ~(1u << e);
                        }
                    }
                }
                dfs_free(depth + 1, ns, nh, frames, nodes);
            }
        }
    }

    void dfs_avoider(int depth, uint32_t cmask, uint32_t sat_mask, const array<uint8_t, 16>& have_av,
                     vector<Frame>& frames, long long& nodes) {
        if (found.load(memory_order_relaxed)) return;
        if (cmask == 0) {
            dfs_free(depth, sat_mask, have_av, frames, nodes);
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

        if (sat_mask && !check_req_avoid(P, sat_mask, have_av, need)) return;

        int best_e = -1, best_cnt = INT_MAX;
        for (uint32_t cm = cmask; cm; cm &= cm - 1) {
            int e = __builtin_ctz(cm);
            const uint64_t* ave = &avoid_elem[(size_t)e * words];
            int cnt = 0;
            for (int w = 0; w < words; ++w) cnt += __builtin_popcountll(P[w] & ave[w]);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_e = e; }
        }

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
                array<uint8_t, 16> nh = have_av;
                uint32_t ns = sat_mask;
                uint32_t mq = masks[q];
                for (uint32_t um = ns; um; um &= um - 1) {
                    int e = __builtin_ctz(um);
                    if (!((mq >> e) & 1u)) {
                        if (++nh[e] >= req_avoid) ns &= ~(1u << e);
                    }
                }
                dfs_avoider(depth + 1, cmask & mq, ns, nh, frames, nodes);
            }
        }
    }

    bool solve_slice(int pct_lo = 0, int pct_hi = 100, bool reverse_dir = false, const string& ckpt_path = "") {
        found.store(false);
        total_nodes.store(0);
        vector<int> roots;
        for (int r = 0; r <= M - T; ++r) {
            if (masks[r] <= refl_mask(masks[r], N)) roots.push_back(r);
        }
        size_t i_lo = (roots.size() * pct_lo) / 100;
        size_t i_hi = (roots.size() * pct_hi) / 100;
        vector<int> my_roots(roots.begin() + i_lo, roots.begin() + i_hi);
        if (reverse_dir) reverse(my_roots.begin(), my_roots.end());

        unordered_set<int> done_roots;
        if (!ckpt_path.empty()) {
            ifstream fin(ckpt_path);
            int dr; long long dn;
            while (fin >> dr >> dn) {
                done_roots.insert(dr);
                total_nodes.fetch_add(dn, memory_order_relaxed);
            }
        }
        atomic<int> completed{(int)done_roots.size()};
        #pragma omp parallel
        {
            vector<Frame> frames(T + 2);
            for (int d = 0; d <= T + 1; ++d) frames[d].init(words, M);
            #pragma omp for schedule(dynamic, 1)
            for (size_t ri = 0; ri < my_roots.size(); ++ri) {
                int r = my_roots[ri];
                if (found.load(memory_order_relaxed) || done_roots.count(r)) continue;
                long long local_nodes = 0;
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
                if (cnt >= T - 1) {
                    array<uint8_t, 16> nh{};
                    uint32_t ns = 0;
                    uint32_t mr = masks[r];
                    for (int e = 0; e < N; ++e) {
                        nh[e] = ((mr >> e) & 1u) ? 0 : 1;
                        if (nh[e] < req_avoid) ns |= (1u << e);
                    }
                    dfs_avoider(1, mr, ns, nh, frames, local_nodes);
                }
                total_nodes.fetch_add(local_nodes, memory_order_relaxed);
                int cnow = ++completed;
                if (!ckpt_path.empty()) {
                    lock_guard<mutex> lk(mtx);
                    ofstream fout(ckpt_path, ios::app);
                    fout << r << " " << local_nodes << "\n";
                    if (cnow % 100 == 0 || cnow == (int)my_roots.size()) {
                        cout << "[Progress N=" << N << " slice " << pct_lo << "-" << pct_hi << "%] "
                             << cnow << "/" << my_roots.size() << " roots | nodes=" << total_nodes.load() << "\n" << flush;
                    }
                }
            }
        }
        return found.load();
    }
};

int main(int argc, char** argv) {
    int mode_n = (argc > 1) ? atoi(argv[1]) : 0;
    int pct_lo = (argc > 2) ? atoi(argv[2]) : 0;
    int pct_hi = (argc > 3) ? atoi(argv[3]) : 100;
    bool rev = (argc > 4) ? (atoi(argv[4]) != 0) : false;
    string ckpt = (argc > 5) ? argv[5] : "";

    if (mode_n == 0) {
        // Quick benchmark on N=10, 11!
        for (int N : {10, 11}) {
            int T = N * (N - 1) / 2 + 2;
            auto t0 = chrono::steady_clock::now();
            StrictV3Solver s; s.init_graph(N, T);
            bool sat = s.solve_slice();
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "[StrictV3 N=" << N << " T=" << T << " req_avoid=" << s.req_avoid << "] sat=" << sat
                 << " nodes=" << s.total_nodes.load() << " time=" << fixed << setprecision(3) << dt << "s\n" << flush;
            assert(!sat);
        }
        return 0;
    }
    int BN = mode_n * (mode_n - 1) / 2 + 1 + (mode_n - 1) / 4;
    auto t0 = chrono::steady_clock::now();
    StrictV3Solver s; s.init_graph(mode_n, BN);
    cout << "[StrictV3 START] N=" << mode_n << " T=" << BN << " req_avoid=" << s.req_avoid
         << " slice=" << pct_lo << ".." << pct_hi << "% rev=" << rev << " threads=" << omp_get_max_threads() << "\n" << flush;
    bool sat = s.solve_slice(pct_lo, pct_hi, rev, ckpt);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "*** [StrictV3 DONE | N=" << mode_n << " | slice " << pct_lo << ".." << pct_hi << "%] "
         << (sat ? "SAT!" : "UNSAT!") << " | nodes=" << s.total_nodes.load() << " | time=" << fixed << setprecision(3) << dt << "s ***\n" << flush;
    return 0;
}
