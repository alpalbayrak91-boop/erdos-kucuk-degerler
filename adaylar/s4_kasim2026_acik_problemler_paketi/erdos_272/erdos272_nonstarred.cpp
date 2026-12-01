#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Exact solver for t_ns(N): maximum size of a NON-STARRED family F of subsets of {0..N-1}
// such that for all distinct A, B in F, A & B is a nonempty arithmetic progression.
// By Zhanfu Yang (arXiv:2607.23004, Theorem 1.4), max starred size is B(N) = C(N,2) + 1 + (N-1)/4.
// Thus if t_ns(N) <= B(N), then t(N) = B(N); and if t_ns(N) < B(N), Szabo's kernel conjecture holds at N!

static bool is_ap[1 << 16];

void init_ap(int N) {
    int V = 1 << N;
    is_ap[0] = false;
    for (int m = 1; m < V; ++m) {
        int k = __builtin_popcount(m);
        if (k <= 2) { is_ap[m] = true; continue; }
        int first = __builtin_ctz(m);
        int rest = m & (m - 1);
        int second = __builtin_ctz(rest);
        int d = second - first;
        bool ok = true;
        int cur = first;
        for (int i = 1; i < k; ++i) {
            cur += d;
            if (cur >= N || !((m >> cur) & 1)) { ok = false; break; }
        }
        is_ap[m] = ok;
    }
}

struct Solver {
    int N;
    vector<int> masks; // all subsets of size >= 2
    int M;
    int words;
    vector<uint64_t> adj; // M * words
    vector<uint64_t> avoid_elem; // N * words: subsets in masks avoiding element e
    atomic<int> best_ns;
    vector<int> best_clique;
    mutex mtx;

    Solver(int n) : N(n), best_ns(0) {
        init_ap(N);
        for (int m = 1; m < (1 << N); ++m) {
            if (__builtin_popcount(m) >= 2) masks.push_back(m);
        }
        M = masks.size();
        words = (M + 63) / 64;
        adj.assign((size_t)M * words, 0ULL);
        avoid_elem.assign((size_t)N * words, 0ULL);
        for (int i = 0; i < M; ++i) {
            for (int e = 0; e < N; ++e) {
                if (!((masks[i] >> e) & 1)) avoid_elem[e * words + (i >> 6)] |= (1ULL << (i & 63));
            }
            for (int j = i + 1; j < M; ++j) {
                if (is_ap[masks[i] & masks[j]]) {
                    adj[i * words + (j >> 6)] |= (1ULL << (j & 63));
                    adj[j * words + (i >> 6)] |= (1ULL << (i & 63));
                }
            }
        }
    }

    // Standard greedy coloring bitset MaxClique once common_mask == 0 (already non-starred!)
    void max_clique_free(vector<int>& C, const vector<uint64_t>& P) {
        int pcnt = 0;
        for (int w = 0; w < words; ++w) pcnt += __builtin_popcountll(P[w]);
        int cur_best = best_ns.load(memory_order_relaxed);
        if ((int)C.size() + pcnt <= cur_best) return;
        if (pcnt == 0) {
            if ((int)C.size() > cur_best) {
                lock_guard<mutex> lk(mtx);
                if ((int)C.size() > best_ns.load()) {
                    best_ns.store(C.size());
                    best_clique = C;
                }
            }
            return;
        }
        // Greedy coloring of P for tight upper bound
        vector<int> verts;
        verts.reserve(pcnt);
        vector<int> color_bound;
        color_bound.reserve(pcnt);
        vector<uint64_t> rem = P;
        vector<uint64_t> col_avail(words);
        int cnum = 0;
        while (true) {
            int first_w = -1;
            for (int w = 0; w < words; ++w) if (rem[w]) { first_w = w; break; }
            if (first_w < 0) break;
            ++cnum;
            col_avail = rem;
            for (int w = first_w; w < words; ++w) {
                while (col_avail[w]) {
                    int b = __builtin_ctzll(col_avail[w]);
                    int v = (w << 6) | b;
                    col_avail[w] &= col_avail[w] - 1;
                    rem[w] &= ~(1ULL << b);
                    verts.push_back(v);
                    color_bound.push_back(cnum);
                    const uint64_t* av = &adj[v * words];
                    for (int k = w; k < words; ++k) col_avail[k] &= ~av[k];
                }
            }
        }
        vector<uint64_t> P2(words);
        vector<uint64_t> cand = P;
        for (int idx = (int)verts.size() - 1; idx >= 0; --idx) {
            cur_best = best_ns.load(memory_order_relaxed);
            if ((int)C.size() + color_bound[idx] <= cur_best) return;
            int v = verts[idx];
            cand[v >> 6] &= ~(1ULL << (v & 63));
            const uint64_t* av = &adj[v * words];
            int next_cnt = 0;
            for (int w = 0; w < words; ++w) {
                P2[w] = cand[w] & av[w];
                next_cnt += __builtin_popcountll(P2[w]);
            }
            if ((int)C.size() + 1 + next_cnt > cur_best) {
                C.push_back(v);
                if (next_cnt == 0) {
                    lock_guard<mutex> lk(mtx);
                    if ((int)C.size() > best_ns.load()) {
                        best_ns.store(C.size());
                        best_clique = C;
                    }
                } else {
                    max_clique_free(C, P2);
                }
                C.pop_back();
            }
        }
    }

    // Anti-kernel search while common_mask != 0
    void search_antikernel(vector<int>& C, int common_mask, vector<uint64_t>& P) {
        if (common_mask == 0) {
            max_clique_free(C, P);
            return;
        }
        int pcnt = 0;
        for (int w = 0; w < words; ++w) pcnt += __builtin_popcountll(P[w]);
        if ((int)C.size() + pcnt <= best_ns.load(memory_order_relaxed)) return;

        // Every e in common_mask MUST be avoided by at least one chosen vertex from P.
        // Pick e in common_mask minimizing |P & avoid_elem[e]|.
        int best_e = -1, min_av = INT_MAX;
        for (int e = 0; e < N; ++e) {
            if (!((common_mask >> e) & 1)) continue;
            int cnt = 0;
            const uint64_t* ae = &avoid_elem[e * words];
            for (int w = 0; w < words; ++w) cnt += __builtin_popcountll(P[w] & ae[w]);
            if (cnt == 0) return; // Starred! Prune!
            if (cnt < min_av) { min_av = cnt; best_e = e; }
        }
        vector<int> branch_v;
        branch_v.reserve(min_av);
        const uint64_t* ae = &avoid_elem[best_e * words];
        for (int w = 0; w < words; ++w) {
            uint64_t m = P[w] & ae[w];
            while (m) {
                int b = __builtin_ctzll(m);
                branch_v.push_back((w << 6) | b);
                m &= m - 1;
            }
        }
        // Branch on first chosen vertex from branch_v; exclude previously branched vertices from P!
        vector<uint64_t> curP = P;
        vector<uint64_t> nextP(words);
        for (int v : branch_v) {
            curP[v >> 6] &= ~(1ULL << (v & 63));
            const uint64_t* av = &adj[v * words];
            int ncnt = 0;
            for (int w = 0; w < words; ++w) {
                nextP[w] = curP[w] & av[w];
                ncnt += __builtin_popcountll(nextP[w]);
            }
            int ncommon = common_mask & masks[v];
            if ((int)C.size() + 1 + ncnt > best_ns.load(memory_order_relaxed)) {
                C.push_back(v);
                search_antikernel(C, ncommon, nextP);
                C.pop_back();
            }
        }
    }

    void run_parallel() {
        // Root level: element 0 must be avoided by some member in F!
        vector<int> root_av;
        const uint64_t* a0 = &avoid_elem[0];
        for (int i = 0; i < M; ++i) {
            if ((a0[i >> 6] >> (i & 63)) & 1ULL) root_av.push_back(i);
        }
        int R = root_av.size();
        #pragma omp parallel for schedule(dynamic, 1) num_threads(4)
        for (int idx = 0; idx < R; ++idx) {
            int v = root_av[idx];
            vector<uint64_t> P(words, ~0ULL);
            if (M & 63) P[words - 1] = (1ULL << (M & 63)) - 1ULL;
            // Exclude earlier root_av[0..idx] so each family is visited with unique first 0-avoider
            for (int j = 0; j <= idx; ++j) {
                int u = root_av[j];
                P[u >> 6] &= ~(1ULL << (u & 63));
            }
            const uint64_t* av = &adj[v * words];
            for (int w = 0; w < words; ++w) P[w] &= av[w];
            vector<int> C = {v};
            search_antikernel(C, masks[v], P);
        }
    }
};

int main() {
    ofstream logf("erdos272_nonstarred.log", ios::app);
    for (int N = 3; N <= 14; ++N) {
        auto t0 = chrono::steady_clock::now();
        Solver S(N);
        S.run_parallel();
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        int BN = N * (N - 1) / 2 + 1 + (N - 1) / 4;
        ostringstream oss;
        oss << "N=" << N << " B(N)=" << BN << " exact_t_ns(N)=" << S.best_ns.load()
            << " kernel_proved=" << (S.best_ns.load() < BN ? "YES" : "NO")
            << " time=" << fixed << setprecision(3) << sec << "s witness=[";
        for (size_t i = 0; i < S.best_clique.size(); ++i) {
            if (i) oss << ",";
            oss << S.masks[S.best_clique[i]];
        }
        oss << "]";
        cout << oss.str() << endl;
        logf << oss.str() << endl;
        logf.flush();
    }
    return 0;
}
