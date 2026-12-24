#include <bits/stdc++.h>
using namespace std;

// Pure C++17 exact maximum independent set solver via Tomita's MCQD
// (coloring-bounded branch-and-bound max clique on complement Cayley graph).
// Computes b(m) = alpha_{2^k - 1}(Z/(2m - 1)Z) for m = 1..85.

struct Bits {
    uint64_t w[4] = {0, 0, 0, 0};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    bool any() const { return (w[0] | w[1] | w[2] | w[3]) != 0; }
    int count() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    Bits operator&(const Bits& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
    }
};

struct MaxCliqueSolver {
    int N;
    vector<Bits> adj;
    int best_sz;
    vector<int> best_clq;
    vector<int> cur_clq;

    void color_sort(const vector<int>& R, vector<int>& P, vector<int>& C) {
        int max_c = 0;
        vector<Bits> color_sets;
        P.clear();
        C.clear();
        vector<vector<int>> buckets;
        for (int v : R) {
            int c = 0;
            while (c < max_c) {
                Bits inter = adj[v] & color_sets[c];
                if (!inter.any()) break;
                c++;
            }
            if (c == max_c) {
                max_c++;
                color_sets.push_back(Bits());
                buckets.push_back({});
            }
            color_sets[c].set(v);
            buckets[c].push_back(v);
        }
        for (int c = 0; c < max_c; c++) {
            for (int v : buckets[c]) {
                P.push_back(v);
                C.push_back(c + 1);
            }
        }
    }

    void expand(vector<int>& P, vector<int>& C) {
        while (!P.empty()) {
            if ((int)cur_clq.size() + C.back() <= best_sz) return;
            int v = P.back();
            P.pop_back();
            C.pop_back();
            cur_clq.push_back(v);
            vector<int> Rp;
            Rp.reserve(P.size());
            for (int u : P) {
                if (adj[v].test(u)) Rp.push_back(u);
            }
            if (!Rp.empty()) {
                vector<int> Pn, Cn;
                color_sort(Rp, Pn, Cn);
                expand(Pn, Cn);
            } else if ((int)cur_clq.size() > best_sz) {
                best_sz = cur_clq.size();
                best_clq = cur_clq;
            }
            cur_clq.pop_back();
        }
    }

    pair<int, vector<int>> solve() {
        best_sz = 0;
        best_clq.clear();
        cur_clq.clear();
        if (N == 0) return {0, {}};
        vector<int> order(N);
        iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int a, int b) {
            return adj[a].count() > adj[b].count();
        });
        vector<int> P, C;
        color_sort(order, P, C);
        expand(P, C);
        return {best_sz, best_clq};
    }
};

int main(int argc, char** argv) {
    int m_max = (argc > 1) ? stoi(argv[1]) : 72;
    auto t0 = chrono::steady_clock::now();
    vector<int> seq;
    for (int m = 1; m <= m_max; m++) {
        int n = 2 * m - 1;
        vector<bool> S(n, false);
        if (n > 1) {
            int p = 2 % n;
            while (p != 1) {
                int d = (p - 1 + n) % n;
                if (d != 0) {
                    S[d] = true;
                    S[(n - d) % n] = true;
                }
                p = (p * 2) % n;
            }
        }
        vector<int> allowed;
        for (int v = 1; v < n; v++) {
            if (!S[v]) allowed.push_back(v);
        }
        int k = allowed.size();
        MaxCliqueSolver solver;
        solver.N = k;
        solver.adj.assign(k, Bits());
        for (int i = 0; i < k; i++) {
            for (int j = i + 1; j < k; j++) {
                int diff = (allowed[j] - allowed[i]) % n;
                if (!S[diff]) {
                    solver.adj[i].set(j);
                    solver.adj[j].set(i);
                }
            }
        }
        auto [sz, clq] = solver.solve();
        int ans = 1 + sz;
        vector<int> witness = {0};
        for (int idx : clq) witness.push_back(allowed[idx]);
        for (size_t i = 0; i < witness.size(); i++) {
            for (size_t j = i + 1; j < witness.size(); j++) {
                int diff = (witness[i] - witness[j] + n) % n;
                if (S[diff]) {
                    cerr << "INVALID WITNESS at m=" << m << endl;
                    return 1;
                }
            }
        }
        seq.push_back(ans);
    }
    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();
    cout << "C++ Tomita MCQD done m=1.." << m_max << " in " << fixed << setprecision(3) << elapsed << "s\n";
    for (size_t i = 0; i < seq.size(); i++) {
        if (i) cout << ",";
        cout << seq[i];
    }
    cout << "\n";
    return 0;
}
