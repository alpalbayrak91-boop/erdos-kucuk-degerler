// carbon_coi0_extend_n160_oeis_02345_3fa08a_1_mahmutmaho3169.cpp
// Clean-Room Carbon COI=0 256-bit Tomita MCR exact solver for OEIS-02345-3FA08A-1 (n = 1..160).
// Author: Alp Albayrak (AlpLab Carbon Referee mahmutmaho3169, COI=0).
// License: MIT. Zero ASCII-36 symbols.

#include <iostream>
#include <vector>
#include <cstdint>
#include <set>
#include <chrono>

struct Bits256 {
    uint64_t w[4];
    Bits256() { w[0] = w[1] = w[2] = w[3] = 0; }
    void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    void reset(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    bool empty() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    int ctz() const {
        for (int i = 0; i < 4; ++i) {
            if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        }
        return -1;
    }
    Bits256 operator&(const Bits256& o) const {
        Bits256 r;
        for (int i = 0; i < 4; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    Bits256 operator~() const {
        Bits256 r;
        for (int i = 0; i < 4; ++i) r.w[i] = ~w[i];
        return r;
    }
};

struct MersenneCirculantSolver {
    int n = 0;
    std::vector<Bits256> comp_adj;
    int best_size = 0;

    void expand(Bits256 cands, int cur_size) {
        if (cands.empty()) {
            if (cur_size > best_size) best_size = cur_size;
            return;
        }
        int order[256], bounds[256], m = 0;
        Bits256 rem = cands;
        int color = 0;
        while (!rem.empty()) {
            color++;
            Bits256 indep = rem;
            while (!indep.empty()) {
                int v = indep.ctz();
                order[m] = v;
                bounds[m] = color;
                m++;
                rem.reset(v);
                indep.reset(v);
                indep = indep & (~comp_adj[v]);
            }
        }
        for (int i = m - 1; i >= 0; --i) {
            if (cur_size + bounds[i] <= best_size) return;
            int v = order[i];
            cands.reset(v);
            Bits256 nxt = cands & comp_adj[v];
            if (!nxt.empty()) {
                if (cur_size + 1 + nxt.popcount() > best_size) {
                    expand(nxt, cur_size + 1);
                }
            } else {
                if (cur_size + 1 > best_size) best_size = cur_size + 1;
            }
        }
    }

    int solve(int n_) {
        n = n_;
        if (n <= 1) return n;
        std::set<int> s_set, vis;
        int p = 2 % n;
        while (!vis.count(p)) {
            vis.insert(p);
            int d = (p - 1 + n) % n;
            if (d != 0) {
                s_set.insert(d);
                s_set.insert((n - d) % n);
            }
            p = (p * 2) % n;
        }
        if (static_cast<int>(s_set.size()) == n - 1) return 1;
        std::vector<Bits256> adj(n);
        Bits256 all_n;
        for (int i = 0; i < n; ++i) all_n.set(i);
        for (int u = 0; u < n; ++u) {
            for (int s : s_set) adj[u].set((u + s) % n);
        }
        comp_adj.assign(n, Bits256());
        for (int u = 0; u < n; ++u) {
            Bits256 sn = adj[u];
            sn.set(u);
            comp_adj[u] = all_n & (~sn);
        }
        Bits256 cand0 = comp_adj[0];
        cand0.reset(0);
        best_size = 1;
        expand(cand0, 1);
        return best_size;
    }
};

int main() {
    MersenneCirculantSolver solver;
    for (int n = 1; n <= 160; ++n) {
        std::cout << n << " " << solver.solve(n) << "\n";
    }
    return 0;
}
