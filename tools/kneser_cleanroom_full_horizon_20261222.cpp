// SPDX-License-Identifier: MIT
// Clean-Room C++20 Exact Full-Horizon 2-Burning Solver for KG(n, k)
// Covers KG(8,3) strict & free, Odd Graph O_4 = KG(7,3) strict (t=1..15) & free (t=1..10),
// KG(5..10, 2), and KG(9..11, 3) (repairs missing O_4 solver in kneser_kg83_o4_full_horizon_exact.cpp).
// Zero-heap-allocation WL color-block interval canonicalization P(b) + twin-element factoring.
// Author: Alp Albayrak (Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
// AI Contribution: Gemini Carbon (mulayimabi98@gmail.com)
// Package: KOMUTAN-DALGA-20261222-04-mulayimabi98

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;

struct Bits192 {
    uint64_t w[3]{0, 0, 0};
    bool operator==(const Bits192& o) const { return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2]; }
    bool operator<(const Bits192& o) const {
        if (w[2] != o.w[2]) return w[2] < o.w[2];
        if (w[1] != o.w[1]) return w[1] < o.w[1];
        return w[0] < o.w[0];
    }
    void set_bit(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool get_bit(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
    }
    int disjoint_popcount(const Bits192& o) const {
        return __builtin_popcountll(w[0] & o.w[0]) +
               __builtin_popcountll(w[1] & o.w[1]) +
               __builtin_popcountll(w[2] & o.w[2]);
    }
};

struct Bits192Hash {
    size_t operator()(const Bits192& b) const noexcept {
        uint64_t h = b.w[0] ^ (b.w[1] * 0x9e3779b97f4a7c15ULL) ^ (b.w[2] * 0xbf58476d1ce4e5b9ULL);
        h ^= (h >> 30);
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= (h >> 27);
        return (size_t)h;
    }
};

struct KneserSolver {
    int n, k, V;
    vector<uint16_t> vmask;
    array<int, 4096> mask_to_id{};
    vector<Bits192> adj;
    Bits192 full_mask;

    KneserSolver(int n_, int k_) : n(n_), k(k_) {
        mask_to_id.fill(-1);
        vector<int> comb(k);
        iota(comb.begin(), comb.end(), 0);
        while (true) {
            uint16_t m = 0;
            for (int x : comb) m |= (uint16_t)(1u << x);
            mask_to_id[m] = (int)vmask.size();
            vmask.push_back(m);
            int i = k - 1;
            while (i >= 0 && comb[i] == n - k + i) --i;
            if (i < 0) break;
            comb[i]++;
            for (int j = i + 1; j < k; ++j) comb[j] = comb[j - 1] + 1;
        }
        V = (int)vmask.size();
        adj.resize(V);
        for (int i = 0; i < V; ++i) {
            full_mask.set_bit(i);
            for (int j = i + 1; j < V; ++j) {
                if ((vmask[i] & vmask[j]) == 0) {
                    adj[i].set_bit(j);
                    adj[j].set_bit(i);
                }
            }
        }
    }

    Bits192 step_F(const Bits192& b) const {
        Bits192 out = b;
        for (int v = 0; v < V; ++v) {
            if (!b.get_bit(v) && adj[v].disjoint_popcount(b) >= 2) {
                out.set_bit(v);
            }
        }
        return out;
    }

    pair<Bits192, long long> canonical_and_stabilizer(const Bits192& b) const {
        int pc = b.popcount();
        bool use_comp = (pc > V / 2);
        Bits192 src = b;
        if (use_comp) {
            src.w[0] = (~b.w[0]) & full_mask.w[0];
            src.w[1] = (~b.w[1]) & full_mask.w[1];
            src.w[2] = (~b.w[2]) & full_mask.w[2];
        }
        array<int, 192> active{};
        int act_len = 0;
        array<Bits192, 16> elem_inc{};
        array<int, 16> deg{};
        array<array<int, 16>, 16> co{};

        for (int i = 0; i < V; ++i) {
            if (src.get_bit(i)) {
                active[act_len++] = i;
                uint16_t m = vmask[i];
                for (int e = 0; e < n; ++e) if ((m >> e) & 1) {
                    elem_inc[e].set_bit(i);
                    deg[e]++;
                    for (int f = 0; f < n; ++f) if ((m >> f) & 1) co[e][f]++;
                }
            }
        }

        array<int, 16> col{};
        for (int e = 0; e < n; ++e) col[e] = deg[e];
        for (int iter = 0; iter < 3; ++iter) {
            array<array<uint32_t, 20>, 16> keys{};
            for (int e = 0; e < n; ++e) {
                keys[e][0] = (uint32_t)col[e];
                array<uint32_t, 16> nbr{};
                int nlen = 0;
                for (int f = 0; f < n; ++f) if (f != e) {
                    nbr[nlen++] = ((uint32_t)col[f] << 16) | (uint32_t)co[e][f];
                }
                sort(nbr.begin(), nbr.begin() + nlen);
                for (int j = 0; j < nlen; ++j) keys[e][1 + j] = nbr[j];
            }
            array<int, 16> idx_ord{};
            iota(idx_ord.begin(), idx_ord.begin() + n, 0);
            sort(idx_ord.begin(), idx_ord.begin() + n, [&](int a, int c) {
                return keys[a] < keys[c];
            });
            array<int, 16> ncol{};
            int cur_c = 0;
            ncol[idx_ord[0]] = 0;
            for (int i = 1; i < n; ++i) {
                if (keys[idx_ord[i]] != keys[idx_ord[i - 1]]) ++cur_c;
                ncol[idx_ord[i]] = cur_c;
            }
            if (ncol == col) break;
            col = ncol;
        }

        array<int, 16> order{};
        iota(order.begin(), order.begin() + n, 0);
        sort(order.begin(), order.begin() + n, [&](int a, int c) {
            if (col[a] != col[c]) return col[a] < col[c];
            if (!(elem_inc[a] == elem_inc[c])) return elem_inc[a] < elem_inc[c];
            return a < c;
        });

        array<int, 16> blk_lo{}, blk_hi{};
        for (int i = 0; i < n; ) {
            int j = i + 1;
            while (j < n && col[order[j]] == col[order[i]]) ++j;
            for (int p = i; p < j; ++p) {
                blk_lo[p] = i;
                blk_hi[p] = j - 1;
            }
            i = j;
        }

        array<int, 16> prev_twin{};
        prev_twin.fill(-1);
        long long twin_mult = 1;
        for (int i = 0; i < n; ) {
            int j = i + 1;
            while (j < n && elem_inc[order[j]] == elem_inc[order[i]]) {
                prev_twin[j] = order[j - 1];
                twin_mult *= (long long)(j - i + 1);
                ++j;
            }
            i = j;
        }

        Bits192 best{};
        bool has_best = false;
        long long best_count = 0;
        array<int, 16> perm{};
        array<bool, 16> used{};

        auto dfs = [&](auto&& self, int pos) -> void {
            if (pos == n) {
                Bits192 mapped_src{};
                for (int ai = 0; ai < act_len; ++ai) {
                    uint16_t m = vmask[active[ai]], nm = 0;
                    for (int e = 0; e < n; ++e) if ((m >> e) & 1) nm |= (uint16_t)(1u << perm[e]);
                    mapped_src.set_bit(mask_to_id[nm]);
                }
                Bits192 mapped = mapped_src;
                if (use_comp) {
                    mapped.w[0] = (~mapped_src.w[0]) & full_mask.w[0];
                    mapped.w[1] = (~mapped_src.w[1]) & full_mask.w[1];
                    mapped.w[2] = (~mapped_src.w[2]) & full_mask.w[2];
                }
                if (!has_best || mapped < best) {
                    best = mapped;
                    has_best = true;
                    best_count = twin_mult;
                } else if (mapped == best) {
                    best_count += twin_mult;
                }
                return;
            }
            int u = order[pos];
            int lo = blk_lo[pos];
            if (prev_twin[pos] >= 0 && perm[prev_twin[pos]] + 1 > lo) {
                lo = perm[prev_twin[pos]] + 1;
            }
            int hi = blk_hi[pos];
            for (int v = lo; v <= hi; ++v) {
                if (used[v]) continue;
                perm[u] = v;
                used[v] = true;
                self(self, pos + 1);
                used[v] = false;
            }
        };
        dfs(dfs, 0);
        return {best, best_count};
    }

    void run_horizon(bool strict, const string& tag) const {
        long long fact_n = 1;
        for (int i = 2; i <= n; ++i) fact_n *= i;
        Bits192 init_b{};
        init_b.set_bit(0);
        auto [c0, s0] = canonical_and_stabilizer(init_b);
        unordered_map<Bits192, long long, Bits192Hash> cur;
        cur[c0] = s0;

        vector<long long> orb_seq, lab_seq;
        int b2_min = -1, b2_max = 0, t_stat = -1;

        for (int t = 1; t <= V + 1; ++t) {
            if (cur.empty()) break;
            orb_seq.push_back((long long)cur.size());
            long long lab = 0;
            for (const auto& kv : cur) {
                lab += fact_n / kv.second;
                if (b2_min < 0 && step_F(kv.first) == full_mask) b2_min = t;
            }
            lab_seq.push_back(lab);
            b2_max = t;

            unordered_map<Bits192, long long, Bits192Hash> nxt;
            nxt.reserve(cur.size() * 2 + 16);
            for (const auto& kv : cur) {
                Bits192 fb = step_F(kv.first);
                if (!strict) {
                    auto [cfb, sfb] = canonical_and_stabilizer(fb);
                    nxt.emplace(cfb, sfb);
                }
                array<Bits192, 16> inc{};
                for (int v = 0; v < V; ++v) if (fb.get_bit(v)) {
                    uint16_t mv = vmask[v];
                    for (int e = 0; e < n; ++e) if ((mv >> e) & 1) inc[e].set_bit(v);
                }
                array<uint16_t, 16> classes{};
                int cl_len = 0;
                array<bool, 16> asg{};
                for (int e = 0; e < n; ++e) {
                    if (asg[e]) continue;
                    uint16_t cm = 0;
                    for (int g = e; g < n; ++g) if (inc[g] == inc[e]) {
                        asg[g] = true;
                        cm |= (uint16_t)(1u << g);
                    }
                    classes[cl_len++] = cm;
                }
                array<bool, 192> seen{};
                for (int s = 0; s < V; ++s) {
                    if (fb.get_bit(s)) continue;
                    uint16_t ms = vmask[s], cms = 0;
                    for (int ci = 0; ci < cl_len; ++ci) {
                        uint16_t cl = classes[ci];
                        int cnt = __builtin_popcount((unsigned)(ms & cl));
                        uint16_t tmp = cl;
                        while (cnt-- > 0) {
                            uint16_t low = tmp & (uint16_t)(-tmp);
                            cms |= low;
                            tmp ^= low;
                        }
                    }
                    int rs = mask_to_id[cms];
                    if (seen[rs]) continue;
                    seen[rs] = true;
                    Bits192 nm = fb;
                    nm.set_bit(rs);
                    auto [cnm, st] = canonical_and_stabilizer(nm);
                    nxt.emplace(cnm, st);
                }
            }
            if (!strict && nxt.size() == cur.size()) {
                bool same = true;
                for (const auto& kv : cur) {
                    if (nxt.find(kv.first) == nxt.end()) { same = false; break; }
                }
                if (same) {
                    t_stat = t;
                    break;
                }
            }
            cur = move(nxt);
        }

        printf("%s b2_sp=%d B2_max_sp=%d t_stat=%d orbits=[", tag.c_str(), b2_min, b2_max, t_stat);
        for (size_t i = 0; i < orb_seq.size(); ++i) printf("%s%lld", i ? ", " : "", orb_seq[i]);
        printf("] labeled=[");
        for (size_t i = 0; i < lab_seq.size(); ++i) printf("%s%lld", i ? ", " : "", lab_seq[i]);
        printf("]\n");
    }
};

int main(int argc, char** argv) {
    if (argc >= 3) {
        int n = stoi(argv[1]), k = stoi(argv[2]);
        string mode = (argc >= 4) ? string(argv[3]) : "both";
        KneserSolver solver(n, k);
        if (mode == "strict" || mode == "both") solver.run_horizon(true, "CUSTOM_STRICT");
        if (mode == "free" || mode == "both") solver.run_horizon(false, "CUSTOM_FREE");
        return 0;
    }
    for (int n = 5; n <= 10; ++n) {
        KneserSolver s(n, 2);
        s.run_horizon(true, "KG(" + to_string(n) + ",2)_STRICT");
        s.run_horizon(false, "KG(" + to_string(n) + ",2)_FREE");
    }
    {
        KneserSolver o4(7, 3);
        o4.run_horizon(true, "O4_KG(7,3)_STRICT");
        o4.run_horizon(false, "O4_KG(7,3)_FREE");
    }
    {
        KneserSolver kg83(8, 3);
        kg83.run_horizon(true, "KG(8,3)_STRICT");
        kg83.run_horizon(false, "KG(8,3)_FREE");
    }
    for (int n = 9; n <= 11; ++n) {
        KneserSolver s(n, 3);
        s.run_horizon(true, "KG(" + to_string(n) + ",3)_STRICT");
        s.run_horizon(false, "KG(" + to_string(n) + ",3)_FREE");
    }
    return 0;
}
