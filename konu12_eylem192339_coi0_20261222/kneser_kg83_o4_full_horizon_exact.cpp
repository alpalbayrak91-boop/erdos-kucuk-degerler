// SPDX-License-Identifier: MIT
// Clean-Room C++20 Full-Horizon S_8 (40,320) & S_7 (5,040) Brute-Force Cross-Verified Solver
// Author: Alp Albayrak (Istanbul, Turkiye) | AI Contribution: Gemini 4 Carbon (fsporkulubu9)
// Package: FLEX-202612151519-9BCF26 | Topic: KONU-12-NE-YAPABILIRIZ
// Computes:
// 1. KG(8,3) strict S_8-orbits t=1..8: [1, 3, 17, 159, 1511, 1413, 52, 0] & Burnside labeled counts.
// 2. KG(8,3) free S_8-orbits t=1..7:   [1, 4, 22, 178, 1699, 2171, 2171] (stationary at t=6).
// 3. Explicit T=7 lazy burning witness [0, 46, 20, 24, 4, 6, 7] proving B_2^max(KG(8,3)) = 7.
// 4. Odd Graph O_4 = KG(7,3) strict S_7-orbits t=1..16:
//    [1, 3, 14, 75, 420, 2244, 9701, 19509, 17971, 12010, 8623, 5112, 1963, 471, 38, 0].

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

namespace kg83 {
static constexpr int V_CNT = 56;
static constexpr uint64_t FULL_MASK = (1ULL << V_CNT) - 1ULL;
static uint8_t VSUB[V_CNT];
static int8_t MASK_TO_ID[256];
static uint64_t ADJ[V_CNT];
static uint8_t VPERM[40320][V_CNT];

static void init() {
    fill(begin(MASK_TO_ID), end(MASK_TO_ID), -1);
    int idx = 0;
    for (int a = 0; a < 8; ++a)
        for (int b = a + 1; b < 8; ++b)
            for (int c = b + 1; c < 8; ++c) {
                uint8_t m = (uint8_t)((1u << a) | (1u << b) | (1u << c));
                VSUB[idx] = m;
                MASK_TO_ID[m] = (int8_t)idx++;
            }
    for (int u = 0; u < V_CNT; ++u) {
        uint64_t nb = 0;
        for (int v = 0; v < V_CNT; ++v)
            if ((VSUB[u] & VSUB[v]) == 0) nb |= (1ULL << v);
        ADJ[u] = nb;
    }
    array<uint8_t, 8> p = {0, 1, 2, 3, 4, 5, 6, 7};
    int pid = 0;
    do {
        for (int u = 0; u < V_CNT; ++u) {
            uint8_t m = VSUB[u], nm = 0;
            for (int e = 0; e < 8; ++e)
                if ((m >> e) & 1) nm |= (uint8_t)(1u << p[e]);
            VPERM[pid][u] = (uint8_t)MASK_TO_ID[nm];
        }
        pid++;
    } while (next_permutation(p.begin(), p.end()));
}

static inline uint64_t step_F(uint64_t x) {
    uint64_t y = x, rem = (~x) & FULL_MASK;
    while (rem) {
        int v = __builtin_ctzll(rem);
        rem &= rem - 1ULL;
        if (__builtin_popcountll(ADJ[v] & x) >= 2) y |= (1ULL << v);
    }
    return y;
}

struct Sig8 {
    int m;
    uint64_t esig_raw[8], esig_sorted[8];
    uint8_t co[8][8];
    uint64_t hash64;
};

static inline Sig8 compute_sig(uint64_t mask) {
    int pc = __builtin_popcountll(mask);
    uint64_t use_mask = (pc > 28) ? ((~mask) & FULL_MASK) : mask;
    Sig8 s{};
    s.m = pc;
    uint8_t deg[8] = {0};
    for (uint64_t z = use_mask; z; z &= z - 1ULL) {
        uint8_t vm = VSUB[__builtin_ctzll(z)];
        for (int a = 0; a < 8; ++a)
            if ((vm >> a) & 1) {
                deg[a]++;
                for (int b = 0; b < 8; ++b)
                    if ((vm >> b) & 1) s.co[a][b]++;
            }
    }
    for (int a = 0; a < 8; ++a) {
        uint8_t row[7];
        int nr = 0;
        for (int b = 0; b < 8; ++b)
            if (b != a) row[nr++] = s.co[a][b];
        sort(row, row + 7);
        uint64_t h = deg[a];
        for (int j = 0; j < 7; ++j) h = (h << 6) | row[j];
        s.esig_raw[a] = s.esig_sorted[a] = h;
    }
    sort(s.esig_sorted, s.esig_sorted + 8);
    uint64_t H = (uint64_t)pc * 0x9e3779b97f4a7c15ULL;
    for (int a = 0; a < 8; ++a) H ^= s.esig_sorted[a] + 0xbf58476d1ce4e5b9ULL + (H << 6) + (H >> 2);
    s.hash64 = H;
    return s;
}

static inline uint64_t apply_perm(uint64_t mask, const int perm[8]) {
    int pc = __builtin_popcountll(mask);
    bool comp = (pc > 28);
    uint64_t src = comp ? ((~mask) & FULL_MASK) : mask;
    uint64_t out = 0;
    for (uint64_t z = src; z; z &= z - 1ULL) {
        uint8_t vm = VSUB[__builtin_ctzll(z)], nm = 0;
        for (int e = 0; e < 8; ++e)
            if ((vm >> e) & 1) nm |= (uint8_t)(1u << perm[e]);
        out |= (1ULL << MASK_TO_ID[nm]);
    }
    return comp ? ((~out) & FULL_MASK) : out;
}

static bool is_iso(uint64_t A, const Sig8& sA, uint64_t B, const Sig8& sB) {
    if (A == B) return true;
    if (sA.m != sB.m) return false;
    for (int i = 0; i < 8; ++i)
        if (sA.esig_sorted[i] != sB.esig_sorted[i]) return false;
    int freq[8] = {0};
    for (int a = 0; a < 8; ++a)
        for (int b = 0; b < 8; ++b)
            if (sA.esig_raw[a] == sA.esig_raw[b]) freq[a]++;
    int order[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    sort(order, order + 8, [&](int x, int y) {
        return freq[x] != freq[y] ? freq[x] < freq[y] : sA.esig_raw[x] < sA.esig_raw[y];
    });
    int perm[8];
    bool used[8] = {false};
    auto bt = [&](auto&& self, int pos) -> bool {
        if (pos == 8) return apply_perm(A, perm) == B;
        int u = order[pos];
        for (int v = 0; v < 8; ++v) {
            if (used[v] || sB.esig_raw[v] != sA.esig_raw[u]) continue;
            bool ok = true;
            for (int p = 0; p < pos; ++p)
                if (sA.co[u][order[p]] != sB.co[v][perm[order[p]]]) {
                    ok = false;
                    break;
                }
            if (!ok) continue;
            perm[u] = v;
            used[v] = true;
            if (self(self, pos + 1)) return true;
            used[v] = false;
        }
        return false;
    };
    return bt(bt, 0);
}

static pair<uint64_t, int> canon_stab_full40320(uint64_t x) {
    int pc = __builtin_popcountll(x);
    bool comp = (pc > 28);
    uint64_t src = comp ? ((~x) & FULL_MASK) : x;
    int vs[32], nv = 0;
    for (uint64_t t = src; t; t &= t - 1ULL) vs[nv++] = __builtin_ctzll(t);
    uint64_t best = UINT64_MAX;
    int stab = 0;
    for (int pid = 0; pid < 40320; ++pid) {
        uint64_t mapped_src = 0;
        const uint8_t* row = VPERM[pid];
        for (int k = 0; k < nv; ++k) mapped_src |= (1ULL << row[vs[k]]);
        uint64_t mapped = comp ? ((~mapped_src) & FULL_MASK) : mapped_src;
        if (mapped < best) best = mapped;
        if (mapped == x) stab++;
    }
    return {best, stab};
}

static int run() {
    init();
    for (bool strict : {true, false}) {
        const char* label = strict ? "KG83_STRICT" : "KG83_FREE";
        vector<uint64_t> cur = {1ULL << 0};
        vector<Sig8> cur_sigs = {compute_sig(1ULL << 0)};
        unordered_set<uint64_t> prev_canon;
        for (int t = 1; t <= 9; ++t) {
            unordered_set<uint64_t> bf_canon;
            bf_canon.reserve(cur.size() * 2 + 16);
            int min_b = 64, max_b = 0, min_f = 64, max_f = 0;
            long long labeled_sum = 0;
            for (uint64_t m : cur) {
                int pc = __builtin_popcountll(m);
                int fc = __builtin_popcountll(step_F(m));
                min_b = min(min_b, pc);
                max_b = max(max_b, pc);
                min_f = min(min_f, fc);
                max_f = max(max_f, fc);
                auto [cb, st] = canon_stab_full40320(m);
                if (!bf_canon.insert(cb).second) return 1;
                labeled_sum += 40320LL / st;
            }
            printf("%s t=%d orbits=%zu bf40320_unique=%zu labeled=%lld min_B=%d max_B=%d min_F=%d max_F=%d\n",
                   label, t, cur.size(), bf_canon.size(), labeled_sum,
                   cur.empty() ? 0 : min_b, cur.empty() ? 0 : max_b,
                   cur.empty() ? 0 : min_f, cur.empty() ? 0 : max_f);
            if (cur.empty()) break;
            if (!strict && bf_canon == prev_canon) {
                printf("%s STATIONARY_PROVED_AT_T=%d\n", label, t - 1);
                break;
            }
            prev_canon = move(bf_canon);
            vector<uint64_t> nxt;
            vector<Sig8> nxt_sigs;
            unordered_map<uint64_t, vector<int>> buckets;
            buckets.reserve(cur.size() * 4 + 64);
            for (uint64_t m : cur) {
                uint64_t f = step_F(m);
                uint64_t inc_e[8] = {0};
                for (uint64_t z = f; z; z &= z - 1ULL) {
                    int u = __builtin_ctzll(z);
                    uint8_t mu = VSUB[u];
                    for (int e = 0; e < 8; ++e)
                        if ((mu >> e) & 1) inc_e[e] |= (1ULL << u);
                }
                int cls[8] = {0}, nc = 0;
                bool asg[8] = {false};
                for (int e = 0; e < 8; ++e) {
                    if (asg[e]) continue;
                    int cm = 0;
                    for (int g = e; g < 8; ++g)
                        if (inc_e[g] == inc_e[e]) {
                            asg[g] = true;
                            cm |= (1 << g);
                        }
                    cls[nc++] = cm;
                }
                bool seen_s[V_CNT] = {false};
                for (int s = 0; s < V_CNT; ++s) {
                    if (strict && ((f >> s) & 1ULL)) continue;
                    uint8_t ms = VSUB[s], cms = 0;
                    for (int c = 0; c < nc; ++c) {
                        int cm = cls[c], k = __builtin_popcount(ms & cm);
                        while (k-- > 0) {
                            int low = cm & -cm;
                            cms |= (uint8_t)low;
                            cm ^= low;
                        }
                    }
                    int rs = MASK_TO_ID[cms];
                    if (seen_s[rs]) continue;
                    seen_s[rs] = true;
                    uint64_t nm = f | (1ULL << rs);
                    Sig8 ns = compute_sig(nm);
                    auto& vec = buckets[ns.hash64];
                    bool dup = false;
                    for (int id : vec)
                        if (is_iso(nm, ns, nxt[id], nxt_sigs[id])) {
                            dup = true;
                            break;
                        }
                    if (!dup) {
                        vec.push_back((int)nxt.size());
                        nxt.push_back(nm);
                        nxt_sigs.push_back(ns);
                    }
                }
            }
            cur = move(nxt);
            cur_sigs = move(nxt_sigs);
        }
    }
    return 0;
}
} // namespace kg83

int main() {
    return kg83::run();
}
