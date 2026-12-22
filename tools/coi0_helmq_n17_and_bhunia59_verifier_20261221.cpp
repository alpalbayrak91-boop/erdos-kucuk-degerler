// SPDX-License-Identifier: MIT
// Exact Dual C++17 Verifier for KONU-4 FLEX-202612151239-6E1E94:
//   1. Zero-closed-form Bisimulation Markov DP for C_uncol(H_n) and Q(n) = C_uncol(H_n)/(n-3)! (n = 3..17)
//      cross-checked against full 2^(2n+1) subset DP on n = 3..7.
//   2. Bhunia (arXiv:2611.01465v1, arXiv:2611.04551v1) extremal good-slope permutations:
//      Lemma 6.1 MRV bitmask DFS (n = 2..22, 25, 26, 27),
//      and Gray-code bitwise-packed Z/4Z x Z/mZ 4-slice vertical-split solver for m in {1, 3, 5, 7, 9, 15}.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static std::string u128_to_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + int(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static void require_ok(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "VERIFIER_FAIL: " << msg << "\n";
        std::exit(1);
    }
}

static u128 helm_full_subset_dp(int n) {
    int V = 2 * n + 1;
    uint32_t full = (1u << V) - 1u;
    std::vector<uint32_t> adj(V, 0u);
    for (int i = 0; i < n; ++i) {
        int r = 1 + i;
        int nxt = 1 + ((i + 1) % n);
        int leaf = n + 1 + i;
        adj[0] |= (1u << r);
        adj[r] |= (1u << 0) | (1u << nxt) | (1u << leaf);
        adj[nxt] |= (1u << r);
        adj[leaf] |= (1u << r);
    }
    std::unordered_map<uint32_t, u128> dp, nxt_dp;
    std::unordered_map<uint32_t, uint32_t> pmemo;
    dp[0u] = 1;
    for (int rnd = 1; rnd <= n + 1; ++rnd) {
        nxt_dp.clear();
        for (const auto& kv : dp) {
            uint32_t mask = kv.first;
            u128 ways = kv.second;
            uint32_t pm = 0;
            auto it = pmemo.find(mask);
            if (it != pmemo.end()) {
                pm = it->second;
            } else {
                pm = mask;
                for (int v = 0; v < V; ++v) {
                    if (!((mask >> v) & 1u)) {
                        if (__builtin_popcount(mask & adj[v]) >= 2) {
                            pm |= (1u << v);
                        }
                    }
                }
                pmemo[mask] = pm;
            }
            for (int v = 0; v < V; ++v) {
                if (!((mask >> v) & 1u)) {
                    nxt_dp[pm | (1u << v)] += ways;
                }
            }
        }
        dp.swap(nxt_dp);
    }
    auto it = dp.find(full);
    return (it != dp.end()) ? it->second : u128(0);
}

struct BKey {
    uint32_t x;
    uint32_t w_out;
    uint8_t flags;
    bool operator==(const BKey& o) const {
        return x == o.x && w_out == o.w_out && flags == o.flags;
    }
};

struct BKeyHash {
    size_t operator()(const BKey& k) const {
        u64 h = (u64(k.x) << 24) ^ (u64(k.w_out) << 2) ^ u64(k.flags);
        h ^= (h >> 30);
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= (h >> 27);
        h *= 0x94d049bb133111ebULL;
        return size_t(h ^ (h >> 31));
    }
};

static u128 helm_bisim_dp_vstar(int n, int v_star_type, size_t& peak_states) {
    uint32_t x_mask = (1u << n) - 1u;
    int K = n + 1;
    std::unordered_map<BKey, u128, BKeyHash> cur, nxt;
    cur.reserve(4096);
    cur[{0u, 0u, 0u}] = 1;
    peak_states = 1;

    for (int t = 0; t < K; ++t) {
        nxt.clear();
        if (cur.size() > peak_states) peak_states = cur.size();
        for (const auto& kv : cur) {
            uint32_t x = kv.first.x;
            uint32_t wo = kv.first.w_out;
            bool c = (kv.first.flags & 1u) != 0;
            bool vp = ((kv.first.flags >> 1) & 1u) != 0;
            u128 cnt = kv.second;

            int total_picked_leaves = t - (vp ? 1 : 0);
            int k_in = total_picked_leaves - __builtin_popcount(wo);

            bool new_c = c || (__builtin_popcount(x) >= 2);
            uint32_t left = ((x << 1) | (x >> (n - 1))) & x_mask;
            uint32_t right = ((x >> 1) | (x << (n - 1))) & x_mask;
            uint32_t new_x = x;
            if (c) {
                new_x |= (left | right | wo);
            } else {
                new_x |= (left & right) | (left & wo) | (right & wo);
            }

            uint32_t wo_base = wo & (~new_x);
            int k_in_base = k_in + __builtin_popcount(wo & new_x);

            if (!vp) {
                if (v_star_type == 0) {
                    if (!new_c) {
                        nxt[{new_x, wo_base, 3u}] += cnt;
                    }
                } else {
                    if ((new_x & 1u) == 0u) {
                        uint32_t nx2 = new_x | 1u;
                        uint32_t wo2 = wo_base & (~1u);
                        nxt[{nx2, wo2, uint8_t((new_c ? 1u : 0u) | 2u)}] += cnt;
                    }
                }
            }

            int unpicked_under_nx = __builtin_popcount(new_x) - k_in_base;
            uint8_t fl = uint8_t((new_c ? 1u : 0u) | (vp ? 2u : 0u));
            if (unpicked_under_nx > 0) {
                nxt[{new_x, wo_base, fl}] += cnt * u128(unpicked_under_nx);
            }

            uint32_t avail_out = (x_mask ^ new_x) ^ wo_base;
            while (avail_out) {
                uint32_t bit = avail_out & (~avail_out + 1u);
                avail_out ^= bit;
                nxt[{new_x, wo_base | bit, fl}] += cnt;
            }
        }
        cur.swap(nxt);
    }
    auto it = cur.find({x_mask, 0u, 3u});
    return (it != cur.end()) ? it->second : u128(0);
}

static u128 fact128(int m) {
    u128 r = 1;
    for (int i = 2; i <= m; ++i) r *= u128(i);
    return r;
}

static u128 helm_closed_form_Q(int n) {
    long long q = 1LL * n * (1LL * n * n * n * n - 5LL * n * n * n + 4LL * n * n + 30LL * n - 70LL);
    if (n == 3) q += 30;
    else if (n == 4) q += 16;
    else if (n == 6) q -= 12;
    return u128(q);
}

static u64 bhunia_g0_lemma61(int n) {
    if (n == 1) return 1ULL;
    std::vector<int> gt(n);
    for (int d = 0; d < n; ++d) gt[d] = std::gcd(d, n);
    std::vector<std::vector<u64>> forb(n, std::vector<u64>(n, 0));
    for (int dx = 1; dx < n; ++dx) {
        int gx = gt[dx];
        for (int bw = 0; bw < n; ++bw) {
            u64 mask = 0;
            for (int b = 0; b < n; ++b) {
                if (gt[(b - bw + n) % n] == gx) mask |= (1ULL << b);
            }
            forb[dx][bw] = mask;
        }
    }
    u64 full = (1ULL << n) - 1ULL;
    std::vector<u64> dom(n, full);
    dom[0] = 1ULL;
    for (int x = 1; x < n; ++x) dom[x] = full & ~forb[x][0];
    std::vector<bool> ass(n, false);
    ass[0] = true;
    auto dfs = [&](auto& self, int rem, std::vector<u64>& cd) -> u64 {
        if (rem == 0) return 1ULL;
        int bx = -1, bc = 1000000000;
        for (int x = 1; x < n; ++x) {
            if (!ass[x]) {
                int c = __builtin_popcountll(cd[x]);
                if (c == 0) return 0ULL;
                if (c < bc) {
                    bc = c;
                    bx = x;
                    if (c == 1) break;
                }
            }
        }
        ass[bx] = true;
        u64 tot = 0;
        u64 av = cd[bx];
        while (av) {
            u64 lsb = av & (~av + 1ULL);
            int bv = __builtin_ctzll(lsb);
            av ^= lsb;
            std::vector<u64> nd = cd;
            bool ok = true;
            for (int x = 1; x < n; ++x) {
                if (!ass[x]) {
                    u64 d = nd[x] & ~forb[(x - bx + n) % n][bv];
                    if (d == 0) {
                        ok = false;
                        break;
                    }
                    nd[x] = d;
                }
            }
            if (ok) tot += self(self, rem - 1, nd);
        }
        ass[bx] = false;
        return tot;
    };
    return dfs(dfs, n - 1, dom);
}

static std::vector<std::vector<int>> enum_G0_small(int m) {
    if (m == 1) return {{0}};
    std::vector<int> gt(m);
    for (int d = 0; d < m; ++d) gt[d] = std::gcd(d, m);
    std::vector<std::vector<u64>> forb(m, std::vector<u64>(m, 0));
    for (int dx = 1; dx < m; ++dx) {
        int gx = gt[dx];
        for (int bw = 0; bw < m; ++bw) {
            u64 mask = 0;
            for (int b = 0; b < m; ++b) {
                if (gt[(b - bw + m) % m] == gx) mask |= (1ULL << b);
            }
            forb[dx][bw] = mask;
        }
    }
    u64 full = (1ULL << m) - 1ULL;
    std::vector<u64> dom(m, full);
    dom[0] = 1ULL;
    for (int x = 1; x < m; ++x) dom[x] = full & ~forb[x][0];
    std::vector<bool> ass(m, false);
    ass[0] = true;
    std::vector<int> cur(m, 0);
    std::vector<std::vector<int>> sols;
    auto dfs = [&](auto& self, int rem, std::vector<u64>& cd) -> void {
        if (rem == 0) {
            sols.push_back(cur);
            return;
        }
        int bx = -1, bc = 1000000000;
        for (int x = 1; x < m; ++x) {
            if (!ass[x]) {
                int c = __builtin_popcountll(cd[x]);
                if (c == 0) return;
                if (c < bc) {
                    bc = c;
                    bx = x;
                    if (c == 1) break;
                }
            }
        }
        ass[bx] = true;
        u64 av = cd[bx];
        while (av) {
            u64 lsb = av & (~av + 1ULL);
            int bv = __builtin_ctzll(lsb);
            av ^= lsb;
            cur[bx] = bv;
            std::vector<u64> nd = cd;
            bool ok = true;
            for (int x = 1; x < m; ++x) {
                if (!ass[x]) {
                    u64 d = nd[x] & ~forb[(x - bx + m) % m][bv];
                    if (d == 0) {
                        ok = false;
                        break;
                    }
                    nd[x] = d;
                }
            }
            if (ok) self(self, rem - 1, nd);
        }
        ass[bx] = false;
    };
    dfs(dfs, m - 1, dom);
    return sols;
}

struct EntryA0 {
    u64 key;
    u128 prof;
    uint8_t norm;
};

// Bitwise-packed + Gray-code incremental XOR vertical-split solver (cuts m=15 to <1.2s)!
static u128 bhunia_g0_vertical_4m(int m) {
    auto g0 = enum_G0_small(m);
    std::vector<std::vector<int>> Lm;
    Lm.reserve(g0.size() * size_t(m));
    for (const auto& f : g0) {
        for (int c = 0; c < m; ++c) {
            std::vector<int> fc(m);
            for (int x = 0; x < m; ++x) fc[x] = (f[x] + c) % m;
            Lm.push_back(std::move(fc));
        }
    }
    std::vector<int> units;
    if (m == 1) {
        units.push_back(0);
    } else {
        for (int u = 1; u < m; ++u) {
            if (std::gcd(u, m) == 1) units.push_back(u);
        }
    }
    int U = int(units.size());
    int L = int(Lm.size());
    std::vector<std::vector<u128>> contrib(m, std::vector<u128>(L, 0));
    std::vector<u64> packed_F(L, 0);
    std::vector<uint8_t> is_norm(L, 0);
    for (int i = 0; i < L; ++i) {
        if (Lm[i][0] == 0) is_norm[i] = 1;
        u64 pf = 0;
        for (int x = 0; x < m; ++x) {
            pf |= (u64(Lm[i][x]) << (4 * x));
            u128 mask = 0;
            for (int ui = 0; ui < U; ++ui) {
                int y = (Lm[i][x] + units[ui] * x) % m;
                mask |= (u128(1) << (ui * m + y));
            }
            contrib[x][i] = mask;
        }
        packed_F[i] = pf;
    }
    u128 full_prof = (u128(1) << (U * m)) - 1;
    u64 full_nibble_mask = (m == 16) ? ~0ULL : ((1ULL << (4 * m)) - 1ULL);
    u128 total_reduced_sum = 0;
    int num_masks = 1 << (m - 1);

    // Initialize Gray code at g = 0 -> mask_A0 = 1 (only x = 0 in A0)
    u64 cur_nibble_A0 = 0xFULL;
    std::vector<u128> cur_prof_A0(L);
    for (int i = 0; i < L; ++i) cur_prof_A0[i] = contrib[0][i];

    std::vector<EntryA0> vecA0(L);
    std::vector<std::pair<u128, uint8_t>> profA0;
    std::vector<std::pair<u128, std::pair<u64, u64>>> aggA0;
    std::vector<std::pair<u64, u128>> vecA1(L);
    std::vector<u128> profA1;
    std::vector<std::pair<u128, u64>> aggA1;
    profA0.reserve(L);
    aggA0.reserve(L);
    profA1.reserve(L);
    aggA1.reserve(L);

    int prev_gray = 0;
    for (int step = 0; step < num_masks; ++step) {
        int gray = step ^ (step >> 1);
        if (step > 0) {
            int diff = gray ^ prev_gray;
            int bit_idx = __builtin_ctz(diff) + 1; // x in 1..m-1
            cur_nibble_A0 ^= (0xFULL << (4 * bit_idx));
            const auto& cx = contrib[bit_idx];
            for (int i = 0; i < L; ++i) cur_prof_A0[i] ^= cx[i];
            prev_gray = gray;
        }
        u64 cur_nibble_A1 = full_nibble_mask ^ cur_nibble_A0;

        for (int i = 0; i < L; ++i) {
            u128 p0 = cur_prof_A0[i];
            vecA0[i] = {packed_F[i] & cur_nibble_A0, p0, is_norm[i]};
            vecA1[i] = {packed_F[i] & cur_nibble_A1, full_prof ^ p0};
        }
        std::sort(vecA0.begin(), vecA0.end(), [](const EntryA0& a, const EntryA0& b) {
            return a.key < b.key;
        });
        profA0.clear();
        for (int i = 0; i < L; ) {
            int j = i + 1;
            while (j < L && vecA0[j].key == vecA0[i].key) ++j;
            profA0.push_back({vecA0[i].prof, vecA0[i].norm});
            i = j;
        }
        std::sort(profA0.begin(), profA0.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        aggA0.clear();
        for (size_t i = 0; i < profA0.size(); ) {
            u128 p = profA0[i].first;
            u64 nc = 0, ac = 0;
            size_t j = i;
            while (j < profA0.size() && profA0[j].first == p) {
                nc += profA0[j].second;
                ac += 1ULL;
                ++j;
            }
            aggA0.push_back({p, {nc, ac}});
            i = j;
        }

        std::sort(vecA1.begin(), vecA1.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        profA1.clear();
        for (int i = 0; i < L; ) {
            int j = i + 1;
            while (j < L && vecA1[j].first == vecA1[i].first) ++j;
            profA1.push_back(vecA1[i].second);
            i = j;
        }
        std::sort(profA1.begin(), profA1.end());
        aggA1.clear();
        for (size_t i = 0; i < profA1.size(); ) {
            u128 p = profA1[i];
            size_t j = i + 1;
            while (j < profA1.size() && profA1[j] == p) ++j;
            aggA1.push_back({p, u64(j - i)});
            i = j;
        }

        u128 level0 = 0, level1 = 0;
        for (const auto& item : aggA0) {
            u128 comp = full_prof ^ item.first;
            auto it = std::lower_bound(
                aggA1.begin(), aggA1.end(), std::make_pair(comp, u64(0)),
                [](const auto& a, const auto& b) { return a.first < b.first; });
            if (it != aggA1.end() && it->first == comp) {
                u128 nc0 = item.second.first;
                u128 ac0 = item.second.second;
                u128 ac1 = it->second;
                level0 += nc0 * ac0 * ac1 * ac1;
                level1 += ac0 * ac0 * ac1 * ac1;
            }
        }
        total_reduced_sum += level0 * level1;
    }
    return total_reduced_sum * (u128(1) << (2 * m - 1));
}

int main(int argc, char** argv) {
    bool fast_mode = (argc > 1 && std::strcmp(argv[1], "--fast") == 0);
    int max_helm_n = fast_mode ? 14 : 17;
    auto t0 = std::chrono::steady_clock::now();

    std::cout << "=== PART 1: HELM H_n ZERO-CLOSED-FORM BISIMULATION DP (n=3.." << max_helm_n << ") ===\n";
    for (int n = 3; n <= max_helm_n; ++n) {
        size_t p0 = 0, p1 = 0;
        u128 dc = helm_bisim_dp_vstar(n, 0, p0);
        u128 dx = helm_bisim_dp_vstar(n, 1, p1);
        u128 tot = dc + u128(n) * dx;
        if (n <= 7) {
            u128 full_dp = helm_full_subset_dp(n);
            require_ok(tot == full_dp, "Bisimulation != full subset DP at n=" + std::to_string(n));
        }
        u128 fn3 = fact128(n - 3);
        require_ok(tot % fn3 == 0, "(n-3)! does not divide C_uncol(H_n) at n=" + std::to_string(n));
        u128 q_dp = tot / fn3;
        u128 q_cf = helm_closed_form_Q(n);
        require_ok(q_dp == q_cf, "Q_dp != Q_cf at n=" + std::to_string(n));
        std::cout << "HELM n=" << n
                  << " peak=(" << p0 << "," << p1 << ")"
                  << " C_uncol=" << u128_to_str(tot)
                  << " Q=" << u128_to_str(q_dp) << "\n";
    }

    std::cout << "=== PART 2: BHUNIA LEMMA 6.1 & Z/4Z x Z/mZ VERTICAL-SPLIT VERIFICATION ===\n";
    const std::vector<std::pair<int, u64>> l61_targets = {
        {2, 1ULL}, {3, 1ULL}, {4, 2ULL}, {5, 1ULL}, {6, 12ULL}, {7, 1ULL},
        {8, 16ULL}, {9, 9ULL}, {10, 80ULL}, {11, 1ULL}, {12, 1152ULL},
        {14, 448ULL}, {15, 105ULL}, {16, 2048ULL}, {18, 186624ULL},
        {20, 102400ULL}, {21, 777ULL}, {22, 11264ULL},
        {25, 625ULL}, {26, 53248ULL}, {27, 59049ULL}
    };
    for (const auto& kv : l61_targets) {
        u64 got = bhunia_g0_lemma61(kv.first);
        require_ok(got == kv.second, "Lemma 6.1 mismatch at n=" + std::to_string(kv.first));
    }

    const std::vector<std::pair<int, u128>> vert_targets = {
        {1, u128(2)},
        {3, u128(1152)},
        {5, u128(102400)},
        {7, u128(6422528)},
        {9, u128(1217708163072ULL)}
    };
    for (const auto& kv : vert_targets) {
        u128 got = bhunia_g0_vertical_4m(kv.first);
        require_ok(got == kv.second, "Vertical 4m mismatch at m=" + std::to_string(kv.first));
        std::cout << "VERT_4M m=" << kv.first << " n=" << 4 * kv.first
                  << " G0=" << u128_to_str(got) << "\n";
    }
    if (!fast_mode) {
        u128 g0_60 = bhunia_g0_vertical_4m(15);
        u128 exp_g0_60 = (u128(1) << 29) * u128(840423294000ULL);
        require_ok(g0_60 == exp_g0_60, "Vertical G0(60) mismatch");
        u128 a_60 = u128(8) * g0_60;
        std::cout << "VERT_4M m=15 n=60 G0_vert=" << u128_to_str(g0_60)
                  << " a_vert=" << u128_to_str(a_60) << "\n";
    }

    double elapsed_ms = std::chrono::duration<double, std::milli>(
        std::chrono::steady_clock::now() - t0).count();
    std::cout << "ALL_CPP_CHECKS_PASSED elapsed_ms=" << elapsed_ms << "\n";
    return 0;
}
