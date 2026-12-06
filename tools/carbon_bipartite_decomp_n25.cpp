// COI=0 Carbon clean-room C++17 verifier & n=1..25 extension for OEIS-72530-288789-1
// Account: mahmutmaho3169@gmail.com (Carbon, COI=0)
// Cross-verifies n=1..9 brute force, n=1..15 unpruned Held-Karp, n=1..23 frontier Held-Karp
// (and n=24..25 with --full-hk), and n=1..25 Bipartite Alternating + Single Even-Even Defect Decomposition.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>

using u128 = unsigned __int128;

static std::string u128_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(char('0' + (v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static bool sqfree_sieve(int x) {
    if (x <= 0) return false;
    for (int p = 2; p * p <= x; ++p) {
        if (x % (p * p) == 0) return false;
    }
    return true;
}

static u128 solve_bruteforce(int n) {
    std::vector<int> p(n);
    std::iota(p.begin(), p.end(), 1);
    u128 cnt = 0;
    do {
        bool ok = true;
        for (int i = 0; i + 1 < n; ++i) {
            int s = p[i] + p[i + 1];
            int d = std::abs(p[i] - p[i + 1]);
            if (!sqfree_sieve(s) || !sqfree_sieve(d)) {
                ok = false;
                break;
            }
        }
        if (ok) ++cnt;
    } while (std::next_permutation(p.begin(), p.end()));
    return cnt;
}

static u128 solve_unpruned_hk(int n) {
    if (n == 1) return 1;
    std::vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            int a = i + 1, b = j + 1;
            if (sqfree_sieve(a + b) && sqfree_sieve(std::abs(a - b))) {
                adj[i] |= (1u << j);
            }
        }
    }
    size_t N = 1ull << n;
    std::vector<uint64_t> dp(N * n, 0);
    for (int i = 0; i < n; ++i) dp[(1ull << i) * n + i] = 1;
    for (size_t mask = 1; mask + 1 < N; ++mask) {
        for (int u = 0; u < n; ++u) {
            uint64_t ways = dp[mask * n + u];
            if (!ways) continue;
            uint32_t rem = adj[u] & ~uint32_t(mask);
            while (rem) {
                int v = __builtin_ctz(rem);
                rem &= rem - 1;
                dp[(mask | (1ull << v)) * n + v] += ways;
            }
        }
    }
    u128 ans = 0;
    for (int u = 0; u < n; ++u) ans += dp[(N - 1) * n + u];
    return ans;
}

static u128 solve_frontier_hk(int n) {
    if (n == 1) return 1;
    std::vector<uint32_t> adj(n, 0);
    uint32_t odd_mask = 0;
    for (int i = 0; i < n; ++i) {
        if ((i + 1) & 1) odd_mask |= (1u << i);
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            int a = i + 1, b = j + 1;
            if (sqfree_sieve(a + b) && sqfree_sieve(std::abs(a - b))) adj[i] |= (1u << j);
        }
    }
    int total_odds = (n + 1) / 2;
    std::vector<std::vector<uint32_t>> layers(n + 1);
    uint32_t N = 1u << n;
    for (uint32_t m = 1; m < N; ++m) {
        int pc = __builtin_popcount(m);
        int oc = __builtin_popcount(m & odd_mask);
        if (oc <= (pc + 1) / 2 && (total_odds - oc) <= (n - pc + 1) / 2) {
            layers[pc].push_back(m);
        }
    }
    std::vector<uint32_t> pos_in_layer(N, UINT32_MAX);
    for (int pc = 1; pc <= n; ++pc) {
        for (size_t idx = 0; idx < layers[pc].size(); ++idx) {
            pos_in_layer[layers[pc][idx]] = (uint32_t)idx;
        }
    }
    std::vector<uint64_t> cur(layers[1].size() * n, 0);
    for (size_t idx = 0; idx < layers[1].size(); ++idx) {
        int u = __builtin_ctz(layers[1][idx]);
        cur[idx * n + u] = 1;
    }
    for (int pc = 1; pc < n; ++pc) {
        std::vector<uint64_t> nxt(layers[pc + 1].size() * n, 0);
        for (size_t idx = 0; idx < layers[pc].size(); ++idx) {
            uint32_t m = layers[pc][idx];
            size_t base = idx * n;
            for (int u = 0; u < n; ++u) {
                uint64_t w = cur[base + u];
                if (!w) continue;
                uint32_t rem = adj[u] & ~m;
                while (rem) {
                    int v = __builtin_ctz(rem);
                    rem &= rem - 1;
                    uint32_t m2 = m | (1u << v);
                    uint32_t idx2 = pos_in_layer[m2];
                    if (idx2 != UINT32_MAX) nxt[size_t(idx2) * n + v] += w;
                }
            }
        }
        cur.swap(nxt);
    }
    u128 ans = 0;
    for (int u = 0; u < n; ++u) ans += cur[u];
    return ans;
}

static std::tuple<u128, u128, u128> solve_bipartite_decomposition(int n) {
    if (n == 1) return {1, 1, 0};
    int kO = (n + 1) / 2;
    int kE = n / 2;
    std::vector<int> odds(kO), evens(kE);
    for (int i = 0; i < kO; ++i) odds[i] = 2 * i + 1;
    for (int j = 0; j < kE; ++j) evens[j] = 2 * (j + 1);

    std::vector<uint32_t> oe_adj(kO, 0), eo_adj(kE, 0), ee_adj(kE, 0);
    for (int i = 0; i < kO; ++i) {
        for (int j = 0; j < kE; ++j) {
            int s = odds[i] + evens[j];
            int d = std::abs(odds[i] - evens[j]);
            if (sqfree_sieve(s) && sqfree_sieve(d)) {
                oe_adj[i] |= (1u << j);
                eo_adj[j] |= (1u << i);
            }
        }
    }
    for (int j1 = 0; j1 < kE; ++j1) {
        for (int j2 = 0; j2 < kE; ++j2) {
            if (j1 == j2) continue;
            int s = evens[j1] + evens[j2];
            int d = std::abs(evens[j1] - evens[j2]);
            if (sqfree_sieve(s) && sqfree_sieve(d)) {
                ee_adj[j1] |= (1u << j2);
            }
        }
    }

    std::vector<std::vector<uint32_t>> o_masks(kO + 1), e_masks(kE + 1);
    std::vector<uint32_t> o_idx(1u << kO, 0), e_idx(1u << kE, 0);
    for (uint32_t m = 0; m < (1u << kO); ++m) {
        int c = __builtin_popcount(m);
        o_idx[m] = (uint32_t)o_masks[c].size();
        o_masks[c].push_back(m);
    }
    for (uint32_t m = 0; m < (1u << kE); ++m) {
        int c = __builtin_popcount(m);
        e_idx[m] = (uint32_t)e_masks[c].size();
        e_masks[c].push_back(m);
    }

    if (n % 2 == 1) {
        int k = kE;
        int m_left = k / 2;
        int m_right = k - m_left;
        int max_step = std::max(m_left, m_right);
        std::vector<uint64_t> G_cur(o_masks[1].size() * e_masks[0].size() * kO, 0);
        for (int i = 0; i < kO; ++i) {
            uint32_t om = 1u << i;
            G_cur[(o_idx[om] * 1 + 0) * kO + i] = 1;
        }
        std::vector<uint64_t> G_left, G_right;
        if (m_left == 0) G_left = G_cur;
        if (m_right == 0) G_right = G_cur;
        for (int step = 1; step <= max_step; ++step) {
            size_t nO_prev = o_masks[step].size();
            size_t nE_prev = e_masks[step - 1].size();
            size_t nE_cur = e_masks[step].size();
            std::vector<uint64_t> F_step(nO_prev * nE_cur * kE, 0);
            for (size_t oi = 0; oi < nO_prev; ++oi) {
                for (size_t ei = 0; ei < nE_prev; ++ei) {
                    uint32_t em = e_masks[step - 1][ei];
                    size_t base = (oi * nE_prev + ei) * kO;
                    for (int o = 0; o < kO; ++o) {
                        uint64_t w = G_cur[base + o];
                        if (!w) continue;
                        uint32_t rem = oe_adj[o] & ~em;
                        while (rem) {
                            int e = __builtin_ctz(rem);
                            rem &= rem - 1;
                            uint32_t em2 = em | (1u << e);
                            F_step[(oi * nE_cur + e_idx[em2]) * kE + e] += w;
                        }
                    }
                }
            }
            size_t nO_next = o_masks[step + 1].size();
            std::vector<uint64_t> G_next(nO_next * nE_cur * kO, 0);
            for (size_t oi = 0; oi < nO_prev; ++oi) {
                uint32_t om = o_masks[step][oi];
                for (size_t ei = 0; ei < nE_cur; ++ei) {
                    size_t base = (oi * nE_cur + ei) * kE;
                    for (int e = 0; e < kE; ++e) {
                        uint64_t w = F_step[base + e];
                        if (!w) continue;
                        uint32_t rem = eo_adj[e] & ~om;
                        while (rem) {
                            int o2 = __builtin_ctz(rem);
                            rem &= rem - 1;
                            uint32_t om2 = om | (1u << o2);
                            G_next[(o_idx[om2] * nE_cur + ei) * kO + o2] += w;
                        }
                    }
                }
            }
            G_cur.swap(G_next);
            if (step == m_left) G_left = G_cur;
            if (step == m_right) G_right = G_cur;
        }
        uint32_t allO = (1u << kO) - 1;
        uint32_t allE = (1u << kE) - 1;
        size_t nO_L = o_masks[m_left + 1].size();
        size_t nE_L = e_masks[m_left].size();
        size_t nE_R = e_masks[m_right].size();
        u128 total = 0;
        for (size_t oi = 0; oi < nO_L; ++oi) {
            uint32_t omL = o_masks[m_left + 1][oi];
            for (size_t ei = 0; ei < nE_L; ++ei) {
                uint32_t emL = e_masks[m_left][ei];
                uint32_t emR = allE ^ emL;
                size_t eiR = e_idx[emR];
                size_t baseL = (oi * nE_L + ei) * kO;
                uint32_t tmp = omL;
                while (tmp) {
                    int o = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    uint64_t wL = G_left[baseL + o];
                    if (!wL) continue;
                    uint32_t omR = (allO ^ omL) | (1u << o);
                    uint64_t wR = G_right[(o_idx[omR] * nE_R + eiR) * kO + o];
                    total += u128(wL) * u128(wR);
                }
            }
        }
        return {total, total, 0};
    }

    int k = kE;
    std::vector<std::vector<uint64_t>> F_all(k + 1);
    size_t nO1 = o_masks[1].size(), nE1 = e_masks[1].size();
    F_all[1].assign(nO1 * nE1 * kE, 0);
    for (int o = 0; o < kO; ++o) {
        uint32_t om = 1u << o;
        uint32_t rem = oe_adj[o];
        while (rem) {
            int e = __builtin_ctz(rem);
            rem &= rem - 1;
            uint32_t em = 1u << e;
            F_all[1][(o_idx[om] * nE1 + e_idx[em]) * kE + e] += 1;
        }
    }
    for (int r = 1; r < k; ++r) {
        size_t nOr = o_masks[r].size(), nEr = e_masks[r].size();
        size_t nOr1 = o_masks[r + 1].size(), nEr1 = e_masks[r + 1].size();
        std::vector<uint64_t> G_tmp(nOr1 * nEr * kO, 0);
        for (size_t oi = 0; oi < nOr; ++oi) {
            uint32_t om = o_masks[r][oi];
            for (size_t ei = 0; ei < nEr; ++ei) {
                size_t base = (oi * nEr + ei) * kE;
                for (int e = 0; e < kE; ++e) {
                    uint64_t w = F_all[r][base + e];
                    if (!w) continue;
                    uint32_t rem = eo_adj[e] & ~om;
                    while (rem) {
                        int o2 = __builtin_ctz(rem);
                        rem &= rem - 1;
                        uint32_t om2 = om | (1u << o2);
                        G_tmp[(o_idx[om2] * nEr + ei) * kO + o2] += w;
                    }
                }
            }
        }
        F_all[r + 1].assign(nOr1 * nEr1 * kE, 0);
        for (size_t oi = 0; oi < nOr1; ++oi) {
            for (size_t ei = 0; ei < nEr; ++ei) {
                uint32_t em = e_masks[r][ei];
                size_t base = (oi * nEr + ei) * kO;
                for (int o = 0; o < kO; ++o) {
                    uint64_t w = G_tmp[base + o];
                    if (!w) continue;
                    uint32_t rem = oe_adj[o] & ~em;
                    while (rem) {
                        int e2 = __builtin_ctz(rem);
                        rem &= rem - 1;
                        uint32_t em2 = em | (1u << e2);
                        F_all[r + 1][(oi * nEr1 + e_idx[em2]) * kE + e2] += w;
                    }
                }
            }
        }
    }
    u128 fam1 = 0;
    for (int e = 0; e < kE; ++e) fam1 += F_all[k][e];
    fam1 *= 2;
    uint32_t allO = (1u << kO) - 1;
    uint32_t allE = (1u << kE) - 1;
    u128 fam2 = 0;
    for (int r = 1; 2 * r <= k; ++r) {
        int r2 = k - r;
        size_t nOr = o_masks[r].size(), nEr = e_masks[r].size();
        size_t nEr2 = e_masks[r2].size();
        u128 sub = 0;
        for (size_t oi = 0; oi < nOr; ++oi) {
            uint32_t omL = o_masks[r][oi];
            size_t oiR = o_idx[allO ^ omL];
            for (size_t ei = 0; ei < nEr; ++ei) {
                uint32_t emL = e_masks[r][ei];
                uint32_t emR = allE ^ emL;
                size_t eiR = e_idx[emR];
                size_t baseL = (oi * nEr + ei) * kE;
                size_t baseR = (oiR * nEr2 + eiR) * kE;
                uint32_t tmpE = emL;
                while (tmpE) {
                    int e1 = __builtin_ctz(tmpE);
                    tmpE &= tmpE - 1;
                    uint64_t wL = F_all[r][baseL + e1];
                    if (!wL) continue;
                    uint32_t valid_e2 = ee_adj[e1] & emR;
                    while (valid_e2) {
                        int e2 = __builtin_ctz(valid_e2);
                        valid_e2 &= valid_e2 - 1;
                        sub += u128(wL) * u128(F_all[r2][baseR + e2]);
                    }
                }
            }
        }
        fam2 += (2 * r == k) ? sub : 2 * sub;
    }
    return {fam1 + fam2, fam1, fam2};
}

int main(int argc, char** argv) {
    bool full_hk = (argc > 1 && std::strcmp(argv[1], "--full-hk") == 0);
    int hk_cap = full_hk ? 25 : 23;
    for (int n = 1; n <= 25; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        auto [c_bip, fam1, fam2] = solve_bipartite_decomposition(n);
        auto t1 = std::chrono::steady_clock::now();
        double bip_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        if (n <= 9) {
            u128 c_bf = solve_bruteforce(n);
            if (c_bf != c_bip) {
                std::cerr << "BRUTEFORCE_MISMATCH at n=" << n << std::endl;
                return 1;
            }
        }
        if (n <= 15) {
            u128 c_hk_raw = solve_unpruned_hk(n);
            if (c_hk_raw != c_bip) {
                std::cerr << "UNPRUNED_HK_MISMATCH at n=" << n << std::endl;
                return 2;
            }
        }
        if (n <= hk_cap) {
            u128 c_fhk = solve_frontier_hk(n);
            if (c_fhk != c_bip) {
                std::cerr << "FRONTIER_HK_MISMATCH at n=" << n << std::endl;
                return 3;
            }
        }
        std::cout << "n=" << n << " c(n)=" << u128_str(c_bip)
                  << " zero_ee=" << u128_str(fam1)
                  << " one_ee=" << u128_str(fam2)
                  << " bip_ms=" << bip_ms << std::endl;
    }
    return 0;
}
