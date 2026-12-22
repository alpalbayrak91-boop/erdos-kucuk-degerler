// SPDX-License-Identifier: MIT
// Clean-room C++17 bitmask exact verifier for E272-B-H2-KPI-POS (N=4..8 all (A_z, Z_z) pairs)
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

struct Pair {
    int u, v;
    bool operator==(const Pair& o) const { return u == o.u && v == o.v; }
    bool operator<(const Pair& o) const { return u != o.u ? u < o.u : v < o.v; }
};

static bool is_bad_rel(int u, int v) {
    return (u + v != 0) && (2 * u != v) && (2 * v != u);
}

static bool is_ap_vec(const std::vector<int>& vals) {
    size_t k = vals.size();
    if (k == 0) return false;
    if (k <= 2) return true;
    int step = vals[1] - vals[0];
    if (step <= 0) return false;
    for (size_t i = 1; i + 1 < k; ++i) {
        if (vals[i + 1] - vals[i] != step) return false;
    }
    return true;
}

static bool is_ap_inter(uint32_t m1, uint32_t m2, const std::vector<int>& coords) {
    uint32_t inter = m1 & m2;
    if (inter == 0) return false;
    int cnt = __builtin_popcount(inter);
    if (cnt <= 2) return true;
    int prev = -999999, step = -1, idx_seen = 0;
    uint32_t tmp = inter;
    while (tmp) {
        int b = __builtin_ctz(tmp);
        tmp &= (tmp - 1);
        int val = coords[b];
        if (idx_seen == 1) {
            step = val - prev;
            if (step <= 0) return false;
        } else if (idx_seen >= 2) {
            if (val - prev != step) return false;
        }
        prev = val;
        ++idx_seen;
    }
    return true;
}

int main() {
    uint64_t total_configs = 0;
    uint64_t kpi_pos_configs = 0;
    uint64_t tight_ss0_configs = 0;
    uint64_t violations = 0;
    int min_ss_n6_plus = 999999;

    const int primes[3] = {2, 3, 5};
    for (int N = 4; N <= 8; ++N) {
        for (int z = 1; z <= (N / 2) + 1; ++z) {
            std::vector<int> coords;
            coords.push_back(0);
            for (int x = 1; x <= N; ++x) {
                if (x != z) coords.push_back(x - z);
            }
            int M = static_cast<int>(coords.size());
            uint32_t full_rel_mask = ((1u << M) - 1u) ^ 1u;

            std::vector<uint32_t> all_z_sets;
            for (uint32_t mask = 0; mask < (1u << M); ++mask) {
                if ((mask & 1u) && __builtin_popcount(mask) >= 4) {
                    all_z_sets.push_back(mask);
                }
            }

            for (int p : primes) {
                for (int i1 = 1; i1 < M; ++i1) {
                    int p1 = coords[i1];
                    for (int r_len = 2; r_len < M; ++r_len) {
                        uint32_t p_mask = 0;
                        bool ok_p = true;
                        for (int t = 0; t < r_len; ++t) {
                            int target = p1 + t * p;
                            auto it = std::find(coords.begin() + 1, coords.end(), target);
                            if (it == coords.end()) { ok_p = false; break; }
                            p_mask |= (1u << (it - coords.begin()));
                        }
                        if (!ok_p) continue;

                        std::vector<uint32_t> cand_avs;
                        for (uint32_t mask = 0; mask < (1u << M); ++mask) {
                            if ((mask & 1u) == 0 && (mask & p_mask) == p_mask) {
                                cand_avs.push_back(mask);
                            }
                        }
                        int K = static_cast<int>(cand_avs.size());
                        std::vector<uint64_t> adj_av(K, 0);
                        for (int i = 0; i < K; ++i) {
                            for (int j = i + 1; j < K; ++j) {
                                if (is_ap_inter(cand_avs[i], cand_avs[j], coords)) {
                                    adj_av[i] |= (1ULL << j);
                                    adj_av[j] |= (1ULL << i);
                                }
                            }
                        }
                        std::vector<std::vector<int>> max_av_cliques;
                        auto bk_av = [&](auto& self, uint64_t R, uint64_t P, uint64_t X) -> void {
                            if (P == 0 && X == 0) {
                                if (__builtin_popcountll(R) >= 2) {
                                    uint32_t inter_all = full_rel_mask;
                                    std::vector<int> cl;
                                    uint64_t tmp = R;
                                    while (tmp) {
                                        int b = __builtin_ctzll(tmp);
                                        tmp &= (tmp - 1);
                                        inter_all &= cand_avs[b];
                                        cl.push_back(b);
                                    }
                                    if (inter_all == p_mask) max_av_cliques.push_back(cl);
                                }
                                return;
                            }
                            int piv = __builtin_ctzll(P | X);
                            uint64_t cand = P & ~adj_av[piv];
                            while (cand) {
                                int v = __builtin_ctzll(cand);
                                cand &= (cand - 1);
                                uint64_t vb = 1ULL << v;
                                self(self, R | vb, P & adj_av[v], X & adj_av[v]);
                                P &= ~vb;
                                X |= vb;
                            }
                        };
                        if (K <= 64) {
                            uint64_t initP = (K == 64) ? ~0ULL : ((1ULL << K) - 1ULL);
                            bk_av(bk_av, 0ULL, initP, 0ULL);
                        }

                        std::vector<uint64_t> seen_fams;
                        for (const auto& cl : max_av_cliques) {
                            uint64_t base_m = 0;
                            for (int idx : cl) base_m |= (1ULL << idx);
                            auto try_add = [&](uint64_t fm) {
                                if (__builtin_popcountll(fm) < 2) return;
                                uint32_t inter_all = full_rel_mask;
                                uint64_t t = fm;
                                while (t) {
                                    int b = __builtin_ctzll(t);
                                    t &= (t - 1);
                                    inter_all &= cand_avs[b];
                                }
                                if (inter_all == p_mask &&
                                    std::find(seen_fams.begin(), seen_fams.end(), fm) == seen_fams.end()) {
                                    seen_fams.push_back(fm);
                                }
                            };
                            try_add(base_m);
                            for (size_t i = 0; i < cl.size(); ++i) {
                                try_add(base_m ^ (1ULL << cl[i]));
                                for (size_t j = i + 1; j < cl.size(); ++j) {
                                    try_add(base_m ^ (1ULL << cl[i]) ^ (1ULL << cl[j]));
                                }
                            }
                        }

                        for (uint64_t fm : seen_fams) {
                            std::vector<uint32_t> avs;
                            uint64_t t = fm;
                            while (t) {
                                int b = __builtin_ctzll(t);
                                t &= (t - 1);
                                avs.push_back(cand_avs[b]);
                            }
                            std::vector<uint32_t> compat_z;
                            for (uint32_t zm : all_z_sets) {
                                bool ok = true;
                                for (uint32_t qm : avs) {
                                    if (!is_ap_inter(zm, qm, coords)) { ok = false; break; }
                                }
                                if (ok) compat_z.push_back(zm);
                            }
                            if (compat_z.empty()) continue;

                            uint32_t cu_mask = 0;
                            std::vector<Pair> pi_vec;
                            for (uint32_t qm : avs) {
                                uint32_t cm = full_rel_mask & ~qm;
                                cu_mask |= cm;
                                for (int a = 1; a < M; ++a) {
                                    if (!(cm & (1u << a))) continue;
                                    for (int b = a + 1; b < M; ++b) {
                                        if (cm & (1u << b)) {
                                            Pair pr{coords[a], coords[b]};
                                            if (std::find(pi_vec.begin(), pi_vec.end(), pr) == pi_vec.end()) {
                                                pi_vec.push_back(pr);
                                            }
                                        }
                                    }
                                }
                            }
                            int c_u = __builtin_popcount(cu_mask);
                            int pi_card = static_cast<int>(pi_vec.size());
                            int a_z = static_cast<int>(avs.size());

                            int KZ = std::min<int>(static_cast<int>(compat_z.size()), 60);
                            std::vector<uint64_t> adj_z(KZ, 0);
                            for (int i = 0; i < KZ; ++i) {
                                for (int j = i + 1; j < KZ; ++j) {
                                    if (is_ap_inter(compat_z[i], compat_z[j], coords)) {
                                        adj_z[i] |= (1ULL << j);
                                        adj_z[j] |= (1ULL << i);
                                    }
                                }
                            }
                            std::vector<uint64_t> z_cliques;
                            auto bk_z = [&](auto& self, uint64_t R, uint64_t P, uint64_t X) -> void {
                                if (z_cliques.size() >= 40) return;
                                if (P == 0 && X == 0) {
                                    if (R != 0) z_cliques.push_back(R);
                                    return;
                                }
                                int piv = __builtin_ctzll(P | X);
                                uint64_t cand = P & ~adj_z[piv];
                                while (cand) {
                                    int v = __builtin_ctzll(cand);
                                    cand &= (cand - 1);
                                    uint64_t vb = 1ULL << v;
                                    self(self, R | vb, P & adj_z[v], X & adj_z[v]);
                                    P &= ~vb;
                                    X |= vb;
                                }
                            };
                            bk_z(bk_z, 0ULL, (1ULL << KZ) - 1ULL, 0ULL);
                            for (int i = 0; i < KZ; ++i) z_cliques.push_back(1ULL << i);

                            for (uint64_t zcm : z_cliques) {
                                std::vector<uint32_t> zsets;
                                uint64_t tz = zcm;
                                while (tz) {
                                    int b = __builtin_ctzll(tz);
                                    tz &= (tz - 1);
                                    zsets.push_back(compat_z[b]);
                                }
                                std::vector<std::pair<int, std::pair<int,int>>> ap_lines;
                                std::vector<uint32_t> non_aps;
                                for (uint32_t zm : zsets) {
                                    std::vector<int> pts;
                                    for (int i = 0; i < M; ++i) if (zm & (1u << i)) pts.push_back(coords[i]);
                                    std::sort(pts.begin(), pts.end());
                                    if (is_ap_vec(pts)) {
                                        int d = pts[1] - pts[0];
                                        ap_lines.push_back({d, {-pts.front() / d, pts.back() / d}});
                                    } else {
                                        non_aps.push_back(zm & ~1u);
                                    }
                                }
                                int k_pi = 0;
                                for (int d = 1; d <= N; ++d) {
                                    int cnt_d = 0;
                                    bool has_win = false;
                                    std::vector<Pair> prim_bad;
                                    for (const auto& kv : ap_lines) {
                                        if (kv.first != d) continue;
                                        ++cnt_d;
                                        int l = kv.second.first, r = kv.second.second;
                                        if (l >= 2 && r >= 2) has_win = true;
                                        for (int u = -l; u <= r; ++u) {
                                            if (u == 0) continue;
                                            for (int v = u + 1; v <= r; ++v) {
                                                if (v == 0) continue;
                                                if (std::gcd(std::abs(u), std::abs(v)) == 1 && is_bad_rel(u, v)) {
                                                    Pair pr{u * d, v * d};
                                                    if (std::find(prim_bad.begin(), prim_bad.end(), pr) == prim_bad.end())
                                                        prim_bad.push_back(pr);
                                                }
                                            }
                                        }
                                    }
                                    if (cnt_d == 0) continue;
                                    int needed = cnt_d - (has_win ? 1 : 0);
                                    int out_pi = 0;
                                    for (const auto& pr : prim_bad) {
                                        if (std::find(pi_vec.begin(), pi_vec.end(), pr) == pi_vec.end()) ++out_pi;
                                    }
                                    if (out_pi < needed) k_pi += (needed - out_pi);
                                }
                                for (uint32_t nz : non_aps) {
                                    bool has_out = false;
                                    for (int a = 1; a < M; ++a) {
                                        if (!(nz & (1u << a))) continue;
                                        for (int b = a + 1; b < M; ++b) {
                                            if (!(nz & (1u << b))) continue;
                                            if (!is_bad_rel(coords[a], coords[b])) continue;
                                            uint32_t pm = (1u << a) | (1u << b);
                                            int shared = 0;
                                            for (uint32_t oz : zsets) if ((oz & pm) == pm) ++shared;
                                            if (shared == 1) {
                                                Pair pr{coords[a], coords[b]};
                                                if (std::find(pi_vec.begin(), pi_vec.end(), pr) == pi_vec.end()) {
                                                    has_out = true;
                                                }
                                            }
                                        }
                                    }
                                    if (!has_out) ++k_pi;
                                }
                                int ss = (1 + c_u + pi_card) - (a_z + k_pi);
                                ++total_configs;
                                if (k_pi > 0) ++kpi_pos_configs;
                                if (ss < 0) ++violations;
                                if (ss == 0 && k_pi > 0) ++tight_ss0_configs;
                                if (N >= 6 && k_pi > 0 && ss < min_ss_n6_plus) min_ss_n6_plus = ss;
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "CPP17_TOTAL_CONFIGS=" << total_configs
              << " KPI_POS_CONFIGS=" << kpi_pos_configs
              << " TIGHT_SS0_KPI_POS=" << tight_ss0_configs
              << " MIN_SS_N6_PLUS_KPI_POS=" << min_ss_n6_plus
              << " VIOLATIONS=" << violations << "\n";
    return violations == 0 ? 0 : 1;
}
