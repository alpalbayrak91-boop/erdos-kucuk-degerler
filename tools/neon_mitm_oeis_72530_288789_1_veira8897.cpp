#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static bool is_squarefree(int x) {
    if (x <= 0) return false;
    for (int d = 2; d * d <= x; ++d) {
        if (x % (d * d) == 0) return false;
    }
    return true;
}

static std::string u128_to_string(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(char('0' + int(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

// COI=0 Neon Independent Verifier (veira8897@gmail.com)
// Meet-in-the-Middle (odd n) + EE-edge-split (even n) for OEIS-72530-288789-1 (n=1..25).
struct Result {
    u128 total;
    u128 zero_ee;
    u128 one_ee;
    double ms;
};

static Result solve_n(int n) {
    auto t0 = std::chrono::steady_clock::now();
    if (n <= 1) {
        return {1, 1, 0, 0.0};
    }
    std::vector<int> odds, evens;
    for (int x = 1; x <= n; ++x) {
        if (x & 1) odds.push_back(x);
        else evens.push_back(x);
    }
    int no = (int)odds.size();
    int ne = (int)evens.size();

    std::vector<std::vector<int>> oe_adj(no), eo_adj(ne), ee_adj(ne);
    for (int oi = 0; oi < no; ++oi) {
        for (int ei = 0; ei < ne; ++ei) {
            int u = odds[oi], v = evens[ei];
            if (is_squarefree(u + v) && is_squarefree(std::abs(u - v))) {
                oe_adj[oi].push_back(ei);
                eo_adj[ei].push_back(oi);
            }
        }
    }
    for (int e1 = 0; e1 < ne; ++e1) {
        for (int e2 = e1 + 1; e2 < ne; ++e2) {
            int u = evens[e1], v = evens[e2];
            if (is_squarefree(u + v) && is_squarefree(std::abs(u - v))) {
                ee_adj[e1].push_back(e2);
                ee_adj[e2].push_back(e1);
            }
        }
    }

    auto pack_key = [&](uint32_t om, uint32_t em, int last) -> uint64_t {
        return (uint64_t(om) << 20) | (uint64_t(em) << 5) | uint64_t(last);
    };

    uint32_t full_o = (1u << no) - 1u;
    uint32_t full_e = (1u << ne) - 1u;

    if (n % 2 == 1) {
        int k = ne;
        int h = k / 2;
        std::unordered_map<uint64_t, u64> cur_o;
        cur_o.reserve(1024);
        for (int oi = 0; oi < no; ++oi) {
            cur_o[pack_key(1u << oi, 0u, oi)] = 1;
        }
        std::unordered_map<uint64_t, u64> cur_e;
        for (int step = 0; step < h; ++step) {
            cur_e.clear();
            for (const auto& kv : cur_o) {
                uint64_t key = kv.first;
                u64 val = kv.second;
                int oi = int(key & 31u);
                uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                uint32_t om = uint32_t(key >> 20);
                for (int ei : oe_adj[oi]) {
                    if (!(em & (1u << ei))) {
                        cur_e[pack_key(om, em | (1u << ei), ei)] += val;
                    }
                }
            }
            cur_o.clear();
            for (const auto& kv : cur_e) {
                uint64_t key = kv.first;
                u64 val = kv.second;
                int ei = int(key & 31u);
                uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                uint32_t om = uint32_t(key >> 20);
                for (int oi : eo_adj[ei]) {
                    if (!(om & (1u << oi))) {
                        cur_o[pack_key(om | (1u << oi), em, oi)] += val;
                    }
                }
            }
        }
        u128 total = 0;
        if (k % 2 == 0) {
            for (const auto& kv : cur_o) {
                uint64_t key = kv.first;
                u64 v1 = kv.second;
                int m = int(key & 31u);
                uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                uint32_t om = uint32_t(key >> 20);
                uint32_t comp_om = (full_o ^ om) | (1u << m);
                uint32_t comp_em = full_e ^ em;
                auto it = cur_o.find(pack_key(comp_om, comp_em, m));
                if (it != cur_o.end()) {
                    total += u128(v1) * u128(it->second);
                }
            }
        } else {
            cur_e.clear();
            for (const auto& kv : cur_o) {
                uint64_t key = kv.first;
                u64 val = kv.second;
                int oi = int(key & 31u);
                uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                uint32_t om = uint32_t(key >> 20);
                for (int ei : oe_adj[oi]) {
                    if (!(em & (1u << ei))) {
                        cur_e[pack_key(om, em | (1u << ei), ei)] += val;
                    }
                }
            }
            for (const auto& kv : cur_e) {
                uint64_t key = kv.first;
                u64 v1 = kv.second;
                int ei = int(key & 31u);
                uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                uint32_t om = uint32_t(key >> 20);
                uint32_t comp_om = full_o ^ om;
                uint32_t comp_em = full_e ^ em;
                for (int oi : eo_adj[ei]) {
                    if (comp_om & (1u << oi)) {
                        auto it = cur_o.find(pack_key(comp_om, comp_em, oi));
                        if (it != cur_o.end()) {
                            total += u128(v1) * u128(it->second);
                        }
                    }
                }
            }
        }
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        return {total, total, 0, ms};
    } else {
        int k = ne;
        int half = k / 2;
        std::vector<std::unordered_map<uint64_t, u64>> saved_even(half + 1);

        std::unordered_map<uint64_t, u64> cur_o;
        for (int oi = 0; oi < no; ++oi) {
            cur_o[pack_key(1u << oi, 0u, oi)] = 1;
        }
        std::unordered_map<uint64_t, u64> cur_e;
        u128 one_ee = 0;
        u128 zero_ee = 0;

        for (int r = 1; r <= k; ++r) {
            cur_e.clear();
            for (const auto& kv : cur_o) {
                uint64_t key = kv.first;
                u64 val = kv.second;
                int oi = int(key & 31u);
                uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                uint32_t om = uint32_t(key >> 20);
                for (int ei : oe_adj[oi]) {
                    if (!(em & (1u << ei))) {
                        cur_e[pack_key(om, em | (1u << ei), ei)] += val;
                    }
                }
            }
            if (r == k) {
                for (const auto& kv : cur_e) {
                    zero_ee += u128(kv.second);
                }
                zero_ee *= 2;
                break;
            }
            if (r <= half) {
                saved_even[r] = cur_e;
            }
            if (r * 2 == k) {
                for (const auto& kv : cur_e) {
                    uint64_t key = kv.first;
                    u64 v1 = kv.second;
                    int e1 = int(key & 31u);
                    uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                    uint32_t om = uint32_t(key >> 20);
                    uint32_t comp_om = full_o ^ om;
                    uint32_t comp_em = full_e ^ em;
                    for (int e2 : ee_adj[e1]) {
                        if (comp_em & (1u << e2)) {
                            auto it = cur_e.find(pack_key(comp_om, comp_em, e2));
                            if (it != cur_e.end()) {
                                one_ee += u128(v1) * u128(it->second);
                            }
                        }
                    }
                }
            } else if (r > half) {
                const auto& other = saved_even[k - r];
                for (const auto& kv : cur_e) {
                    uint64_t key = kv.first;
                    u64 v1 = kv.second;
                    int e1 = int(key & 31u);
                    uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                    uint32_t om = uint32_t(key >> 20);
                    uint32_t comp_om = full_o ^ om;
                    uint32_t comp_em = full_e ^ em;
                    for (int e2 : ee_adj[e1]) {
                        if (comp_em & (1u << e2)) {
                            auto it = other.find(pack_key(comp_om, comp_em, e2));
                            if (it != other.end()) {
                                one_ee += u128(2) * u128(v1) * u128(it->second);
                            }
                        }
                    }
                }
            }
            cur_o.clear();
            for (const auto& kv : cur_e) {
                uint64_t key = kv.first;
                u64 val = kv.second;
                int ei = int(key & 31u);
                uint32_t em = uint32_t((key >> 5) & 0x7FFFu);
                uint32_t om = uint32_t(key >> 20);
                for (int oi : eo_adj[ei]) {
                    if (!(om & (1u << oi))) {
                        cur_o[pack_key(om | (1u << oi), em, oi)] += val;
                    }
                }
            }
        }
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        return {zero_ee + one_ee, zero_ee, one_ee, ms};
    }
}

int main() {
    for (int n = 1; n <= 25; ++n) {
        Result r = solve_n(n);
        std::cout << "n=" << n
                  << " c(n)=" << u128_to_string(r.total)
                  << " zero_ee=" << u128_to_string(r.zero_ee)
                  << " one_ee=" << u128_to_string(r.one_ee)
                  << " ms=" << r.ms << "\n";
    }
    return 0;
}
