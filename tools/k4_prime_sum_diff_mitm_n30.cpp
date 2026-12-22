// Clean-Room COI=0 Bipartite Meet-in-the-Middle & Full-Length DP Dual Solver (n=1..30)
// Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
// Package: FLEX-202612151216-25C38A (K4-OEIS-PRIME-SUM-DIFF-P22) | Model: Carbon (COI=0)
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static std::string to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static bool is_prime(int x) {
    if (x < 2) return false;
    if (x % 2 == 0) return x == 2;
    for (int d = 3; d * d <= x; d += 2) {
        if (x % d == 0) return false;
    }
    return true;
}

static bool edge_pm(int a, int b) {
    if (a == b) return false;
    int d = a > b ? (a - b) : (b - a);
    return is_prime(a + b) && is_prime(d);
}

struct Entry {
    u64 key;
    u128 val;
};

static void compress(std::vector<Entry>& v) {
    if (v.empty()) return;
    std::sort(v.begin(), v.end(), [](const Entry& a, const Entry& b) {
        return a.key < b.key;
    });
    size_t w = 0;
    for (size_t i = 0; i < v.size(); ++i) {
        if (w > 0 && v[w - 1].key == v[i].key) {
            v[w - 1].val += v[i].val;
        } else {
            v[w++] = v[i];
        }
    }
    v.resize(w);
}

static std::vector<std::vector<Entry>> run_half_dp(
    int p, int q,
    const std::vector<uint32_t>& o2e,
    const std::vector<uint32_t>& e2o,
    bool start_odd,
    int fixed_root,
    int steps
) {
    bool cur_odd = start_odd;
    std::vector<std::vector<Entry>> cur(cur_odd ? p : q);
    if (cur_odd) {
        if (fixed_root >= 0) {
            cur[fixed_root].push_back({(static_cast<u64>(1u << fixed_root) << 20) | 0u, 1});
        } else {
            for (int i = 0; i < p; ++i)
                cur[i].push_back({(static_cast<u64>(1u << i) << 20) | 0u, 1});
        }
    } else {
        if (fixed_root >= 0) {
            cur[fixed_root].push_back({static_cast<u64>(1u << fixed_root), 1});
        } else {
            for (int j = 0; j < q; ++j)
                cur[j].push_back({static_cast<u64>(1u << j), 1});
        }
    }

    for (int s = 0; s < steps; ++s) {
        bool nxt_odd = !cur_odd;
        std::vector<std::vector<Entry>> nxt(nxt_odd ? p : q);
        if (cur_odd) {
            for (int u = 0; u < p; ++u) {
                for (const auto& e : cur[u]) {
                    uint32_t om = static_cast<uint32_t>(e.key >> 20);
                    uint32_t em = static_cast<uint32_t>(e.key & 0xFFFFFu);
                    uint32_t cand = o2e[u] & (~em);
                    while (cand) {
                        uint32_t v = static_cast<uint32_t>(__builtin_ctz(cand));
                        cand &= cand - 1;
                        nxt[v].push_back({(static_cast<u64>(om) << 20) | (em | (1u << v)), e.val});
                    }
                }
                std::vector<Entry>().swap(cur[u]);
            }
        } else {
            for (int u = 0; u < q; ++u) {
                for (const auto& e : cur[u]) {
                    uint32_t om = static_cast<uint32_t>(e.key >> 20);
                    uint32_t em = static_cast<uint32_t>(e.key & 0xFFFFFu);
                    uint32_t cand = e2o[u] & (~om);
                    while (cand) {
                        uint32_t v = static_cast<uint32_t>(__builtin_ctz(cand));
                        cand &= cand - 1;
                        nxt[v].push_back({(static_cast<u64>(om | (1u << v)) << 20) | em, e.val});
                    }
                }
                std::vector<Entry>().swap(cur[u]);
            }
        }
        for (auto& vec : nxt) compress(vec);
        cur.swap(nxt);
        cur_odd = nxt_odd;
    }
    return cur;
}

static u128 count_undir_paths_mitm(int n, int delta) {
    if (n == 1) return 1;
    int p = (n + 1) / 2;
    int q = n / 2;
    std::vector<uint32_t> o2e(p, 0), e2o(q, 0);
    for (int i = 0; i < p; ++i)
        for (int j = 0; j < q; ++j)
            if (edge_pm(2 * i + 1, 2 * j + 2)) {
                o2e[i] |= (1u << j);
                e2o[j] |= (1u << i);
            }
    for (int i = 0; i < p; ++i) if (o2e[i] == 0) return 0;
    for (int j = 0; j < q; ++j) if (e2o[j] == 0) return 0;

    uint32_t full_o = (1u << p) - 1;
    uint32_t full_e = (1u << q) - 1;

    if ((n % 2 == 1) && delta == 0) {
        int k = n / 2;
        auto half = run_half_dp(p, q, o2e, e2o, true, -1, k);
        bool mid_odd = (k % 2 == 0);
        int mid_cnt = mid_odd ? p : q;
        u128 dir_paths = 0;
        for (int m = 0; m < mid_cnt; ++m) {
            const auto& vec = half[m];
            size_t j = vec.size();
            for (size_t i = 0; i < vec.size(); ++i) {
                uint32_t om = static_cast<uint32_t>(vec[i].key >> 20);
                uint32_t em = static_cast<uint32_t>(vec[i].key & 0xFFFFFu);
                uint32_t tom = (full_o ^ om) | (mid_odd ? (1u << m) : 0u);
                uint32_t tem = (full_e ^ em) | (!mid_odd ? (1u << m) : 0u);
                u64 tkey = (static_cast<u64>(tom) << 20) | tem;
                while (j > 0 && vec[j - 1].key > tkey) --j;
                if (j > 0 && vec[j - 1].key == tkey)
                    dir_paths += vec[i].val * vec[j - 1].val;
            }
        }
        return dir_paths / 2;
    }

    int total_edges = n - 1;
    int s_left = std::max(1, std::min(total_edges - 1, (n / 2) - delta));
    int s_right = total_edges - s_left;
    bool right_start_odd = (n % 2 == 1);
    auto left = run_half_dp(p, q, o2e, e2o, true, -1, s_left);
    auto right = run_half_dp(p, q, o2e, e2o, right_start_odd, -1, s_right);
    bool mid_odd = (s_left % 2 == 0);
    int mid_cnt = mid_odd ? p : q;
    u128 total = 0;
    for (int m = 0; m < mid_cnt; ++m) {
        const auto& L = left[m];
        const auto& R = right[m];
        size_t j = R.size();
        for (size_t i = 0; i < L.size(); ++i) {
            uint32_t om = static_cast<uint32_t>(L[i].key >> 20);
            uint32_t em = static_cast<uint32_t>(L[i].key & 0xFFFFFu);
            uint32_t tom = (full_o ^ om) | (mid_odd ? (1u << m) : 0u);
            uint32_t tem = (full_e ^ em) | (!mid_odd ? (1u << m) : 0u);
            u64 tkey = (static_cast<u64>(tom) << 20) | tem;
            while (j > 0 && R[j - 1].key > tkey) --j;
            if (j > 0 && R[j - 1].key == tkey)
                total += L[i].val * R[j - 1].val;
        }
    }
    return (n % 2 == 0) ? total : (total / 2);
}

static u128 count_undir_cycles_mitm(int n) {
    if (n < 4 || (n % 2 == 1)) return 0;
    int k = n / 2;
    std::vector<uint32_t> o2e(k, 0), e2o(k, 0);
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j)
            if (edge_pm(2 * i + 1, 2 * j + 2)) {
                o2e[i] |= (1u << j);
                e2o[j] |= (1u << i);
            }
    int root = 0, min_d = 999;
    for (int i = 0; i < k; ++i) {
        int d = __builtin_popcount(o2e[i]);
        if (d < 2) return 0;
        if (d < min_d) { min_d = d; root = i; }
    }
    for (int j = 0; j < k; ++j)
        if (__builtin_popcount(e2o[j]) < 2) return 0;

    auto half = run_half_dp(k, k, o2e, e2o, true, root, k);
    bool mid_odd = (k % 2 == 0);
    uint32_t full_o = (1u << k) - 1;
    uint32_t full_e = (1u << k) - 1;
    u128 dir_cycles = 0;
    for (int m = 0; m < k; ++m) {
        if (mid_odd && m == root) continue;
        const auto& vec = half[m];
        size_t j = vec.size();
        for (size_t i = 0; i < vec.size(); ++i) {
            uint32_t om = static_cast<uint32_t>(vec[i].key >> 20);
            uint32_t em = static_cast<uint32_t>(vec[i].key & 0xFFFFFu);
            uint32_t tom = (full_o ^ om) | (1u << root) | (mid_odd ? (1u << m) : 0u);
            uint32_t tem = (full_e ^ em) | (!mid_odd ? (1u << m) : 0u);
            u64 tkey = (static_cast<u64>(tom) << 20) | tem;
            while (j > 0 && vec[j - 1].key > tkey) --j;
            if (j > 0 && vec[j - 1].key == tkey)
                dir_cycles += vec[i].val * vec[j - 1].val;
        }
    }
    return dir_cycles / 2;
}

int main(int argc, char** argv) {
    int max_n = (argc >= 2) ? std::atoi(argv[1]) : 30;
    for (int n = 1; n <= max_n; ++n) {
        u128 sym = count_undir_paths_mitm(n, 0);
        if (n >= 4 && n <= 28) {
            u128 asym = count_undir_paths_mitm(n, 2);
            if (sym != asym) {
                std::cerr << "MITM split mismatch at n=" << n << "\n";
                return 2;
            }
        }
        u128 cyc = count_undir_cycles_mitm(n);
        std::cout << n << "," << to_str(sym) << "," << to_str(cyc) << "\n";
    }
    return 0;
}
