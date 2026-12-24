#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cmath>
#include <chrono>

using u128 = unsigned __int128;

static inline int popcount128(u128 x) {
    uint64_t lo = (uint64_t)x;
    uint64_t hi = (uint64_t)(x >> 64);
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
}

static inline int bitlen128(u128 x) {
    uint64_t hi = (uint64_t)(x >> 64);
    if (hi) return 64 + (64 - __builtin_clzll(hi));
    uint64_t lo = (uint64_t)x;
    if (lo) return 64 - __builtin_clzll(lo);
    return 0;
}

struct Solver361 {
    int n, half_n;
    u128 full_mask;
    int best_card;
    std::vector<int> best_set;
    std::vector<int> cur;

    void try_seed(const std::vector<int>& order) {
        u128 m = (u128)1;
        std::vector<int> chosen;
        for (int x : order) {
            if (x >= 1 && x <= half_n && !((m >> (n - x)) & 1)) {
                m = (m | (m << x)) & full_mask;
                chosen.push_back(x);
            }
        }
        if ((int)chosen.size() > best_card) {
            best_card = (int)chosen.size();
            best_set = chosen;
            std::sort(best_set.begin(), best_set.end());
        }
    }

    void dfs(int k, int cnt, u128 mask) {
        if (k <= 0) {
            if (cnt > best_card) {
                best_card = cnt;
                best_set = cur;
                std::sort(best_set.begin(), best_set.end());
            }
            return;
        }
        u128 win = (mask >> (n - k)) & (((u128)1 << k) - 1);
        if (win == 0) {
            if (mask > 1) {
                int max_s = bitlen128(mask) - 1;
                int t_rem = n - max_s;
                int pairs = (t_rem <= 2 * k - 1) ? ((2 * k - t_rem + 1) / 2) : 0;
                if (cnt + k - pairs <= best_card) return;
                if (max_s + (k * (k + 1)) / 2 < n) {
                    if (cnt + k > best_card) {
                        best_card = cnt + k;
                        best_set = cur;
                        for (int i = 1; i <= k; ++i) best_set.push_back(i);
                        std::sort(best_set.begin(), best_set.end());
                    }
                    return;
                }
            } else {
                if (cnt + k <= best_card) return;
                if ((k * (k + 1)) / 2 < n) {
                    if (cnt + k > best_card) {
                        best_card = cnt + k;
                        best_set = cur;
                        for (int i = 1; i <= k; ++i) best_set.push_back(i);
                        std::sort(best_set.begin(), best_set.end());
                    }
                    return;
                }
            }
        } else {
            if (cnt + (k - popcount128(win)) <= best_card) return;
        }

        if (!((mask >> (n - k)) & 1)) {
            cur.push_back(k);
            dfs(k - 1, cnt + 1, (mask | (mask << k)) & full_mask);
            cur.pop_back();
        }
        dfs(k - 1, cnt, mask);
    }

    int solve(int target_n) {
        n = target_n;
        half_n = n / 2;
        if (half_n == 0) {
            best_card = 0;
            best_set.clear();
            return 0;
        }
        full_mask = ((u128)1 << (n + 1)) - 1;
        best_card = 0;
        best_set.clear();
        cur.clear();

        std::vector<int> desc;
        for (int x = half_n; x >= 1; --x) desc.push_back(x);
        try_seed(desc);
        for (int d = 2; d <= std::min(half_n, 7); ++d) {
            if (n % d != 0) {
                std::vector<int> ord;
                for (int x = half_n; x >= 1; --x) if (x % d == 0) ord.push_back(x);
                for (int x = half_n; x >= 1; --x) if (x % d != 0) ord.push_back(x);
                try_seed(ord);
            }
        }
        dfs(half_n, 0, (u128)1);

        u128 chk = 1;
        for (int x : best_set) {
            if (x < 1 || x > half_n) { std::cerr << "BAD RANGE\n"; exit(2); }
            chk = (chk | (chk << x)) & full_mask;
        }
        if ((chk >> n) & 1) { std::cerr << "WITNESS SUMS TO N\n"; exit(3); }
        return best_card;
    }
};

static int closed_form_3regime(int n) {
    int half_n = n / 2;
    int u_opt = (n >= 4) ? (half_n - (n / 3) + 1) : ((half_n >= 1) ? 1 : 0);
    int k_tri = 0;
    while (k_tri + 1 <= half_n && (k_tri + 1) * (k_tri + 2) / 2 < n) k_tri++;
    int odd_ev = (n % 2 == 1) ? (n / 4) : 0;
    return std::max({u_opt, k_tri, odd_ev});
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    Solver361 s;
    std::vector<int> seq;
    int matches_3regime = 0;
    for (int n = 1; n <= 90; ++n) {
        int val = s.solve(n);
        seq.push_back(val);
        int cf = closed_form_3regime(n);
        if (val == cf) matches_3regime++;
        else std::cerr << "MISMATCH 3-REGIME at n=" << n << ": exact=" << val << " cf=" << cf << "\n";
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "a(1..90)=";
    for (int i = 0; i < 90; ++i) {
        if (i) std::cout << ",";
        std::cout << seq[i];
    }
    std::cout << "\n";
    std::cout << "3regime_matches=" << matches_3regime << "/90 elapsed_sec=" << sec << "\n";
    return 0;
}
