#include <iostream>
#include <vector>
#include <cstdint>
#include <chrono>
#include <algorithm>
#include <string>
#include <unordered_map>

// Independent exact 2-burning verifier for the Helm graph H_n (|V| = 2n + 1).
// Vertices: 0..n-1 = inner cycle x_0..x_{n-1}, n..2n-1 = outer leaves w_0..w_{n-1}, 2n = center c.
// Propagation rule: each round t=1..n+1, first every unburned vertex with >= 2 burned neighbors
// burns simultaneously; then 1 currently unburned vertex is chosen as source and burned.

static inline uint32_t propagate_step(int n, uint32_t burned, bool& c_burned_flag) {
    uint32_t x_mask = (1u << n) - 1u;
    uint32_t x = burned & x_mask;
    uint32_t w = (burned >> n) & x_mask;
    bool c = (burned >> (2 * n)) & 1u;

    uint32_t new_x = x;
    int x_cnt = __builtin_popcount(x);
    bool new_c = c || (x_cnt >= 2);

    uint32_t left = ((x << 1) | (x >> (n - 1))) & x_mask;
    uint32_t right = ((x >> 1) | (x << (n - 1))) & x_mask;
    if (c) {
        new_x |= (left | right | w);
    } else {
        new_x |= (left & right) | (left & w) | (right & w);
    }
    c_burned_flag = new_c;
    return new_x | (w << n) | (uint32_t(new_c) << (2 * n));
}

// 1) Exact brute-force count (NO leaf-source lemma assumed) for small n (n <= 4).
uint64_t exact_bruteforce_rec(int n, int K, int round, uint32_t burned, uint32_t full_mask) {
    if (round == K) return (burned == full_mask) ? 1ULL : 0ULL;
    bool dummy = false;
    uint32_t prop = propagate_step(n, burned, dummy);
    if (round + 1 == K) {
        uint32_t rem = full_mask ^ prop;
        return (__builtin_popcount(rem) == 1) ? 1ULL : 0ULL;
    }
    uint32_t rem = full_mask ^ prop;
    uint64_t total = 0;
    while (rem) {
        uint32_t bit = rem & (~rem + 1u);
        rem ^= bit;
        total += exact_bruteforce_rec(n, K, round + 1, prop | bit, full_mask);
    }
    return total;
}

// 2) Exact memoized simulation DP for fixed v_star in {c, x_0} (n <= 12).
struct Key {
    uint32_t x;
    uint32_t w;
    uint8_t flags; // bit0 = c burned, bit1 = v_star picked
    bool operator==(const Key& o) const { return x == o.x && w == o.w && flags == o.flags; }
};
struct KeyHash {
    size_t operator()(const Key& k) const {
        uint64_t h = (uint64_t(k.x) << 26) ^ (uint64_t(k.w) << 2) ^ k.flags;
        h ^= (h >> 30); h *= 0xbf58476d1ce4e5b9ULL;
        h ^= (h >> 27); h *= 0x94d049bb133111ebULL;
        return size_t(h ^ (h >> 31));
    }
};

uint64_t exact_dp_for_vstar(int n, int v_star_type) {
    uint32_t x_mask = (1u << n) - 1u;
    int K = n + 1;

    std::unordered_map<Key, uint64_t, KeyHash> cur, nxt;
    cur.reserve(2048);
    cur[{0u, 0u, 0u}] = 1ULL;

    for (int t = 0; t < K; ++t) {
        nxt.clear();
        for (const auto& kv : cur) {
            uint32_t x = kv.first.x;
            uint32_t w = kv.first.w;
            bool c = kv.first.flags & 1u;
            bool vp = (kv.first.flags >> 1) & 1u;
            uint64_t cnt = kv.second;

            int x_cnt = __builtin_popcount(x);
            bool new_c = c || (x_cnt >= 2);
            uint32_t left = ((x << 1) | (x >> (n - 1))) & x_mask;
            uint32_t right = ((x >> 1) | (x << (n - 1))) & x_mask;
            uint32_t new_x = x;
            if (c) new_x |= (left | right | w);
            else new_x |= (left & right) | (left & w) | (right & w);

            if (!vp) {
                bool alive = (v_star_type == 0) ? (!new_c) : (((new_x & 1u) == 0u));
                if (alive) {
                    uint32_t nx = (v_star_type == 1) ? (new_x | 1u) : new_x;
                    bool nc = (v_star_type == 0) ? true : new_c;
                    nxt[{nx, w, uint8_t((nc ? 1u : 0u) | 2u)}] += cnt;
                }
            }
            uint32_t unpicked_w = x_mask ^ w;
            while (unpicked_w) {
                uint32_t bit = unpicked_w & (~unpicked_w + 1u);
                unpicked_w ^= bit;
                nxt[{new_x, w | bit, uint8_t((new_c ? 1u : 0u) | (vp ? 2u : 0u))}] += cnt;
            }
        }
        cur.swap(nxt);
    }

    uint64_t total = 0;
    for (const auto& kv : cur) {
        if (kv.first.x == x_mask && kv.first.w == x_mask && (kv.first.flags & 1u) && (kv.first.flags & 2u)) {
            total += kv.second;
        }
    }
    return total;
}

uint64_t factorial(int m) {
    uint64_t r = 1;
    for (int i = 2; i <= m; ++i) r *= uint64_t(i);
    return r;
}

// Closed form: C_uncol(H_n) = n * (n-3)! * (n^4 - 5n^3 + 4n^2 + 30n - 70) + corr(n)
// where corr(3)=+30, corr(4)=+16, corr(5)=0, corr(6)=-72, corr(n>=7)=0.
uint64_t closed_form_C(int n) {
    int64_t poly = int64_t(n) * (int64_t(n)*n*n*n - 5LL*n*n*n + 4LL*n*n + 30LL*n - 70LL);
    int64_t corr = 0;
    if (n == 3) corr = 30;
    else if (n == 4) corr = 16;
    else if (n == 5) corr = 0;
    else if (n == 6) corr = -72;
    int64_t val = poly * int64_t(factorial(n - 3)) + corr;
    return uint64_t(val);
}

// 3) Direct exact permutation enumeration for v_star = x_0 (n <= 7).
uint64_t exact_direct_x0_perm(int n) {
    std::vector<int> perm(n + 1);
    for (int i = 0; i <= n; ++i) perm[i] = i;
    uint32_t full = (1u << (2 * n + 1)) - 1u;
    uint64_t ok = 0;
    do {
        uint32_t burned = 0;
        bool valid = true;
        for (int t = 0; t <= n; ++t) {
            bool dummy = false;
            burned = propagate_step(n, burned, dummy);
            int s = perm[t];
            uint32_t bit = (s == n) ? 1u : (1u << (n + s));
            if (burned & bit) { valid = false; break; }
            burned |= bit;
        }
        if (valid && burned == full) ++ok;
    } while (std::next_permutation(perm.begin(), perm.end()));
    return ok;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::cout << "n,brute_force,dp_c,dp_x0,dp_total,closed_form,match_all,Q_n,elapsed_ms\n";
    bool all_ok = true;
    for (int n = 3; n <= 12; ++n) {
        auto tn0 = std::chrono::steady_clock::now();
        uint64_t bf = 0;
        if (n <= 4) {
            uint32_t full = (1u << (2 * n + 1)) - 1u;
            bf = exact_bruteforce_rec(n, n + 1, 0, 0u, full);
        }
        uint64_t dp_c = exact_dp_for_vstar(n, 0);
        uint64_t dp_x0 = exact_dp_for_vstar(n, 1);
        uint64_t dp_tot = dp_c + uint64_t(n) * dp_x0;
        uint64_t cf = closed_form_C(n);
        uint64_t Q = dp_tot / factorial(n - 3);
        bool mod_ok = (dp_tot % factorial(n - 3) == 0);
        bool m = (dp_tot == cf) && mod_ok;
        if (n <= 4) m = m && (bf == dp_tot);
        if (n <= 7) {
            uint64_t p_x0 = exact_direct_x0_perm(n);
            m = m && (p_x0 == dp_x0);
        }
        if (!m) all_ok = false;
        auto tn1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(tn1 - tn0).count();
        std::cout << n << "," << (n <= 4 ? std::to_string(bf) : "SKIP")
                  << "," << dp_c << "," << dp_x0 << "," << dp_tot
                  << "," << cf << "," << (m ? "OK" : "FAIL")
                  << "," << Q << "," << ms << "\n";
    }
    auto t1 = std::chrono::steady_clock::now();
    double total_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    std::cout << "ALL_OK=" << (all_ok ? "TRUE" : "FALSE") << " TOTAL_MS=" << total_ms << "\n";
    return all_ok ? 0 : 1;
}
