// Self-contained C++17 64-bit odd-only bitset multiplicity sieve for Erdos Problem 11.
// License: MIT. Zero external dependencies, zero ASCII-36 characters.
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    int64_t limit_x = 100000000LL;
    if (argc >= 2) {
        limit_x = std::stoll(argv[1]);
    }
    if (limit_x < 10) {
        std::cerr << "Expected limit_x >= 10\n";
        return 1;
    }

    const auto t0 = std::chrono::steady_clock::now();
    const int64_t n_odd = (limit_x + 1) / 2;
    std::vector<uint64_t> sqf((n_odd + 63) / 64, ~0ULL);

    const int64_t lim_p = static_cast<int64_t>(std::sqrt(static_cast<double>(limit_x)));
    std::vector<uint8_t> is_prime(lim_p + 1, 1);
    for (int64_t p = 3; p * p <= lim_p; p += 2) {
        if (is_prime[p]) {
            for (int64_t q = p * p; q <= lim_p; q += 2 * p) {
                is_prime[q] = 0;
            }
        }
    }
    for (int64_t p = 3; p <= lim_p; p += 2) {
        if (!is_prime[p]) continue;
        const int64_t p2 = p * p;
        for (int64_t idx = (p2 - 1) >> 1; idx < n_odd; idx += p2) {
            sqf[idx >> 6] &= ~(1ULL << (idx & 63));
        }
    }

    auto get_odd_sqf = [&](int64_t odd_val) -> int {
        const int64_t idx = odd_val >> 1;
        return static_cast<int>((sqf[idx >> 6] >> (idx & 63)) & 1ULL);
    };
    auto get_even_sqf = [&](int64_t even_val) -> int {
        if ((even_val & 3LL) != 2LL) return 0;
        return get_odd_sqf(even_val >> 1);
    };

    int64_t odd_cnt = 0;
    int64_t sum_r0 = 0;
    int64_t sum_r1 = 0;
    int64_t exc_0 = 0;
    int64_t exc_1 = 0;
    int64_t r0_le5_cnt = 0, r0_le5_max = 0;
    int64_t r1_le5_cnt = 0, r1_le5_max = 0;
    std::vector<int64_t> min_n_r1(64, 0), max_n_r1(64, 0);
    std::vector<int64_t> min_n_r0(64, 0), max_n_r0(64, 0);

    for (int64_t n = 3; n <= limit_x; n += 2) {
        ++odd_cnt;
        int c1 = 0;
        for (int64_t p2 = 2; p2 < n; p2 <<= 1) {
            c1 += get_odd_sqf(n - p2);
        }
        const int c0 = c1 + get_even_sqf(n - 1);
        sum_r0 += c0;
        sum_r1 += c1;
        if (c0 == 0) ++exc_0;
        if (c1 == 0) ++exc_1;
        if (c0 <= 5) { ++r0_le5_cnt; r0_le5_max = n; }
        if (c1 <= 5) { ++r1_le5_cnt; r1_le5_max = n; }
        if (c1 < 64) {
            if (min_n_r1[c1] == 0) min_n_r1[c1] = n;
            max_n_r1[c1] = n;
        }
        if (c0 < 64) {
            if (min_n_r0[c0] == 0) min_n_r0[c0] = n;
            max_n_r0[c0] = n;
        }
    }

    const auto t1 = std::chrono::steady_clock::now();
    const double elapsed = std::chrono::duration<double>(t1 - t0).count();

    std::cout << std::fixed << std::setprecision(6);
    std::cout << "{\n"
              << "  \"limit_x\": " << limit_x << ",\n"
              << "  \"odd_cnt\": " << odd_cnt << ",\n"
              << "  \"exc_0\": " << exc_0 << ",\n"
              << "  \"exc_1\": " << exc_1 << ",\n"
              << "  \"sum_r0\": " << sum_r0 << ",\n"
              << "  \"sum_r1\": " << sum_r1 << ",\n"
              << "  \"avg_r0\": " << static_cast<double>(sum_r0) / static_cast<double>(odd_cnt) << ",\n"
              << "  \"avg_r1\": " << static_cast<double>(sum_r1) / static_cast<double>(odd_cnt) << ",\n"
              << "  \"r0_le5_cnt\": " << r0_le5_cnt << ",\n"
              << "  \"r0_le5_max\": " << r0_le5_max << ",\n"
              << "  \"r1_le5_cnt\": " << r1_le5_cnt << ",\n"
              << "  \"r1_le5_max\": " << r1_le5_max << ",\n"
              << "  \"elapsed_sec\": " << elapsed << "\n"
              << "}\n";
    return (exc_0 == 0 && exc_1 == 0) ? 0 : 2;
}
