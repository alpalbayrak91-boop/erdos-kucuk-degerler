// Erdos Problem #648 / OEIS A391751 Dual-Method Exact Engine (N <= 2^27)
// Work Item: FLEX-202612021346-25C9A2 | Referee: mulayimabi98 (COI=0)
// Method 1: Eratosthenes GPF Sieve + Reversed-Prime-Rank Max-Fenwick BIT
// Method 2: Linear Euler SPF Sieve + Patience-Sorting tails[] Binary Search
// Compile: g++ -O3 -std=c++17 -Wall -Wextra erdos648_a391751_n27_dual_engine.cpp -o erdos648_n27

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <chrono>

struct RunResult {
    std::vector<uint32_t> records;
    std::vector<uint32_t> record_gpf;
    double total_s;
};

static RunResult run_fenwick(uint32_t N) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<uint32_t> rank_gpf(N + 1, 0);
    std::vector<uint32_t> primes;
    primes.reserve(N / 10);
    primes.push_back(0);
    for (uint32_t i = 2; i <= N; ++i) {
        if (rank_gpf[i] == 0) {
            uint32_t r = static_cast<uint32_t>(primes.size());
            primes.push_back(i);
            for (uint32_t j = i; j <= N; j += i) rank_gpf[j] = r;
        }
    }
    const uint32_t P = static_cast<uint32_t>(primes.size()) - 1;
    std::vector<uint16_t> bit(P + 1, 0);
    auto bit_query = [&](uint32_t idx) -> uint16_t {
        uint16_t res = 0;
        for (; idx > 0; idx -= idx & -idx) if (bit[idx] > res) res = bit[idx];
        return res;
    };
    auto bit_update = [&](uint32_t idx, uint16_t val) {
        for (; idx <= P; idx += idx & -idx) if (val > bit[idx]) bit[idx] = val;
    };
    RunResult out;
    out.records.reserve(8192);
    out.record_gpf.reserve(8192);
    uint16_t best_len = 0;
    for (uint32_t m = 2; m <= N; ++m) {
        uint32_t r = rank_gpf[m];
        uint32_t idx = P - r + 1;
        uint16_t dp_m = static_cast<uint16_t>(1 + bit_query(idx - 1));
        bit_update(idx, dp_m);
        if (dp_m > best_len) {
            best_len = dp_m;
            if (m >= 4) {
                out.records.push_back(m);
                out.record_gpf.push_back(primes[r]);
            }
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    out.total_s = std::chrono::duration<double>(t1 - t0).count();
    return out;
}

static RunResult run_patience(uint32_t N) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<uint32_t> gpf(N + 1, 0);
    std::vector<uint32_t> primes;
    primes.reserve(N / 10);
    for (uint32_t i = 2; i <= N; ++i) {
        if (gpf[i] == 0) {
            gpf[i] = i;
            primes.push_back(i);
        }
        for (uint32_t p : primes) {
            uint64_t v = static_cast<uint64_t>(i) * p;
            if (v > N) break;
            gpf[static_cast<uint32_t>(v)] = gpf[i];
            if (i % p == 0) break;
        }
    }
    std::vector<uint32_t> tails;
    tails.reserve(8192);
    tails.push_back(UINT32_MAX);
    RunResult out;
    out.records.reserve(8192);
    out.record_gpf.reserve(8192);
    for (uint32_t m = 2; m <= N; ++m) {
        uint32_t p = gpf[m];
        size_t lo = 0, hi = tails.size() - 1;
        while (lo < hi) {
            size_t mid = lo + (hi - lo + 1) / 2;
            if (tails[mid] > p) lo = mid;
            else hi = mid - 1;
        }
        size_t dp_m = lo + 1;
        if (dp_m == tails.size()) {
            tails.push_back(p);
            if (m >= 4) {
                out.records.push_back(m);
                out.record_gpf.push_back(p);
            }
        } else if (p > tails[dp_m]) {
            tails[dp_m] = p;
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    out.total_s = std::chrono::duration<double>(t1 - t0).count();
    return out;
}

int main(int argc, char** argv) {
    int max_k = (argc >= 2) ? std::atoi(argv[1]) : 27;
    const uint32_t N = 1u << max_k;
    RunResult r1 = run_fenwick(N);
    RunResult r2 = run_patience(N);
    if (r1.records != r2.records || r1.record_gpf != r2.record_gpf) {
        std::fprintf(stderr, "MISMATCH between Fenwick-BIT and Patience-Sorting!\n");
        return 1;
    }
    uint32_t cofactor_viol = 0;
    for (size_t i = 0; i < r1.records.size(); ++i) {
        uint64_t g_val = static_cast<uint64_t>(i + 2);
        uint64_t m = r1.records[i];
        uint64_t pm = r1.record_gpf[i];
        if ((g_val - 1) * (pm + 1) >= m) ++cofactor_viol;
    }
    std::printf("EXACT_DUAL_MATCH k=%d N=%u records=%zu fenwick_s=%.3f patience_s=%.3f cofactor_viol=%u\n",
                max_k, N, r1.records.size(), r1.total_s, r2.total_s, cofactor_viol);
    return cofactor_viol == 0 ? 0 : 2;
}
