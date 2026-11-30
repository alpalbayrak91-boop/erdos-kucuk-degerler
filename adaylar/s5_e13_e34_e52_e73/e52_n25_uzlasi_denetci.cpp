// IS-OEIS-52-N23-UZLASI: Bounds-checked exact n=1..25 enumeration & Carbon n=23
// 512-bit prod_mask[8] overflow (23*23 = 529 >= 512) forensic root-cause verifier.
// Zero-cost (0.0000 USD), zero chr(36), deterministic OpenMP C++17.

#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <vector>

static constexpr int MAX_SUPP_N = 26;
static constexpr int SUM_WORDS = 1;   // max sum <= 52 < 64
static constexpr int PROD_WORDS = 12; // 12 * 64 = 768 > 26 * 26 = 676
static_assert(PROD_WORDS * 64 > MAX_SUPP_N * MAX_SUPP_N, "PROD_WORDS too small");

struct SafeState52 {
    uint64_t sum_mask;
    std::array<uint64_t, PROD_WORDS> prod_mask;
    std::array<uint8_t, MAX_SUPP_N> elems;
    int sz;
};

struct LocalBuckets {
    std::array<uint64_t, MAX_SUPP_N + 1> gt{};
    std::array<uint64_t, MAX_SUPP_N + 1> eq{};
    std::array<uint64_t, MAX_SUPP_N + 1> lt{};
    // Forensic boundary buckets at max(A) == 23 for non-singleton subsets (|A| >= 2):
    uint64_t n23_nonsing_diff_plus1 = 0; // |AA| - |A+A| == 1
    uint64_t n23_nonsing_diff_zero  = 0; // |AA| - |A+A| == 0
    // Simulated 512-bit (w < 8) truncated counts at max(A) == 23:
    uint64_t n23_trunc512_gt = 0;
    uint64_t n23_trunc512_eq = 0;
    uint64_t n23_trunc512_lt = 0;
};

static void dfs_exact(int cur_x, int max_n, const SafeState52& st, LocalBuckets& out) {
    for (int x = cur_x; x <= max_n; ++x) {
        SafeState52 nst = st;
        nst.elems[static_cast<size_t>(nst.sz)] = static_cast<uint8_t>(x);
        nst.sz++;
        for (int i = 0; i < nst.sz; ++i) {
            int y = static_cast<int>(nst.elems[static_cast<size_t>(i)]);
            int s = x + y;
            nst.sum_mask |= (1ULL << s);
            int p = x * y;
            nst.prod_mask[static_cast<size_t>(p >> 6)] |= (1ULL << (p & 63));
        }
        int ls = __builtin_popcountll(nst.sum_mask);
        int lp_full = 0;
        for (int w = 0; w < PROD_WORDS; ++w) {
            lp_full += __builtin_popcountll(nst.prod_mask[static_cast<size_t>(w)]);
        }
        if (lp_full > ls) out.gt[static_cast<size_t>(x)]++;
        else if (lp_full == ls) out.eq[static_cast<size_t>(x)]++;
        else out.lt[static_cast<size_t>(x)]++;

        if (x == 23 && nst.sz >= 2) {
            int diff = lp_full - ls;
            if (diff == 1) out.n23_nonsing_diff_plus1++;
            else if (diff == 0) out.n23_nonsing_diff_zero++;

            int lp_512 = 0;
            for (int w = 0; w < 8; ++w) {
                lp_512 += __builtin_popcountll(nst.prod_mask[static_cast<size_t>(w)]);
            }
            if (lp_512 > ls) out.n23_trunc512_gt++;
            else if (lp_512 == ls) out.n23_trunc512_eq++;
            else out.n23_trunc512_lt++;
        }

        if (x < max_n) {
            dfs_exact(x + 1, max_n, nst, out);
        }
    }
}

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? std::atoi(argv[1]) : 25;
    if (max_n < 1 || max_n > MAX_SUPP_N) {
        std::fprintf(stderr, "Invalid max_n=%d\n", max_n);
        return 1;
    }
    auto t0 = std::chrono::steady_clock::now();

    int K = (max_n >= 10) ? 10 : max_n;
    int split = max_n - K;
    LocalBuckets total{};

    // Parallelize over all 2^K masks on {1..K}, then run exact DFS on {K+1..max_n}
    #pragma omp parallel
    {
        LocalBuckets loc{};
        #pragma omp for schedule(dynamic, 1)
        for (int mask = 0; mask < (1 << K); ++mask) {
            SafeState52 st{};
            st.sum_mask = 0;
            st.prod_mask.fill(0);
            st.elems.fill(0);
            st.sz = 0;
            int top_elem = 0;
            for (int b = 0; b < K; ++b) {
                if ((mask >> b) & 1) {
                    int x = b + 1;
                    top_elem = x;
                    st.elems[static_cast<size_t>(st.sz)] = static_cast<uint8_t>(x);
                    st.sz++;
                    for (int i = 0; i < st.sz; ++i) {
                        int y = static_cast<int>(st.elems[static_cast<size_t>(i)]);
                        int s = x + y;
                        st.sum_mask |= (1ULL << s);
                        int p = x * y;
                        st.prod_mask[static_cast<size_t>(p >> 6)] |= (1ULL << (p & 63));
                    }
                }
            }
            if (top_elem > 0) {
                int ls = __builtin_popcountll(st.sum_mask);
                int lp = 0;
                for (int w = 0; w < PROD_WORDS; ++w) {
                    lp += __builtin_popcountll(st.prod_mask[static_cast<size_t>(w)]);
                }
                if (lp > ls) loc.gt[static_cast<size_t>(top_elem)]++;
                else if (lp == ls) loc.eq[static_cast<size_t>(top_elem)]++;
                else loc.lt[static_cast<size_t>(top_elem)]++;
            }
            if (K < max_n) {
                dfs_exact(K + 1, max_n, st, loc);
            }
        }
        #pragma omp critical
        {
            for (int n = 1; n <= max_n; ++n) {
                total.gt[static_cast<size_t>(n)] += loc.gt[static_cast<size_t>(n)];
                total.eq[static_cast<size_t>(n)] += loc.eq[static_cast<size_t>(n)];
                total.lt[static_cast<size_t>(n)] += loc.lt[static_cast<size_t>(n)];
            }
            total.n23_nonsing_diff_plus1 += loc.n23_nonsing_diff_plus1;
            total.n23_nonsing_diff_zero  += loc.n23_nonsing_diff_zero;
            total.n23_trunc512_gt += loc.n23_trunc512_gt;
            total.n23_trunc512_eq += loc.n23_trunc512_eq;
            total.n23_trunc512_lt += loc.n23_trunc512_lt;
        }
    }
    (void)split;

    std::vector<uint64_t> c_gt(max_n + 1, 0), c_eq(max_n + 1, 0), c_lt(max_n + 1, 0);
    for (int n = 1; n <= max_n; ++n) {
        c_gt[n] = c_gt[n - 1] + total.gt[static_cast<size_t>(n)];
        c_eq[n] = c_eq[n - 1] + total.eq[static_cast<size_t>(n)];
        c_lt[n] = c_lt[n - 1] + total.lt[static_cast<size_t>(n)];
        uint64_t exp_sum = (1ULL << n) - 1ULL;
        if (c_gt[n] + c_eq[n] + c_lt[n] != exp_sum) {
            std::fprintf(stderr, "Conservation failure at n=%d\n", n);
            return 2;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();

    std::printf("elapsed_sec=%.4f max_n=%d\n", elapsed, max_n);
    for (int n = 1; n <= max_n; ++n) {
        std::printf("n=%2d |AA|>|A+A|=%10llu |AA|=|A+A|=%8llu |A+A|>|AA|=%8llu sum=%10llu\n",
                    n,
                    static_cast<unsigned long long>(c_gt[n]),
                    static_cast<unsigned long long>(c_eq[n]),
                    static_cast<unsigned long long>(c_lt[n]),
                    static_cast<unsigned long long>(c_gt[n] + c_eq[n] + c_lt[n]));
    }
    if (max_n >= 23) {
        uint64_t sim_carbon_gt = c_gt[22] + total.n23_trunc512_gt;
        uint64_t sim_carbon_eq = c_eq[22] + 1ULL + total.n23_trunc512_eq; // +1 for singleton {23}
        uint64_t sim_carbon_lt = c_lt[22] + total.n23_trunc512_lt;
        std::printf("FORENSIC_N23_BOUNDARY: C_plus1=%llu C_zero_nonsing=%llu\n",
                    static_cast<unsigned long long>(total.n23_nonsing_diff_plus1),
                    static_cast<unsigned long long>(total.n23_nonsing_diff_zero));
        std::printf("FORENSIC_N23_TRUNC512: gt=%llu eq=%llu lt=%llu (Carbon reported: 8348351, 30817, 9439)\n",
                    static_cast<unsigned long long>(sim_carbon_gt),
                    static_cast<unsigned long long>(sim_carbon_eq),
                    static_cast<unsigned long long>(sim_carbon_lt));
        if (sim_carbon_gt != 8348351ULL || sim_carbon_eq != 30817ULL || sim_carbon_lt != 9439ULL) {
            std::fprintf(stderr, "Mismatch with Carbon forensic reproduction!\n");
            return 3;
        }
    }
    return 0;
}
