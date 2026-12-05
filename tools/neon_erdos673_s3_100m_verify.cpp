#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>

static constexpr uint32_t MAXN = 100000000;
static constexpr uint32_t SQRT_MAXN = 10000;

struct Hit {
    uint32_t n;
    uint64_t W;
    uint64_t G;
    uint32_t tau;
};

int main() {
    auto t0 = std::chrono::steady_clock::now();

    std::vector<uint16_t> spf(MAXN + 1, 0);
    for (uint32_t i = 2; i <= SQRT_MAXN; ++i) {
        if (spf[i] == 0) {
            for (uint32_t j = i * i; j <= MAXN; j += i) {
                if (spf[j] == 0) {
                    spf[j] = static_cast<uint16_t>(i);
                }
            }
        }
    }

    int num_threads = omp_get_max_threads();
    std::vector<std::vector<Hit>> thread_hits(num_threads);
    thread_hits[0].push_back({1, 0, 0, 1});

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        auto& local_hits = thread_hits[tid];
        uint32_t divs[1024];
        uint32_t primes[16];
        uint8_t exps[16];

        #pragma omp for schedule(dynamic, 65536)
        for (uint32_t n = 2; n <= MAXN; ++n) {
            if (spf[n] == 0) continue;

            uint32_t x = n;
            int nfac = 0;
            while (x > 1) {
                uint32_t p = spf[x];
                if (p == 0) p = x;
                uint8_t e = 0;
                while (x % p == 0) {
                    x /= p;
                    ++e;
                }
                primes[nfac] = p;
                exps[nfac] = e;
                ++nfac;
            }

            if (nfac == 1) {
                uint32_t p = primes[0];
                uint8_t e = exps[0];
                if (e % p == 0) {
                    uint64_t G = e / p;
                    local_hits.push_back({n, G * static_cast<uint64_t>(n), G, static_cast<uint32_t>(e + 1)});
                }
                continue;
            }

            if (nfac == 2 && exps[0] == 1 && exps[1] == 1) {
                continue;
            }

            int cnt = 1;
            divs[0] = 1;
            for (int f = 0; f < nfac; ++f) {
                uint32_t p = primes[f];
                uint8_t e = exps[f];
                int prev_cnt = cnt;
                uint32_t pk = 1;
                for (uint8_t k = 1; k <= e; ++k) {
                    pk *= p;
                    for (int idx = 0; idx < prev_cnt; ++idx) {
                        divs[cnt++] = divs[idx] * pk;
                    }
                }
            }

            std::sort(divs, divs + cnt);

            uint64_t W = 0;
            int i = 0, j = cnt - 2;
            while (i < j) {
                W += 2ULL * static_cast<uint64_t>(divs[i]) * static_cast<uint64_t>(divs[j]);
                ++i;
                --j;
            }
            if (i == j) {
                W += static_cast<uint64_t>(divs[i]) * static_cast<uint64_t>(divs[i]);
            }

            if (W % n == 0) {
                local_hits.push_back({n, W, W / n, static_cast<uint32_t>(cnt)});
            }
        }
    }

    std::vector<Hit> all_hits;
    for (auto& v : thread_hits) {
        all_hits.insert(all_hits.end(), v.begin(), v.end());
    }
    std::sort(all_hits.begin(), all_hits.end(), [](const Hit& a, const Hit& b) {
        return a.n < b.n;
    });

    auto t1 = std::chrono::steady_clock::now();
    std::fprintf(stderr, "Total %.2f s, hits=%zu\n",
                 std::chrono::duration<double>(t1 - t0).count(), all_hits.size());
    for (size_t k = 0; k < all_hits.size(); ++k) {
        const auto& h = all_hits[k];
        std::printf("%zu\t%u\t%llu\t%llu\t%u\n", k + 1, h.n,
                    static_cast<unsigned long long>(h.G),
                    static_cast<unsigned long long>(h.W), h.tau);
    }
    return 0;
}
