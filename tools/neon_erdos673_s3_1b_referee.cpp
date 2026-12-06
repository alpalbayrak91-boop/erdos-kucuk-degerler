// Clean-room Neon C++17 lossless-pruned exact exhaustive scanner for Erdos #673 / A227993
// Package: PAKET-K4-ERDOS673-NEON-S3-20261205 | Account: keremp309
//
// Formally proven lossless pruning rules (see formal/Erdos673GeneralHeightAndSmoothness.lean):
//   (R1) n = 1: G(1) = 0 in Z.
//   (R2) n = p^e (p prime): G(p^e) = e/p in Z iff p | e.
//   (R3) Large prime leaf: if n = m * p with p prime, p > m >= 1, then
//        W(m*p) = 2*p*W(m) + m^2 == m^2 != 0 (mod p), so G(m*p) is NEVER integer.
//        Consequently every hit n <= N is floor(sqrt(N))-smooth (p^2 <= n).
//   (R4) Non-interleaved large prime power: if n = m * p^e with p > m, then p | e is necessary.
//   (R5) Arbitrary two-prime single-multiplicity n = q * p^b (p, q distinct primes):
//        exact O(1) unified height-r formula (p^r < q < p^{r+1}, r >= 0).
//   (R6) All remaining composites: stack-allocated sorted divisor generation +
//        exact __uint128_t half-symmetry W(n) % n == 0.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using u128 = unsigned __int128;

struct Hit {
    u64 n;
    u64 g;
    u32 tau;
};

static inline u64 isqrt_u64(u64 x) {
    u64 r = (u64)std::sqrt((long double)x);
    while ((u128)(r + 1) * (r + 1) <= x) ++r;
    while ((u128)r * r > x) --r;
    return r;
}

static inline bool check_qp_pow(u64 q, u64 p, u32 b, u64& g_out) {
    u32 r = 0;
    u64 pr = 1;
    while (pr <= q / p) {
        pr *= p;
        ++r;
    }
    if (b < r) {
        return false;
    }
    u128 pr1 = (u128)pr * p;
    u128 p2r1 = pr1 * pr;
    u128 num = (u128)(2 * r) * q * pr + p2r1 + (u128)(b - r) * (p2r1 + (u128)q * q);
    u128 den = (u128)q * pr1;
    if (num % den == 0) {
        g_out = (u64)(num / den);
        return true;
    }
    return false;
}

static inline void check_general(
    u64 n, const u32* ps, const u32* es, int nf,
    u64* divs, std::vector<Hit>& out
) {
    int tau = 1;
    divs[0] = 1;
    for (int i = 0; i < nf; ++i) {
        u64 p = ps[i];
        u32 e = es[i];
        int sz = tau;
        u64 pk = 1;
        for (u32 k = 1; k <= e; ++k) {
            pk *= p;
            for (int j = 0; j < sz; ++j) {
                divs[tau++] = divs[j] * pk;
            }
        }
    }
    std::sort(divs, divs + tau);
    int m = tau - 1;
    int half = m >> 1;
    u128 w = 0;
    for (int i = 0; i < half; ++i) {
        w += (u128)divs[i] * (u128)(n / divs[i + 1]);
    }
    w <<= 1;
    if (m & 1) {
        u128 mid = divs[half];
        w += mid * mid;
    }
    if (w % (u128)n == 0) {
        out.push_back({n, (u64)(w / (u128)n), (u32)tau});
    }
}

int main(int argc, char** argv) {
    u64 N = (argc > 1) ? std::stoull(argv[1]) : 1000000000ull;
    auto t0 = std::chrono::steady_clock::now();

    u32 plim = (u32)isqrt_u64(N);
    std::vector<uint8_t> is_comp(plim + 1, 0);
    std::vector<u32> primes;
    for (u32 i = 2; (u64)i * i <= plim; ++i) {
        if (!is_comp[i]) {
            for (u32 j = i * i; j <= plim; j += i) is_comp[j] = 1;
        }
    }
    for (u32 i = 2; i <= plim; ++i) if (!is_comp[i]) primes.push_back(i);

    std::vector<Hit> hits;
    hits.push_back({1, 0, 1});

    for (u32 p : primes) {
        u64 val = 1;
        bool ok = true;
        for (u32 k = 0; k < p; ++k) {
            if (val > N / p) { ok = false; break; }
            val *= p;
        }
        if (!ok) break;
        u64 step = val;
        u32 mult = 1;
        while (true) {
            hits.push_back({val, mult, mult * p + 1});
            if (val > N / step) break;
            val *= step;
            ++mult;
        }
    }

    struct Task {
        u32 p0, e0;
        u64 cur;
        size_t next_idx;
        bool has_p1;
        u32 p1, e1;
    };
    std::vector<Task> tasks;
    for (size_t i0 = 0; i0 < primes.size(); ++i0) {
        u64 p0 = primes[i0];
        if ((u128)p0 * p0 * p0 > N) break;
        u64 v0 = p0;
        u32 e0 = 1;
        while (v0 <= N / p0) {
            if (i0 < 8) {
                u64 rem = N / v0;
                u64 cut = std::max(v0, isqrt_u64(rem));
                if (cut > rem) cut = rem;
                for (size_t i1 = i0 + 1; i1 < primes.size(); ++i1) {
                    u64 p1 = primes[i1];
                    if (p1 > cut) break;
                    u64 v1 = v0 * p1;
                    u32 e1 = 1;
                    while (true) {
                        tasks.push_back({(u32)p0, e0, v1, i1 + 1, true, (u32)p1, e1});
                        if (v1 > N / p1) break;
                        v1 *= p1;
                        ++e1;
                    }
                }
            } else {
                tasks.push_back({(u32)p0, e0, v0, i0 + 1, false, 0, 0});
            }
            if (v0 > N / p0) break;
            v0 *= p0;
            ++e0;
        }
    }

    int nthreads = omp_get_max_threads();
    std::vector<std::vector<Hit>> local_hits(nthreads);
    u64 total_qp = 0, total_gen = 0, total_pruned_r4 = 0;

    #pragma omp parallel reduction(+:total_qp,total_gen,total_pruned_r4)
    {
        int tid = omp_get_thread_num();
        auto& lh = local_hits[tid];
        u64 divs[4096];
        u32 ps[16], es[16];

        auto eval_node = [&](u64 cur, u64 prev_cur, int nf) {
            u32 plast = ps[nf - 1];
            u32 elast = es[nf - 1];
            if (plast > prev_cur && (elast % plast != 0)) {
                ++total_pruned_r4;
                return;
            }
            if (nf == 2) {
                if (es[0] == 1 && es[1] == 1) return;
                if (es[0] == 1) {
                    ++total_qp;
                    u64 g = 0;
                    if (check_qp_pow(ps[0], ps[1], es[1], g))
                        lh.push_back({cur, g, 2 * (es[1] + 1)});
                    return;
                }
                if (es[1] == 1) {
                    ++total_qp;
                    u64 g = 0;
                    if (check_qp_pow(ps[1], ps[0], es[0], g))
                        lh.push_back({cur, g, 2 * (es[0] + 1)});
                    return;
                }
            }
            ++total_gen;
            check_general(cur, ps, es, nf, divs, lh);
        };

        auto dfs = [&](auto&& self, size_t idx, u64 cur, int nf) -> void {
            u64 rem = N / cur;
            u64 sq = isqrt_u64(rem);
            u64 cut = (cur > sq) ? cur : sq;
            if (cut > rem) cut = rem;

            for (size_t i = idx; i < primes.size(); ++i) {
                u64 p = primes[i];
                if (p > cut) break;
                u64 nxt = cur * p;
                u32 e = 1;
                while (true) {
                    ps[nf] = (u32)p;
                    es[nf] = e;
                    eval_node(nxt, cur, nf + 1);
                    if (nxt <= N / p) {
                        if (i + 1 < primes.size() && primes[i + 1] <= N / nxt) {
                            self(self, i + 1, nxt, nf + 1);
                        }
                        nxt *= p;
                        ++e;
                    } else {
                        break;
                    }
                }
            }
        };

        #pragma omp for schedule(dynamic, 64)
        for (size_t t = 0; t < tasks.size(); ++t) {
            const auto& tk = tasks[t];
            ps[0] = tk.p0; es[0] = tk.e0;
            if (tk.has_p1) {
                ps[1] = tk.p1; es[1] = tk.e1;
                u64 prev = tk.cur;
                for (u32 k = 0; k < tk.e1; ++k) prev /= tk.p1;
                eval_node(tk.cur, prev, 2);
                dfs(dfs, tk.next_idx, tk.cur, 2);
            } else {
                dfs(dfs, tk.next_idx, tk.cur, 1);
            }
        }
    }

    for (auto& lh : local_hits) hits.insert(hits.end(), lh.begin(), lh.end());
    std::sort(hits.begin(), hits.end(), [](const Hit& a, const Hit& b) { return a.n < b.n; });
    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cerr << "[SMOOTH-PRUNED-DFS] N=" << N << " sqrtN=" << plim
              << " primes=" << primes.size() << " tasks=" << tasks.size()
              << " qp=" << total_qp << " gen=" << total_gen
              << " pruned_r4=" << total_pruned_r4
              << " time=" << dt << "s hits=" << hits.size() << "\n";
    for (size_t i = 0; i < hits.size(); ++i) {
        std::cout << (i + 1) << " " << hits[i].n << " " << hits[i].g << " " << hits[i].tau << "\n";
    }
    return 0;
}
