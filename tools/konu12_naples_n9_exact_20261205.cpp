#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>

struct Stats {
    uint64_t total = 0;
    uint64_t E = 0;
    uint64_t B = 0;
    uint64_t G = 0;
    uint64_t conservation_violations = 0;
    uint64_t linf_improved = 0;
    int max_pen1 = 0;
};

static inline void eval_pf(int n, const uint8_t* a, Stats& st) {
    st.total++;
    const uint32_t full_mask = (1u << n) - 1u;

    uint32_t occ1 = 0;
    int back1 = 0;
    int disp1 = 0;
    int linf1 = 0;
    for (int i = 0; i < n; ++i) {
        int pref = a[i];
        int pos;
        if (!((occ1 >> pref) & 1u)) {
            pos = pref;
        } else if (pref > 0 && !((occ1 >> (pref - 1)) & 1u)) {
            pos = pref - 1;
            back1++;
        } else {
            uint32_t free_ge = (~occ1) & full_mask & (~((1u << pref) - 1u));
            pos = __builtin_ctz(free_ge);
        }
        occ1 |= (1u << pos);
        int d = (pos >= pref) ? (pos - pref) : (pref - pos);
        disp1 += d;
        if (d > linf1) linf1 = d;
    }

    if (back1 == 0) {
        st.E++;
        return;
    }

    st.B++;
    uint32_t occ0 = 0;
    int disp0 = 0;
    int linf0 = 0;
    for (int i = 0; i < n; ++i) {
        int pref = a[i];
        uint32_t free_ge = (~occ0) & full_mask & (~((1u << pref) - 1u));
        int pos = __builtin_ctz(free_ge);
        occ0 |= (1u << pos);
        int d = pos - pref;
        disp0 += d;
        if (d > linf0) linf0 = d;
    }

    int pen = disp1 - disp0;
    if (pen != 2 * back1) st.conservation_violations++;
    if (pen < 0) st.G++;
    if (pen > st.max_pen1) st.max_pen1 = pen;
    if (linf1 < linf0) st.linf_improved++;
}

static Stats run_n(int n, int num_threads) {
    if (n == 1) {
        Stats st;
        uint8_t a[1] = {0};
        eval_pf(1, a, st);
        return st;
    }
    const int mod = n + 1;
    const uint32_t ring_mask = (1u << mod) - 1u;

    int first_choices = mod;
    std::vector<Stats> part(num_threads);
    std::vector<std::thread> threads;

    for (int t = 0; t < num_threads; ++t) {
        threads.emplace_back([&, t]() {
            Stats local;
            uint8_t d[16];
            uint8_t a[16];
            d[0] = 0;

            for (int c1 = t; c1 < first_choices; c1 += num_threads) {
                d[1] = static_cast<uint8_t>(c1);
                uint64_t rem_total = 1;
                for (int i = 2; i < n; ++i) rem_total *= mod;

                for (uint64_t idx = 0; idx < rem_total; ++idx) {
                    uint64_t x = idx;
                    for (int i = n - 1; i >= 2; --i) {
                        d[i] = static_cast<uint8_t>(x % mod);
                        x /= mod;
                    }

                    uint32_t occ = 1u;
                    for (int i = 1; i < n; ++i) {
                        int pref = d[i];
                        uint32_t free_all = (~occ) & ring_mask;
                        uint32_t free_ge = free_all & (~((1u << pref) - 1u));
                        int pos = free_ge ? __builtin_ctz(free_ge) : __builtin_ctz(free_all);
                        occ |= (1u << pos);
                    }
                    int empty_spot = __builtin_ctz((~occ) & ring_mask);
                    int shift = n - empty_spot;

                    for (int i = 0; i < n; ++i) {
                        int v = d[i] + shift;
                        if (v >= mod) v -= mod;
                        a[i] = static_cast<uint8_t>(v);
                    }
                    eval_pf(n, a, local);
                }
            }
            part[t] = local;
        });
    }

    for (auto& th : threads) th.join();

    Stats merged;
    for (const auto& s : part) {
        merged.total += s.total;
        merged.E += s.E;
        merged.B += s.B;
        merged.G += s.G;
        merged.conservation_violations += s.conservation_violations;
        merged.linf_improved += s.linf_improved;
        if (s.max_pen1 > merged.max_pen1) merged.max_pen1 = s.max_pen1;
    }
    return merged;
}

int main() {
    int threads = std::max(1u, std::thread::hardware_concurrency());
    std::cout << "threads=" << threads << "\n";
    for (int n = 1; n <= 9; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        Stats st = run_n(n, threads);
        auto t1 = std::chrono::steady_clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        std::cout << "n=" << n
                  << " total=" << st.total
                  << " E=" << st.E
                  << " B=" << st.B
                  << " G=" << st.G
                  << " viol=" << st.conservation_violations
                  << " max_pen1=" << st.max_pen1
                  << " linf_imp=" << st.linf_improved
                  << " time_ms=" << ms << "\n" << std::flush;
    }
    return 0;
}
