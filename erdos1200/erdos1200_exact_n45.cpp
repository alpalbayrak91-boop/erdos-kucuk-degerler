#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <chrono>

using u64 = uint64_t;
using u128 = __uint128_t;

static std::vector<int> primes_up_to(int N) {
    std::vector<int> ps;
    for (int x = 2; x <= N; ++x) {
        bool ok = true;
        for (int d = 2; d * d <= x; ++d) {
            if (x % d == 0) { ok = false; break; }
        }
        if (ok) ps.push_back(x);
    }
    return ps;
}

struct Solver {
    int N;
    std::vector<int> primes;
    int k;
    u64 M;
    std::vector<u64> W;
    u64 full;
    std::vector<std::vector<u64>> masks;
    std::vector<std::vector<u64>> cover_by;
    u64 best_W;
    std::vector<std::pair<int, int>> best_sol;
    u64 nodes = 0;

    Solver(int n) : N(n), primes(primes_up_to(n)), k((int)primes.size()) {
        M = 1;
        for (int p : primes) M *= (u64)p;
        W.resize(k);
        for (int i = 0; i < k; ++i) W[i] = M / (u64)primes[i];
        full = (N == 64) ? ~u64(0) : ((u64(1) << N) - 1);
        masks.resize(k);
        cover_by.assign(k, std::vector<u64>(N, 0));
        for (int i = 0; i < k; ++i) {
            int p = primes[i];
            masks[i].assign(p, 0);
            for (int a = 0; a < p; ++a) {
                u64 bit = 0;
                for (int x = 1; x <= N; ++x) {
                    if (x % p == a) bit |= (u64(1) << (x - 1));
                }
                masks[i][a] = bit;
            }
            for (int x = 1; x <= N; ++x) {
                cover_by[i][x - 1] = masks[i][x % p];
            }
        }
        best_W = ~u64(0);
    }

    bool lb_ok(u64 uncov, uint32_t used, u64 cur_W) {
        int rem = __builtin_popcountll(uncov);
        if (rem == 0) return true;
        struct Item { u64 w; int g; };
        Item items[20];
        int cnt = 0;
        for (int i = 0; i < k; ++i) {
            if ((used >> i) & 1u) continue;
            int mg = 0;
            for (u64 m : masks[i]) {
                int c = __builtin_popcountll(m & uncov);
                if (c > mg) mg = c;
            }
            if (mg > 0) items[cnt++] = {W[i], mg};
        }
        std::sort(items, items + cnt, [](const Item& a, const Item& b) {
            return (u128)a.w * (u128)b.g < (u128)b.w * (u128)a.g;
        });
        u64 lb = 0;
        int need = rem;
        for (int i = 0; i < cnt; ++i) {
            if (need <= items[i].g) {
                lb += (u64)(((u128)items[i].w * (u128)need) / (u128)items[i].g);
                need = 0;
                break;
            }
            lb += items[i].w;
            need -= items[i].g;
        }
        if (need > 0) return false;
        if (best_W != ~u64(0) && cur_W + lb >= best_W) return false;
        return true;
    }

    void dfs(u64 cov, uint32_t used, u64 cur_W, std::vector<std::pair<int, int>>& chosen) {
        ++nodes;
        if (cov == full) {
            if (cur_W < best_W) {
                best_W = cur_W;
                best_sol = chosen;
            }
            return;
        }
        u64 uncov = full ^ cov;
        if (!lb_ok(uncov, used, cur_W)) return;

        int xi = __builtin_ctzll(uncov);
        struct Cand { int score; int neg_p; int idx; u64 m; };
        Cand cands[20];
        int cnt = 0;
        for (int i = 0; i < k; ++i) {
            if ((used >> i) & 1u) continue;
            u64 m = cover_by[i][xi];
            int g = __builtin_popcountll(m & uncov);
            cands[cnt++] = {g * primes[i], -primes[i], i, m};
        }
        std::sort(cands, cands + cnt, [](const Cand& a, const Cand& b) {
            if (a.score != b.score) return a.score > b.score;
            return a.neg_p > b.neg_p;
        });

        for (int j = 0; j < cnt; ++j) {
            int i = cands[j].idx;
            u64 nw = cur_W + W[i];
            if (best_W != ~u64(0) && nw >= best_W) continue;
            chosen.push_back({primes[i], (xi + 1) % primes[i]});
            dfs(cov | cands[j].m, used | (1u << i), nw, chosen);
            chosen.pop_back();
        }
    }

    void solve() {
        if (k == 0) return;
        std::vector<std::pair<int, int>> chosen;
        dfs(0, 0, 0, chosen);
        std::sort(best_sol.begin(), best_sol.end());
    }
};

int main(int argc, char** argv) {
    int maxN = (argc > 1) ? std::stoi(argv[1]) : 45;
    auto t0 = std::chrono::steady_clock::now();
    for (int N = 1; N <= maxN; ++N) {
        auto tn0 = std::chrono::steady_clock::now();
        Solver s(N);
        s.solve();
        auto tn1 = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(tn1 - tn0).count();
        if (s.best_W == ~u64(0)) {
            std::cout << "N=" << N << " | INF | nodes=" << s.nodes << " | dt=" << dt << "s\n";
        } else {
            u64 Q = 1;
            for (auto [p, a] : s.best_sol) Q *= (u64)p;
            u64 P = 0;
            for (auto [p, a] : s.best_sol) P += Q / (u64)p;
            u64 g = std::gcd(P, Q);
            if (g != 1 || P * (s.M / Q) != s.best_W) {
                std::cerr << "INTERNAL ERROR at N=" << N << "\n";
                return 1;
            }
            std::cout << "N=" << N << " | P=" << P << " | Q=" << Q
                      << " | |P*|=" << s.best_sol.size()
                      << " | nodes=" << s.nodes << " | dt=" << dt << "s | w=";
            for (size_t i = 0; i < s.best_sol.size(); ++i) {
                if (i) std::cout << ",";
                std::cout << "(" << s.best_sol[i].first << "," << s.best_sol[i].second << ")";
            }
            std::cout << "\n";
        }
        std::cout.flush();
    }
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "TOTAL_ELAPSED=" << std::chrono::duration<double>(t1 - t0).count() << "s\n";
    return 0;
}
