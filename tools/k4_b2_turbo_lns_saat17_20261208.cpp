#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <vector>

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        return s = x;
    }
    inline int randint(int n) { return (int)(next() % (uint64_t)n); }
    inline double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct GridState {
    uint32_t row[16];
};

inline void step_passive(const GridState& in, GridState& out, int M, uint32_t row_mask) {
    for (int i = 0; i < M; ++i) {
        uint32_t up = (i > 0) ? in.row[i - 1] : 0;
        uint32_t dn = (i + 1 < M) ? in.row[i + 1] : 0;
        uint32_t cur = in.row[i];
        uint32_t lf = (cur << 1) & row_mask;
        uint32_t rt = (cur >> 1);
        uint32_t ge2 = (up & dn) | (lf & rt) | ((up | dn) & (lf | rt));
        out.row[i] = cur | ge2;
    }
}

inline int count_burned(const GridState& g, int M) {
    int c = 0;
    for (int i = 0; i < M; ++i) c += __builtin_popcount(g.row[i]);
    return c;
}

inline int semi_perim(const GridState& g, int M) {
    int v = 0, eh = 0, ev = 0;
    for (int i = 0; i < M; ++i) {
        uint32_t r = g.row[i];
        v += __builtin_popcount(r);
        eh += __builtin_popcount(r & (r >> 1));
        if (i + 1 < M) ev += __builtin_popcount(r & g.row[i + 1]);
    }
    return 2 * v - eh - ev;
}

inline uint64_t hash_prefix(const int* seeds, int K) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < K; ++i) {
        h ^= (uint64_t)(seeds[i] + 1);
        h *= 1099511628211ULL;
    }
    return h;
}

inline int eval_prefix(
    const int* seeds, int M, int N, int T, uint32_t row_mask,
    int& out_burned, int& out_sTm2, int& out_sTm1
) {
    const int K = T - 2;
    const int total = M * N;
    GridState cur, nxt;
    for (int i = 0; i < M; ++i) cur.row[i] = 0;

    for (int t = 0; t < K; ++t) {
        if (t > 0) {
            step_passive(cur, nxt, M, row_mask);
            cur = nxt;
        }
        int s = seeds[t];
        cur.row[s / N] |= (1u << (s % N));
    }

    GridState pTm1;
    step_passive(cur, pTm1, M, row_mask);
    int sp = semi_perim(pTm1, M);
    int sp_deficit = (M + N) - (sp + 4);
    if (sp_deficit < 0) sp_deficit = 0;

    GridState pT_base;
    step_passive(pTm1, pT_base, M, row_mask);
    int base_burned = count_burned(pT_base, M);
    int rem_cnt = total - base_burned;

    if (rem_cnt <= 1) {
        out_burned = total;
        out_sTm2 = 0;
        out_sTm1 = 0;
        for (int i = 0; i < M; ++i) {
            uint32_t u = (~pT_base.row[i]) & row_mask;
            if (u) { out_sTm1 = i * N + __builtin_ctz(u); break; }
        }
        return 0;
    }

    int best_after = (base_burned + 2 <= total) ? (base_burned + 2) : total;
    out_sTm2 = 0;
    out_sTm1 = 0;
    for (int i = 0; i < M; ++i) {
        uint32_t u = (~pT_base.row[i]) & row_mask;
        if (u) {
            int first_b = __builtin_ctz(u);
            out_sTm2 = i * N + first_b;
            u &= (u - 1);
            if (u) out_sTm1 = i * N + __builtin_ctz(u);
            else {
                for (int r2 = i + 1; r2 < M; ++r2) {
                    uint32_t u2 = (~pT_base.row[r2]) & row_mask;
                    if (u2) { out_sTm1 = r2 * N + __builtin_ctz(u2); break; }
                }
            }
            break;
        }
    }

    if (rem_cnt <= 20) {
        GridState cand;
        for (int i = 0; i < M; ++i) {
            uint32_t u = (~pT_base.row[i]) & row_mask;
            uint32_t up = (i > 0) ? ((~pT_base.row[i - 1]) & row_mask) : 0;
            uint32_t dn = (i + 1 < M) ? ((~pT_base.row[i + 1]) & row_mask) : 0;
            uint32_t nb = u | up | dn | ((u << 1) & row_mask) | (u >> 1);
            cand.row[i] = nb & (~pTm1.row[i]) & row_mask;
        }
        for (int i = 0; i < M; ++i) {
            uint32_t cm = cand.row[i];
            while (cm) {
                int c = __builtin_ctz(cm);
                cm &= (cm - 1);
                GridState mTm1 = pTm1;
                mTm1.row[i] |= (1u << c);
                GridState pT;
                step_passive(mTm1, pT, M, row_mask);
                int b_pT = count_burned(pT, M);
                int final_b = (b_pT < total) ? (b_pT + 1) : total;
                if (final_b > best_after) {
                    best_after = final_b;
                    out_sTm2 = i * N + c;
                    out_sTm1 = 0;
                    for (int r = 0; r < M; ++r) {
                        uint32_t uu = (~pT.row[r]) & row_mask;
                        if (uu) { out_sTm1 = r * N + __builtin_ctz(uu); break; }
                    }
                    if (final_b == total) {
                        out_burned = total;
                        return 0;
                    }
                }
            }
        }
    }

    out_burned = best_after;
    int unburned = total - best_after;
    return unburned * 32 + rem_cnt * 4 + sp_deficit * 24;
}

std::vector<int> known_tp1_witness(int M, int N, int T) {
    auto enc = [&](int r, int c) { return r * N + c; };
    if (M == 11 && N == 11 && T == 15) {
        return {enc(7,2),enc(7,5),enc(8,6),enc(6,4),enc(4,4),enc(7,8),enc(2,4),enc(10,5),
                enc(6,10),enc(0,4),enc(8,0),enc(2,0),enc(2,5),enc(1,10),enc(0,10),enc(7,5)};
    }
    if (M == 14 && N == 14 && T == 19) {
        return {enc(7,9),enc(6,8),enc(5,7),enc(4,4),enc(9,9),enc(5,5),enc(2,6),enc(5,2),enc(11,8),enc(7,11),
                enc(0,5),enc(5,0),enc(13,8),enc(5,13),enc(11,13),enc(9,1),enc(12,1),enc(13,0),enc(0,13),enc(12,6)};
    }
    if (M == 15 && N == 15 && T == 20) {
        return {enc(6,6),enc(8,4),enc(10,10),enc(10,8),enc(8,6),enc(8,8),enc(4,6),enc(7,2),enc(8,12),enc(12,7),
                enc(2,6),enc(7,0),enc(8,14),enc(0,4),enc(14,10),enc(14,3),enc(0,10),enc(0,13),enc(1,14),enc(7,14),enc(6,0)};
    }
    return {};
}

int main(int argc, char** argv) {
    if (argc < 5) return 1;
    const int M = std::atoi(argv[1]);
    const int N = std::atoi(argv[2]);
    const int T = std::atoi(argv[3]);
    const double max_sec = std::atof(argv[4]);
    const int nthreads = (argc >= 6) ? std::atoi(argv[5]) : omp_get_max_threads();
    const uint32_t row_mask = (1u << N) - 1u;
    const int total = M * N;
    const int K = T - 2;

    std::vector<std::pair<int, int>> d2_pairs;
    for (int u = 0; u < total; ++u) {
        int ru = u / N, cu = u % N;
        for (int v = u + 1; v < total; ++v) {
            int rv = v / N, cv = v % N;
            if (std::abs(ru - rv) + std::abs(cu - cv) == 2) d2_pairs.push_back({u, v});
        }
    }
    std::vector<int> warm = known_tp1_witness(M, N, T);

    std::atomic<bool> found{false};
    std::atomic<int> global_best_burned{0};
    std::atomic<uint64_t> total_evals{0};
    std::vector<int> winning_seeds(T, 0);
    std::vector<int> best_probe_seeds(T, 0);
    auto t_start = std::chrono::steady_clock::now();

    #pragma omp parallel num_threads(nthreads)
    {
        int tid = omp_get_thread_num();
        XorShift64 rng(0x5AA71720261208ULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL));
        std::vector<int> cur_seeds(T, 0), cand_seeds(T, 0);
        uint64_t tabu[64] = {0};
        int tabu_ptr = 0;

        auto is_tabu = [&](uint64_t h) {
            for (int i = 0; i < 64; ++i) if (tabu[i] == h) return true;
            return false;
        };
        auto push_tabu = [&](uint64_t h) {
            tabu[tabu_ptr] = h;
            tabu_ptr = (tabu_ptr + 1) & 63;
        };

        auto init_state = [&]() {
            if (!warm.empty() && ((tid + rng.randint(4)) % 2 == 0)) {
                int drop = rng.randint((int)warm.size());
                int p = 0;
                for (int i = 0; i < (int)warm.size() && p < K; ++i) {
                    if (i == drop) continue;
                    cur_seeds[p++] = warm[i];
                }
                while (p < K) cur_seeds[p++] = rng.randint(total);
            } else if (!d2_pairs.empty() && K >= 2) {
                auto pr = d2_pairs[rng.randint((int)d2_pairs.size())];
                cur_seeds[0] = pr.first;
                cur_seeds[1] = pr.second;
                for (int i = 2; i < K; ++i) cur_seeds[i] = rng.randint(total);
            } else {
                for (int i = 0; i < K; ++i) cur_seeds[i] = rng.randint(total);
            }
        };

        init_state();
        int cur_burned = 0, s_tm2 = 0, s_tm1 = 0;
        int cur_cost = eval_prefix(cur_seeds.data(), M, N, T, row_mask, cur_burned, s_tm2, s_tm1);
        if (cur_cost == 0) {
            cur_seeds[K] = s_tm2; cur_seeds[K + 1] = s_tm1;
            if (!found.exchange(true)) {
#pragma omp critical
                { winning_seeds = cur_seeds; } }
        }

        uint64_t local_evals = 0;
        double temp = 42.0;
        int stag = 0;
        int local_best_cost = cur_cost;
        std::vector<int> local_best = cur_seeds;

        while (!found.load(std::memory_order_relaxed)) {
            if ((local_evals & 0x1FFF) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                if (el >= max_sec) break;
            }

            cand_seeds = cur_seeds;
            uint64_t rtype = rng.next() & 15;
            if (rtype < 7) {
                int idx = rng.randint(K);
                if ((rng.next() & 3) != 0) {
                    int r = cand_seeds[idx] / N, c = cand_seeds[idx] % N;
                    r = std::max(0, std::min(M - 1, r + rng.randint(5) - 2));
                    c = std::max(0, std::min(N - 1, c + rng.randint(5) - 2));
                    cand_seeds[idx] = r * N + c;
                } else {
                    cand_seeds[idx] = rng.randint(total);
                }
            } else if (rtype < 10 && K >= 3) {
                // Time-shift delete-and-insert
                int del_i = rng.randint(K);
                int ins_j = rng.randint(K);
                int val = (rng.next() & 1) ? cand_seeds[del_i] : rng.randint(total);
                if (del_i < ins_j) {
                    for (int k = del_i; k < ins_j; ++k) cand_seeds[k] = cand_seeds[k + 1];
                } else if (del_i > ins_j) {
                    for (int k = del_i; k > ins_j; --k) cand_seeds[k] = cand_seeds[k - 1];
                }
                cand_seeds[ins_j] = val;
            } else if (rtype < 12 && K >= 2) {
                int i = rng.randint(K), j = rng.randint(K);
                std::swap(cand_seeds[i], cand_seeds[j]);
            } else if (rtype < 14 && K >= 3) {
                // 2-seed LNS
                int i1 = rng.randint(K), i2 = rng.randint(K);
                cand_seeds[i1] = rng.randint(total);
                cand_seeds[i2] = rng.randint(total);
            } else {
                // Border seed injection
                int idx = 2 + rng.randint(std::max(1, K - 2));
                int side = rng.randint(4);
                int r = 0, c = 0;
                if (side == 0) { r = 0; c = rng.randint(N); }
                else if (side == 1) { r = M - 1; c = rng.randint(N); }
                else if (side == 2) { r = rng.randint(M); c = 0; }
                else { r = rng.randint(M); c = N - 1; }
                cand_seeds[idx] = r * N + c;
            }

            int nb_burned = 0, nb_s2 = 0, nb_s1 = 0;
            int nb_cost = eval_prefix(cand_seeds.data(), M, N, T, row_mask, nb_burned, nb_s2, nb_s1);
            ++local_evals;

            // Steepest-descent 1-opt Tabu polish when within 2 cells of full burn!
            if (nb_burned >= total - 2 && nb_cost > 0 && (rng.next() & 7) == 0) {
                int idx = rng.randint(K);
                int orig = cand_seeds[idx];
                int best_p_cost = nb_cost;
                int best_p_cell = orig;
                for (int cell = 0; cell < total; ++cell) {
                    cand_seeds[idx] = cell;
                    uint64_t hh = hash_prefix(cand_seeds.data(), K);
                    if (is_tabu(hh)) continue;
                    int tb = 0, ts2 = 0, ts1 = 0;
                    int tc = eval_prefix(cand_seeds.data(), M, N, T, row_mask, tb, ts2, ts1);
                    ++local_evals;
                    if (tc == 0) {
                        nb_cost = 0; nb_burned = total; nb_s2 = ts2; nb_s1 = ts1;
                        best_p_cell = cell;
                        break;
                    }
                    if (tc < best_p_cost) {
                        best_p_cost = tc; best_p_cell = cell;
                        nb_burned = tb; nb_s2 = ts2; nb_s1 = ts1;
                    }
                }
                cand_seeds[idx] = best_p_cell;
                nb_cost = best_p_cost;
                push_tabu(hash_prefix(cand_seeds.data(), K));
            }

            if (nb_burned > global_best_burned.load(std::memory_order_relaxed)) {
                #pragma omp critical
                {
                    if (nb_burned > global_best_burned.load()) {
                        global_best_burned.store(nb_burned);
                        best_probe_seeds = cand_seeds;
                        best_probe_seeds[K] = nb_s2;
                        best_probe_seeds[K + 1] = nb_s1;
                    }
                }
            }

            if (nb_cost == 0) {
                cand_seeds[K] = nb_s2; cand_seeds[K + 1] = nb_s1;
                if (!found.exchange(true)) {
                    #pragma omp critical
                    { winning_seeds = cand_seeds; }
                }
                break;
            }

            int delta = nb_cost - cur_cost;
            if (delta <= 0 || rng.uniform() < std::exp(-delta / temp)) {
                cur_seeds = cand_seeds;
                cur_cost = nb_cost;
                if (cur_cost < local_best_cost) {
                    local_best_cost = cur_cost;
                    local_best = cur_seeds;
                    stag = 0;
                } else { ++stag; }
            } else { ++stag; }

            temp *= 0.99995;
            if (temp < 1.0) temp = 36.0;
            if (stag > 140000) {
                if ((rng.next() & 3) != 0) {
                    cur_seeds = local_best;
                    int kmut = 2 + rng.randint(2);
                    for (int q = 0; q < kmut; ++q) cur_seeds[rng.randint(K)] = rng.randint(total);
                } else {
                    init_state();
                }
                cur_cost = eval_prefix(cur_seeds.data(), M, N, T, row_mask, nb_burned, nb_s2, nb_s1);
                local_best_cost = cur_cost;
                local_best = cur_seeds;
                temp = 42.0;
                stag = 0;
            }
        }
        total_evals.fetch_add(local_evals);
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    if (found.load()) {
        std::cout << "FOUND " << M << "x" << N << " T=" << T
                  << " burned=" << total << "/" << total
                  << " evals=" << total_evals.load()
                  << " sec=" << elapsed << " seeds=[";
        for (int i = 0; i < T; ++i) {
            std::cout << "(" << (winning_seeds[i] / N) << "," << (winning_seeds[i] % N) << ")"
                      << (i + 1 < T ? "," : "");
        }
        std::cout << "]\n";
        return 0;
    } else {
        std::cout << "NOT_FOUND " << M << "x" << N << " T=" << T
                  << " best=" << global_best_burned.load() << "/" << total
                  << " evals=" << total_evals.load()
                  << " sec=" << elapsed << " best_seeds=[";
        for (int i = 0; i < T; ++i) {
            std::cout << "(" << (best_probe_seeds[i] / N) << "," << (best_probe_seeds[i] % N) << ")"
                      << (i + 1 < T ? "," : "");
        }
        std::cout << "]\n";
        return 1;
    }
}
