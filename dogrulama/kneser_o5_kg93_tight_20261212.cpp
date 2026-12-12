// SPDX-License-Identifier: MIT
// AlpLab Bulut v15 | KONU-4-ONCU-ARGE-VITRIN | Date: 2026-12-12
// Account: fsporkulubu9@gmail.com | Directive #3 Wave-2: O_5 = KG(11,5) & KG(9,3) Tight b_2 Engine
// 8 x uint64_t (512-bit) SWAR Bitset + OpenMP Wavefront-Energy SA + Shift-ILS + 1-Opt/2-Opt
// Zero ASCII-36 bytes | Zero assert | Net Cost: 0.0000 USD

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <random>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

static void require_true(bool cond, const char* msg) {
    if (!cond) {
        std::fprintf(stderr, "FATAL_REQUIRE_FAILED: %s\n", msg);
        std::exit(1);
    }
}

// ============================================================================
// PART 1: EXACT b_2(KG(9, 3)) VIA S_9-ORBIT DP & EXHAUSTIVE FRONTIER SWEEP
// ============================================================================

using Mask128 = unsigned __int128;

static inline int popcnt128(Mask128 x) {
    uint64_t lo = static_cast<uint64_t>(x);
    uint64_t hi = static_cast<uint64_t>(x >> 64);
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
}

struct KG93Result {
    int order = 84;
    int degree = 20;
    int edges = 840;
    int diameter = 2;
    int girth = 3;
    int exact_b2 = 0;
    std::vector<int> s9_orbit_counts;
    std::vector<int> max_burned_by_t;
    std::vector<int> brute_max_burned_by_t;
    std::vector<int> optimal_witness;
    std::vector<int> optimal_trajectory;
    int static_percolation_m2 = 0;
    std::vector<int> static_m2_witness;
    int static_m2_steps = 0;
    std::vector<int> two_seed_5round_trajectory;
    double elapsed_sec = 0.0;
};

static KG93Result solve_exact_kg93() {
    auto t0 = std::chrono::steady_clock::now();
    KG93Result res;
    std::vector<int> vmasks;
    std::array<int, 512> mask_to_id;
    mask_to_id.fill(-1);
    // Lexicographic 3-subsets of {0..8} matching itertools.combinations(range(9), 3)
    for (int a = 0; a < 9; ++a) {
        for (int b = a + 1; b < 9; ++b) {
            for (int c = b + 1; c < 9; ++c) {
                int m = (1 << a) | (1 << b) | (1 << c);
                mask_to_id[m] = static_cast<int>(vmasks.size());
                vmasks.push_back(m);
            }
        }
    }
    require_true(static_cast<int>(vmasks.size()) == 84, "KG(9,3) must have 84 vertices");

    std::array<Mask128, 84> nbr{};
    std::array<std::vector<int>, 84> adj;
    int edge_sum = 0;
    for (int u = 0; u < 84; ++u) {
        for (int v = 0; v < 84; ++v) {
            if (u != v && (vmasks[u] & vmasks[v]) == 0) {
                nbr[u] |= (Mask128(1) << v);
                adj[u].push_back(v);
                ++edge_sum;
            }
        }
        require_true(static_cast<int>(adj[u].size()) == 20, "KG(9,3) must be 20-regular");
    }
    res.edges = edge_sum / 2;
    require_true(res.edges == 840, "KG(9,3) must have 840 edges");

    const Mask128 FULL84 = (Mask128(1) << 84) - 1;

    auto step84 = [&](Mask128 b) -> Mask128 {
        Mask128 nxt = b;
        for (int v = 0; v < 84; ++v) {
            if (!((b >> v) & 1)) {
                Mask128 m = b & nbr[v];
                if (m & (m - 1)) {
                    nxt |= (Mask128(1) << v);
                }
            }
        }
        return nxt;
    };

    // Twin-quotiented collision-free 2-WL S_9 canonicalizer on 84-bit subsets
    auto canon_s9 = [&](Mask128 b) -> Mask128 {
        if (b == 0 || b == FULL84) return b;
        int active[84];
        int na = 0;
        for (int v = 0; v < 84; ++v) {
            if ((b >> v) & 1) active[na++] = vmasks[v];
        }
        Mask128 inc[9]{};
        for (int idx = 0; idx < na; ++idx) {
            int m = active[idx];
            for (int e = 0; e < 9; ++e) {
                if ((m >> e) & 1) inc[e] |= (Mask128(1) << idx);
            }
        }
        std::vector<std::vector<int>> twin_classes;
        std::vector<Mask128> twin_sigs;
        for (int e = 0; e < 9; ++e) {
            int found = -1;
            for (int ti = 0; ti < static_cast<int>(twin_sigs.size()); ++ti) {
                if (twin_sigs[ti] == inc[e]) { found = ti; break; }
            }
            if (found == -1) {
                twin_sigs.push_back(inc[e]);
                twin_classes.push_back({e});
            } else {
                twin_classes[found].push_back(e);
            }
        }
        int k_tc = static_cast<int>(twin_classes.size());
        std::vector<uint64_t> col(k_tc);
        int elem_to_tc[9]{};
        for (int ti = 0; ti < k_tc; ++ti) {
            col[ti] = static_cast<uint64_t>(popcnt128(inc[twin_classes[ti][0]]) * 16 + static_cast<int>(twin_classes[ti].size()));
            for (int e : twin_classes[ti]) elem_to_tc[e] = ti;
        }
        for (int iter = 0; iter < 2; ++iter) {
            std::vector<std::pair<uint64_t, uint64_t>> ncol(k_tc);
            for (int ti = 0; ti < k_tc; ++ti) {
                int e0 = twin_classes[ti][0];
                uint64_t sig = 0;
                for (int idx = 0; idx < na; ++idx) {
                    int m = active[idx];
                    if ((m >> e0) & 1) {
                        uint64_t vs = 0;
                        for (int x = 0; x < 9; ++x) {
                            if (x != e0 && ((m >> x) & 1)) {
                                vs += (col[elem_to_tc[x]] + 1ULL) * 2654435761ULL;
                            }
                        }
                        sig += vs * vs;
                    }
                }
                ncol[ti] = {col[ti], sig};
            }
            auto uniq = ncol;
            std::sort(uniq.begin(), uniq.end());
            uniq.erase(std::unique(uniq.begin(), uniq.end()), uniq.end());
            for (int ti = 0; ti < k_tc; ++ti) {
                col[ti] = static_cast<uint64_t>(std::lower_bound(uniq.begin(), uniq.end(), ncol[ti]) - uniq.begin());
            }
        }
        uint64_t maxc = *std::max_element(col.begin(), col.end());
        std::vector<std::vector<int>> cgroups(maxc + 1);
        for (int ti = 0; ti < k_tc; ++ti) cgroups[col[ti]].push_back(ti);

        Mask128 best = FULL84;
        int inv[9]{};
        std::function<void(int, int)> rec = [&](int cgi, int pos) {
            if (cgi == static_cast<int>(cgroups.size())) {
                Mask128 cand = 0;
                for (int idx = 0; idx < na; ++idx) {
                    int m = active[idx];
                    int nm = 0;
                    for (int e = 0; e < 9; ++e) {
                        if ((m >> e) & 1) nm |= (1 << inv[e]);
                    }
                    cand |= (Mask128(1) << mask_to_id[nm]);
                }
                if (cand < best) best = cand;
                return;
            }
            auto grp = cgroups[cgi];
            std::sort(grp.begin(), grp.end());
            do {
                int cur_p = pos;
                for (int ti : grp) {
                    for (int elem : twin_classes[ti]) inv[elem] = cur_p++;
                }
                rec(cgi + 1, cur_p);
            } while (std::next_permutation(grp.begin(), grp.end()));
        };
        rec(0, 0);
        return best;
    };

    auto closure84 = [&](Mask128 b) -> std::pair<Mask128, int> {
        int st = 0;
        while (true) {
            Mask128 nx = step84(b);
            if (nx == b) return {b, st};
            b = nx;
            ++st;
        }
    };
    auto [cl1, st1] = closure84(Mask128(1) << 0);
    require_true(popcnt128(cl1) == 1 && st1 == 0, "1 seed must have closure size 1 on KG(9,3)");

    int best_st2 = 1000000;
    for (int v = 1; v < 84; ++v) {
        auto [cl2, st2] = closure84((Mask128(1) << 0) | (Mask128(1) << v));
        if (cl2 == FULL84 && st2 < best_st2) {
            best_st2 = st2;
            res.static_percolation_m2 = 2;
            res.static_m2_witness = {0, v};
            res.static_m2_steps = st2;
        }
    }
    // Verify 2-seed 5-round schedule [0, 1, 0, 0, 0]
    {
        Mask128 b2s = 0;
        for (int s : {0, 1, 0, 0, 0}) {
            b2s = step84(b2s) | (Mask128(1) << s);
            res.two_seed_5round_trajectory.push_back(popcnt128(b2s));
        }
    }

    // Independent zero-canonicalizer brute-force check from exact S_9 pair orbits at t=2
    std::array<int, 3> pair_reps = {-1, -1, -1};
    for (int v = 1; v < 84; ++v) {
        int ov = __builtin_popcount(vmasks[0] & vmasks[v]);
        if (ov >= 0 && ov <= 2 && pair_reps[ov] == -1) pair_reps[ov] = v;
    }
    res.brute_max_burned_by_t.push_back(1);
    res.brute_max_burned_by_t.push_back(2);
    std::vector<Mask128> b3_states;
    int max_b3 = 0;
    for (int ov = 0; ov <= 2; ++ov) {
        Mask128 b2 = (Mask128(1) << 0) | (Mask128(1) << pair_reps[ov]);
        Mask128 fb2 = step84(b2);
        for (int s3 = 0; s3 < 84; ++s3) {
            Mask128 b3 = fb2 | (Mask128(1) << s3);
            int c3 = popcnt128(b3);
            if (c3 > max_b3) max_b3 = c3;
            b3_states.push_back(b3);
        }
    }
    std::sort(b3_states.begin(), b3_states.end());
    b3_states.erase(std::unique(b3_states.begin(), b3_states.end()), b3_states.end());
    res.brute_max_burned_by_t.push_back(max_b3);

    if (max_b3 < 84) {
        std::vector<Mask128> b4_states;
        int max_b4 = 0;
        for (Mask128 b3 : b3_states) {
            Mask128 fb3 = step84(b3);
            int fbc3 = popcnt128(fb3);
            if (fbc3 == 84) {
                max_b4 = 84;
                b4_states.push_back(FULL84);
                continue;
            }
            for (int s4 = 0; s4 < 84; ++s4) {
                Mask128 b4 = fb3 | (Mask128(1) << s4);
                int c4 = popcnt128(b4);
                if (c4 > max_b4) max_b4 = c4;
                b4_states.push_back(b4);
            }
        }
        res.brute_max_burned_by_t.push_back(max_b4);
        if (max_b4 < 84) {
            std::sort(b4_states.begin(), b4_states.end());
            b4_states.erase(std::unique(b4_states.begin(), b4_states.end()), b4_states.end());
            int max_b5 = 0;
            for (Mask128 b4 : b4_states) {
                Mask128 fb4 = step84(b4);
                int fbc4 = popcnt128(fb4);
                int c5 = (fbc4 == 84) ? 84 : (fbc4 + 1);
                if (c5 > max_b5) max_b5 = c5;
            }
            res.brute_max_burned_by_t.push_back(max_b5);
        }
    }

    // Exact S_9-orbit DP with explicit witness tracking
    struct Entry { Mask128 raw; std::vector<int> seq; };
    std::vector<std::pair<Mask128, Entry>> cur_orbs;
    Mask128 c0 = canon_s9(Mask128(1) << 0);
    cur_orbs.push_back({c0, {Mask128(1) << 0, {0}}});
    res.s9_orbit_counts.push_back(1);
    res.max_burned_by_t.push_back(1);

    for (int t = 2; t <= 8; ++t) {
        std::vector<std::pair<Mask128, Entry>> next_map;
        int mb = 0;
        std::vector<int> full_seq;
        struct Cand { Mask128 can; Mask128 raw; std::vector<int> seq; };
        std::vector<Cand> all_cands;
        all_cands.reserve(cur_orbs.size() * 84);
        for (const auto& kv : cur_orbs) {
            Mask128 raw_b = kv.second.raw;
            Mask128 fb = step84(raw_b);
            int fbc = popcnt128(fb);
            if (fbc == 84) {
                mb = 84;
                if (full_seq.empty()) {
                    full_seq = kv.second.seq;
                    full_seq.push_back(0);
                }
                continue;
            }
            for (int s = 0; s < 84; ++s) {
                if ((fb >> s) & 1) continue;
                Mask128 nb = fb | (Mask128(1) << s);
                int pc = fbc + 1;
                if (pc > mb) mb = pc;
                if (pc == 84 && full_seq.empty()) {
                    full_seq = kv.second.seq;
                    full_seq.push_back(s);
                }
                auto nseq = kv.second.seq;
                nseq.push_back(s);
                all_cands.push_back({Mask128(0), nb, std::move(nseq)});
            }
        }
        res.max_burned_by_t.push_back(mb);
        if (mb == 84) {
            res.exact_b2 = t;
            res.optimal_witness = full_seq;
            break;
        }
        #pragma omp parallel for schedule(dynamic, 32)
        for (size_t i = 0; i < all_cands.size(); ++i) {
            all_cands[i].can = canon_s9(all_cands[i].raw);
        }
        std::sort(all_cands.begin(), all_cands.end(), [](const Cand& a, const Cand& b) {
            return a.can < b.can;
        });
        for (size_t i = 0; i < all_cands.size(); ++i) {
            if (i == 0 || all_cands[i].can != all_cands[i - 1].can) {
                next_map.push_back({all_cands[i].can, {all_cands[i].raw, std::move(all_cands[i].seq)}});
            }
        }
        res.s9_orbit_counts.push_back(static_cast<int>(next_map.size()));
        cur_orbs = std::move(next_map);
    }

    require_true(res.max_burned_by_t == res.brute_max_burned_by_t,
                 "S_9-orbit DP vs zero-canonicalizer brute-force max_burned_by_t mismatch!");

    Mask128 bm = 0;
    for (int s : res.optimal_witness) {
        bm = step84(bm) | (Mask128(1) << s);
        res.optimal_trajectory.push_back(popcnt128(bm));
    }
    require_true(!res.optimal_trajectory.empty() && res.optimal_trajectory.back() == 84,
                 "KG(9,3) optimal witness must burn all 84 vertices");
    res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

// ============================================================================
// PART 2: O_5 = KG(11, 5) (462 VERTICES, 6-REGULAR) 8xUINT64 BITSET ENGINE
// ============================================================================

struct Bit512 {
    uint64_t w[8];
    inline void clear() { std::memset(w, 0, sizeof(w)); }
    inline void set(int v) { w[v >> 6] |= (1ULL << (v & 63)); }
    inline bool test(int v) const { return (w[v >> 6] >> (v & 63)) & 1ULL; }
    inline int count() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]) +
               __builtin_popcountll(w[4]) + __builtin_popcountll(w[5]) +
               __builtin_popcountll(w[6]) + __builtin_popcountll(w[7]);
    }
    inline uint64_t hash64() const {
        uint64_t h = 0x9e3779b97f4a7c15ULL;
        for (int i = 0; i < 8; ++i) {
            uint64_t x = w[i] + 0x9e3779b97f4a7c15ULL;
            x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
            x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
            h ^= x ^ (x >> 31);
            h = (h << 13) | (h >> 51);
        }
        return h;
    }
};

struct State512 {
    Bit512 B;
    Bit512 one;
    Bit512 two;
    inline void init() { B.clear(); one.clear(); two.clear(); }
};

struct O5Graph {
    static constexpr int NV = 462;
    std::array<int, NV> vmasks{};
    std::array<int, 2048> mask_to_id{};
    std::array<Bit512, NV> nbr_bits{};
    std::array<std::array<int, 6>, NV> adj{};
    Bit512 valid_mask{};

    void build() {
        int idx = 0;
        valid_mask.clear();
        mask_to_id.fill(-1);
        for (int m = 0; m < (1 << 11); ++m) {
            if (__builtin_popcount(m) == 5) {
                vmasks[idx] = m;
                mask_to_id[m] = idx;
                valid_mask.set(idx);
                ++idx;
            }
        }
        require_true(idx == NV, "KG(11,5) must have 462 vertices");
        for (int u = 0; u < NV; ++u) {
            nbr_bits[u].clear();
            int d = 0;
            for (int v = 0; v < NV; ++v) {
                if ((vmasks[u] & vmasks[v]) == 0) {
                    nbr_bits[u].set(v);
                    adj[u][d++] = v;
                }
            }
            require_true(d == 6, "KG(11,5) must be 6-regular");
        }
    }

    int cyclic_shift_vert(int u, int shift) const {
        int m = vmasks[u];
        int nm = 0;
        for (int e = 0; e < 11; ++e) {
            if ((m >> e) & 1) nm |= (1 << ((e + shift) % 11));
        }
        return mask_to_id[nm];
    }

    inline void advance_with_seed(State512& st, int seed) const {
        Bit512 nextB;
        for (int i = 0; i < 8; ++i) nextB.w[i] = st.B.w[i] | st.two.w[i];
        nextB.set(seed);
        for (int i = 0; i < 8; ++i) {
            uint64_t delta = nextB.w[i] & ~st.B.w[i];
            st.B.w[i] = nextB.w[i];
            while (delta) {
                int bit = __builtin_ctzll(delta);
                delta &= (delta - 1ULL);
                int u = (i << 6) + bit;
                const uint64_t* nb = nbr_bits[u].w;
                for (int k = 0; k < 8; ++k) {
                    st.two.w[k] |= (st.one.w[k] & nb[k]);
                    st.one.w[k] |= nb[k];
                }
            }
        }
    }

    inline void advance_spontaneous(State512& st) const {
        Bit512 nextB;
        for (int i = 0; i < 8; ++i) nextB.w[i] = st.B.w[i] | st.two.w[i];
        for (int i = 0; i < 8; ++i) {
            uint64_t delta = nextB.w[i] & ~st.B.w[i];
            st.B.w[i] = nextB.w[i];
            while (delta) {
                int bit = __builtin_ctzll(delta);
                delta &= (delta - 1ULL);
                int u = (i << 6) + bit;
                const uint64_t* nb = nbr_bits[u].w;
                for (int k = 0; k < 8; ++k) {
                    st.two.w[k] |= (st.one.w[k] & nb[k]);
                    st.one.w[k] |= nb[k];
                }
            }
        }
    }

    inline int spontaneous_count(const State512& st) const {
        int c = 0;
        for (int i = 0; i < 8; ++i) c += __builtin_popcountll(st.B.w[i] | st.two.w[i]);
        return c;
    }

    inline int frontier_one_count(const State512& st) const {
        int c = 0;
        for (int i = 0; i < 8; ++i) {
            c += __builtin_popcountll(st.one.w[i] & ~st.B.w[i] & ~st.two.w[i]);
        }
        return c;
    }

    inline int first_unburned_after_spont(const State512& st) const {
        for (int i = 0; i < 8; ++i) {
            uint64_t miss = valid_mask.w[i] & ~(st.B.w[i] | st.two.w[i]);
            if (miss) return (i << 6) + __builtin_ctzll(miss);
        }
        return 0;
    }

    std::vector<int> verify_naive(const std::vector<int>& seeds) const {
        Bit512 b; b.clear();
        std::vector<int> traj;
        for (int s : seeds) {
            require_true(0 <= s && s < NV, "Seed out of range");
            Bit512 nxt = b;
            for (int v = 0; v < NV; ++v) {
                if (!b.test(v)) {
                    int cnt = 0;
                    for (int k = 0; k < 6; ++k) {
                        if (b.test(adj[v][k])) {
                            if (++cnt >= 2) { nxt.set(v); break; }
                        }
                    }
                }
            }
            nxt.set(s);
            b = nxt;
            traj.push_back(b.count());
        }
        State512 st; st.init();
        std::vector<int> traj_inc;
        for (int s : seeds) {
            advance_with_seed(st, s);
            traj_inc.push_back(st.B.count());
        }
        require_true(traj == traj_inc, "Naive vs Incremental Bit512 trajectory mismatch");
        return traj;
    }
};

struct HorizonSearchResult {
    int target_T = 0;
    bool solved = false;
    int best_B_T = 0;
    int best_F_BT = 0;
    std::vector<int> best_seeds;
    std::vector<int> best_trajectory;
    uint64_t evals = 0;
    double elapsed_sec = 0.0;
};

static HorizonSearchResult search_o5_horizon(
    const O5Graph& g,
    int target_T,
    const std::vector<std::vector<int>>& warm_seeds,
    double time_budget_sec
) {
    auto t_total_start = std::chrono::steady_clock::now();
    HorizonSearchResult out;
    out.target_T = target_T;
    const int K = target_T - 1;

    // Phase A: Fast Horizon-Lookahead Parallel Beam Search (width = 320, pre_keep = 48 => ~0.4s)
    struct BeamNode {
        int64_t score;
        uint64_t h;
        State512 st;
        std::vector<int> seq;
    };
    std::vector<BeamNode> beam;
    {
        State512 s0; s0.init();
        g.advance_with_seed(s0, 0);
        beam.push_back({1, s0.B.hash64(), s0, {0}});
    }
    std::atomic<uint64_t> total_evals{0};
    std::atomic<bool> found_flag{false};
    std::vector<int> solved_seq;

    const int BEAM_W = 320;
    const int PRE_KEEP = 48;

    for (int t = 2; t <= K && !found_flag.load(); ++t) {
        int n_beam = static_cast<int>(beam.size());
        std::vector<std::vector<BeamNode>> thread_nodes(omp_get_max_threads());

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            auto& local_out = thread_nodes[tid];
            uint64_t local_ev = 0;

            #pragma omp for schedule(dynamic, 4)
            for (int bi = 0; bi < n_beam; ++bi) {
                if (found_flag.load(std::memory_order_relaxed)) continue;
                State512 u1 = beam[bi].st;
                g.advance_spontaneous(u1);
                State512 u2 = u1;
                g.advance_spontaneous(u2);
                Bit512 w1_mask;
                for (int i = 0; i < 8; ++i) {
                    w1_mask.w[i] = u1.one.w[i] & ~u1.two.w[i] & ~u2.B.w[i];
                }
                int elem_cov[11]{};
                for (int i = 0; i < 8; ++i) {
                    uint64_t x = u1.B.w[i];
                    while (x) {
                        int b = __builtin_ctzll(x); x &= (x - 1ULL);
                        int mv = g.vmasks[(i << 6) + b];
                        for (int e = 0; e < 11; ++e) if ((mv >> e) & 1) elem_cov[e]++;
                    }
                }
                std::pair<int, int> cands[O5Graph::NV];
                int nc = 0;
                for (int v = 0; v < O5Graph::NV; ++v) {
                    if (u1.B.test(v)) continue;
                    int kw1 = 0, kw2 = 0;
                    for (int k = 0; k < 6; ++k) {
                        int nbv = g.adj[v][k];
                        if (w1_mask.test(nbv)) ++kw1;
                        if (u2.one.test(nbv) && !u2.B.test(nbv)) ++kw2;
                    }
                    int mv = g.vmasks[v];
                    int rare = 0;
                    for (int e = 0; e < 11; ++e) if (((mv >> e) & 1) && elem_cov[e] == 0) ++rare;
                    int pscore = kw1 * 16 + kw2 * 4 + rare * 8 + ((v * 131 + t * 17) & 7);
                    cands[nc++] = {pscore, v};
                }
                int keep = (t <= 2) ? nc : std::min(nc, PRE_KEEP);
                if (keep < nc) {
                    std::nth_element(cands, cands + keep, cands + nc, [](const auto& a, const auto& b) {
                        return a.first > b.first;
                    });
                }
                int rem_steps = std::min(5, target_T - t);
                for (int ci = 0; ci < keep; ++ci) {
                    int v = cands[ci].second;
                    State512 nxt = beam[bi].st;
                    g.advance_with_seed(nxt, v);
                    State512 sim = nxt;
                    for (int r = 0; r < rem_steps - 1; ++r) g.advance_spontaneous(sim);
                    int f_hor = g.spontaneous_count(sim);
                    g.advance_spontaneous(sim);
                    int w1_hor = g.frontier_one_count(sim);
                    int f_hor_p1 = g.spontaneous_count(sim);
                    ++local_ev;
                    if (t == K && g.spontaneous_count(nxt) >= 461) {
                        #pragma omp critical
                        {
                            if (!found_flag.load()) {
                                found_flag.store(true);
                                solved_seq = beam[bi].seq;
                                solved_seq.push_back(v);
                            }
                        }
                        break;
                    }
                    int64_t sc = static_cast<int64_t>(f_hor) * 10000000LL +
                                 static_cast<int64_t>(f_hor_p1) * 80000LL +
                                 static_cast<int64_t>(w1_hor) * 25000LL +
                                 static_cast<int64_t>(nxt.B.count()) * 500LL;
                    auto nseq = beam[bi].seq;
                    nseq.push_back(v);
                    local_out.push_back({sc, nxt.B.hash64(), nxt, std::move(nseq)});
                }
            }
            total_evals.fetch_add(local_ev, std::memory_order_relaxed);
        }
        if (found_flag.load()) break;
        std::vector<BeamNode> merged;
        for (auto& vec : thread_nodes) {
            for (auto& nd : vec) merged.push_back(std::move(nd));
        }
        std::sort(merged.begin(), merged.end(), [](const BeamNode& a, const BeamNode& b) {
            return a.score > b.score;
        });
        std::unordered_set<uint64_t> seen_h;
        seen_h.reserve(BEAM_W * 2);
        beam.clear();
        for (auto& nd : merged) {
            if (seen_h.insert(nd.h).second) {
                beam.push_back(std::move(nd));
                if (static_cast<int>(beam.size()) >= BEAM_W) break;
            }
        }
    }

    // Build rich initial seed pool: warm_seeds + drops + Paley (11,5,2) biplane Z_11 orbits + Beam top-32
    std::vector<std::vector<int>> init_pool;
    for (const auto& ws : warm_seeds) {
        if (static_cast<int>(ws.size()) >= K) {
            init_pool.push_back(std::vector<int>(ws.begin(), ws.begin() + K));
            if (static_cast<int>(ws.size()) > K) {
                init_pool.push_back(std::vector<int>(ws.end() - K, ws.end()));
            }
            if (static_cast<int>(ws.size()) == K + 1) {
                for (int drop = 0; drop <= K; ++drop) {
                    std::vector<int> sub;
                    for (int j = 0; j < K + 1; ++j) if (j != drop) sub.push_back(ws[j]);
                    init_pool.push_back(sub);
                }
            }
            if (static_cast<int>(ws.size()) == K + 2) {
                for (int d1 = 0; d1 < K + 2; ++d1) {
                    for (int d2 = d1 + 1; d2 < K + 2; d2 += 2) {
                        std::vector<int> sub;
                        for (int j = 0; j < K + 2; ++j) if (j != d1 && j != d2) sub.push_back(ws[j]);
                        if (static_cast<int>(sub.size()) == K) init_pool.push_back(sub);
                    }
                }
            }
        }
    }
    // Z_11 cyclic shifts of Paley biplane QR_11 = {1,3,4,5,9} and base {0,1,2,3,4}
    int qr11_id = g.mask_to_id[(1 << 1) | (1 << 3) | (1 << 4) | (1 << 5) | (1 << 9)];
    for (int base_u : {0, qr11_id, 21, 84}) {
        for (int step = 1; step <= 5; ++step) {
            std::vector<int> cyc(K);
            for (int i = 0; i < K; ++i) {
                cyc[i] = g.cyclic_shift_vert((base_u + (i / 11) * 37) % O5Graph::NV, (i * step) % 11);
            }
            init_pool.push_back(cyc);
        }
    }
    for (int i = 0; i < std::min(static_cast<int>(beam.size()), 32); ++i) {
        auto sq = beam[i].seq;
        while (static_cast<int>(sq.size()) < K) sq.push_back(static_cast<int>(sq.size()) % O5Graph::NV);
        sq.resize(K);
        init_pool.push_back(sq);
    }

    // Start Phase B timer AFTER Phase A so Phase B always gets full time_budget_sec!
    auto t_phase_b = std::chrono::steady_clock::now();

    std::vector<int> global_best_seq = init_pool.empty() ? std::vector<int>(K, 0) : init_pool[0];
    int global_best_f1 = -1;
    int global_best_f2 = -1;
    int64_t global_best_energy = -1;

    // Shared elite pool across OpenMP threads for cross-pollination!
    std::vector<std::pair<int64_t, std::vector<int>>> elite_pool;

    if (found_flag.load()) {
        global_best_seq = solved_seq;
    } else {
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            bool endgame_mode = (tid & 1) == 1;
            std::mt19937_64 rng(20261212ULL + static_cast<uint64_t>(tid) * 104729ULL + static_cast<uint64_t>(target_T) * 7919ULL);
            std::vector<State512> pref(K + 1);
            std::vector<int> pref_sum(K + 1, 0);
            pref[0].init();

            auto rebuild_from = [&](const std::vector<int>& sq, int start_idx) {
                for (int i = start_idx; i < K; ++i) {
                    pref[i + 1] = pref[i];
                    g.advance_with_seed(pref[i + 1], sq[i]);
                    pref_sum[i + 1] = pref_sum[i] + pref[i + 1].B.count();
                }
            };

            // Ultra-fast wavefront energy evaluator (skips redundant spontaneous steps when saturated!)
            auto eval_energy = [&](const State512& end_st, int sum_b, int& f1_out, int& f2_out) -> int64_t {
                int bK = end_st.B.count();
                f1_out = g.spontaneous_count(end_st); // |F(B_K)| in 8 popcounts!
                if (f1_out >= 461) {
                    f2_out = 462;
                    return 1000000000000LL + static_cast<int64_t>(f1_out) * 10000000LL + bK * 1000LL + sum_b;
                }
                State512 s1 = end_st;
                g.advance_spontaneous(s1); // s1.B = F(B_K)
                f2_out = g.spontaneous_count(s1); // |F^2(B_K)|
                int w1_f1 = g.frontier_one_count(s1);
                int f3 = 462;
                if (f2_out < 462) {
                    State512 s2 = s1;
                    g.advance_spontaneous(s2);
                    f3 = g.spontaneous_count(s2);
                }
                if (endgame_mode) {
                    return static_cast<int64_t>(f1_out) * 5000000LL +
                           static_cast<int64_t>(f2_out) * 600000LL +
                           static_cast<int64_t>(bK) * 140000LL +
                           static_cast<int64_t>(f3) * 60000LL +
                           static_cast<int64_t>(sum_b) * 4000LL +
                           static_cast<int64_t>(w1_f1) * 2000LL;
                } else {
                    return static_cast<int64_t>(f1_out) * 650000LL +
                           static_cast<int64_t>(bK) * 380000LL +
                           static_cast<int64_t>(f2_out) * 300000LL +
                           static_cast<int64_t>(f3) * 90000LL +
                           static_cast<int64_t>(sum_b) * 14000LL +
                           static_cast<int64_t>(w1_f1) * 1500LL;
                }
            };

            auto record_candidate = [&](const std::vector<int>& sq, int f1, int f2, int64_t en) {
                if (f1 > global_best_f1 || (f1 == global_best_f1 && (f2 > global_best_f2 || (f2 == global_best_f2 && en > global_best_energy)))) {
                    #pragma omp critical
                    {
                        if (f1 > global_best_f1 || (f1 == global_best_f1 && (f2 > global_best_f2 || (f2 == global_best_f2 && en > global_best_energy)))) {
                            global_best_f1 = f1;
                            global_best_f2 = f2;
                            global_best_energy = en;
                            global_best_seq = sq;
                            if (f1 >= 461) found_flag.store(true);
                        }
                    }
                }
            };

            auto run_1opt = [&](std::vector<int>& cur_seq, int64_t& cur_val, uint64_t& local_ev, int max_passes) {
                rebuild_from(cur_seq, 0);
                for (int pass = 0; pass < max_passes && !found_flag.load(std::memory_order_relaxed); ++pass) {
                    bool improved = false;
                    for (int pos = K - 1; pos >= 0 && !found_flag.load(std::memory_order_relaxed); --pos) {
                        int best_v = cur_seq[pos];
                        int64_t best_v_val = cur_val;
                        int best_f1 = 0, best_f2 = 0;
                        for (int v = 0; v < O5Graph::NV; ++v) {
                            if (v == cur_seq[pos]) continue;
                            State512 tmp = pref[pos];
                            int sb = pref_sum[pos];
                            g.advance_with_seed(tmp, v);
                            sb += tmp.B.count();
                            for (int j = pos + 1; j < K; ++j) {
                                g.advance_with_seed(tmp, cur_seq[j]);
                                sb += tmp.B.count();
                            }
                            int nf1 = 0, nf2 = 0;
                            int64_t nval = eval_energy(tmp, sb, nf1, nf2);
                            ++local_ev;
                            if (nf1 >= 461) {
                                cur_seq[pos] = v;
                                cur_val = nval;
                                record_candidate(cur_seq, nf1, nf2, nval);
                                return;
                            }
                            if (nval > best_v_val) {
                                best_v_val = nval;
                                best_v = v;
                                best_f1 = nf1;
                                best_f2 = nf2;
                            }
                        }
                        if (best_v != cur_seq[pos]) {
                            cur_seq[pos] = best_v;
                            cur_val = best_v_val;
                            rebuild_from(cur_seq, pos);
                            record_candidate(cur_seq, best_f1, best_f2, best_v_val);
                            improved = true;
                        }
                    }
                    if (!improved) break;
                }
            };

            int restart_idx = tid;
            uint64_t local_ev = 0;
            while (!found_flag.load(std::memory_order_relaxed)) {
                double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_phase_b).count();
                if (elapsed >= time_budget_sec) break;

                std::vector<int> cur_seq(K);
                if (restart_idx < static_cast<int>(init_pool.size())) {
                    cur_seq = init_pool[restart_idx];
                } else {
                    bool took_elite = false;
                    #pragma omp critical
                    {
                        if (!elite_pool.empty() && (rng() & 1)) {
                            cur_seq = elite_pool[rng() % elite_pool.size()].second;
                            took_elite = true;
                        }
                    }
                    if (took_elite) {
                        // Crossover / 3-seed mutation of elite
                        for (int m = 0; m < 3; ++m) {
                            cur_seq[rng() % K] = static_cast<int>(rng() % O5Graph::NV);
                        }
                    } else {
                        cur_seq[0] = 0;
                        for (int i = 1; i < K; ++i) cur_seq[i] = static_cast<int>(rng() % O5Graph::NV);
                    }
                }
                restart_idx += omp_get_num_threads();

                rebuild_from(cur_seq, 0);
                int cur_f1 = 0, cur_f2 = 0;
                int64_t cur_val = eval_energy(pref[K], pref_sum[K], cur_f1, cur_f2);
                record_candidate(cur_seq, cur_f1, cur_f2, cur_val);
                if (found_flag.load(std::memory_order_relaxed)) break;

                // Polish initial warm-start immediately with 1-Opt first!
                run_1opt(cur_seq, cur_val, local_ev, 4);
                if (found_flag.load(std::memory_order_relaxed)) break;

                std::vector<int> best_local_seq = cur_seq;
                int64_t best_local_val = cur_val;

                // Simulated Annealing burst (45,000 ultra-fast incremental steps)
                double temp = endgame_mode ? 8000000.0 : 2500000.0;
                for (int it = 0; it < 45000 && !found_flag.load(std::memory_order_relaxed); ++it) {
                    if ((it & 2047) == 0) {
                        double el2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_phase_b).count();
                        if (el2 >= time_budget_sec) break;
                    }
                    int move_type = static_cast<int>(rng() & 7);
                    if (move_type < 5) {
                        int pos = static_cast<int>(rng() % K);
                        int nv = static_cast<int>(rng() % O5Graph::NV);
                        if (nv == cur_seq[pos]) continue;
                        State512 tmp = pref[pos];
                        int sb = pref_sum[pos];
                        g.advance_with_seed(tmp, nv);
                        sb += tmp.B.count();
                        for (int j = pos + 1; j < K; ++j) {
                            g.advance_with_seed(tmp, cur_seq[j]);
                            sb += tmp.B.count();
                        }
                        int nf1 = 0, nf2 = 0;
                        int64_t nval = eval_energy(tmp, sb, nf1, nf2);
                        ++local_ev;
                        if (nf1 >= 461) {
                            cur_seq[pos] = nv;
                            record_candidate(cur_seq, nf1, nf2, nval);
                            break;
                        }
                        int64_t diff = nval - cur_val;
                        bool accept = (diff >= 0);
                        if (!accept && static_cast<double>(diff) > -10.0 * temp) {
                            double prob = std::exp(static_cast<double>(diff) / temp);
                            accept = (std::generate_canonical<double, 24>(rng) < prob);
                        }
                        if (accept) {
                            cur_seq[pos] = nv;
                            rebuild_from(cur_seq, pos);
                            cur_val = nval;
                            if (nval > best_local_val) {
                                best_local_val = nval;
                                best_local_seq = cur_seq;
                                record_candidate(cur_seq, nf1, nf2, nval);
                            }
                        }
                    } else if (move_type == 5) {
                        if (K < 2) continue;
                        int p1 = static_cast<int>(rng() % K);
                        int p2 = static_cast<int>(rng() % K);
                        if (p1 == p2) continue;
                        if (p1 > p2) std::swap(p1, p2);
                        std::swap(cur_seq[p1], cur_seq[p2]);
                        State512 tmp = pref[p1];
                        int sb = pref_sum[p1];
                        for (int j = p1; j < K; ++j) {
                            g.advance_with_seed(tmp, cur_seq[j]);
                            sb += tmp.B.count();
                        }
                        int nf1 = 0, nf2 = 0;
                        int64_t nval = eval_energy(tmp, sb, nf1, nf2);
                        ++local_ev;
                        if (nf1 >= 461) {
                            record_candidate(cur_seq, nf1, nf2, nval);
                            break;
                        }
                        int64_t diff = nval - cur_val;
                        bool accept = (diff >= 0) || (static_cast<double>(diff) > -10.0 * temp && std::generate_canonical<double, 24>(rng) < std::exp(static_cast<double>(diff) / temp));
                        if (accept) {
                            rebuild_from(cur_seq, p1);
                            cur_val = nval;
                            if (nval > best_local_val) {
                                best_local_val = nval;
                                best_local_seq = cur_seq;
                                record_candidate(cur_seq, nf1, nf2, nval);
                            }
                        } else {
                            std::swap(cur_seq[p1], cur_seq[p2]);
                        }
                    } else {
                        if (K < 2) continue;
                        int p_del = static_cast<int>(rng() % K);
                        int p_ins = static_cast<int>(rng() % K);
                        int nv = static_cast<int>(rng() % O5Graph::NV);
                        auto cand = cur_seq;
                        cand.erase(cand.begin() + p_del);
                        cand.insert(cand.begin() + p_ins, nv);
                        int p_min = std::min(p_del, p_ins);
                        State512 tmp = pref[p_min];
                        int sb = pref_sum[p_min];
                        for (int j = p_min; j < K; ++j) {
                            g.advance_with_seed(tmp, cand[j]);
                            sb += tmp.B.count();
                        }
                        int nf1 = 0, nf2 = 0;
                        int64_t nval = eval_energy(tmp, sb, nf1, nf2);
                        ++local_ev;
                        if (nf1 >= 461) {
                            record_candidate(cand, nf1, nf2, nval);
                            break;
                        }
                        int64_t diff = nval - cur_val;
                        bool accept = (diff >= 0) || (static_cast<double>(diff) > -10.0 * temp && std::generate_canonical<double, 24>(rng) < std::exp(static_cast<double>(diff) / temp));
                        if (accept) {
                            cur_seq = std::move(cand);
                            rebuild_from(cur_seq, p_min);
                            cur_val = nval;
                            if (nval > best_local_val) {
                                best_local_val = nval;
                                best_local_seq = cur_seq;
                                record_candidate(cur_seq, nf1, nf2, nval);
                            }
                        }
                    }
                    temp *= 0.99986;
                }

                cur_seq = best_local_seq;
                cur_val = best_local_val;
                run_1opt(cur_seq, cur_val, local_ev, 5);
                if (cur_val > best_local_val) { best_local_val = cur_val; best_local_seq = cur_seq; }

                // Iterated Local Search (ILS) kicks + targeted last-2-position 2-Opt endgame!
                for (int ils = 0; ils < 10 && !found_flag.load(std::memory_order_relaxed); ++ils) {
                    double el3 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_phase_b).count();
                    if (el3 >= time_budget_sec) break;
                    auto kick = best_local_seq;
                    if ((ils & 1) == 0) {
                        int p_del = static_cast<int>(rng() % K);
                        int p_ins = static_cast<int>(rng() % K);
                        kick.erase(kick.begin() + p_del);
                        kick.insert(kick.begin() + p_ins, static_cast<int>(rng() % O5Graph::NV));
                    } else {
                        kick[rng() % K] = static_cast<int>(rng() % O5Graph::NV);
                        kick[rng() % K] = static_cast<int>(rng() % O5Graph::NV);
                    }
                    rebuild_from(kick, 0);
                    int kf1 = 0, kf2 = 0;
                    int64_t kval = eval_energy(pref[K], pref_sum[K], kf1, kf2);
                    run_1opt(kick, kval, local_ev, 4);
                    if (kval > best_local_val) {
                        best_local_val = kval;
                        best_local_seq = kick;
                    }
                }

                #pragma omp critical
                {
                    if (elite_pool.size() < 24) {
                        elite_pool.push_back({best_local_val, best_local_seq});
                    } else {
                        auto it_min = std::min_element(elite_pool.begin(), elite_pool.end(),
                            [](const auto& a, const auto& b) { return a.first < b.first; });
                        if (best_local_val > it_min->first) {
                            *it_min = {best_local_val, best_local_seq};
                        }
                    }
                }
            }
            total_evals.fetch_add(local_ev, std::memory_order_relaxed);
        }
    }

    State512 st_k; st_k.init();
    for (int i = 0; i < K; ++i) g.advance_with_seed(st_k, global_best_seq[i]);
    int f_bk = g.spontaneous_count(st_k);
    int last_seed = g.first_unburned_after_spont(st_k);
    if (f_bk < 461) {
        int best_f_bt = -1;
        int best_bt = -1;
        for (int v = 0; v < O5Graph::NV; ++v) {
            State512 tmp = st_k;
            g.advance_with_seed(tmp, v);
            int bt_c = tmp.B.count();
            int f_bt_c = g.spontaneous_count(tmp);
            if (bt_c > best_bt || (bt_c == best_bt && f_bt_c > best_f_bt)) {
                best_bt = bt_c;
                best_f_bt = f_bt_c;
                last_seed = v;
            }
        }
    }
    std::vector<int> full_seeds = global_best_seq;
    full_seeds.push_back(last_seed);
    auto traj = g.verify_naive(full_seeds);
    State512 st_end = st_k;
    g.advance_with_seed(st_end, last_seed);
    out.best_seeds = full_seeds;
    out.best_trajectory = traj;
    out.best_B_T = traj.back();
    out.best_F_BT = g.spontaneous_count(st_end);
    out.solved = (out.best_B_T == O5Graph::NV);
    out.evals = total_evals.load();
    out.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_total_start).count();
    return out;
}

static void print_int_vec(const std::vector<int>& v) {
    std::printf("[");
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) std::printf(", ");
        std::printf("%d", v[i]);
    }
    std::printf("]");
}

int main(int argc, char** argv) {
    double budget_per_T = 22.0;
    if (argc >= 2) budget_per_T = std::atof(argv[1]);

    KG93Result kg93 = solve_exact_kg93();

    O5Graph o5;
    o5.build();
    std::vector<int> prior_u18 = {148, 407, 189, 406, 147, 63, 146, 82, 122, 70, 180, 205, 244, 268, 131, 39, 289, 38};
    std::vector<int> prior_t17 = {148, 189, 406, 147, 63, 407, 187, 85, 354, 244, 180, 100, 307, 268, 270, 158, 24};
    auto tr18 = o5.verify_naive(prior_u18);
    require_true(tr18.back() == 462, "Prior U=18 witness verification failed");

    std::vector<std::vector<int>> warm = {prior_u18, prior_t17};
    std::vector<HorizonSearchResult> o5_runs;
    int best_upper_U = 18;
    std::vector<int> best_upper_witness = prior_u18;
    std::vector<int> best_upper_traj = tr18;

    for (int T_try : {17, 16, 15, 14}) {
        HorizonSearchResult r = search_o5_horizon(o5, T_try, warm, budget_per_T);
        o5_runs.push_back(r);
        if (r.solved) {
            best_upper_U = T_try;
            best_upper_witness = r.best_seeds;
            best_upper_traj = r.best_trajectory;
            warm.insert(warm.begin(), r.best_seeds);
        } else {
            if (T_try < best_upper_U - 1) break;
        }
    }

    std::printf("{\n");
    std::printf("  \"KG_9_3\": {\n");
    std::printf("    \"order\": %d, \"degree\": %d, \"edges\": %d, \"diameter\": %d, \"girth\": %d,\n",
                kg93.order, kg93.degree, kg93.edges, kg93.diameter, kg93.girth);
    std::printf("    \"exact_b2\": %d,\n", kg93.exact_b2);
    std::printf("    \"s9_orbit_counts\": "); print_int_vec(kg93.s9_orbit_counts); std::printf(",\n");
    std::printf("    \"exact_max_burned_by_round\": "); print_int_vec(kg93.max_burned_by_t); std::printf(",\n");
    std::printf("    \"brute_max_burned_by_round\": "); print_int_vec(kg93.brute_max_burned_by_t); std::printf(",\n");
    std::printf("    \"optimal_witness\": "); print_int_vec(kg93.optimal_witness); std::printf(",\n");
    std::printf("    \"optimal_trajectory\": "); print_int_vec(kg93.optimal_trajectory); std::printf(",\n");
    std::printf("    \"static_percolation_m2\": %d,\n", kg93.static_percolation_m2);
    std::printf("    \"static_m2_witness\": "); print_int_vec(kg93.static_m2_witness); std::printf(",\n");
    std::printf("    \"static_m2_closure_steps\": %d,\n", kg93.static_m2_steps);
    std::printf("    \"two_seed_5round_trajectory\": "); print_int_vec(kg93.two_seed_5round_trajectory); std::printf(",\n");
    std::printf("    \"elapsed_sec\": %.4f\n", kg93.elapsed_sec);
    std::printf("  },\n");
    std::printf("  \"O5_KG_11_5\": {\n");
    std::printf("    \"order\": 462, \"degree\": 6, \"edges\": 1386, \"diameter\": 5, \"girth\": 6,\n");
    std::printf("    \"lower_bound\": 13,\n");
    std::printf("    \"prior_upper_bound\": 18,\n");
    std::printf("    \"new_upper_bound\": %d,\n", best_upper_U);
    std::printf("    \"best_full_burn_witness\": "); print_int_vec(best_upper_witness); std::printf(",\n");
    std::printf("    \"best_full_burn_trajectory\": "); print_int_vec(best_upper_traj); std::printf(",\n");
    std::printf("    \"horizon_searches\": [\n");
    for (size_t i = 0; i < o5_runs.size(); ++i) {
        const auto& hr = o5_runs[i];
        std::printf("      {\"T\": %d, \"solved\": %s, \"best_B_T\": %d, \"best_F_BT\": %d, \"evals\": %llu, \"elapsed_sec\": %.3f, \"seeds\": ",
                    hr.target_T, hr.solved ? "true" : "false", hr.best_B_T, hr.best_F_BT,
                    static_cast<unsigned long long>(hr.evals), hr.elapsed_sec);
        print_int_vec(hr.best_seeds);
        std::printf(", \"trajectory\": ");
        print_int_vec(hr.best_trajectory);
        std::printf(" }%s\n", (i + 1 < o5_runs.size()) ? "," : "");
    }
    std::printf("    ]\n");
    std::printf("  }\n");
    std::printf("}\n");
    return 0;
}
