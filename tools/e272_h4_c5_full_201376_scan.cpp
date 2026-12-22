// Exact Exhaustive C(32, 5) = 201,376 (100,688 reflection-symmetry classes) Solver v2
// for Erdos Problem #272 H4 Case III (N = 33, z = 17, |C| = 5).
// Author: Alp Albayrak (Istanbul, Turkiye) / AlpLab Bulut v15 (mahokardas1)
// Exact Zero-Private-Kill peeling + forced-vertex reduction + exact greedy-coloring clique UB.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

static constexpr int N_VAL = 33;
static constexpr int Z_VAL = 17;
static constexpr uint64_t Z_BIT = 1ULL << (Z_VAL - 1);
static constexpr uint64_t ALL_N_BM = (1ULL << N_VAL) - 1ULL;
static constexpr uint64_t PTS_BM = ALL_N_BM ^ Z_BIT;
static constexpr int BASE_XY = 513;
static constexpr int KW = 8;  // 512 >= 464 non-AP pairs
static constexpr int VW = 8;  // 512 max vertices in Z_surv0

struct KillMask {
    uint64_t w[KW];
    KillMask() { std::memset(w, 0, sizeof(w)); }
    inline void clear_all() { std::memset(w, 0, sizeof(w)); }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void clear(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline bool any() const {
        uint64_t a = 0;
        for (int i = 0; i < KW; ++i) a |= w[i];
        return a != 0;
    }
    inline int popcount() const {
        int c = 0;
        for (int i = 0; i < KW; ++i) c += __builtin_popcountll(w[i]);
        return c;
    }
    inline void or_with(const KillMask& o) {
        for (int i = 0; i < KW; ++i) w[i] |= o.w[i];
    }
    inline KillMask operator|(const KillMask& o) const {
        KillMask r;
        for (int i = 0; i < KW; ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }
    inline KillMask operator&(const KillMask& o) const {
        KillMask r;
        for (int i = 0; i < KW; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    inline KillMask diff(const KillMask& o) const {
        KillMask r;
        for (int i = 0; i < KW; ++i) r.w[i] = w[i] & ~o.w[i];
        return r;
    }
};

struct VMask {
    uint64_t w[VW];
    VMask() { std::memset(w, 0, sizeof(w)); }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void clear(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline bool any() const {
        uint64_t a = 0;
        for (int i = 0; i < VW; ++i) a |= w[i];
        return a != 0;
    }
    inline int popcount() const {
        int c = 0;
        for (int i = 0; i < VW; ++i) c += __builtin_popcountll(w[i]);
        return c;
    }
    inline VMask operator&(const VMask& o) const {
        VMask r;
        for (int i = 0; i < VW; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    inline VMask andnot(const VMask& o) const {
        VMask r;
        for (int i = 0; i < VW; ++i) r.w[i] = w[i] & ~o.w[i];
        return r;
    }
    inline void xor_with(const VMask& o) {
        for (int i = 0; i < VW; ++i) w[i] ^= o.w[i];
    }
    inline bool intersects(const VMask& o) const {
        uint64_t a = 0;
        for (int i = 0; i < VW; ++i) a |= (w[i] & o.w[i]);
        return a != 0;
    }
    inline bool equals(const VMask& o) const {
        for (int i = 0; i < VW; ++i) if (w[i] != o.w[i]) return false;
        return true;
    }
};

static inline bool is_ap_bm(uint64_t m) {
    if (m == 0) return false;
    int pc = __builtin_popcountll(m);
    if (pc <= 2) return true;
    int a = __builtin_ctzll(m);
    m &= m - 1;
    int b = __builtin_ctzll(m);
    m &= m - 1;
    int d = b - a;
    while (m) {
        int c = __builtin_ctzll(m);
        if (c - b != d) return false;
        b = c;
        m &= m - 1;
    }
    return true;
}

// Fast open-addressing flat hash map with generation stamp (zero alloc per call)
struct FlatCandMap {
    static constexpr int CAP = 16384; // power of 2, plenty for any |cand_cov|
    static constexpr int MASK = CAP - 1;
    uint64_t keys[CAP];
    KillMask vals[CAP];
    uint32_t stamps[CAP];
    int used_slots[CAP];
    int used_cnt = 0;
    uint32_t gen = 0;

    FlatCandMap() { std::memset(stamps, 0, sizeof(stamps)); }
    inline void reset() {
        ++gen;
        if (gen == 0) { std::memset(stamps, 0, sizeof(stamps)); gen = 1; }
        used_cnt = 0;
    }
    static inline uint32_t hash64(uint64_t x) {
        x ^= x >> 33;
        x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33;
        return (uint32_t)x;
    }
    inline void insert_empty(uint64_t k) {
        int pos = hash64(k) & MASK;
        while (stamps[pos] == gen) {
            if (keys[pos] == k) return;
            pos = (pos + 1) & MASK;
        }
        stamps[pos] = gen;
        keys[pos] = k;
        vals[pos].clear_all();
        used_slots[used_cnt++] = pos;
    }
    inline void or_insert(uint64_t k, const KillMask& v) {
        int pos = hash64(k) & MASK;
        while (stamps[pos] == gen) {
            if (keys[pos] == k) {
                vals[pos].or_with(v);
                return;
            }
            pos = (pos + 1) & MASK;
        }
        stamps[pos] = gen;
        keys[pos] = k;
        vals[pos] = v;
        used_slots[used_cnt++] = pos;
    }
};

struct GlobalPrecomp {
    int pts[32];
    int num_nonap = 0;
    int pair_to_pid[34][34];
    std::vector<uint64_t> aps_no_z_ge3;
    std::vector<std::pair<uint64_t, KillMask>> aps_z_ge4;
    KillMask all_nonap_mask;

    GlobalPrecomp() {
        int idx = 0;
        for (int x = 1; x <= N_VAL; ++x) {
            if (x != Z_VAL) pts[idx++] = x;
        }
        std::memset(pair_to_pid, -1, sizeof(pair_to_pid));
        for (int i = 0; i < 32; ++i) {
            for (int j = i + 1; j < 32; ++j) {
                int a = pts[i], b = pts[j];
                uint64_t tbm = Z_BIT | (1ULL << (a - 1)) | (1ULL << (b - 1));
                if (!is_ap_bm(tbm)) {
                    int pid = num_nonap++;
                    pair_to_pid[a][b] = pid;
                    pair_to_pid[b][a] = pid;
                    all_nonap_mask.set(pid);
                }
            }
        }
        for (int d = 1; d < N_VAL; ++d) {
            for (int a = 1; a <= N_VAL - 2 * d; ++a) {
                uint64_t bm = (1ULL << (a - 1)) | (1ULL << (a + d - 1));
                int len = 2;
                for (int nxt = a + 2 * d; nxt <= N_VAL; nxt += d) {
                    bm |= (1ULL << (nxt - 1));
                    ++len;
                    if (bm & Z_BIT) {
                        if (len >= 4) {
                            KillMask km;
                            uint64_t rem = bm ^ Z_BIT;
                            int el[33], ec = 0;
                            while (rem) {
                                el[ec++] = __builtin_ctzll(rem) + 1;
                                rem &= rem - 1;
                            }
                            for (int i = 0; i < ec; ++i) {
                                for (int j = i + 1; j < ec; ++j) {
                                    int pid = pair_to_pid[el[i]][el[j]];
                                    if (pid >= 0) km.set(pid);
                                }
                            }
                            aps_z_ge4.push_back({bm, km});
                        }
                    } else {
                        aps_no_z_ge3.push_back(bm);
                    }
                }
            }
        }
    }
};

struct SolveResult {
    int max_G;
    int K_surv;
    int M0;
    std::vector<uint64_t> best_Z;
};

// Greedy coloring upper bound on maximum clique size in induced subgraph (exact!)
static inline int color_ub_64(uint64_t cm, const uint64_t* s_adj) {
    int colors = 0;
    while (cm) {
        ++colors;
        uint64_t rem = cm;
        uint64_t indep = 0;
        while (rem) {
            uint64_t lsb = rem & -rem;
            int v = __builtin_ctzll(lsb);
            indep |= lsb;
            rem &= ~(lsb | s_adj[v]);
        }
        cm ^= indep;
    }
    return colors;
}

static inline int color_ub_V(VMask cm, const std::vector<VMask>& s_adj) {
    int colors = 0;
    while (cm.any()) {
        ++colors;
        VMask rem = cm;
        VMask indep;
        for (int w = 0; w < VW; ++w) {
            while (rem.w[w]) {
                uint64_t lsb = rem.w[w] & -rem.w[w];
                int v = (w << 6) + __builtin_ctzll(lsb);
                indep.set(v);
                rem.clear(v);
                rem = rem.andnot(s_adj[v]);
            }
        }
        cm.xor_with(indep);
    }
    return colors;
}

struct ThreadScratch {
    FlatCandMap cand_cov;
    std::vector<uint64_t> aps_Q_bm;
    std::vector<uint64_t> by_elem_Q[34];
    std::vector<uint64_t> Z_surv0;
    std::vector<KillMask> Z_km0;
};

static SolveResult solve_one(const GlobalPrecomp& G, const std::array<int, 5>& c_abs, ThreadScratch& S) {
    uint64_t C_bm = 0;
    for (int x : c_abs) C_bm |= (1ULL << (x - 1));
    uint64_t Q_bm = PTS_BM ^ C_bm;

    int q_arr[27], qc = 0;
    {
        uint64_t t = Q_bm;
        while (t) {
            q_arr[qc++] = __builtin_ctzll(t) + 1;
            t &= t - 1;
        }
    }

    KillMask y_nonap_mask = G.all_nonap_mask;
    for (int i = 0; i < 5; ++i) {
        for (int j = i + 1; j < 5; ++j) {
            int pid = G.pair_to_pid[c_abs[i]][c_abs[j]];
            if (pid >= 0) y_nonap_mask.clear(pid);
        }
    }

    S.aps_Q_bm.clear();
    for (int i = 0; i < 27; ++i) S.aps_Q_bm.push_back(1ULL << (q_arr[i] - 1));
    for (int i = 0; i < 27; ++i) {
        uint64_t ba = 1ULL << (q_arr[i] - 1);
        for (int j = i + 1; j < 27; ++j) S.aps_Q_bm.push_back(ba | (1ULL << (q_arr[j] - 1)));
    }
    for (uint64_t pbm : G.aps_no_z_ge3) {
        if ((pbm & Q_bm) == pbm) S.aps_Q_bm.push_back(pbm);
    }

    for (int i = 0; i < 27; ++i) S.by_elem_Q[q_arr[i]].clear();
    for (uint64_t aq : S.aps_Q_bm) {
        uint64_t t = aq;
        while (t) {
            int v = __builtin_ctzll(t) + 1;
            S.by_elem_Q[v].push_back(aq);
            t &= t - 1;
        }
    }

    uint64_t c_bms[32];
    c_bms[0] = 0;
    int csz = 1;
    for (int i = 0; i < 5; ++i) {
        uint64_t xb = 1ULL << (c_abs[i] - 1);
        for (int j = 0; j < csz; ++j) c_bms[csz + j] = c_bms[j] | xb;
        csz *= 2;
    }

    S.cand_cov.reset();
    for (int i = 0; i < 27; ++i) {
        int q = q_arr[i];
        uint64_t aq = 1ULL << (q - 1);
        for (int k = 0; k < 32; ++k) {
            uint64_t s_bm = Z_BIT | aq | c_bms[k];
            if (__builtin_popcountll(s_bm) >= 4) S.cand_cov.insert_empty(s_bm);
        }
        int q2 = 2 * Z_VAL - q;
        if (q2 > q && ((Q_bm >> (q2 - 1)) & 1ULL)) {
            uint64_t aq2 = aq | (1ULL << (q2 - 1));
            for (int k = 0; k < 32; ++k) {
                uint64_t s_bm = Z_BIT | aq2 | c_bms[k];
                if (__builtin_popcountll(s_bm) >= 4) S.cand_cov.insert_empty(s_bm);
            }
        }
    }

    uint64_t valid_c[32];
    for (const auto& kv : G.aps_z_ge4) {
        uint64_t pbm = kv.first;
        const KillMask& ppm = kv.second;
        uint64_t p_q = pbm & Q_bm;
        uint64_t p_c = pbm & C_bm;
        int vc = 0;
        for (int k = 0; k < 32; ++k) {
            if ((c_bms[k] & p_c) == p_c) valid_c[vc++] = c_bms[k];
        }
        KillMask pm_y = ppm & y_nonap_mask;
        if (p_q == 0) {
            for (uint64_t aq : S.aps_Q_bm) {
                uint64_t base_s = Z_BIT | aq;
                for (int k = 0; k < vc; ++k) {
                    uint64_t s_bm = base_s | valid_c[k];
                    if (__builtin_popcountll(s_bm) >= 4) S.cand_cov.or_insert(s_bm, pm_y);
                }
            }
        } else {
            int first_q = __builtin_ctzll(p_q) + 1;
            for (uint64_t aq : S.by_elem_Q[first_q]) {
                if ((aq & p_q) == p_q) {
                    uint64_t base_s = Z_BIT | aq;
                    for (int k = 0; k < vc; ++k) {
                        uint64_t s_bm = base_s | valid_c[k];
                        if (__builtin_popcountll(s_bm) >= 4) S.cand_cov.or_insert(s_bm, pm_y);
                    }
                }
            }
        }
    }

    S.Z_surv0.clear();
    S.Z_km0.clear();
    for (int u = 0; u < S.cand_cov.used_cnt; ++u) {
        int slot = S.cand_cov.used_slots[u];
        uint64_t s_bm = S.cand_cov.keys[slot];
        const KillMask& cov = S.cand_cov.vals[slot];
        uint64_t rem = s_bm ^ Z_BIT;
        int elems[33], ec = 0;
        while (rem) {
            elems[ec++] = __builtin_ctzll(rem) + 1;
            rem &= rem - 1;
        }
        bool ok = true;
        KillMask km;
        for (int i = 0; i < ec && ok; ++i) {
            int a = elems[i];
            for (int j = i + 1; j < ec; ++j) {
                int pid = G.pair_to_pid[a][elems[j]];
                if (pid >= 0 && y_nonap_mask.test(pid)) {
                    if (!cov.test(pid)) {
                        ok = false;
                        break;
                    }
                    km.set(pid);
                }
            }
        }
        if (ok) {
            S.Z_surv0.push_back(s_bm);
            S.Z_km0.push_back(km);
        }
    }

    int M0 = (int)S.Z_surv0.size();
    if (M0 == 0) return {BASE_XY, 0, 0, {}};
    if (M0 > VW * 64) {
        std::cerr << "FATAL: M0=" << M0 << " exceeds VW*64=" << (VW * 64) << "\n";
        std::exit(2);
    }

    std::vector<VMask> adj(M0);
    for (int i = 0; i < M0; ++i) {
        uint64_t si = S.Z_surv0[i];
        for (int j = i + 1; j < M0; ++j) {
            if (is_ap_bm(si & S.Z_surv0[j])) {
                adj[i].set(j);
                adj[j].set(i);
            }
        }
    }

    std::vector<std::vector<int>> kill_lists(M0);
    VMask who_kills[512];
    for (int i = 0; i < M0; ++i) {
        for (int w = 0; w < KW; ++w) {
            uint64_t bits = S.Z_km0[i].w[w];
            while (bits) {
                int pid = (w << 6) + __builtin_ctzll(bits);
                bits &= bits - 1;
                kill_lists[i].push_back(pid);
                who_kills[pid].set(i);
            }
        }
    }

    // Static Zero-Private-Kill peeling
    VMask active;
    for (int i = 0; i < M0; ++i) active.set(i);
    while (true) {
        VMask remove;
        for (int w = 0; w < VW; ++w) {
            uint64_t bits = active.w[w];
            while (bits) {
                int i = (w << 6) + __builtin_ctzll(bits);
                bits &= bits - 1;
                VMask nb = adj[i] & active;
                for (int pid : kill_lists[i]) {
                    if (!nb.intersects(who_kills[pid])) {
                        remove.set(i);
                        break;
                    }
                }
            }
        }
        if (!remove.any()) break;
        active.xor_with(remove);
    }

    std::vector<int> surv;
    for (int w = 0; w < VW; ++w) {
        uint64_t bits = active.w[w];
        while (bits) {
            surv.push_back((w << 6) + __builtin_ctzll(bits));
            bits &= bits - 1;
        }
    }
    int K = (int)surv.size();
    if (K == 0) return {BASE_XY, 0, M0, {}};

    if (K <= 64) {
        uint64_t s_adj[64];
        KillMask s_km[64];
        int idx_map[VW * 64];
        for (int pos = 0; pos < K; ++pos) idx_map[surv[pos]] = pos;
        uint64_t s_who[512];
        std::memset(s_who, 0, sizeof(s_who));

        for (int pos = 0; pos < K; ++pos) {
            int orig = surv[pos];
            uint64_t m = 0;
            VMask nb = adj[orig] & active;
            for (int w = 0; w < VW; ++w) {
                uint64_t bits = nb.w[w];
                while (bits) {
                    int j = (w << 6) + __builtin_ctzll(bits);
                    bits &= bits - 1;
                    m |= (1ULL << idx_map[j]);
                }
            }
            s_adj[pos] = m;
            s_km[pos] = S.Z_km0[orig];
            for (int pid : kill_lists[orig]) s_who[pid] |= (1ULL << pos);
        }

        int best_f = 0;
        std::vector<int> best_cl;
        std::vector<int> cur_list;
        cur_list.reserve(K);

        auto peel_dyn = [&](uint64_t cm, int cur_len, const KillMask& cur_km, int cur_kc) -> uint64_t {
            while (cm) {
                uint64_t drop = 0;
                uint64_t tmp = cm;
                while (tmp) {
                    uint64_t lsb = tmp & -tmp;
                    int v = __builtin_ctzll(lsb);
                    tmp ^= lsb;
                    uint64_t nb = s_adj[v] & cm;
                    KillMask new_km = s_km[v].diff(cur_km);
                    int new_kc = new_km.popcount();
                    if (cur_len + 1 + __builtin_popcountll(nb) - (cur_kc + new_kc) <= best_f) {
                        drop |= lsb;
                        continue;
                    }
                    if (new_kc) {
                        bool bad = false;
                        for (int w = 0; w < KW && !bad; ++w) {
                            uint64_t bits = new_km.w[w];
                            while (bits) {
                                int pid = (w << 6) + __builtin_ctzll(bits);
                                bits &= bits - 1;
                                if ((nb & s_who[pid]) == 0) {
                                    bad = true;
                                    break;
                                }
                            }
                        }
                        if (bad) drop |= lsb;
                    }
                }
                if (!drop) break;
                cm ^= drop;
            }
            return cm;
        };

        auto dfs = [&](auto&& self, uint64_t cand_mask, const KillMask& cur_km, int cur_kc) -> void {
            int f_val = (int)cur_list.size() - cur_kc;
            if (f_val > best_f) {
                best_f = f_val;
                best_cl = cur_list;
            }
            cand_mask = peel_dyn(cand_mask, (int)cur_list.size(), cur_km, cur_kc);
            if (!cand_mask) return;
            if ((int)cur_list.size() + color_ub_64(cand_mask, s_adj) - cur_kc <= best_f) return;

            int pushed = 0;
            uint64_t tmp_f = cand_mask;
            while (tmp_f) {
                uint64_t lsb = tmp_f & -tmp_f;
                int v = __builtin_ctzll(lsb);
                tmp_f ^= lsb;
                if (!s_km[v].diff(cur_km).any()) {
                    uint64_t others = cand_mask ^ lsb;
                    if ((s_adj[v] & others) == others) {
                        cur_list.push_back(surv[v]);
                        ++pushed;
                        cand_mask = others;
                    }
                }
            }
            if (pushed) {
                f_val = (int)cur_list.size() - cur_kc;
                if (f_val > best_f) {
                    best_f = f_val;
                    best_cl = cur_list;
                }
                cand_mask = peel_dyn(cand_mask, (int)cur_list.size(), cur_km, cur_kc);
                if (!cand_mask || (int)cur_list.size() + color_ub_64(cand_mask, s_adj) - cur_kc <= best_f) {
                    cur_list.resize(cur_list.size() - pushed);
                    return;
                }
            }

            int best_v = -1;
            std::pair<int, int> best_key = {-1, -1};
            uint64_t tmp_p = cand_mask;
            while (tmp_p) {
                uint64_t lsb = tmp_p & -tmp_p;
                int v = __builtin_ctzll(lsb);
                tmp_p ^= lsb;
                int nk = s_km[v].diff(cur_km).popcount();
                int deg_c = __builtin_popcountll(s_adj[v] & cand_mask);
                std::pair<int, int> key = {nk == 0 ? 1000 - deg_c : nk, -deg_c};
                if (key > best_key) {
                    best_key = key;
                    best_v = v;
                }
            }
            int v = best_v;
            uint64_t rem = cand_mask ^ (1ULL << v);
            cur_list.push_back(surv[v]);
            KillMask next_km = cur_km | s_km[v];
            self(self, rem & s_adj[v], next_km, next_km.popcount());
            cur_list.pop_back();
            self(self, rem, cur_km, cur_kc);
            if (pushed) cur_list.resize(cur_list.size() - pushed);
        };

        uint64_t init_mask = (K == 64) ? ~0ULL : ((1ULL << K) - 1ULL);
        dfs(dfs, init_mask, KillMask(), 0);
        std::vector<uint64_t> best_Z;
        best_Z.reserve(best_cl.size());
        for (int id : best_cl) best_Z.push_back(S.Z_surv0[id]);
        return {BASE_XY + best_f, K, M0, std::move(best_Z)};
    } else {
        std::vector<VMask> s_adj(K);
        std::vector<KillMask> s_km(K);
        int idx_map[VW * 64];
        for (int pos = 0; pos < K; ++pos) idx_map[surv[pos]] = pos;
        VMask s_who[512];
        for (int pos = 0; pos < K; ++pos) {
            int orig = surv[pos];
            VMask nb = adj[orig] & active;
            for (int w = 0; w < VW; ++w) {
                uint64_t bits = nb.w[w];
                while (bits) {
                    int j = (w << 6) + __builtin_ctzll(bits);
                    bits &= bits - 1;
                    s_adj[pos].set(idx_map[j]);
                }
            }
            s_km[pos] = S.Z_km0[orig];
            for (int pid : kill_lists[orig]) s_who[pid].set(pos);
        }

        int best_f = 0;
        std::vector<int> best_cl;
        std::vector<int> cur_list;

        auto peel_dyn = [&](VMask cm, int cur_len, const KillMask& cur_km, int cur_kc) -> VMask {
            while (cm.any()) {
                VMask drop;
                for (int w = 0; w < VW; ++w) {
                    uint64_t bits = cm.w[w];
                    while (bits) {
                        int v = (w << 6) + __builtin_ctzll(bits);
                        bits &= bits - 1;
                        VMask nb = s_adj[v] & cm;
                        KillMask new_km = s_km[v].diff(cur_km);
                        int new_kc = new_km.popcount();
                        if (cur_len + 1 + nb.popcount() - (cur_kc + new_kc) <= best_f) {
                            drop.set(v);
                            continue;
                        }
                        if (new_kc) {
                            bool bad = false;
                            for (int kw = 0; kw < KW && !bad; ++kw) {
                                uint64_t kb = new_km.w[kw];
                                while (kb) {
                                    int pid = (kw << 6) + __builtin_ctzll(kb);
                                    kb &= kb - 1;
                                    if (!nb.intersects(s_who[pid])) {
                                        bad = true;
                                        break;
                                    }
                                }
                            }
                            if (bad) drop.set(v);
                        }
                    }
                }
                if (!drop.any()) break;
                cm.xor_with(drop);
            }
            return cm;
        };

        auto dfs = [&](auto&& self, VMask cand_mask, const KillMask& cur_km, int cur_kc) -> void {
            int f_val = (int)cur_list.size() - cur_kc;
            if (f_val > best_f) {
                best_f = f_val;
                best_cl = cur_list;
            }
            cand_mask = peel_dyn(cand_mask, (int)cur_list.size(), cur_km, cur_kc);
            if (!cand_mask.any()) return;
            if ((int)cur_list.size() + color_ub_V(cand_mask, s_adj) - cur_kc <= best_f) return;

            int pushed = 0;
            for (int w = 0; w < VW; ++w) {
                uint64_t bits = cand_mask.w[w];
                while (bits) {
                    int v = (w << 6) + __builtin_ctzll(bits);
                    bits &= bits - 1;
                    if (!s_km[v].diff(cur_km).any()) {
                        VMask others = cand_mask;
                        others.clear(v);
                        if ((s_adj[v] & others).equals(others)) {
                            cur_list.push_back(surv[v]);
                            ++pushed;
                            cand_mask = others;
                        }
                    }
                }
            }
            if (pushed) {
                f_val = (int)cur_list.size() - cur_kc;
                if (f_val > best_f) {
                    best_f = f_val;
                    best_cl = cur_list;
                }
                cand_mask = peel_dyn(cand_mask, (int)cur_list.size(), cur_km, cur_kc);
                if (!cand_mask.any() || (int)cur_list.size() + color_ub_V(cand_mask, s_adj) - cur_kc <= best_f) {
                    cur_list.resize(cur_list.size() - pushed);
                    return;
                }
            }

            int best_v = -1;
            std::pair<int, int> best_key = {-1, -1};
            for (int w = 0; w < VW; ++w) {
                uint64_t bits = cand_mask.w[w];
                while (bits) {
                    int v = (w << 6) + __builtin_ctzll(bits);
                    bits &= bits - 1;
                    int nk = s_km[v].diff(cur_km).popcount();
                    int deg_c = (s_adj[v] & cand_mask).popcount();
                    std::pair<int, int> key = {nk == 0 ? 1000 - deg_c : nk, -deg_c};
                    if (key > best_key) {
                        best_key = key;
                        best_v = v;
                    }
                }
            }
            int v = best_v;
            VMask rem = cand_mask;
            rem.clear(v);
            cur_list.push_back(surv[v]);
            KillMask next_km = cur_km | s_km[v];
            self(self, rem & s_adj[v], next_km, next_km.popcount());
            cur_list.pop_back();
            self(self, rem, cur_km, cur_kc);
            if (pushed) cur_list.resize(cur_list.size() - pushed);
        };

        VMask init_mask;
        for (int pos = 0; pos < K; ++pos) init_mask.set(pos);
        dfs(dfs, init_mask, KillMask(), 0);
        std::vector<uint64_t> best_Z;
        best_Z.reserve(best_cl.size());
        for (int id : best_cl) best_Z.push_back(S.Z_surv0[id]);
        return {BASE_XY + best_f, K, M0, std::move(best_Z)};
    }
}

static std::string fmt_arr(const std::array<int, 5>& a) {
    std::ostringstream oss;
    oss << "[" << a[0] << "," << a[1] << "," << a[2] << "," << a[3] << "," << a[4] << "]";
    return oss.str();
}

static std::string fmt_bm_list(const std::vector<uint64_t>& v) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) oss << ",";
        oss << "[";
        uint64_t bm = v[i];
        bool f = true;
        while (bm) {
            if (!f) oss << ",";
            oss << (__builtin_ctzll(bm) + 1);
            f = false;
            bm &= bm - 1;
        }
        oss << "]";
    }
    oss << "]";
    return oss.str();
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    GlobalPrecomp G;

    std::vector<std::array<int, 5>> reps;
    reps.reserve(100688);
    int total_c5 = 0;
    for (int i0 = 0; i0 < 32; ++i0)
    for (int i1 = i0 + 1; i1 < 32; ++i1)
    for (int i2 = i1 + 1; i2 < 32; ++i2)
    for (int i3 = i2 + 1; i3 < 32; ++i3)
    for (int i4 = i3 + 1; i4 < 32; ++i4) {
        ++total_c5;
        std::array<int, 5> a = {G.pts[i0], G.pts[i1], G.pts[i2], G.pts[i3], G.pts[i4]};
        std::array<int, 5> r = {34 - a[4], 34 - a[3], 34 - a[2], 34 - a[1], 34 - a[0]};
        if (a < r) reps.push_back(a);
    }

    if (total_c5 != 201376 || (int)reps.size() != 100688) {
        std::cerr << "FATAL: count mismatch\n";
        return 1;
    }

    std::atomic<int> done{0};
    std::mutex mtx;
    int hist[600];
    std::memset(hist, 0, sizeof(hist));
    int global_max_G = 0, max_M0 = 0, max_K = 0, count_K_gt64 = 0;

    struct Hit {
        int max_G;
        int z_len;
        int K_surv;
        int M0;
        std::array<int, 5> c_abs;
        std::vector<uint64_t> best_Z;
    };
    std::vector<Hit> hits_ge_522;

    #pragma omp parallel
    {
        ThreadScratch scratch;
        int l_hist[600];
        std::memset(l_hist, 0, sizeof(l_hist));
        int l_max_G = 0, l_max_M0 = 0, l_max_K = 0, l_gt64 = 0;
        std::vector<Hit> l_hits;

        #pragma omp for schedule(dynamic, 128)
        for (int idx = 0; idx < (int)reps.size(); ++idx) {
            auto ts0 = std::chrono::steady_clock::now();
            SolveResult res = solve_one(G, reps[idx], scratch);
            auto ts1 = std::chrono::steady_clock::now();
            double dt = std::chrono::duration<double>(ts1 - ts0).count();
            if (dt > 0.25) {
                std::lock_guard<std::mutex> lk(mtx);
                std::cerr << "[slow] C=" << fmt_arr(reps[idx]) << " K=" << res.K_surv
                          << " M0=" << res.M0 << " max_G=" << res.max_G << " dt=" << dt << "s\n";
            }
            l_hist[res.max_G]++;
            if (res.max_G > l_max_G) l_max_G = res.max_G;
            if (res.M0 > l_max_M0) l_max_M0 = res.M0;
            if (res.K_surv > l_max_K) l_max_K = res.K_surv;
            if (res.K_surv > 64) l_gt64++;
            if (res.max_G >= 522) {
                std::sort(res.best_Z.begin(), res.best_Z.end());
                l_hits.push_back({res.max_G, (int)res.best_Z.size(), res.K_surv, res.M0, reps[idx], std::move(res.best_Z)});
            }
            int d = done.fetch_add(1, std::memory_order_relaxed) + 1;
            if (d % 20000 == 0) {
                auto now = std::chrono::steady_clock::now();
                double sec = std::chrono::duration<double>(now - t0).count();
                std::lock_guard<std::mutex> lk(mtx);
                std::cerr << "[progress] " << d << "/100688 (" << sec << "s)\n";
            }
        }

        std::lock_guard<std::mutex> lk(mtx);
        for (int v = 0; v < 600; ++v) hist[v] += l_hist[v];
        if (l_max_G > global_max_G) global_max_G = l_max_G;
        if (l_max_M0 > max_M0) max_M0 = l_max_M0;
        if (l_max_K > max_K) max_K = l_max_K;
        count_K_gt64 += l_gt64;
        for (auto& h : l_hits) hits_ge_522.push_back(std::move(h));
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();

    std::sort(hits_ge_522.begin(), hits_ge_522.end(), [](const Hit& a, const Hit& b) {
        if (a.max_G != b.max_G) return a.max_G > b.max_G;
        return a.c_abs < b.c_abs;
    });

    std::cout << "{\n";
    std::cout << "  \"N\": " << N_VAL << ", \"z\": " << Z_VAL << ", \"c\": 5,\n";
    std::cout << "  \"total_C32_5\": " << total_c5 << ",\n";
    std::cout << "  \"symmetry_classes_solved\": " << reps.size() << ",\n";
    std::cout << "  \"global_max_G\": " << global_max_G << ",\n";
    std::cout << "  \"global_max_F_with_Q\": " << (global_max_G + 1) << ",\n";
    std::cout << "  \"max_M0\": " << max_M0 << ", \"max_K_surv\": " << max_K << ", \"count_K_gt64\": " << count_K_gt64 << ",\n";
    std::cout << "  \"elapsed_sec\": " << elapsed << ",\n";
    std::cout << "  \"histogram_symmetry_classes\": {";
    bool first = true;
    for (int v = 0; v < 600; ++v) {
        if (hist[v] > 0) {
            if (!first) std::cout << ", ";
            std::cout << "\"" << v << "\": " << hist[v];
            first = false;
        }
    }
    std::cout << "},\n";
    std::cout << "  \"hits_ge_522_count\": " << hits_ge_522.size() << ",\n";
    std::cout << "  \"hits_ge_522\": [\n";
    for (size_t i = 0; i < hits_ge_522.size(); ++i) {
        const auto& h = hits_ge_522[i];
        std::cout << "    {\"max_G\": " << h.max_G << ", \"C_abs\": " << fmt_arr(h.c_abs)
                  << ", \"Z_len\": " << h.z_len << ", \"K_surv\": " << h.K_surv << ", \"M0\": " << h.M0
                  << ", \"best_Z\": " << fmt_bm_list(h.best_Z) << "}";
        if (i + 1 < hits_ge_522.size()) std::cout << ",";
        std::cout << "\n";
    }
    std::cout << "  ]\n";
    std::cout << "}\n";
    return 0;
}
