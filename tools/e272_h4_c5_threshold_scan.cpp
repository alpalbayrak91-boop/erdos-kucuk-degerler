#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

struct Bitset256 {
    uint64_t w[4];
    Bitset256() { w[0] = w[1] = w[2] = w[3] = 0; }
    inline void set(int idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    inline void clear_bit(int idx) { w[idx >> 6] &= ~(1ULL << (idx & 63)); }
    inline bool test(int idx) const { return (w[idx >> 6] >> (idx & 63)) & 1ULL; }
    inline void or_with(const Bitset256& o) { for (int i = 0; i < 4; ++i) w[i] |= o.w[i]; }
    inline void and_not_with(const Bitset256& o) { for (int i = 0; i < 4; ++i) w[i] &= ~o.w[i]; }
    inline Bitset256 operator&(const Bitset256& o) const {
        Bitset256 r; for (int i = 0; i < 4; ++i) r.w[i] = w[i] & o.w[i]; return r;
    }
    inline bool intersects(const Bitset256& o) const {
        return ((w[0] & o.w[0]) | (w[1] & o.w[1]) | (w[2] & o.w[2]) | (w[3] & o.w[3])) != 0;
    }
    inline bool is_superset_of(const Bitset256& o) const {
        return ((w[0] & o.w[0]) == o.w[0]) && ((w[1] & o.w[1]) == o.w[1]) &&
               ((w[2] & o.w[2]) == o.w[2]) && ((w[3] & o.w[3]) == o.w[3]);
    }
    inline int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    inline bool any() const { return (w[0] | w[1] | w[2] | w[3]) != 0; }
};

struct Bitset512 {
    uint64_t w[8];
    Bitset512() { std::memset(w, 0, sizeof(w)); }
    inline void set(int idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    inline bool test(int idx) const { return (w[idx >> 6] >> (idx & 63)) & 1ULL; }
    inline void or_with(const Bitset512& o) { for (int i = 0; i < 8; ++i) w[i] |= o.w[i]; }
    inline void and_not_with(const Bitset512& o) { for (int i = 0; i < 8; ++i) w[i] &= ~o.w[i]; }
    inline int popcount() const {
        int c = 0; for (int i = 0; i < 8; ++i) c += __builtin_popcountll(w[i]); return c;
    }
    inline bool any() const {
        uint64_t a = 0; for (int i = 0; i < 8; ++i) a |= w[i]; return a != 0;
    }
};

struct Solver {
    int N, Z, M_PTS, BASE;
    bool is_ap_triple_z[32][32];
    int16_t nonap_pair_id[32][32];
    int num_nonap_pairs = 0;
    std::vector<uint32_t> aps_z_ge4_mask;
    std::vector<Bitset512> aps_z_ge4_pmask;
    static constexpr uint32_t HT_SIZE = 2048;
    static constexpr uint32_t HT_MASK = HT_SIZE - 1;
    uint32_t ap4_ht[HT_SIZE];
    std::vector<uint32_t> aps_no_z_ge3;
    uint32_t ap_partners_with_z[32];

    inline int bit_to_val(int b) const { return (b < Z - 1) ? (b + 1) : (b + 2); }
    inline int val_to_bit(int v) const { return (v < Z) ? (v - 1) : (v - 2); }

    Solver(int n_, int z_) : N(n_), Z(z_), M_PTS(n_ - 1), BASE(n_ * (n_ - 1) / 2 - 15) {
        std::memset(is_ap_triple_z, 0, sizeof(is_ap_triple_z));
        std::memset(nonap_pair_id, -1, sizeof(nonap_pair_id));
        std::memset(ap4_ht, 0, sizeof(ap4_ht));
        std::memset(ap_partners_with_z, 0, sizeof(ap_partners_with_z));
        auto is_ap3 = [](int a, int b, int c) {
            int arr[3] = {a, b, c};
            std::sort(arr, arr + 3);
            return (arr[1] - arr[0]) == (arr[2] - arr[1]);
        };
        for (int i = 0; i < M_PTS; ++i) {
            for (int j = i + 1; j < M_PTS; ++j) {
                int vi = bit_to_val(i), vj = bit_to_val(j);
                if (is_ap3(Z, vi, vj)) {
                    is_ap_triple_z[i][j] = is_ap_triple_z[j][i] = true;
                    ap_partners_with_z[i] |= (1U << j);
                    ap_partners_with_z[j] |= (1U << i);
                } else {
                    int16_t pid = static_cast<int16_t>(num_nonap_pairs++);
                    nonap_pair_id[i][j] = nonap_pair_id[j][i] = pid;
                }
            }
        }
        std::vector<uint32_t> tmp_z4, tmp_noz3;
        for (int d = 1; d < N; ++d) {
            for (int a = 1; a + 2 * d <= N; ++a) {
                uint32_t mask = 0; bool has_z = false; int len = 0;
                for (int x = a; x <= N; x += d) {
                    if (x == Z) has_z = true;
                    else mask |= (1U << val_to_bit(x));
                    ++len;
                    if (len >= 3) {
                        if (has_z) { if (len >= 4) tmp_z4.push_back(mask); }
                        else tmp_noz3.push_back(mask);
                    }
                }
            }
        }
        std::sort(tmp_z4.begin(), tmp_z4.end());
        tmp_z4.erase(std::unique(tmp_z4.begin(), tmp_z4.end()), tmp_z4.end());
        std::sort(tmp_noz3.begin(), tmp_noz3.end());
        tmp_noz3.erase(std::unique(tmp_noz3.begin(), tmp_noz3.end()), tmp_noz3.end());
        aps_z_ge4_mask = std::move(tmp_z4);
        aps_no_z_ge3 = std::move(tmp_noz3);
        aps_z_ge4_pmask.resize(aps_z_ge4_mask.size());
        for (size_t idx = 0; idx < aps_z_ge4_mask.size(); ++idx) {
            uint32_t m = aps_z_ge4_mask[idx];
            uint32_t h = (m * 2654435761U) >> (32 - 11);
            while (ap4_ht[h] != 0) h = (h + 1) & HT_MASK;
            ap4_ht[h] = m;
            int bits[32], cnt = 0; uint32_t t = m;
            while (t) { bits[cnt++] = __builtin_ctz(t); t &= (t - 1); }
            for (int i = 0; i < cnt; ++i)
                for (int j = i + 1; j < cnt; ++j) {
                    int16_t pid = nonap_pair_id[bits[i]][bits[j]];
                    if (pid >= 0) aps_z_ge4_pmask[idx].set(pid);
                }
        }
    }

    inline bool is_ap_with_z(uint32_t inter) const {
        int pc = __builtin_popcount(inter);
        if (pc <= 1) return true;
        if (pc == 2) {
            int b1 = __builtin_ctz(inter);
            int b2 = __builtin_ctz(inter & (inter - 1));
            return is_ap_triple_z[b1][b2];
        }
        uint32_t h = (inter * 2654435761U) >> (32 - 11);
        while (ap4_ht[h] != 0) {
            if (ap4_ht[h] == inter) return true;
            h = (h + 1) & HT_MASK;
        }
        return false;
    }

    uint32_t reflect_mask(uint32_t m) const {
        uint32_t r = 0;
        while (m) {
            int b = __builtin_ctz(m);
            int rv = (N + 1) - bit_to_val(b);
            r |= (1U << val_to_bit(rv));
            m &= (m - 1);
        }
        return r;
    }

    std::string mask_to_str(uint32_t m) const {
        std::ostringstream oss; oss << "["; bool f = true;
        for (int b = 0; b < M_PTS; ++b) if ((m >> b) & 1U) {
            if (!f) oss << ","; oss << bit_to_val(b); f = false;
        }
        oss << "]"; return oss.str();
    }
};

struct Work {
    const Solver& S;
    std::vector<uint32_t> aps_Q, by_elem_Q[32], z_surv0;
    std::unordered_map<uint32_t, Bitset512> cand_cov;
    std::vector<Bitset512> z_km0;
    std::vector<std::vector<int16_t>> z_kl0;
    uint64_t s_adj64[64], pid_who64[512];
    Bitset512 s_km64[64], s_km256[256];
    Bitset256 s_adj256[256], pid_who256[512];
    int best_f = 0;

    explicit Work(const Solver& s) : S(s) {
        aps_Q.reserve(1024); cand_cov.reserve(2048);
    }

    inline uint64_t peel64(uint64_t cm, int cl, const Bitset512& ckm, int ckc) {
        while (cm) {
            uint64_t drop = 0, tmp = cm;
            while (tmp) {
                uint64_t lsb = tmp & -tmp; int v = __builtin_ctzll(lsb); tmp ^= lsb;
                uint64_t nb = s_adj64[v] & cm; int nbc = __builtin_popcountll(nb);
                Bitset512 nk = s_km64[v]; nk.and_not_with(ckm); int nkc = nk.popcount();
                if (cl + 1 + nbc - (ckc + nkc) <= best_f) { drop |= lsb; continue; }
                if (nkc > 0) {
                    bool dead = false;
                    for (int wi = 0; wi < 8 && !dead; ++wi) {
                        uint64_t wd = nk.w[wi];
                        while (wd) {
                            int b = __builtin_ctzll(wd); wd &= (wd - 1);
                            if ((nb & pid_who64[(wi << 6) | b]) == 0) { dead = true; break; }
                        }
                    }
                    if (dead) drop |= lsb;
                }
            }
            if (!drop) break;
            cm ^= drop;
        }
        return cm;
    }

    void dfs64(uint64_t cm, int cl, const Bitset512& ckm, int ckc) {
        if (cl - ckc > best_f) best_f = cl - ckc;
        cm = peel64(cm, cl, ckm, ckc);
        if (!cm) return;
        int forced = 0;
        {
            uint64_t tmp = cm;
            while (tmp) {
                uint64_t lsb = tmp & -tmp; int v = __builtin_ctzll(lsb); tmp ^= lsb;
                Bitset512 nk = s_km64[v]; nk.and_not_with(ckm);
                if (!nk.any()) {
                    uint64_t others = cm ^ lsb;
                    if ((s_adj64[v] & others) == others) { ++forced; cm = others; }
                }
            }
        }
        if (forced) {
            cl += forced;
            if (cl - ckc > best_f) best_f = cl - ckc;
            cm = peel64(cm, cl, ckm, ckc);
            if (!cm) return;
        }
        int bv = -1, bk1 = -1000000, bk2 = -1000000;
        uint64_t tmp = cm;
        while (tmp) {
            uint64_t lsb = tmp & -tmp; int v = __builtin_ctzll(lsb); tmp ^= lsb;
            Bitset512 nk = s_km64[v]; nk.and_not_with(ckm); int nkc = nk.popcount();
            int dc = __builtin_popcountll(s_adj64[v] & cm);
            int k1 = (nkc == 0) ? (1000 - dc) : nkc, k2 = -dc;
            if (k1 > bk1 || (k1 == bk1 && k2 > bk2)) { bk1 = k1; bk2 = k2; bv = v; }
        }
        uint64_t rem = cm ^ (1ULL << bv);
        Bitset512 nkm = ckm; nkm.or_with(s_km64[bv]);
        dfs64(rem & s_adj64[bv], cl + 1, nkm, nkm.popcount());
        dfs64(rem, cl, ckm, ckc);
    }

    inline Bitset256 peel256(Bitset256 cm, int cl, const Bitset512& ckm, int ckc) {
        while (cm.any()) {
            Bitset256 drop;
            for (int w = 0; w < 4; ++w) {
                uint64_t wd = cm.w[w];
                while (wd) {
                    int b = __builtin_ctzll(wd); wd &= (wd - 1); int v = (w << 6) | b;
                    Bitset256 nb = s_adj256[v] & cm; int nbc = nb.popcount();
                    Bitset512 nk = s_km256[v]; nk.and_not_with(ckm); int nkc = nk.popcount();
                    if (cl + 1 + nbc - (ckc + nkc) <= best_f) { drop.set(v); continue; }
                    if (nkc > 0) {
                        bool dead = false;
                        for (int wi = 0; wi < 8 && !dead; ++wi) {
                            uint64_t kw = nk.w[wi];
                            while (kw) {
                                int kb = __builtin_ctzll(kw); kw &= (kw - 1);
                                if (!nb.intersects(pid_who256[(wi << 6) | kb])) { dead = true; break; }
                            }
                        }
                        if (dead) drop.set(v);
                    }
                }
            }
            if (!drop.any()) break;
            cm.and_not_with(drop);
        }
        return cm;
    }

    void dfs256(Bitset256 cm, int cl, const Bitset512& ckm, int ckc) {
        if (cl - ckc > best_f) best_f = cl - ckc;
        cm = peel256(cm, cl, ckm, ckc);
        if (!cm.any()) return;
        int forced = 0;
        for (int w = 0; w < 4; ++w) {
            uint64_t wd = cm.w[w];
            while (wd) {
                int b = __builtin_ctzll(wd); wd &= (wd - 1); int v = (w << 6) | b;
                if (!cm.test(v)) continue;
                Bitset512 nk = s_km256[v]; nk.and_not_with(ckm);
                if (!nk.any()) {
                    Bitset256 others = cm; others.clear_bit(v);
                    if (s_adj256[v].is_superset_of(others)) { ++forced; cm = others; }
                }
            }
        }
        if (forced) {
            cl += forced;
            if (cl - ckc > best_f) best_f = cl - ckc;
            cm = peel256(cm, cl, ckm, ckc);
            if (!cm.any()) return;
        }
        int bv = -1, bk1 = -1000000, bk2 = -1000000;
        for (int w = 0; w < 4; ++w) {
            uint64_t wd = cm.w[w];
            while (wd) {
                int b = __builtin_ctzll(wd); wd &= (wd - 1); int v = (w << 6) | b;
                Bitset512 nk = s_km256[v]; nk.and_not_with(ckm); int nkc = nk.popcount();
                int dc = (s_adj256[v] & cm).popcount();
                int k1 = (nkc == 0) ? (1000 - dc) : nkc, k2 = -dc;
                if (k1 > bk1 || (k1 == bk1 && k2 > bk2)) { bk1 = k1; bk2 = k2; bv = v; }
            }
        }
        Bitset256 rem = cm; rem.clear_bit(bv);
        Bitset512 nkm = ckm; nkm.or_with(s_km256[bv]);
        dfs256(rem & s_adj256[bv], cl + 1, nkm, nkm.popcount());
        dfs256(rem, cl, ckm, ckc);
    }

    int solve_one(uint32_t C_bm) {
        uint32_t ALL_M = (S.M_PTS == 32) ? ~0U : ((1U << S.M_PTS) - 1U);
        uint32_t Q_bm = ALL_M ^ C_bm;
        int c_bits[5], q_bits[32], ci = 0, qi = 0;
        for (int b = 0; b < S.M_PTS; ++b) {
            if ((C_bm >> b) & 1U) c_bits[ci++] = b; else q_bits[qi++] = b;
        }
        aps_Q.clear();
        for (int i = 0; i < S.M_PTS; ++i) by_elem_Q[i].clear();
        for (int i = 0; i < qi; ++i) { uint32_t m = 1U << q_bits[i]; aps_Q.push_back(m); by_elem_Q[q_bits[i]].push_back(m); }
        for (int i = 0; i < qi; ++i)
            for (int j = i + 1; j < qi; ++j) {
                uint32_t m = (1U << q_bits[i]) | (1U << q_bits[j]);
                aps_Q.push_back(m); by_elem_Q[q_bits[i]].push_back(m); by_elem_Q[q_bits[j]].push_back(m);
            }
        for (uint32_t m : S.aps_no_z_ge3) if ((m & C_bm) == 0) {
            aps_Q.push_back(m); uint32_t t = m;
            while (t) { by_elem_Q[__builtin_ctz(t)].push_back(m); t &= (t - 1); }
        }
        uint32_t c_subs[32]; c_subs[0] = 0;
        for (int i = 0; i < 5; ++i) {
            int sz = 1 << i; uint32_t bit = 1U << c_bits[i];
            for (int j = 0; j < sz; ++j) c_subs[sz + j] = c_subs[j] | bit;
        }
        cand_cov.clear();
        for (int i = 0; i < qi; ++i) {
            int qb = q_bits[i];
            uint32_t ac0 = S.ap_partners_with_z[qb] & C_bm;
            if (__builtin_popcount(ac0) >= 2)
                for (uint32_t ac = ac0; ac; ac = (ac - 1) & ac0)
                    if (__builtin_popcount(ac) >= 2) cand_cov.emplace((1U << qb) | ac, Bitset512());
        }
        for (size_t pid = 0; pid < S.aps_z_ge4_mask.size(); ++pid) {
            uint32_t pbm = S.aps_z_ge4_mask[pid], p_q = pbm & Q_bm, p_c = pbm & C_bm;
            uint32_t vc[32]; int nvc = 0;
            for (int k = 0; k < 32; ++k) if ((c_subs[k] & p_c) == p_c) vc[nvc++] = c_subs[k];
            const Bitset512& ppm = S.aps_z_ge4_pmask[pid];
            if (p_q == 0) {
                for (uint32_t aq : aps_Q)
                    for (int k = 0; k < nvc; ++k) {
                        uint32_t s = aq | vc[k];
                        if (__builtin_popcount(s) >= 3) cand_cov[s].or_with(ppm);
                    }
            } else {
                const auto& ql = by_elem_Q[__builtin_ctz(p_q)];
                for (uint32_t aq : ql) {
                    if ((aq & p_q) != p_q) continue;
                    for (int k = 0; k < nvc; ++k) {
                        uint32_t s = aq | vc[k];
                        if (__builtin_popcount(s) >= 3) cand_cov[s].or_with(ppm);
                    }
                }
            }
        }
        z_surv0.clear(); z_km0.clear(); z_kl0.clear();
        for (const auto& kv : cand_cov) {
            uint32_t s = kv.first; const Bitset512& cov = kv.second;
            int bits[32], cnt = 0; uint32_t t = s;
            while (t) { bits[cnt++] = __builtin_ctz(t); t &= (t - 1); }
            bool ok = true; Bitset512 km; std::vector<int16_t> kl;
            for (int i = 0; i < cnt && ok; ++i) {
                int bi = bits[i]; bool iq = ((Q_bm >> bi) & 1U) != 0;
                for (int j = i + 1; j < cnt; ++j) {
                    int bj = bits[j];
                    if (!iq && !((Q_bm >> bj) & 1U)) continue;
                    int16_t pid = S.nonap_pair_id[bi][bj];
                    if (pid >= 0) {
                        if (!cov.test(pid)) { ok = false; break; }
                        km.set(pid); kl.push_back(pid);
                    }
                }
            }
            if (ok) { z_surv0.push_back(s); z_km0.push_back(km); z_kl0.push_back(std::move(kl)); }
        }
        int M0 = (int)z_surv0.size();
        if (M0 == 0) return S.BASE;
        int nw = (M0 + 63) / 64;
        std::vector<uint64_t> adj((size_t)M0 * nw, 0ULL);
        for (int i = 0; i < M0; ++i)
            for (int j = i + 1; j < M0; ++j)
                if (S.is_ap_with_z(z_surv0[i] & z_surv0[j])) {
                    adj[(size_t)i * nw + (j >> 6)] |= (1ULL << (j & 63));
                    adj[(size_t)j * nw + (i >> 6)] |= (1ULL << (i & 63));
                }
        std::vector<uint64_t> active(nw, ~0ULL);
        if (M0 % 64 != 0) active[nw - 1] = (1ULL << (M0 % 64)) - 1ULL;
        std::vector<uint64_t> who((size_t)S.num_nonap_pairs * nw, 0ULL);
        for (int i = 0; i < M0; ++i)
            for (int16_t pid : z_kl0[i]) who[(size_t)pid * nw + (i >> 6)] |= (1ULL << (i & 63));
        while (true) {
            bool ch = false; std::vector<uint64_t> rm(nw, 0ULL);
            for (int i = 0; i < M0; ++i) {
                if (!((active[i >> 6] >> (i & 63)) & 1ULL)) continue;
                int nbc = 0; for (int w = 0; w < nw; ++w) nbc += __builtin_popcountll(adj[(size_t)i * nw + w] & active[w]);
                if (nbc < (int)z_kl0[i].size()) { rm[i >> 6] |= (1ULL << (i & 63)); ch = true; continue; }
                bool dead = false;
                for (int16_t pid : z_kl0[i]) {
                    uint64_t ov = 0;
                    for (int w = 0; w < nw; ++w) ov |= (adj[(size_t)i * nw + w] & active[w] & who[(size_t)pid * nw + w]);
                    if (ov == 0) { dead = true; break; }
                }
                if (dead) { rm[i >> 6] |= (1ULL << (i & 63)); ch = true; }
            }
            if (!ch) break;
            for (int w = 0; w < nw; ++w) active[w] &= ~rm[w];
        }
        std::vector<int> surv;
        for (int i = 0; i < M0; ++i) if ((active[i >> 6] >> (i & 63)) & 1ULL) surv.push_back(i);
        int K = (int)surv.size();
        if (K == 0) return S.BASE;
        best_f = 0;
        if (K <= 64) {
            std::memset(pid_who64, 0, sizeof(pid_who64));
            for (int p = 0; p < K; ++p) {
                int o = surv[p]; uint64_t m = 0;
                for (int p2 = 0; p2 < K; ++p2) {
                    int o2 = surv[p2];
                    if ((adj[(size_t)o * nw + (o2 >> 6)] >> (o2 & 63)) & 1ULL) m |= (1ULL << p2);
                }
                s_adj64[p] = m; s_km64[p] = z_km0[o];
                for (int16_t pid : z_kl0[o]) pid_who64[pid] |= (1ULL << p);
            }
            uint64_t all_k = (K == 64) ? ~0ULL : ((1ULL << K) - 1ULL);
            dfs64(all_k, 0, Bitset512(), 0);
        } else {
            for (int p = 0; p < S.num_nonap_pairs; ++p) pid_who256[p] = Bitset256();
            for (int p = 0; p < K; ++p) {
                int o = surv[p]; Bitset256 m;
                for (int p2 = 0; p2 < K; ++p2) {
                    int o2 = surv[p2];
                    if ((adj[(size_t)o * nw + (o2 >> 6)] >> (o2 & 63)) & 1ULL) m.set(p2);
                }
                s_adj256[p] = m; s_km256[p] = z_km0[o];
                for (int16_t pid : z_kl0[o]) pid_who256[pid].set(p);
            }
            Bitset256 all_k; for (int p = 0; p < K; ++p) all_k.set(p);
            dfs256(all_k, 0, Bitset512(), 0);
        }
        return S.BASE + best_f;
    }
};

int main(int argc, char** argv) {
    int N = (argc > 1) ? std::atoi(argv[1]) : 23;
    int Z = (argc > 2) ? std::atoi(argv[2]) : (N + 1) / 2;
    auto t0 = std::chrono::steady_clock::now();
    Solver S(N, Z);
    bool use_sym = (2 * Z == N + 1);
    std::vector<uint32_t> masks;
    uint64_t total = 0;
    for (int a = 0; a < S.M_PTS; ++a)
      for (int b = a + 1; b < S.M_PTS; ++b)
        for (int c = b + 1; c < S.M_PTS; ++c)
          for (int d = c + 1; d < S.M_PTS; ++d)
            for (int e = d + 1; e < S.M_PTS; ++e) {
              uint32_t m = (1U<<a)|(1U<<b)|(1U<<c)|(1U<<d)|(1U<<e);
              ++total;
              if (!use_sym || m < S.reflect_mask(m)) masks.push_back(m);
            }
    std::atomic<size_t> idx{0};
    std::mutex mtx;
    int gmax = 0;
    std::vector<uint32_t> gbest;
    std::unordered_map<int, uint64_t> hist;
    int nt = std::max(1U, std::thread::hardware_concurrency());
    auto worker = [&]() {
        Work w(S);
        int lmax = 0; std::vector<uint32_t> lbest;
        std::unordered_map<int, uint64_t> lh;
        while (true) {
            size_t st = idx.fetch_add(128, std::memory_order_relaxed);
            if (st >= masks.size()) break;
            size_t en = std::min(st + 128, masks.size());
            for (size_t i = st; i < en; ++i) {
                int mg = w.solve_one(masks[i]);
                lh[mg]++;
                if (mg > lmax) { lmax = mg; lbest.clear(); lbest.push_back(masks[i]); }
                else if (mg == lmax) lbest.push_back(masks[i]);
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        for (auto& kv : lh) hist[kv.first] += kv.second;
        if (lmax > gmax) { gmax = lmax; gbest = std::move(lbest); }
        else if (lmax == gmax) gbest.insert(gbest.end(), lbest.begin(), lbest.end());
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker);
    for (auto& t : ths) t.join();
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    int c2 = N * (N - 1) / 2;
    std::cout << "N=" << N << " z=" << Z << " total=" << total << " solved=" << masks.size()
              << " C(N,2)=" << c2 << " max_G=" << gmax << " max_F=" << (gmax + 1)
              << " diff=" << (gmax + 1 - c2) << " max_classes=" << gbest.size()
              << " elapsed=" << std::fixed << std::setprecision(3) << dt << "s\n";
    for (uint32_t m : gbest) std::cout << "  CHAMP C=" << S.mask_to_str(m) << "\n";
    return 0;
}
