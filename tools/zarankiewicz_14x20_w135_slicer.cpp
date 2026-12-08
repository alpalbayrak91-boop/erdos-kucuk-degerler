#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <sys/resource.h>
#include <vector>

// < 25 MB 6-Bit Lane-Packed Tomita-MCQ + Stage-3 Venn + S_in/S_out Knapsack Slicer
// For Zarankiewicz 14x20 w=135 -> z(14, 20; 3, 3) <= 134.
// Zero ASCII-36 bytes. Pure C++17 + OpenMP.

static constexpr int NROWS = 14;
inline int pop14(int m) { return __builtin_popcount((unsigned)m); }
inline int c2(int x) { return x >= 2 ? (x * (x - 1)) / 2 : 0; }
inline int c3(int x) { return x >= 3 ? (x * (x - 1) * (x - 2)) / 6 : 0; }

template <int NW>
struct BitSet {
    uint64_t w[NW];
    BitSet() { std::memset(w, 0, sizeof(w)); }
    inline void clear() { std::memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void clr(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline int count() const {
        int s = 0;
        for (int i = 0; i < NW; ++i) s += __builtin_popcountll(w[i]);
        return s;
    }
    inline bool empty() const {
        for (int i = 0; i < NW; ++i) if (w[i]) return false;
        return true;
    }
    inline int first_set() const {
        for (int i = 0; i < NW; ++i) if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        return -1;
    }
    inline BitSet operator&(const BitSet& o) const {
        BitSet r;
        for (int i = 0; i < NW; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    inline BitSet andnot(const BitSet& o) const {
        BitSet r;
        for (int i = 0; i < NW; ++i) r.w[i] = w[i] & ~o.w[i];
        return r;
    }
    inline void operator&=(const BitSet& o) {
        for (int i = 0; i < NW; ++i) w[i] &= o.w[i];
    }
    inline void andnot_eq(const BitSet& o) {
        for (int i = 0; i < NW; ++i) w[i] &= ~o.w[i];
    }
};

using BS7 = BitSet<20>; // up to 1024 d=7 masks (128 bytes -> L1-resident)
using BSL = BitSet<36>; // up to 2304 d<=6 masks (288 bytes)

static std::vector<int> TRIPLES_14;
static std::vector<std::pair<int,int>> PAIRS_14;
static std::vector<int> ALL_MASKS_BY_WT[9];
static constexpr int S_IN_CAP[9]  = {0, 19, 38, 39, 42, 48, 57, 62, 69};
static constexpr int S_OUT_CAP[9] = {0, 134, 133, 109, 100, 91, 82, 74, 64};

void init_globals() {
    for (int a = 0; a < 14; ++a)
        for (int b = a + 1; b < 14; ++b) {
            PAIRS_14.push_back({a, b});
            for (int c = b + 1; c < 14; ++c)
                TRIPLES_14.push_back((1 << a) | (1 << b) | (1 << c));
        }
    for (int m = 0; m < (1 << 14); ++m) {
        int d = pop14(m);
        if (d <= 8) ALL_MASKS_BY_WT[d].push_back(m);
    }
}

// Exact concave knapsack max sum(ov_j) for N columns (c3_cnt with ov<=3, c4_cnt with ov<=4, c5_cnt with ov<=5)
// subject to sum c3(ov_j) <= T, using divisibility chain 1 | 3 | 6 of marginal triple costs.
inline int max_ov_gain_deg7(int c2_cnt, int c3_cnt, int c4_cnt, int c5_cnt, int T) {
    if (T < 0) return -9999;
    int n_ge3 = c3_cnt + c4_cnt + c5_cnt;
    int g = 2 * (c2_cnt + n_ge3);
    int u1 = std::min(n_ge3, T);
    g += u1; T -= u1;
    int u2 = std::min(c4_cnt + c5_cnt, T / 3);
    g += u2; T -= 3 * u2;
    int u3 = std::min(c5_cnt, T / 6);
    g += u3;
    return g;
}

inline int max_allowed_ov(int ap_mask) {
    for (int v = 8; v >= 0; --v) if ((ap_mask >> v) & 1) return v;
    return -1;
}
inline int min_allowed_ov(int ap_mask) {
    for (int v = 0; v <= 8; ++v) if ((ap_mask >> v) & 1) return v;
    return 9;
}

struct ProblemSpec {
    std::string job_id;
    int prof[9] = {0};
    int ap_mask[9][9] = {{0}};
    bool has_surv3_777 = false;
    bool surv3_777[8][8][8][8] = {{{{false}}}};
    std::vector<int> fcols;
    std::vector<int> forbid_masks;
    int cube_cutoff = 0;
};

struct CubeOut {
    std::vector<int> fcols;
    std::vector<int> allow_d7;
};

struct Stats {
    uint64_t nodes_d7 = 0;
    uint64_t nodes_low = 0;
    uint64_t leaves_d7_done = 0;
    bool sat_found = false;
    std::vector<int> sat_witness;
    std::vector<CubeOut> cubes;
};

bool solve_lower_degrees(
    const ProblemSpec& spec,
    const std::vector<int>& fcols_cur,
    const std::vector<int> cand_by_d[9],
    int deg_cur,
    Stats& st
) {
    while (deg_cur >= 4) {
        int fc_d = 0;
        for (int m : fcols_cur) if (pop14(m) == deg_cur) fc_d++;
        if (spec.prof[deg_cur] - fc_d == 0) deg_cur--;
        else break;
    }
    if (deg_cur < 4) {
        st.sat_found = true;
        st.sat_witness = fcols_cur;
        return true;
    }
    int fixed_cnt_d = 0;
    for (int fc : fcols_cur) if (pop14(fc) == deg_cur) fixed_cnt_d++;
    int need = spec.prof[deg_cur] - fixed_cnt_d;

    int k = (int)fcols_cur.size();
    std::vector<int> fdegs(k);
    for (int i = 0; i < k; ++i) fdegs[i] = pop14(fcols_cur[i]);

    // Check per-column S_in / S_out feasibility on all fixed columns
    int rem_by_d[9] = {0};
    for (int d = deg_cur; d >= 4; --d) {
        int fd = 0;
        for (int x : fdegs) if (x == d) fd++;
        rem_by_d[d] = spec.prof[d] - fd;
    }
    for (int q = 0; q < k; ++q) {
        int dq = fdegs[q];
        int lb_sin = (135 - dq) - S_OUT_CAP[dq];
        int ub_sin = S_IN_CAP[dq];
        int cur_sin = 0;
        for (int r = 0; r < k; ++r) if (r != q) cur_sin += pop14(fcols_cur[q] & fcols_cur[r]);
        int max_add = 0, min_add = 0;
        for (int d = deg_cur; d >= 4; --d) if (rem_by_d[d] > 0) {
            int d1 = std::min(d, dq), d2 = std::max(d, dq);
            max_add += rem_by_d[d] * max_allowed_ov(spec.ap_mask[d1][d2]);
            min_add += rem_by_d[d] * min_allowed_ov(spec.ap_mask[d1][d2]);
        }
        if (cur_sin + max_add < lb_sin || cur_sin + min_add > ub_sin) return false;
    }

    std::vector<int> fpairs;
    fpairs.reserve(k * (k - 1) / 2);
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            fpairs.push_back(fcols_cur[i] & fcols_cur[j]);
    std::vector<int> sat_tris;
    for (int ti = 0; ti < 364; ++ti) {
        int tr = TRIPLES_14[ti], u = 0;
        for (int fc : fcols_cur) if ((fc & tr) == tr) u++;
        if (u > 2) return false;
        if (u == 2) sat_tris.push_back(tr);
    }

    std::vector<int> new_cand[9];
    for (int d = deg_cur; d >= 4; --d) {
        if (rem_by_d[d] <= 0) continue;
        for (int m : cand_by_d[d]) {
            bool ok = true;
            for (int q = 0; q < k; ++q) {
                if (m == fcols_cur[q]) { ok = false; break; }
                int d1 = std::min(d, fdegs[q]), d2 = std::max(d, fdegs[q]);
                int ov = pop14(m & fcols_cur[q]);
                if (!((spec.ap_mask[d1][d2] >> ov) & 1)) { ok = false; break; }
            }
            if (!ok) continue;
            for (int fp : fpairs) if (pop14(m & fp) > 2) { ok = false; break; }
            if (!ok) continue;
            for (int tr : sat_tris) if ((m & tr) == tr) { ok = false; break; }
            if (ok) new_cand[d].push_back(m);
        }
        if ((int)new_cand[d].size() < rem_by_d[d]) return false;
    }

    const std::vector<int>& md = new_cand[deg_cur];
    int n = (int)md.size();
    if (n > 36 * 64) { std::cerr << "BSL overflow " << n << "\n"; std::exit(2); }
    if (need == 1) {
        std::vector<int> fnext = fcols_cur;
        fnext.push_back(0);
        for (int m : md) {
            st.nodes_low++;
            fnext.back() = m;
            if (solve_lower_degrees(spec, fnext, new_cand, deg_cur - 1, st)) return true;
        }
        return false;
    }

    int c2_cur = c2(deg_cur - 1), dm2_cur = deg_cur - 2;
    int row_cap[14];
    BSL row_h[14], all_bs;
    for (int i = 0; i < n; ++i) all_bs.set(i);
    for (int r = 0; r < 14; ++r) {
        int scap = 156;
        for (int q = 0; q < k; ++q) if ((fcols_cur[q] >> r) & 1) scap -= c2(fdegs[q] - 1);
        if (scap < 0) return false;
        row_cap[r] = std::min(need, c2_cur > 0 ? scap / c2_cur : need);
        for (int i = 0; i < n; ++i) if ((md[i] >> r) & 1) row_h[r].set(i);
        if (all_bs.andnot(row_h[r]).count() + row_cap[r] < need) return false;
    }

    int ap_dd = spec.ap_mask[deg_cur][deg_cur];
    std::vector<BSL> adj(n);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int mij = md[i] & md[j];
            int ov = pop14(mij);
            if ((ap_dd >> ov) & 1) {
                bool bad = false;
                if (ov >= 3) for (int fc : fcols_cur) if (pop14(mij & fc) >= 3) { bad = true; break; }
                if (!bad) { adj[i].set(j); adj[j].set(i); }
            }
        }
    }
    BSL cur = all_bs;
    while (true) {
        bool chg = false;
        for (int i = 0; i < n; ++i)
            if (cur.test(i) && (adj[i] & cur).count() < need - 1) { cur.clr(i); chg = true; }
        if (!chg) break;
        if (cur.count() < need) return false;
    }

    __uint128_t guard_r = 0, one_r = 0, r_pack0 = 0;
    for (int r = 0; r < 14; ++r) {
        guard_r |= (__uint128_t(32) << (6 * r));
        one_r |= (__uint128_t(1) << (6 * r));
        r_pack0 |= (__uint128_t(32 + row_cap[r]) << (6 * r));
    }
    std::vector<__uint128_t> rdelta(n, 0);
    for (int v = 0; v < n; ++v)
        for (int r = 0; r < 14; ++r)
            if ((md[v] >> r) & 1) rdelta[v] |= (__uint128_t(1) << (6 * r));

    std::vector<int> chosen;
    auto dfs_low = [&](auto& self, BSL P, __uint128_t r_pack) -> bool {
        st.nodes_low++;
        int rem_need = need - (int)chosen.size();
        if (rem_need == 0) {
            std::vector<int> fnext = fcols_cur;
            for (int idx : chosen) fnext.push_back(md[idx]);
            return solve_lower_degrees(spec, fnext, new_cand, deg_cur - 1, st);
        }
        if (P.count() < rem_need) return false;
        BSL rem = P;
        for (int c = 0; c < rem_need - 1; ++c) {
            if (rem.empty()) return false;
            BSL avail = rem;
            while (true) {
                int u = avail.first_set();
                if (u < 0) break;
                avail.clr(u); rem.clr(u);
                avail.andnot_eq(adj[u]);
            }
        }
        if (rem.empty()) return false;
        int bverts[2304], nbv = 0;
        while (!rem.empty()) {
            BSL avail = rem;
            while (true) {
                int u = avail.first_set();
                if (u < 0) break;
                avail.clr(u); rem.clr(u);
                bverts[nbv++] = u;
                avail.andnot_eq(adj[u]);
            }
        }
        BSL cand_cur = P;
        for (int ib = nbv - 1; ib >= 0; --ib) {
            int v = bverts[ib];
            cand_cur.clr(v);
            __uint128_t nr = r_pack - rdelta[v];
            if ((nr & guard_r) == guard_r) {
                BSL Pn = cand_cur & adj[v];
                if (Pn.count() >= rem_need - 1) {
                    __uint128_t zr = ((nr - one_r) ^ nr) & guard_r;
                    if (zr) for (int r = 0; r < 14; ++r) if ((zr >> (6 * r + 5)) & 1) Pn.andnot_eq(row_h[r]);
                    for (int u : chosen) {
                        int muv = md[v] & md[u];
                        if (pop14(muv) >= 3) {
                            for (int wi = 0; wi < 36; ++wi) {
                                uint64_t wd = Pn.w[wi];
                                while (wd) {
                                    int b = __builtin_ctzll(wd);
                                    wd &= wd - 1;
                                    int w_idx = (wi << 6) + b;
                                    if (pop14(muv & md[w_idx]) >= 3) Pn.clr(w_idx);
                                }
                            }
                        }
                    }
                    if (Pn.count() >= rem_need - 1) {
                        chosen.push_back(v);
                        if (self(self, Pn, nr)) return true;
                        chosen.pop_back();
                    }
                }
            }
            if (cand_cur.count() < rem_need) break;
        }
        return false;
    };
    return dfs_low(dfs_low, cur, r_pack0);
}

template <int NW7>
std::vector<std::pair<int, BitSet<NW7>>> compute_d7_orbits(
    const std::vector<int>& fcols,
    const std::vector<int>& m7,
    const BitSet<NW7>& active_c7,
    bool allow_col_aut
) {
    int k = (int)fcols.size();
    std::map<int, int> sig_to_block;
    std::vector<int> block_masks, block_sigs, block_sizes;
    for (int r = 0; r < 14; ++r) {
        int sig = 0;
        for (int q = 0; q < k; ++q) if ((fcols[q] >> r) & 1) sig |= (1 << q);
        auto it = sig_to_block.find(sig);
        if (it == sig_to_block.end()) {
            sig_to_block[sig] = (int)block_masks.size();
            block_masks.push_back(1 << r);
            block_sigs.push_back(sig);
            block_sizes.push_back(1);
        } else {
            block_masks[it->second] |= (1 << r);
            block_sizes[it->second]++;
        }
    }
    int nb = (int)block_masks.size();
    std::vector<std::vector<int>> aut_perms;
    if (allow_col_aut && k <= 5) {
        std::vector<int> fdegs(k);
        for (int q = 0; q < k; ++q) fdegs[q] = pop14(fcols[q]);
        std::vector<int> cp(k);
        std::iota(cp.begin(), cp.end(), 0);
        do {
            bool eq_deg = true;
            for (int q = 0; q < k; ++q) if (fdegs[cp[q]] != fdegs[q]) { eq_deg = false; break; }
            if (!eq_deg) continue;
            std::vector<int> bperm(nb, -1);
            bool ok = true;
            for (int bi = 0; bi < nb; ++bi) {
                int s = block_sigs[bi], ns = 0;
                for (int q = 0; q < k; ++q) if ((s >> q) & 1) ns |= (1 << cp[q]);
                auto it = sig_to_block.find(ns);
                if (it == sig_to_block.end() || block_sizes[it->second] != block_sizes[bi]) { ok = false; break; }
                bperm[bi] = it->second;
            }
            if (ok) aut_perms.push_back(bperm);
        } while (std::next_permutation(cp.begin(), cp.end()));
    }
    if (aut_perms.empty()) {
        std::vector<int> id(nb);
        std::iota(id.begin(), id.end(), 0);
        aut_perms.push_back(id);
    }
    std::map<std::vector<int>, BitSet<NW7>> orb_map;
    std::map<std::vector<int>, int> orb_rep;
    int n7 = (int)m7.size();
    std::vector<int> vec(nb), tmp_v(nb);
    for (int u = 0; u < n7; ++u) {
        if (!active_c7.test(u)) continue;
        int mu = m7[u];
        for (int bi = 0; bi < nb; ++bi) vec[bi] = pop14(mu & block_masks[bi]);
        std::vector<int> best_v;
        for (const auto& bp : aut_perms) {
            for (int bi = 0; bi < nb; ++bi) tmp_v[bp[bi]] = vec[bi];
            if (best_v.empty() || tmp_v < best_v) best_v = tmp_v;
        }
        orb_map[best_v].set(u);
        if (orb_rep.find(best_v) == orb_rep.end()) orb_rep[best_v] = u;
    }
    std::vector<std::pair<int, BitSet<NW7>>> res;
    res.reserve(orb_map.size());
    for (auto& [kv, bs] : orb_map) res.push_back({orb_rep[kv], bs});
    return res;
}

bool solve_d7_anchor(
    const ProblemSpec& spec,
    const std::vector<int>& fcols,
    const std::vector<int>& extra_forbid_m7,
    int sym_depth_left,
    Stats& st
);

template <int NW7, int NWL>
bool solve_d7_anchor_t(
    const ProblemSpec& spec,
    const std::vector<int>& fcols,
    const std::vector<int>& extra_forbid_m7,
    int sym_depth_left,
    Stats& st
) {
    using BS7T = BitSet<NW7>;
    using BSLT = BitSet<NWL>;
    int k = (int)fcols.size();
    std::vector<int> fdegs(k);
    int fixed_cnt[9] = {0};
    std::vector<int> f7_idx;
    for (int q = 0; q < k; ++q) {
        fdegs[q] = pop14(fcols[q]);
        fixed_cnt[fdegs[q]]++;
        if (fdegs[q] == 7) f7_idx.push_back(q);
    }
    int need7 = spec.prof[7] - fixed_cnt[7];
    int need6 = spec.prof[6] - fixed_cnt[6];
    int need5 = spec.prof[5] - fixed_cnt[5];
    int need4 = spec.prof[4] - fixed_cnt[4];

    // Check Stage-3 surv3_777 among fixed d=7 columns immediately
    int nf7 = (int)f7_idx.size();
    if (spec.has_surv3_777 && nf7 >= 3) {
        for (int a = 0; a < nf7; ++a)
            for (int b = a + 1; b < nf7; ++b)
                for (int c = b + 1; c < nf7; ++c) {
                    int ma = fcols[f7_idx[a]], mb = fcols[f7_idx[b]], mc = fcols[f7_idx[c]];
                    if (!spec.surv3_777[pop14(ma & mb)][pop14(ma & mc)][pop14(mb & mc)][pop14(ma & mb & mc)])
                        return false;
                }
    }

    // Per-fixed-column S_in / S_out + triple-packing check
    int low_c2 = 0, low_c3 = 0, low_c4 = 0, low_c5 = 0, low_min_ov7 = 0;
    for (int d : {6, 5, 4}) {
        int nd = spec.prof[d] - fixed_cnt[d];
        if (nd <= 0) continue;
        int mx = max_allowed_ov(spec.ap_mask[d][7]);
        int mn = min_allowed_ov(spec.ap_mask[d][7]);
        low_min_ov7 += nd * mn;
        if (mx <= 2) low_c2 += nd;
        else if (mx == 3) low_c3 += nd;
        else if (mx == 4) low_c4 += nd;
        else low_c5 += nd;
    }
    int max_ov77 = max_allowed_ov(spec.ap_mask[7][7]);
    int min_ov77 = min_allowed_ov(spec.ap_mask[7][7]);

    std::vector<int> f7_cur_ov(nf7, 0), f7_rem_tri(nf7, 35);
    for (int a = 0; a < nf7; ++a) {
        int qa = f7_idx[a];
        for (int r = 0; r < k; ++r) if (r != qa) {
            int ov = pop14(fcols[qa] & fcols[r]);
            f7_cur_ov[a] += ov;
            f7_rem_tri[a] -= c3(ov);
        }
        if (f7_rem_tri[a] < 0) return false;
        int c3c = low_c3 + (max_ov77 == 3 ? need7 : 0);
        int c4c = low_c4 + (max_ov77 == 4 ? need7 : 0);
        int c5c = low_c5 + (max_ov77 >= 5 ? need7 : 0);
        if (f7_cur_ov[a] + max_ov_gain_deg7(low_c2, c3c, c4c, c5c, f7_rem_tri[a]) < 54) return false;
        if (f7_cur_ov[a] + low_min_ov7 + need7 * min_ov77 > 62) return false;
    }

    std::vector<int> fpairs;
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            fpairs.push_back(fcols[i] & fcols[j]);
    std::vector<int> sat_tris;
    for (int ti = 0; ti < 364; ++ti) {
        int tr = TRIPLES_14[ti], u = 0;
        for (int fc : fcols) if ((fc & tr) == tr) u++;
        if (u > 2) return false;
        if (u == 2) sat_tris.push_back(tr);
    }

    bool forb7[1 << 14] = {false};
    for (int m : spec.forbid_masks) forb7[m] = true;
    for (int m : extra_forbid_m7) forb7[m] = true;
    for (int fc : fcols) if (pop14(fc) == 7) forb7[fc] = true;

    int ov_f7_f7[16][16] = {{0}}, pair_f7_f7[16][16] = {{0}};
    for (int a = 0; a < nf7; ++a)
        for (int b = a + 1; b < nf7; ++b) {
            pair_f7_f7[a][b] = fcols[f7_idx[a]] & fcols[f7_idx[b]];
            ov_f7_f7[a][b] = pop14(pair_f7_f7[a][b]);
        }

    std::vector<int> pool[9];
    for (int d : {7, 6, 5, 4}) {
        int nd = spec.prof[d] - fixed_cnt[d];
        if (nd <= 0) continue;
        for (int m : ALL_MASKS_BY_WT[d]) {
            if (d == 7 && forb7[m]) continue;
            bool ok = true;
            int ov_f[16];
            for (int q = 0; q < k; ++q) {
                if (m == fcols[q]) { ok = false; break; }
                int d1 = std::min(d, fdegs[q]), d2 = std::max(d, fdegs[q]);
                int ov = pop14(m & fcols[q]);
                if (!((spec.ap_mask[d1][d2] >> ov) & 1)) { ok = false; break; }
                if (q < 16) ov_f[q] = ov;
            }
            if (!ok) continue;
            for (int fp : fpairs) if (pop14(m & fp) > 2) { ok = false; break; }
            if (!ok) continue;
            for (int tr : sat_tris) if ((m & tr) == tr) { ok = false; break; }
            if (!ok) continue;
            if (d == 7 && spec.has_surv3_777 && nf7 >= 2) {
                for (int a = 0; a < nf7 && ok; ++a) {
                    int oa = ov_f[f7_idx[a]];
                    for (int b = a + 1; b < nf7; ++b) {
                        int ob = ov_f[f7_idx[b]];
                        int n111 = pop14(m & pair_f7_f7[a][b]);
                        if (!spec.surv3_777[ov_f7_f7[a][b]][oa][ob][n111]) { ok = false; break; }
                    }
                }
                if (!ok) continue;
            }
            pool[d].push_back(m);
        }
        if ((int)pool[d].size() < nd) return false;
    }

    if (need7 == 0) {
        st.leaves_d7_done++;
        if (spec.cube_cutoff > 0) {
            st.cubes.push_back({fcols, {}});
            return false;
        }
        return solve_lower_degrees(spec, fcols, pool, 6, st);
    }

    std::vector<int>& m7 = pool[7];
    const std::vector<int>& m6 = pool[6];
    const std::vector<int>& m5 = pool[5];
    const std::vector<int>& m4 = pool[4];
    int n7 = (int)m7.size(), n6 = (int)m6.size(), n5 = (int)m5.size(), n4 = (int)m4.size();
    if (n7 > NW7 * 64 || n6 > NWL * 64 || n5 > NWL * 64 || n4 > NWL * 64) {
        std::cerr << "Pool overflow: n7=" << n7 << " n6=" << n6 << "\n";
        std::exit(2);
    }



    BS7T all7;
    for (int i = 0; i < n7; ++i) all7.set(i);
    int row_cap7[14];
    BS7T row_h7[14];
    for (int r = 0; r < 14; ++r) {
        int scap = 156;
        for (int q = 0; q < k; ++q) if ((fcols[q] >> r) & 1) scap -= c2(fdegs[q] - 1);
        if (scap < 0) return false;
        row_cap7[r] = std::min(need7, scap / 15);
        for (int i = 0; i < n7; ++i) if ((m7[i] >> r) & 1) row_h7[r].set(i);
        if (all7.andnot(row_h7[r]).count() + row_cap7[r] < need7) return false;
    }

    struct RawPair { int r1, r2, cap7, pm; BS7T bh; };
    std::vector<RawPair> raw_pairs;
    for (auto [r1, r2] : PAIRS_14) {
        int pm = (1 << r1) | (1 << r2);
        int scap2 = 24;
        for (int q = 0; q < k; ++q) if ((fcols[q] & pm) == pm) scap2 -= (fdegs[q] - 2);
        if (scap2 < 0) return false;
        int cap7 = scap2 / 5;
        if (cap7 < need7) {
            BS7T bh;
            for (int i = 0; i < n7; ++i) if ((m7[i] & pm) == pm) bh.set(i);
            if (all7.andnot(bh).count() + cap7 < need7) return false;
            raw_pairs.push_back({r1, r2, cap7, pm, bh});
        }
    }

    int ap77 = spec.ap_mask[7][7];
    std::vector<BS7T> adj7(n7);
    for (int i = 0; i < n7; ++i) {
        int mi = m7[i];
        int ovi_f7[16];
        for (int a = 0; a < nf7; ++a) ovi_f7[a] = pop14(mi & fcols[f7_idx[a]]);
        for (int j = i + 1; j < n7; ++j) {
            int mij = mi & m7[j];
            int ov = pop14(mij);
            if ((ap77 >> ov) & 1) {
                bool bad = false;
                if (ov >= 3) {
                    for (int fc : fcols) if (pop14(mij & fc) >= 3) { bad = true; break; }
                }
                if (!bad && spec.has_surv3_777) {
                    for (int a = 0; a < nf7; ++a) {
                        int fc = fcols[f7_idx[a]];
                        int ovj = pop14(m7[j] & fc);
                        int n111 = pop14(mij & fc);
                        if (!spec.surv3_777[ov][ovi_f7[a]][ovj][n111]) { bad = true; break; }
                    }
                }
                if (!bad) { adj7[i].set(j); adj7[j].set(i); }
            }
        }
    }

    auto peel_kcore = [&](BS7T cur, int kdeg) -> BS7T {
        while (true) {
            bool chg = false;
            for (int i = 0; i < n7; ++i) {
                if (cur.test(i) && (adj7[i] & cur).count() < kdeg) {
                    cur.clr(i);
                    chg = true;
                }
            }
            if (!chg) return cur;
            if (cur.count() < kdeg + 1) { cur.clear(); return cur; }
        }
    };

    BS7T c7 = peel_kcore(all7, need7 - 1);
    if (c7.count() < need7) return false;

    if (sym_depth_left > 0 && k <= 6 && need7 >= 2) {
        bool allow_ca = (spec.forbid_masks.empty() && extra_forbid_m7.empty());
        auto orbs = compute_d7_orbits<NW7>(fcols, m7, c7, allow_ca);
        int best_r = 0;
        for (int r = 1; r < 14; ++r) if (row_cap7[r] < row_cap7[best_r]) best_r = r;
        int min_miss = need7 - row_cap7[best_r];
        BS7T forced_comp = (min_miss > 0) ? c7.andnot(row_h7[best_r]) : c7;
        std::sort(orbs.begin(), orbs.end(), [&](const auto& a, const auto& b) {
            int fa = forced_comp.test(a.first) ? 0 : 1;
            int fb = forced_comp.test(b.first) ? 0 : 1;
            if (fa != fb) return fa < fb;
            int ca = a.second.count(), cb = b.second.count();
            if (ca != cb) return ca > cb;
            return a.first < b.first;
        });
        BS7T rem7 = c7;
        std::vector<uint8_t> fb_set(1 << 14, 0);
        for (int fm : extra_forbid_m7) fb_set[fm] = 1;
        for (int u = 0; u < n7; ++u) if (!c7.test(u)) fb_set[m7[u]] = 1;
        for (auto& [rep_u, omask] : orbs) {
            if (min_miss > 0 && (rem7 & forced_comp).count() < min_miss) break;
            if (rem7.count() < need7) break;
            if (rem7.test(rep_u)) {
                std::vector<int> fnext = fcols;
                fnext.push_back(m7[rep_u]);
                std::vector<int> acc_forbid;
                for (int fm = 0; fm < (1 << 14); ++fm) if (fb_set[fm]) acc_forbid.push_back(fm);
                if (solve_d7_anchor(spec, fnext, acc_forbid, sym_depth_left - 1, st)) return true;
            }
            for (int u = 0; u < n7; ++u) if (omask.test(u)) fb_set[m7[u]] = 1;
            rem7.andnot_eq(omask);
            rem7 = peel_kcore(rem7, need7 - 1);
            for (int u = 0; u < n7; ++u) if (!rem7.test(u)) fb_set[m7[u]] = 1;
        }
        return false;
    }

    // Precompute s_fix buckets for global d=7 pair convexity bound
    int n7_tot = spec.prof[7];
    int qr7 = (7 * n7_tot) / 14, rr7 = (7 * n7_tot) % 14;
    int min_pairs7 = rr7 * c2(qr7 + 1) + (14 - rr7) * c2(qr7);
    int base_pair7 = 0;
    for (int a = 0; a < nf7; ++a)
        for (int b = a + 1; b < nf7; ++b)
            base_pair7 += ov_f7_f7[a][b];
    std::vector<int> sfix_v(n7, 0);
    std::vector<std::array<int, 16>> v_ov_f7(n7), v_tri_f7(n7);
    int max_sfix = 0, min_sfix = 999;
    BS7T sfix_bkt[48];
    for (int i = 0; i < n7; ++i) {
        int s = 0;
        for (int a = 0; a < nf7; ++a) {
            int o = pop14(m7[i] & fcols[f7_idx[a]]);
            v_ov_f7[i][a] = o;
            v_tri_f7[i][a] = c3(o);
            s += o;
        }
        sfix_v[i] = s;
        if (s < 48) sfix_bkt[s].set(i);
        if (c7.test(i)) {
            max_sfix = std::max(max_sfix, s);
            min_sfix = std::min(min_sfix, s);
        }
    }

    std::vector<BSLT> compat76(n7), compat75(n7), compat74(n7);
    BSLT all6, all5, all4;
    if (need6 > 0) {
        for (int j = 0; j < n6; ++j) all6.set(j);
        int ap67 = spec.ap_mask[6][7];
        for (int i = 0; i < n7; ++i)
            for (int j = 0; j < n6; ++j) {
                int mij = m7[i] & m6[j], ov = pop14(mij);
                if ((ap67 >> ov) & 1) {
                    bool bad = false;
                    if (ov >= 3) for (int fc : fcols) if (pop14(mij & fc) >= 3) { bad = true; break; }
                    if (!bad) compat76[i].set(j);
                }
            }
    }
    if (need5 > 0) {
        for (int j = 0; j < n5; ++j) all5.set(j);
        int ap57 = spec.ap_mask[5][7];
        for (int i = 0; i < n7; ++i)
            for (int j = 0; j < n5; ++j) {
                int mij = m7[i] & m5[j], ov = pop14(mij);
                if ((ap57 >> ov) & 1) {
                    bool bad = false;
                    if (ov >= 3) for (int fc : fcols) if (pop14(mij & fc) >= 3) { bad = true; break; }
                    if (!bad) compat75[i].set(j);
                }
            }
    }
    if (need4 > 0) {
        for (int j = 0; j < n4; ++j) all4.set(j);
        int ap47 = spec.ap_mask[4][7];
        for (int i = 0; i < n7; ++i)
            for (int j = 0; j < n4; ++j) {
                int mij = m7[i] & m4[j], ov = pop14(mij);
                if ((ap47 >> ov) & 1) {
                    bool bad = false;
                    if (ov >= 3) for (int fc : fcols) if (pop14(mij & fc) >= 3) { bad = true; break; }
                    if (!bad) compat74[i].set(j);
                }
            }
    }

    std::vector<RawPair> active_pairs;
    for (auto& rp : raw_pairs) if ((c7 & rp.bh).count() > rp.cap7) active_pairs.push_back(rp);
    int kp = (int)active_pairs.size();
    int n_pwords = (kp + 9) / 10;
    uint64_t guard_p[10] = {0}, one_p[10] = {0}, p_pack0[10] = {0};
    for (int ip = 0; ip < kp; ++ip) {
        int wi = ip / 10, sh = 6 * (ip % 10);
        guard_p[wi] |= (32ULL << sh);
        one_p[wi] |= (1ULL << sh);
        p_pack0[wi] |= (uint64_t(32 + active_pairs[ip].cap7) << sh);
    }
    std::vector<std::array<uint64_t, 10>> pdelta(n7, {0});
    for (int v = 0; v < n7; ++v)
        for (int ip = 0; ip < kp; ++ip)
            if ((m7[v] & active_pairs[ip].pm) == active_pairs[ip].pm)
                pdelta[v][ip / 10] |= (1ULL << (6 * (ip % 10)));

    __uint128_t guard_r = 0, one_r = 0, r_pack0 = 0;
    for (int r = 0; r < 14; ++r) {
        guard_r |= (__uint128_t(32) << (6 * r));
        one_r |= (__uint128_t(1) << (6 * r));
        r_pack0 |= (__uint128_t(32 + row_cap7[r]) << (6 * r));
    }
    std::vector<__uint128_t> rdelta(n7, 0);
    for (int v = 0; v < n7; ++v)
        for (int r = 0; r < 14; ++r)
            if ((m7[v] >> r) & 1) rdelta[v] |= (__uint128_t(1) << (6 * r));

    std::vector<int> chosen;
    std::array<int, 16> cur_f7_ov{}, cur_f7_tri{};
    for (int a = 0; a < nf7; ++a) {
        cur_f7_ov[a] = f7_cur_ov[a];
        cur_f7_tri[a] = f7_rem_tri[a];
    }

    auto dfs7 = [&](auto& self, BS7T P, BSLT av6, BSLT av5, BSLT av4, __uint128_t r_pack, const uint64_t* p_pack, int cur_pair7) -> bool {
        st.nodes_d7++;
        int need = need7 - (int)chosen.size();
        if (need == 0) {
            if (cur_pair7 < min_pairs7) return false;
            st.leaves_d7_done++;
            std::vector<int> fnext = fcols;
            for (int u : chosen) fnext.push_back(m7[u]);
            if (spec.cube_cutoff > 0) {
                st.cubes.push_back({fnext, {}});
                return false;
            }
            std::vector<int> sub_pool[9];
            for (int j = 0; j < n6; ++j) if (av6.test(j)) sub_pool[6].push_back(m6[j]);
            for (int j = 0; j < n5; ++j) if (av5.test(j)) sub_pool[5].push_back(m5[j]);
            for (int j = 0; j < n4; ++j) if (av4.test(j)) sub_pool[4].push_back(m4[j]);
            return solve_lower_degrees(spec, fnext, sub_pool, 6, st);
        }
        int cntP = P.count();
        if (cntP < need) return false;

        // Global d=7 pair-overlap convexity check via sfix buckets
        if (max_sfix < 48) {
            int rem_take = need, top_sfix = 0;
            for (int s = max_sfix; s >= min_sfix && rem_take > 0; --s) {
                int c_b = (P & sfix_bkt[s]).count();
                if (c_b > 0) {
                    int tk = std::min(rem_take, c_b);
                    top_sfix += tk * s;
                    rem_take -= tk;
                }
            }
            int max_tot_p7 = cur_pair7 + top_sfix + max_ov77 * ((int)chosen.size() * need + c2(need));
            if (max_tot_p7 < min_pairs7) return false;
        }

        if (spec.cube_cutoff > 0 && cntP <= spec.cube_cutoff) {
            std::vector<int> fnext = fcols;
            for (int u : chosen) fnext.push_back(m7[u]);
            std::vector<int> al7;
            for (int u = 0; u < n7; ++u) if (P.test(u)) al7.push_back(m7[u]);
            st.cubes.push_back({fnext, al7});
            return false;
        }

        // Bitwise Tomita MCQ greedy coloring for colors 1 .. need-1
        BS7T rem = P;
        for (int c = 0; c < need - 1; ++c) {
            if (rem.empty()) return false;
            BS7T avail = rem;
            while (true) {
                int u = avail.first_set();
                if (u < 0) break;
                avail.clr(u);
                rem.clr(u);
                avail.andnot_eq(adj7[u]);
            }
        }
        if (rem.empty()) return false;

        int bverts[1280], nbv = 0;
        while (!rem.empty()) {
            BS7T avail = rem;
            while (true) {
                int u = avail.first_set();
                if (u < 0) break;
                avail.clr(u);
                rem.clr(u);
                bverts[nbv++] = u;
                avail.andnot_eq(adj7[u]);
            }
        }

        int rem_after = need - 1;
        int c3c_rem = low_c3 + (max_ov77 == 3 ? rem_after : 0);
        int c4c_rem = low_c4 + (max_ov77 == 4 ? rem_after : 0);
        int c5c_rem = low_c5 + (max_ov77 >= 5 ? rem_after : 0);
        int min_ov_rem = low_min_ov7 + rem_after * min_ov77;

        BS7T cand_cur = P;
        uint64_t np_val[10];
        for (int ib = nbv - 1; ib >= 0; --ib) {
            int v = bverts[ib];
            cand_cur.clr(v);

            // Check per-fixed-d7-col S_in / S_out + internal triple capacity BEFORE touching bitsets!
            bool f7_ok = true;
            for (int a = 0; a < nf7; ++a) {
                int nov = cur_f7_ov[a] + v_ov_f7[v][a];
                int ntr = cur_f7_tri[a] - v_tri_f7[v][a];
                if (ntr < 0 || nov + min_ov_rem > 62 || nov + max_ov_gain_deg7(low_c2, c3c_rem, c4c_rem, c5c_rem, ntr) < 54) {
                    f7_ok = false; break;
                }
            }
            if (!f7_ok) {
                if (cand_cur.count() < need) break;
                continue;
            }

            __uint128_t nr = r_pack - rdelta[v];
            if ((nr & guard_r) == guard_r) {
                bool pok = true;
                for (int wi = 0; wi < n_pwords; ++wi) {
                    np_val[wi] = p_pack[wi] - pdelta[v][wi];
                    if ((np_val[wi] & guard_p[wi]) != guard_p[wi]) { pok = false; break; }
                }
                if (pok) {
                    BSLT av6_n = need6 ? (av6 & compat76[v]) : av6;
                    if (!need6 || av6_n.count() >= need6) {
                        BSLT av5_n = need5 ? (av5 & compat75[v]) : av5;
                        if (!need5 || av5_n.count() >= need5) {
                            BSLT av4_n = need4 ? (av4 & compat74[v]) : av4;
                            if (!need4 || av4_n.count() >= need4) {
                                int mv = m7[v];
                                int add_pair7 = sfix_v[v];
                                for (int u : chosen) add_pair7 += pop14(mv & m7[u]);
                                int next_pair7 = cur_pair7 + add_pair7;

                                if (need == 1) {
                                    if (next_pair7 >= min_pairs7) {
                                        for (int a = 0; a < nf7; ++a) {
                                            cur_f7_ov[a] += v_ov_f7[v][a];
                                            cur_f7_tri[a] -= v_tri_f7[v][a];
                                        }
                                        chosen.push_back(v);
                                        if (self(self, BS7T(), av6_n, av5_n, av4_n, nr, np_val, next_pair7)) return true;
                                        chosen.pop_back();
                                        for (int a = 0; a < nf7; ++a) {
                                            cur_f7_ov[a] -= v_ov_f7[v][a];
                                            cur_f7_tri[a] += v_tri_f7[v][a];
                                        }
                                    }
                                } else {
                                    BS7T Pn = cand_cur & adj7[v];
                                    if (Pn.count() >= rem_after) {
                                        __uint128_t zr = ((nr - one_r) ^ nr) & guard_r;
                                        if (zr) {
                                            for (int r = 0; r < 14; ++r)
                                                if ((zr >> (6 * r + 5)) & 1) Pn.andnot_eq(row_h7[r]);
                                        }
                                        if (kp && Pn.count() >= rem_after) {
                                            for (int wi = 0; wi < n_pwords; ++wi) {
                                                uint64_t zp = ((np_val[wi] - one_p[wi]) ^ np_val[wi]) & guard_p[wi];
                                                if (zp) {
                                                    for (int j = 0; j < 10 && wi * 10 + j < kp; ++j)
                                                        if ((zp >> (6 * j + 5)) & 1) Pn.andnot_eq(active_pairs[wi * 10 + j].bh);
                                                }
                                            }
                                        }
                                        // Zero-remaining-triple pruning on fixed d=7 cols!
                                        if (Pn.count() >= rem_after) {
                                            for (int a = 0; a < nf7; ++a) {
                                                int ntr = cur_f7_tri[a] - v_tri_f7[v][a];
                                                if (ntr < 4) {
                                                    // Filter out any w in Pn whose c3(ov(w, fc_a)) > ntr
                                                    for (int wi = 0; wi < NW7; ++wi) {
                                                        uint64_t wd = Pn.w[wi];
                                                        while (wd) {
                                                            int b = __builtin_ctzll(wd);
                                                            wd &= wd - 1;
                                                            int w_idx = (wi << 6) + b;
                                                            if (v_tri_f7[w_idx][a] > ntr) Pn.clr(w_idx);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if (Pn.count() >= rem_after) {
                                            for (int u : chosen) {
                                                int mu = m7[u];
                                                int muv = mv & mu;
                                                int ov_uv = pop14(muv);
                                                if (spec.has_surv3_777) {
                                                    for (int wi = 0; wi < NW7; ++wi) {
                                                        uint64_t wd = Pn.w[wi];
                                                        while (wd) {
                                                            int b = __builtin_ctzll(wd);
                                                            wd &= wd - 1;
                                                            int w_idx = (wi << 6) + b;
                                                            int mw = m7[w_idx];
                                                            if (!spec.surv3_777[ov_uv][pop14(mu & mw)][pop14(mv & mw)][pop14(muv & mw)])
                                                                Pn.clr(w_idx);
                                                        }
                                                    }
                                                } else if (ov_uv >= 3) {
                                                    for (int wi = 0; wi < NW7; ++wi) {
                                                        uint64_t wd = Pn.w[wi];
                                                        while (wd) {
                                                            int b = __builtin_ctzll(wd);
                                                            wd &= wd - 1;
                                                            int w_idx = (wi << 6) + b;
                                                            if (pop14(muv & m7[w_idx]) >= 3) Pn.clr(w_idx);
                                                        }
                                                    }
                                                }
                                                if (Pn.count() < rem_after) break;
                                            }
                                            if (Pn.count() >= rem_after) {
                                                for (int a = 0; a < nf7; ++a) {
                                                    cur_f7_ov[a] += v_ov_f7[v][a];
                                                    cur_f7_tri[a] -= v_tri_f7[v][a];
                                                }
                                                chosen.push_back(v);
                                                if (self(self, Pn, av6_n, av5_n, av4_n, nr, np_val, next_pair7)) return true;
                                                chosen.pop_back();
                                                for (int a = 0; a < nf7; ++a) {
                                                    cur_f7_ov[a] -= v_ov_f7[v][a];
                                                    cur_f7_tri[a] += v_tri_f7[v][a];
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (cand_cur.count() < need) break;
        }
        return false;
    };

    return dfs7(dfs7, c7, all6, all5, all4, r_pack0, p_pack0, base_pair7);
}


bool solve_d7_anchor(
    const ProblemSpec& spec,
    const std::vector<int>& fcols,
    const std::vector<int>& extra_forbid_m7,
    int sym_depth_left,
    Stats& st
) {
    // Fast-path sizing: for k >= 5 fixed columns, n7 <= 640 (NW7=10) and n6 <= 1152 (NWL=18);
    // for k == 5 with Stage-3 surv3, n7 <= 512 (NW7=8) and n6 <= 1024 (NWL=16) almost always!
    // Check conservative upper bound from k = fcols.size():
    if (fcols.size() >= 5) {
        return solve_d7_anchor_t<16, 36>(spec, fcols, extra_forbid_m7, sym_depth_left, st);
    }
    return solve_d7_anchor_t<20, 36>(spec, fcols, extra_forbid_m7, sym_depth_left, st);
}

int main(int argc, char** argv) {
    init_globals();
    if (argc < 2) {
        std::cerr << "Usage: slicer_w135_v3 <jobs.txt> [cli_cutoff] [cubes_out.txt]\n";
        return 1;
    }
    std::ifstream in(argv[1]);
    int cli_cutoff = -1;
    std::ofstream cube_out;
    if (argc >= 3) cli_cutoff = std::stoi(argv[2]);
    if (argc >= 4) cube_out.open(argv[3]);
    std::string line;
    std::vector<std::pair<ProblemSpec, int>> jobs;
    ProblemSpec cur;
    int cur_sym = 1;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string tag;
        iss >> tag;
        if (tag == "JOB") {
            cur = ProblemSpec();
            iss >> cur.job_id >> cur_sym >> cur.cube_cutoff;
        } else if (tag == "PROF") {
            std::string kv;
            while (iss >> kv) {
                auto pos = kv.find(':');
                cur.prof[std::stoi(kv.substr(0, pos))] = std::stoi(kv.substr(pos + 1));
            }
        } else if (tag == "AP") {
            int d1, d2, m;
            iss >> d1 >> d2 >> m;
            cur.ap_mask[d1][d2] = cur.ap_mask[d2][d1] = m;
        } else if (tag == "SURV3") {
            cur.has_surv3_777 = true;
            int a, b, c, n;
            while (iss >> a >> b >> c >> n) {
                int arr[3] = {a, b, c};
                std::sort(arr, arr + 3);
                do {
                    cur.surv3_777[arr[0]][arr[1]][arr[2]][n] = true;
                } while (std::next_permutation(arr, arr + 3));
            }
        } else if (tag == "FCOLS") {
            int m;
            while (iss >> m) cur.fcols.push_back(m);
        } else if (tag == "FORBID") {
            int m;
            while (iss >> m) cur.forbid_masks.push_back(m);
        } else if (tag == "ENDJOB") {
            if (cli_cutoff >= 0) cur.cube_cutoff = cli_cutoff;
            jobs.push_back({cur, cur_sym});
        }
    }

    auto t_all = std::chrono::steady_clock::now();
    uint64_t tot_n7 = 0, tot_nl = 0, tot_l7 = 0, tot_cubes = 0;
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t ji = 0; ji < jobs.size(); ++ji) {
        auto& sp = jobs[ji].first;
        int sdepth = jobs[ji].second;
        auto t0 = std::chrono::steady_clock::now();
        Stats st;
        bool sat = solve_d7_anchor(sp, sp.fcols, {}, sdepth, st);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        #pragma omp critical
        {
            tot_n7 += st.nodes_d7;
            tot_nl += st.nodes_low;
            tot_l7 += st.leaves_d7_done;
            tot_cubes += st.cubes.size();
            std::cout << (sat ? "SAT" : "UNSAT") << " " << sp.job_id
                      << " nodes7=" << st.nodes_d7
                      << " leaves7=" << st.leaves_d7_done
                      << " nodes_low=" << st.nodes_low
                      << " cubes=" << st.cubes.size()
                      << " sec=" << dt << std::endl;
            if (sat) {
                std::cout << "WITNESS:";
                for (int m : st.sat_witness) std::cout << " " << m;
                std::cout << std::endl;
                std::exit(10);
            }
            if (cube_out.is_open()) {
                for (const auto& cb : st.cubes) {
                    cube_out << "CUBE " << sp.job_id << " " << cb.fcols.size();
                    for (int m : cb.fcols) cube_out << " " << m;
                    cube_out << " " << cb.allow_d7.size();
                    for (int m : cb.allow_d7) cube_out << " " << m;
                    cube_out << "\n";
                }
            }
        }
    }
    struct rusage ru{};
    getrusage(RUSAGE_SELF, &ru);
    double rss_mb = ru.ru_maxrss / 1024.0;
    {
        std::ifstream pstat("/proc/self/status");
        std::string sline;
        while (std::getline(pstat, sline)) {
            if (sline.rfind("VmHWM:", 0) == 0) {
                std::istringstream piss(sline.substr(6));
                long hwm_kb = 0;
                if (piss >> hwm_kb && hwm_kb > 0) {
                    rss_mb = hwm_kb / 1024.0;
                }
                break;
            }
        }
    }
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
    std::cout << "SUMMARY jobs=" << jobs.size()
              << " tot_nodes7=" << tot_n7
              << " tot_leaves7=" << tot_l7
              << " tot_nodes_low=" << tot_nl
              << " tot_cubes=" << tot_cubes
              << " peak_rss_mb=" << rss_mb
              << " total_sec=" << dt_all << std::endl;
    return 0;
}
