// Exact Unified Sub-Maximal Monotone-Sandwich + Periphery-Symmetry + Twin-Collapse Solver
// Task: K4-WOWII184-SUBMAX-N13-N14-CLOSURE-20261214 (Closes K4-WOWII184-GC6-ULTRA-20261218 & K4-WOWII184-DNM3-20261219)
// Target: Written on the Wall II (Graffiti.pc) Conjecture 184, n in {13, 14}, Delta(G^2) <= n - 2
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
// Hygiene: Zero ASCII-36 characters.

#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static inline int popc(uint32_t x) { return __builtin_popcount(x); }
static inline int ctz(uint32_t x) { return __builtin_ctz(x); }

struct FastK1Info {
    int max_deg;
    int diam;
    int barE;
    uint32_t tight_mask;
    uint32_t reach2_z0;
    array<uint32_t, 16> sqm;
    array<int, 16> deg;
};

struct SqDist {
    int max_deg;
    int diam;
    int barE;
    uint32_t tight_mask;
    array<uint32_t, 16> sqm;
    array<int, 16> deg;
    array<int, 16> ecc;
    array<int, 16> rsum;
};

struct UnifiedSubmaxSolver {
    int n;
    uint32_t full;

    inline int fast_alpha_sub(const array<uint32_t, 16>& adj, int start_v, int cnt) const {
        int best = 0;
        auto rec = [&](auto& self, int i, uint32_t forb, int sz) -> void {
            if (sz + (cnt - i) <= best) return;
            if (i == cnt) { best = sz; return; }
            int v = start_v + i;
            if (!((forb >> v) & 1))
                self(self, i + 1, forb | adj[v] | (1u << v), sz + 1);
            self(self, i + 1, forb, sz);
        };
        rec(rec, 0, 0, 0);
        return best;
    }

    int exact_b_bip_capped(const array<uint32_t, 16>& adj, int stop_at) const {
        int ord[16];
        for (int i = 0; i < n; ++i) ord[i] = i;
        sort(ord, ord + n, [&](int a, int b) { return popc(adj[a]) > popc(adj[b]); });
        int best = 0;
        auto dfs = [&](auto& self, int idx, uint32_t ma, uint32_t mb, int sz) -> void {
            if (best >= stop_at) return;
            if (sz + (n - idx) <= best) return;
            if (idx == n) { best = sz; return; }
            int v = ord[idx];
            uint32_t av = adj[v], bit = 1u << v;
            if ((av & ma) == 0) self(self, idx + 1, ma | bit, mb, sz + 1);
            if (best < stop_at && (ma | mb) != 0 && (av & mb) != 0 ? false : (best < stop_at && (ma | mb) != 0 && (av & mb) == 0))
                self(self, idx + 1, ma, mb | bit, sz + 1);
            if (best < stop_at) self(self, idx + 1, ma, mb, sz);
        };
        dfs(dfs, 0, 0, 0, 0);
        return best;
    }

    // Exact test: when nua = ua \ {(u1, u2)} and b_exact(ua) == b_prev, does nua have an induced bipartite
    // subgraph (A, B) of size >= target_sz (= b_prev + 1) with {u1, u2} subset A?
    bool has_bip_with_pair_in_A(const array<uint32_t, 16>& adj, int u1, int u2, int target_sz) const {
        int ord[16], m = 0;
        for (int i = 0; i < n; ++i)
            if (i != u1 && i != u2) ord[m++] = i;
        sort(ord, ord + m, [&](int a, int b) { return popc(adj[a]) > popc(adj[b]); });
        uint32_t ma0 = (1u << u1) | (1u << u2);
        bool found = false;
        auto dfs = [&](auto& self, int idx, uint32_t ma, uint32_t mb, int sz) -> void {
            if (found) return;
            if (sz >= target_sz) { found = true; return; }
            if (sz + (m - idx) < target_sz) return;
            int v = ord[idx];
            uint32_t av = adj[v], bit = 1u << v;
            if ((av & ma) == 0) self(self, idx + 1, ma | bit, mb, sz + 1);
            if (!found && (av & mb) == 0) self(self, idx + 1, ma, mb | bit, sz + 1);
            if (!found) self(self, idx + 1, ma, mb, sz);
        };
        dfs(dfs, 0, ma0, 0, 2);
        return found;
    }

    inline int layer_b_lb(const array<uint32_t, 16>& ua, int d1, int d2, bool gc6_mode) const {
        int a1 = fast_alpha_sub(ua, 1, d1);
        int a2 = fast_alpha_sub(ua, d1 + 1, d2);
        return (gc6_mode ? max(2, a1) + max(3, a2) : a1 + a2) + 2;
    }

    // Update exact b(ua) after deleting a single edge (eu, ev) (when old_b_exact < stop_at):
    inline int inc_b_after_del(const array<uint32_t, 16>& nua, int eu, int ev, int old_b_exact, int d1, int d2, int stop_at, bool gc6_mode, int& out_eff_b) const {
        int lb = layer_b_lb(nua, d1, d2, gc6_mode);
        if (lb >= stop_at) { out_eff_b = lb; return old_b_exact; }
        int nb = has_bip_with_pair_in_A(nua, eu, ev, old_b_exact + 1) ? (old_b_exact + 1) : old_b_exact;
        out_eff_b = max(nb, lb);
        return nb;
    }

    inline int fast_b_bip(const array<uint32_t, 16>& ua, int d1, int d2, int stop_at, bool gc6_mode = false) const {
        int a1 = fast_alpha_sub(ua, 1, d1);
        int a2 = fast_alpha_sub(ua, d1 + 1, d2);
        int lb = (gc6_mode ? max(2, a1) + max(3, a2) : a1 + a2) + 2;
        if (lb >= stop_at) return lb;
        return max(lb, exact_b_bip_capped(ua, stop_at));
    }

    inline bool ca_alpha_ok(const array<uint32_t, 16>& ca, int d1, int d2, bool gc6_mode) const {
        if (!gc6_mode) return true;
        uint32_t v1_all = ((1u << d1) - 1u) << 1;
        bool v1_clique = true;
        for (int u = 1; u <= d1; ++u) {
            if (((ca[u] | (1u << u)) & v1_all) != v1_all) { v1_clique = false; break; }
        }
        if (v1_clique) return false;
        uint32_t v2_all = ((1u << d2) - 1u) << (d1 + 1);
        uint32_t znb = ca[n - 1] & v2_all;
        while (znb) {
            int w = ctz(znb);
            znb &= znb - 1;
            uint32_t cw = (ca[w] | (1u << w)) & v2_all;
            if (cw == v2_all) return false;
            for (int y = d1 + 1; y <= d1 + d2; ++y) {
                if ((cw | ((ca[y] | (1u << y)) & v2_all)) == v2_all) return false;
            }
        }
        if (fast_alpha_sub(ca, d1 + 1, d2) < 3) return false;
        return true;
    }

    // Exact incremental CDS test: when ca has NO connected dominating set of size <= k (so Ls(ca) <= n - 1 - k)
    // and nca = ca + {(u1, u2)}, does nca have a connected dominating set S of size <= k?
    // Any such new S MUST intersect {u1, u2}, so starting from root u1 and root u2 (with u1 forbidden) is 100% exact!
    bool has_cds_le_k_touching(const array<uint32_t, 16>& adj, int u1, int u2, int k) const {
        if (k <= 0) return false;
        array<uint32_t, 16> cnb;
        int max_gain = 0;
        for (int v = 0; v < n; ++v) {
            cnb[v] = adj[v] | (1u << v);
            if (cnb[v] == full) return true;
            max_gain = max(max_gain, popc(adj[v]));
        }
        if (k == 1) return false;
        bool found = false;
        auto dfs = [&](auto& self, uint32_t S, uint32_t dom, uint32_t cand, uint32_t forb, int sz) -> void {
            if (found) return;
            if (dom == full) { found = true; return; }
            if (sz >= k) return;
            if ((k - sz) * max_gain < popc(full ^ dom)) return;
            uint32_t c = cand, f = forb;
            while (c) {
                int v = ctz(c);
                uint32_t lsb = 1u << v;
                c ^= lsb;
                f |= lsb;
                uint32_t nS = S | lsb, ndom = dom | cnb[v];
                if (ndom != dom || (adj[v] & ~nS & ~f) != 0) {
                    self(self, nS, ndom, (cand | (adj[v] & ~nS)) & ~f, f, sz + 1);
                    if (found) return;
                }
            }
        };
        uint32_t b1 = 1u << u1;
        dfs(dfs, b1, cnb[u1], adj[u1] & ~b1, b1, 1);
        if (found) return true;
        uint32_t b2 = 1u << u2, f2 = b1 | b2;
        dfs(dfs, b2, cnb[u2], adj[u2] & ~f2, f2, 1);
        return found;
    }

    // Incremental update of cls = Ls(ca) <= max_ls after adding single edge (u1, u2):
    inline int inc_ls_after_add(const array<uint32_t, 16>& nca, int u1, int u2, int old_ls, int max_ls, int abort_k) const {
        if (old_ls == max_ls) {
            return has_cds_le_k_touching(nca, u1, u2, abort_k) ? (max_ls + 1) : max_ls;
        }
        return exact_ls_capped(nca, abort_k);
    }

    int exact_ls_capped(const array<uint32_t, 16>& adj, int abort_k) const {
        array<uint32_t, 16> cnb;
        int max_gain = 0;
        for (int v = 0; v < n; ++v) {
            cnb[v] = adj[v] | (1u << v);
            if (cnb[v] == full) return n - 1;
            max_gain = max(max_gain, popc(adj[v]));
        }
        int best_k = n - 2;
        auto dfs = [&](auto& self, uint32_t S, uint32_t dom, uint32_t cand, uint32_t forb, int sz) -> void {
            if (best_k <= abort_k) return;
            if (dom == full) { if (sz < best_k) best_k = sz; return; }
            if (sz + 1 >= best_k) return;
            if ((best_k - 1 - sz) * max_gain < popc(full ^ dom)) return;
            uint32_t c = cand, f = forb;
            while (c) {
                int v = ctz(c);
                uint32_t lsb = 1u << v;
                c ^= lsb;
                f |= lsb;
                uint32_t nS = S | lsb, ndom = dom | cnb[v];
                if (ndom != dom || (adj[v] & ~nS & ~f) != 0) {
                    self(self, nS, ndom, (cand | (adj[v] & ~nS)) & ~f, f, sz + 1);
                    if (best_k <= abort_k) return;
                }
            }
        };
        uint32_t forb = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t b = 1u << u;
            forb |= b;
            dfs(dfs, b, cnb[u], adj[u] & ~forb, forb, 1);
            if (best_k <= max(2, abort_k)) break;
        }
        return n - best_k;
    }

    inline FastK1Info k1_info(const array<uint32_t, 16>& adj, int delta_t) const {
        FastK1Info info{0, 2, 0, 0, 0, {}, {}};
        int tot_d = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t m = adj[u], nb = m;
            while (nb) { m |= adj[ctz(nb)]; nb &= nb - 1; }
            m &= ~(1u << u);
            info.sqm[u] = m;
            int d = popc(m);
            info.deg[u] = d;
            tot_d += d;
            if (d > info.max_deg) info.max_deg = d;
            if (d == delta_t) info.tight_mask |= (1u << u);
        }
        info.barE = (n * (n - 1) - tot_d) / 2;
        int z0 = n - 1;
        uint32_t r2 = (1u << z0) | info.sqm[z0], t = info.sqm[z0];
        while (t) { r2 |= info.sqm[ctz(t)]; t &= t - 1; }
        info.reach2_z0 = r2;
        info.diam = (r2 == full) ? 2 : 3;
        return info;
    }

    inline int k1_ua_diam(const array<uint32_t, 16>& ua) const {
        array<uint32_t, 16> sqm{};
        for (int u = 0; u < n; ++u) {
            uint32_t m = ua[u], nb = m;
            while (nb) { m |= ua[ctz(nb)]; nb &= nb - 1; }
            sqm[u] = m & ~(1u << u);
        }
        int z0 = n - 1;
        uint32_t r2 = (1u << z0) | sqm[z0], t = sqm[z0];
        while (t) { r2 |= sqm[ctz(t)]; t &= t - 1; }
        return (r2 == full) ? 2 : 3;
    }

    inline void build_sqm(const array<uint32_t, 16>& adj, int delta_t, array<uint32_t, 16>& sqm, array<int, 16>& deg, int& md, int& barE, uint32_t& tight) const {
        md = 0; tight = 0;
        int tot_d = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t m = adj[u], nb = m;
            while (nb) { m |= adj[ctz(nb)]; nb &= nb - 1; }
            m &= ~(1u << u);
            sqm[u] = m;
            int d = popc(m);
            deg[u] = d;
            tot_d += d;
            if (d > md) md = d;
            if (d == delta_t) tight |= (1u << u);
        }
        barE = (n * (n - 1) - tot_d) / 2;
    }

    inline int edge_sq_loss(const array<uint32_t, 16>& ca, const array<uint32_t, 16>& sqm, uint32_t tight, int delta_t, int u, int v) const {
        uint32_t nu = (sqm[u] | ca[v] | (1u << v)) & ~(1u << u);
        if (popc(nu) > delta_t) return -1;
        uint32_t nv = (sqm[v] | ca[u] | (1u << u)) & ~(1u << v);
        if (popc(nv) > delta_t) return -1;
        uint32_t add_u = ca[v] & ~sqm[u] & ~(1u << u);
        if ((add_u & tight) != 0) return -1;
        uint32_t add_v = ca[u] & ~sqm[v] & ~(1u << v);
        if ((add_v & tight) != 0) return -1;
        int uv_new = ((sqm[u] >> v) & 1) ? 0 : 1;
        return uv_new + popc(add_u) + popc(add_v);
    }

    SqDist sq_dist(const array<uint32_t, 16>& adj, int delta_t) const {
        SqDist sd{0, 0, 0, 0, {}, {}, {}, {}};
        build_sqm(adj, delta_t, sd.sqm, sd.deg, sd.max_deg, sd.barE, sd.tight_mask);
        if (sd.max_deg > delta_t) return sd;
        for (int u = 0; u < n; ++u) {
            uint32_t vis = 1u << u, cur = 1u << u;
            int d = 0, rs = 0, eu = 0;
            while (cur) {
                uint32_t nxt = 0, tmp = cur;
                while (tmp) { nxt |= sd.sqm[ctz(tmp)]; tmp &= tmp - 1; }
                nxt &= ~vis;
                if (nxt) {
                    d++;
                    rs += d * popc(nxt);
                    eu = d;
                    vis |= nxt;
                }
                cur = nxt;
            }
            if (vis != full) { sd.diam = 99; sd.ecc[u] = 99; sd.rsum[u] = 9999; }
            else { sd.ecc[u] = eu; sd.rsum[u] = rs; if (eu > sd.diam) sd.diam = eu; }
        }
        return sd;
    }

    inline bool k1_can_violate(const FastK1Info& ci, int udiam, int d1, int rhs_lb) const {
        if (ci.max_deg > n - 2) return false;
        if (rhs_lb >= n + 2) return false;
        int lo = max(2, udiam), hi = ci.diam;
        if (lo <= 2 && 2 <= hi) {
            if (rhs_lb <= n) return true;
            if (4LL * ci.barE > 1LL * (rhs_lb - n) * n * (n - 1)) return true;
        }
        if (lo <= 3 && 3 <= hi) {
            if (rhs_lb <= n) return true;
            int z0 = n - 1;
            int w[16], m = 0;
            for (int y = d1 + 1; y < z0; ++y)
                if (!((ci.reach2_z0 >> y) & 1)) w[m++] = ci.deg[y] - 2;
            if (m >= 1) {
                sort(w, w + m);
                int pref = ci.deg[z0];
                for (int p = 1; p <= m; ++p) {
                    pref += w[p - 1];
                    if (2 * pref < (p + 1) * (n - 1)) return true;
                }
            }
        }
        return false;
    }

    inline bool kout2_d3_can_exceed(const SqDist& csd, int rhs_lb) const {
        int z0 = n - 2, z1 = n - 1;
        if (csd.ecc[z0] < 3 && csd.ecc[z1] < 3) return false;
        auto reach2 = [&](int z) -> uint32_t {
            uint32_t r = (1u << z) | csd.sqm[z], t = csd.sqm[z];
            while (t) { r |= csd.sqm[ctz(t)]; t &= t - 1; }
            return r;
        };
        uint32_t r2_0 = reach2(z0), r2_1 = reach2(z1);
        int zz_d3 = (!((r2_0 >> z1) & 1)) ? 1 : 0;
        int w_in[16], m_in_cand = 0;
        for (int u = 0; u < z0; ++u) {
            bool d3_0 = !((r2_0 >> u) & 1);
            bool d3_1 = !((r2_1 >> u) & 1);
            if (d3_0 || d3_1) w_in[m_in_cand++] = max(2, csd.deg[u]);
        }
        sort(w_in, w_in + m_in_cand);
        int wz[2], mz = 0;
        if (csd.ecc[z0] >= 3) wz[mz++] = max(2, csd.deg[z0]);
        if (csd.ecc[z1] >= 3) wz[mz++] = max(2, csd.deg[z1]);
        if (mz == 2 && wz[0] > wz[1]) swap(wz[0], wz[1]);
        for (int q = 1; q <= mz; ++q) {
            int sum_deg_z = (q == 1) ? wz[0] : (wz[0] + wz[1]);
            int zz_term = (q == 2) ? (2 * zz_d3) : 0;
            int pref_in = 0;
            for (int p = (q == 1 ? 1 : 0); p <= m_in_cand; ++p) {
                if (p > 0) pref_in += w_in[p - 1];
                if (q == 2 && p == 0 && zz_d3 == 0) continue;
                long long bsz = p + q;
                long long max_sumB = 2LL * (n - 1) * bsz + 2LL * p * q + zz_term - (sum_deg_z + pref_in);
                long long lhs_num = 1LL * (n - 3) * bsz * (n - 1) + 2LL * max_sumB;
                long long rhs_num = 1LL * rhs_lb * bsz * (n - 1);
                if (lhs_num > rhs_num) return true;
            }
        }
        return false;
    }

    inline bool general_can_violate(const SqDist& csd, const SqDist* usd_ptr, int k_out, int delta_t, int rhs_lb, int min_D2) const {
        if (csd.max_deg > delta_t) return false;
        if (usd_ptr && usd_ptr->diam == 99) return false;
        if (csd.diam == 99) return true;
        if (csd.diam < min_D2) return false;
        int d_lo = max(2, min_D2);
        if (usd_ptr) d_lo = max(d_lo, usd_ptr->diam);
        if (k_out == 2 && d_lo >= 3) {
            if (csd.diam < 3 || (usd_ptr && usd_ptr->diam > 3)) return false;
            return kout2_d3_can_exceed(csd, rhs_lb);
        }
        int d_hi = min(n / 2, csd.diam);
        int thresh = (rhs_lb - delta_t) * (n - 1);
        for (int D = d_lo; D <= d_hi; ++D) {
            if (delta_t < n - 1 - max(1, 2 * D - 5)) continue;
            int r1 = -1, r2 = -1, cnt = 0;
            int cap = D * (n - D);
            for (int u = 0; u < n; ++u) {
                bool ok_lo = (!usd_ptr) || (usd_ptr->ecc[u] <= D);
                if (ok_lo && D <= csd.ecc[u]) {
                    int val = min(csd.rsum[u], cap);
                    cnt++;
                    if (val >= r1) { r2 = r1; r1 = val; }
                    else if (val > r2) { r2 = val; }
                }
            }
            if (cnt >= 2 && r1 + r2 > thresh) return true;
        }
        return false;
    }
};

void run_fast_k1(int n, int d1, int max_ls, int chunk_idx, int num_chunks) {
    auto t0 = chrono::steady_clock::now();
    int delta_t = n - 2, m_in = n - 2, d2 = m_in - d1;
    int abort_k = (n - 1) - max_ls;
    bool gc6_mode = (max_ls <= n - 6);
    UnifiedSubmaxSolver slv{n, (1u << n) - 1u};

    vector<array<uint16_t, 12>> items;
    items.reserve(2100000);
    {
        array<uint16_t, 12> cols{};
        int rdeg[16]{};
        auto choose_old = [&](auto& sc, int ub, int ko, int sb, int cm, auto&& cb) -> void {
            if (ko == 0) { cb(cm); return; }
            for (int b = sb; b <= ub - ko; ++b) sc(sc, ub, ko - 1, b + 1, cm | (1 << b), cb);
        };
        auto dfs_x = [&](auto& sx, int idx, int last_m, int ub) -> void {
            if (idx == d2) {
                for (int b = 0; b < ub; ++b) if (rdeg[b] == d2) return;
                items.push_back(cols);
                return;
            }
            int min_pc = (last_m == 0) ? 1 : popc(last_m);
            for (int pc = min_pc; pc <= d1; ++pc) {
                int max_new = min(d1 - ub, pc);
                for (int kn = 0; kn <= max_new; ++kn) {
                    int ko = pc - kn;
                    if (ko > ub) continue;
                    int np = ((1 << kn) - 1) << ub;
                    choose_old(choose_old, ub, ko, 0, np, [&](int m) {
                        if (pc == min_pc && m < last_m) return;
                        for (int b = 0; b < ub + kn; ++b) if (((m >> b) & 1) && rdeg[b] + 1 == d2) return;
                        for (int b = 0; b < ub + kn; ++b) if ((m >> b) & 1) rdeg[b]++;
                        cols[idx] = (uint16_t)m;
                        sx(sx, idx + 1, m, ub + kn);
                        for (int b = 0; b < ub + kn; ++b) if ((m >> b) & 1) rdeg[b]--;
                    });
                }
            }
        };
        dfs_x(dfs_x, 0, 0, 0);
    }

    long long z_cfg = 0, surv_z = 0, nodes = 0, hits = 0;
    int forbid_gx = (n - 2) - max_ls - 1;

    #pragma omp parallel for schedule(dynamic, 64) reduction(+:z_cfg,surv_z,nodes,hits)
    for (size_t it = chunk_idx; it < items.size(); it += num_chunks) {
        const auto& cvec = items[it];
        if (forbid_gx >= 1) {
            uint32_t row_cov[16]{};
            for (int b = 0; b < d1; ++b)
                for (int yi = 0; yi < d2; ++yi)
                    if ((cvec[yi] >> b) & 1) row_cov[b] |= (1u << yi);
            uint32_t all_v2 = (1u << d2) - 1u;
            bool covered = false;
            auto chk_cov = [&](auto& sc, int idx, int left, uint32_t cm) -> void {
                if (covered) return;
                if (cm == all_v2) { covered = true; return; }
                if (left == 0 || idx == d1) return;
                sc(sc, idx + 1, left - 1, cm | row_cov[idx]);
                sc(sc, idx + 1, left, cm);
            };
            chk_cov(chk_cov, 0, min(d1, forbid_gx), 0);
            if (covered) continue;
        }

        array<uint32_t, 16> base_ca{};
        for (int x = 1; x <= d1; ++x) { base_ca[0] |= (1u << x); base_ca[x] |= 1u; }
        for (int yi = 0; yi < d2; ++yi) {
            int y = d1 + 1 + yi, cm = cvec[yi];
            for (int b = 0; b < d1; ++b)
                if ((cm >> b) & 1) { int x = 1 + b; base_ca[x] |= (1u << y); base_ca[y] |= (1u << x); }
        }
        auto binfo = slv.k1_info(base_ca, delta_t);
        if (binfo.max_deg > delta_t) continue;

        int z0 = n - 1;
        vector<pair<int, int>> inner_cand;
        for (int u = 1; u <= d1; ++u)
            for (int v = u + 1; v <= d1; ++v)
                if (slv.edge_sq_loss(base_ca, binfo.sqm, binfo.tight_mask, delta_t, u, v) >= 0)
                    inner_cand.push_back({u, v});
        for (int u = d1 + 1; u <= m_in; ++u)
            for (int v = u + 1; v <= m_in; ++v)
                if (slv.edge_sq_loss(base_ca, binfo.sqm, binfo.tight_mask, delta_t, u, v) >= 0)
                    inner_cand.push_back({u, v});

        bool eq_prev[16]{};
        for (int b = 1; b < d2; ++b) eq_prev[b] = (cvec[b] == cvec[b - 1]);

        long long loc_z = 0, loc_sz = 0, loc_nodes = 0, loc_hits = 0;

        auto solve_inner = [&](const array<uint32_t, 16>& ca_z, const FastK1Info& csd0) {
            loc_z++;
            if (!slv.k1_can_violate(csd0, 2, d1, n + 1)) return;
            if (!slv.ca_alpha_ok(ca_z, d1, d2, gc6_mode)) return;
            int ls0 = slv.exact_ls_capped(ca_z, abort_k);
            if (ls0 > max_ls) return;

            struct PEdge { int loss, u, v; };
            vector<PEdge> pos_edges;
            vector<pair<int, int>> zero_edges;
            array<uint32_t, 16> ua_z = ca_z;
            for (auto [u, v] : inner_cand) {
                int loss = slv.edge_sq_loss(ca_z, csd0.sqm, csd0.tight_mask, delta_t, u, v);
                if (loss >= 0) {
                    ua_z[u] |= (1u << v); ua_z[v] |= (1u << u);
                    if (loss == 0) zero_edges.push_back({u, v});
                    else pos_edges.push_back({loss, u, v});
                }
            }
            int ud0 = slv.k1_ua_diam(ua_z);
            int stop0 = (n + 2) - ls0;
            int lb0 = slv.layer_b_lb(ua_z, d1, d2, gc6_mode);
            if (lb0 >= stop0 && !slv.k1_can_violate(csd0, ud0, d1, ls0 + lb0)) return;
            int ub0_ex = slv.exact_b_bip_capped(ua_z, stop0);
            int ub0 = max(ub0_ex, lb0);
            if (!slv.k1_can_violate(csd0, ud0, d1, ls0 + ub0)) return;
            loc_sz++;

            sort(pos_edges.begin(), pos_edges.end(), [](const PEdge& a, const PEdge& b) { return a.loss > b.loss; });

            vector<pair<int, int>> twins;
            for (int i = 0; i + 1 < d2; ++i) {
                int u1 = d1 + 1 + i, u2 = d1 + 2 + i;
                if (ca_z[u1] == ca_z[u2]) twins.push_back({u1, u2});
            }
            for (int u1 = 1; u1 <= d1; ++u1)
                for (int u2 = u1 + 1; u2 <= d1; ++u2)
                    if (ca_z[u1] == ca_z[u2]) { twins.push_back({u1, u2}); break; }

            auto twin_ok = [&](const array<uint32_t, 16>& ca, const array<uint32_t, 16>& ua) -> bool {
                for (auto [u1, u2] : twins) {
                    uint32_t mo = ~((1u << u1) | (1u << u2));
                    if ((ua[u1] & mo) < (ca[u2] & mo)) return false;
                }
                return true;
            };

            auto eval_zero_stage = [&](const array<uint32_t, 16>& ca_p, const FastK1Info& ci_p, uint32_t touched_mask) {
                auto ca2 = ca_p;
                vector<pair<int, int>> rem_e;
                for (auto [u, v] : zero_edges) {
                    int l2 = slv.edge_sq_loss(ca2, ci_p.sqm, ci_p.tight_mask, delta_t, u, v);
                    if (l2 < 0) continue;
                    uint32_t bu = 1u << u, bv = 1u << v;
                    if (l2 == 0 && ((touched_mask & (bu | bv)) == 0) && ca_z[u] == ca_z[v]) {
                        ca2[u] |= bv; ca2[v] |= bu;
                    } else {
                        rem_e.push_back({u, v});
                    }
                }
                if (!slv.ca_alpha_ok(ca2, d1, d2, gc6_mode)) return;
                auto ua2 = ca2;
                vector<pair<int, int>> act_rem;
                for (auto [u, v] : rem_e) {
                    if (slv.edge_sq_loss(ca2, ci_p.sqm, ci_p.tight_mask, delta_t, u, v) >= 0) {
                        ua2[u] |= (1u << v); ua2[v] |= (1u << u);
                        act_rem.push_back({u, v});
                    }
                }
                if (!twin_ok(ca2, ua2)) return;
                int ls2 = slv.exact_ls_capped(ca2, abort_k);
                if (ls2 > max_ls) return;
                int ud2 = slv.k1_ua_diam(ua2);
                int stop2 = (n + 2) - ls2;
                int lb2 = slv.layer_b_lb(ua2, d1, d2, gc6_mode);
                if (lb2 >= stop2 && !slv.k1_can_violate(ci_p, ud2, d1, ls2 + lb2)) return;
                int ub2_ex = slv.exact_b_bip_capped(ua2, stop2);
                int ub2 = max(ub2_ex, lb2);
                if (!slv.k1_can_violate(ci_p, ud2, d1, ls2 + ub2)) return;

                int mz = act_rem.size();
                auto bnb_z = [&](auto& self_z, int zidx, array<uint32_t, 16> zca, array<uint32_t, 16> zua, FastK1Info zci, int zud, int zls, int zub_ex, int zub) -> void {
                    loc_nodes++;
                    if (zls > max_ls || !twin_ok(zca, zua)) return;
                    if (!slv.k1_can_violate(zci, zud, d1, zls + zub)) return;
                    int nxt = zidx;
                    while (nxt < mz && (!((zua[act_rem[nxt].first] >> act_rem[nxt].second) & 1) || ((zca[act_rem[nxt].first] >> act_rem[nxt].second) & 1))) nxt++;
                    if (nxt == mz) {
                        auto fsd = slv.sq_dist(zca, delta_t);
                        int exact_ls_v = slv.exact_ls_capped(zca, 0);
                        int exact_b_v = slv.exact_b_bip_capped(zca, n + 1);
                        long long bcard = 0, sumB = 0;
                        for (int u = 0; u < n; ++u) if (fsd.ecc[u] == fsd.diam) { bcard++; sumB += fsd.rsum[u]; }
                        long long den = bcard * (n - 1);
                        long long num = 1LL * delta_t * den + 2LL * sumB - 1LL * (exact_ls_v + exact_b_v) * den;
                        if (num > 0) loc_hits++;
                        return;
                    }
                    auto [zu, zv] = act_rem[nxt];
                    int zl = slv.edge_sq_loss(zca, zci.sqm, zci.tight_mask, delta_t, zu, zv);
                    if (zl >= 0) {
                        auto nca = zca; nca[zu] |= (1u << zv); nca[zv] |= (1u << zu);
                        if (twin_ok(nca, zua) && slv.ca_alpha_ok(nca, d1, d2, gc6_mode)) {
                            int nls = slv.inc_ls_after_add(nca, zu, zv, zls, max_ls, abort_k);
                            if (nls <= max_ls) {
                                FastK1Info nci = (zl == 0) ? zci : slv.k1_info(nca, delta_t);
                                if (nci.max_deg <= delta_t)
                                    self_z(self_z, nxt + 1, nca, zua, nci, zud, nls, zub_ex, zub);
                            }
                        }
                    }
                    auto nua = zua; nua[zu] &= ~(1u << zv); nua[zv] &= ~(1u << zu);
                    if (twin_ok(zca, nua)) {
                        int nud = slv.k1_ua_diam(nua);
                        int nub_eff = 0;
                        int nub_ex = slv.inc_b_after_del(nua, zu, zv, zub_ex, d1, d2, (n + 2) - zls, gc6_mode, nub_eff);
                        self_z(self_z, nxt + 1, zca, nua, zci, nud, zls, nub_ex, nub_eff);
                    }
                };
                bnb_z(bnb_z, 0, ca2, ua2, ci_p, ud2, ls2, ub2_ex, ub2);
            };

            int mp = pos_edges.size();
            auto bnb_p = [&](auto& self_p, int idx, array<uint32_t, 16> ca, array<uint32_t, 16> ua, FastK1Info ci, int ud, int cls, int cub_ex, int cub, uint32_t touched) -> void {
                loc_nodes++;
                if (cls > max_ls || !twin_ok(ca, ua)) return;
                if (!slv.k1_can_violate(ci, ud, d1, cls + cub)) return;

                bool changed = false;
                for (int k = idx; k < mp; ++k) {
                    auto& e = pos_edges[k];
                    if (!((ua[e.u] >> e.v) & 1) || ((ca[e.u] >> e.v) & 1)) continue;
                    if (slv.edge_sq_loss(ca, ci.sqm, ci.tight_mask, delta_t, e.u, e.v) < 0) {
                        ua[e.u] &= ~(1u << e.v); ua[e.v] &= ~(1u << e.u);
                        changed = true;
                    }
                }
                if (changed) {
                    for (auto [zu, zv] : zero_edges)
                        if (((ua[zu] >> zv) & 1) && !((ca[zu] >> zv) & 1))
                            if (slv.edge_sq_loss(ca, ci.sqm, ci.tight_mask, delta_t, zu, zv) < 0) {
                                ua[zu] &= ~(1u << zv); ua[zv] &= ~(1u << zu);
                            }
                    if (!twin_ok(ca, ua)) return;
                    ud = slv.k1_ua_diam(ua);
                    int stop_c = (n + 2) - cls;
                    int lb_c = slv.layer_b_lb(ua, d1, d2, gc6_mode);
                    if (lb_c >= stop_c) { cub = lb_c; if (!slv.k1_can_violate(ci, ud, d1, cls + cub)) return; }
                    else { cub_ex = slv.exact_b_bip_capped(ua, stop_c); cub = max(cub_ex, lb_c); if (!slv.k1_can_violate(ci, ud, d1, cls + cub)) return; }
                }
                int nxt = idx;
                while (nxt < mp && (!((ua[pos_edges[nxt].u] >> pos_edges[nxt].v) & 1) || ((ca[pos_edges[nxt].u] >> pos_edges[nxt].v) & 1))) nxt++;
                if (nxt == mp) {
                    eval_zero_stage(ca, ci, touched);
                    return;
                }
                auto& pe = pos_edges[nxt];
                if (slv.edge_sq_loss(ca, ci.sqm, ci.tight_mask, delta_t, pe.u, pe.v) >= 0) {
                    auto nca = ca; nca[pe.u] |= (1u << pe.v); nca[pe.v] |= (1u << pe.u);
                    if (twin_ok(nca, ua) && slv.ca_alpha_ok(nca, d1, d2, gc6_mode)) {
                        int nls = slv.inc_ls_after_add(nca, pe.u, pe.v, cls, max_ls, abort_k);
                        if (nls <= max_ls) {
                            auto nci = slv.k1_info(nca, delta_t);
                            if (nci.max_deg <= delta_t) {
                                auto ua_p = ua;
                                bool zchg = false;
                                for (auto [zu, zv] : zero_edges)
                                    if (((ua_p[zu] >> zv) & 1) && !((nca[zu] >> zv) & 1))
                                        if (slv.edge_sq_loss(nca, nci.sqm, nci.tight_mask, delta_t, zu, zv) < 0) {
                                            ua_p[zu] &= ~(1u << zv); ua_p[zv] &= ~(1u << zu);
                                            zchg = true;
                                        }
                                int nud = zchg ? slv.k1_ua_diam(ua_p) : ud;
                                int ncub_ex = cub_ex, ncub = cub;
                                if (zchg) {
                                    int st_p = (n + 2) - nls;
                                    int lbp = slv.layer_b_lb(ua_p, d1, d2, gc6_mode);
                                    if (lbp >= st_p) ncub = lbp;
                                    else { ncub_ex = slv.exact_b_bip_capped(ua_p, st_p); ncub = max(ncub_ex, lbp); }
                                }
                                self_p(self_p, nxt + 1, nca, ua_p, nci, nud, nls, ncub_ex, ncub, touched | (1u << pe.u) | (1u << pe.v));
                            }
                        }
                    }
                }
                auto nua = ua; nua[pe.u] &= ~(1u << pe.v); nua[pe.v] &= ~(1u << pe.u);
                if (twin_ok(ca, nua)) {
                    int nud = slv.k1_ua_diam(nua);
                    int ncub_eff = 0;
                    int ncub_ex = slv.inc_b_after_del(nua, pe.u, pe.v, cub_ex, d1, d2, (n + 2) - cls, gc6_mode, ncub_eff);
                    self_p(self_p, nxt + 1, ca, nua, ci, nud, cls, ncub_ex, ncub_eff, touched);
                }
            };
            bnb_p(bnb_p, 0, ca_z, ua_z, csd0, ud0, ls0, ub0_ex, ub0, 0);
        };

        auto sub_z0 = [&](auto& self_v, int b, array<uint32_t, 16> sca, FastK1Info sinfo, uint32_t vm, bool prev_took) -> void {
            if (b == d2) {
                if (vm != 0) solve_inner(sca, sinfo);
                return;
            }
            self_v(self_v, b + 1, sca, sinfo, vm, false);
            if (eq_prev[b] && !prev_took) return;
            int y = d1 + 1 + b;
            if (slv.edge_sq_loss(sca, sinfo.sqm, sinfo.tight_mask, delta_t, y, z0) >= 0) {
                sca[y] |= (1u << z0); sca[z0] |= (1u << y);
                auto ninfo = slv.k1_info(sca, delta_t);
                if (ninfo.max_deg <= delta_t)
                    self_v(self_v, b + 1, sca, ninfo, vm | (1u << b), true);
            }
        };
        sub_z0(sub_z0, 0, base_ca, binfo, 0, false);

        z_cfg += loc_z;
        surv_z += loc_sz;
        nodes += loc_nodes;
        hits += loc_hits;
    }
    double s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "K1_SLICE[" << chunk_idx << "/" << num_chunks << "] n=" << n << " d1=" << d1 << " max_ls=" << max_ls
         << " | X_tot=" << items.size() << " Z_cfg=" << z_cfg << " surv_Z=" << surv_z
         << " nodes=" << nodes << " hits=" << hits << " sec=" << fixed << setprecision(3) << s << endl;
}

void run_general_kout(int n, int k_out, int d1_lo, int d1_hi, int max_ls) {
    auto t0 = chrono::steady_clock::now();
    int delta_t = n - 1 - k_out, m_in = delta_t;
    int min_D2 = (k_out == 1 ? 2 : (k_out == 2 ? 3 : 4));
    int abort_k = (n - 1) - max_ls;
    UnifiedSubmaxSolver slv{n, (1u << n) - 1u};

    struct XItem { int d1; array<uint16_t, 12> cvec; };
    vector<XItem> items;
    for (int d1 = max(2, d1_lo); d1 <= min(m_in - 1, d1_hi); ++d1) {
        int d2 = m_in - d1;
        array<uint16_t, 12> cols{};
        int rdeg[16]{};
        auto choose_old = [&](auto& sc, int ub, int ko, int sb, int cm, auto&& cb) -> void {
            if (ko == 0) { cb(cm); return; }
            for (int b = sb; b <= ub - ko; ++b) sc(sc, ub, ko - 1, b + 1, cm | (1 << b), cb);
        };
        auto dfs_x = [&](auto& sx, int idx, int last_m, int ub) -> void {
            if (idx == d2) {
                for (int b = 0; b < ub; ++b) if (rdeg[b] == d2) return;
                items.push_back({d1, cols});
                return;
            }
            int min_pc = (last_m == 0) ? 1 : popc(last_m);
            for (int pc = min_pc; pc <= d1; ++pc) {
                int max_new = min(d1 - ub, pc);
                for (int kn = 0; kn <= max_new; ++kn) {
                    int ko = pc - kn;
                    if (ko > ub) continue;
                    int np = ((1 << kn) - 1) << ub;
                    choose_old(choose_old, ub, ko, 0, np, [&](int m) {
                        if (pc == min_pc && m < last_m) return;
                        for (int b = 0; b < ub + kn; ++b) if (((m >> b) & 1) && rdeg[b] + 1 == d2) return;
                        for (int b = 0; b < ub + kn; ++b) if ((m >> b) & 1) rdeg[b]++;
                        cols[idx] = (uint16_t)m;
                        sx(sx, idx + 1, m, ub + kn);
                        for (int b = 0; b < ub + kn; ++b) if ((m >> b) & 1) rdeg[b]--;
                    });
                }
            }
        };
        dfs_x(dfs_x, 0, 0, 0);
    }

    long long z_cfg = 0, surv_z = 0, nodes = 0, hits = 0;
    #pragma omp parallel for schedule(dynamic, 64) reduction(+:z_cfg,surv_z,nodes,hits)
    for (size_t it = 0; it < items.size(); ++it) {
        int d1 = items[it].d1, d2 = m_in - d1;
        const auto& cvec = items[it].cvec;
        array<uint32_t, 16> base_ca{};
        for (int x = 1; x <= d1; ++x) { base_ca[0] |= (1u << x); base_ca[x] |= 1u; }
        for (int yi = 0; yi < d2; ++yi) {
            int y = d1 + 1 + yi, cm = cvec[yi];
            for (int b = 0; b < d1; ++b)
                if ((cm >> b) & 1) { int x = 1 + b; base_ca[x] |= (1u << y); base_ca[y] |= (1u << x); }
        }
        array<uint32_t, 16> base_sqm{};
        array<int, 16> base_deg{};
        int base_md = 0, base_barE = 0; uint32_t base_tight = 0;
        slv.build_sqm(base_ca, delta_t, base_sqm, base_deg, base_md, base_barE, base_tight);
        if (base_md > delta_t) continue;
        if (k_out == 2) {
            int pos_surplus = 0;
            for (int u = 0; u <= m_in; ++u) {
                int d = max(2, base_deg[u]);
                if (d < 4) pos_surplus += (4 - d);
            }
            if (pos_surplus <= 2) continue;
        }

        int z0 = 1 + m_in;
        vector<pair<int, int>> inner_cand;
        for (int u = 1; u <= d1; ++u)
            for (int v = u + 1; v <= d1; ++v)
                if (slv.edge_sq_loss(base_ca, base_sqm, base_tight, delta_t, u, v) >= 0)
                    inner_cand.push_back({u, v});
        for (int u = d1 + 1; u <= m_in; ++u)
            for (int v = u + 1; v <= m_in; ++v)
                if (slv.edge_sq_loss(base_ca, base_sqm, base_tight, delta_t, u, v) >= 0)
                    inner_cand.push_back({u, v});

        bool eq_prev[16]{};
        for (int b = 1; b < d2; ++b) eq_prev[b] = (cvec[b] == cvec[b - 1]);
        long long loc_z = 0, loc_sz = 0, loc_nodes = 0, loc_hits = 0;

        auto solve_inner = [&](const array<uint32_t, 16>& ca_z) {
            loc_z++;
            auto csd0 = slv.sq_dist(ca_z, delta_t);
            if (csd0.max_deg > delta_t) return;
            if (!slv.general_can_violate(csd0, nullptr, k_out, delta_t, n + 1, min_D2)) return;
            int ls0 = slv.exact_ls_capped(ca_z, abort_k);
            if (ls0 > max_ls) return;
            struct PEdge { int loss, u, v; };
            vector<PEdge> pos_edges;
            vector<pair<int, int>> zero_edges;
            array<uint32_t, 16> ua_z = ca_z;
            for (auto [u, v] : inner_cand) {
                int loss = slv.edge_sq_loss(ca_z, csd0.sqm, csd0.tight_mask, delta_t, u, v);
                if (loss >= 0) {
                    ua_z[u] |= (1u << v); ua_z[v] |= (1u << u);
                    if (loss == 0) zero_edges.push_back({u, v});
                    else pos_edges.push_back({loss, u, v});
                }
            }
            auto usd0 = slv.sq_dist(ua_z, 99);
            int ub0 = slv.exact_b_bip_capped(ua_z, n + 1);
            if (!slv.general_can_violate(csd0, &usd0, k_out, delta_t, ls0 + ub0, min_D2)) return;
            loc_sz++;
            sort(pos_edges.begin(), pos_edges.end(), [](const PEdge& a, const PEdge& b) { return a.loss > b.loss; });

            vector<pair<int, int>> twins;
            for (int i = 0; i + 1 < d2; ++i) {
                int u1 = d1 + 1 + i, u2 = d1 + 2 + i;
                if (ca_z[u1] == ca_z[u2]) twins.push_back({u1, u2});
            }
            for (int u1 = 1; u1 <= d1; ++u1)
                for (int u2 = u1 + 1; u2 <= d1; ++u2)
                    if (ca_z[u1] == ca_z[u2]) { twins.push_back({u1, u2}); break; }
            auto twin_ok = [&](const array<uint32_t, 16>& ca, const array<uint32_t, 16>& ua) -> bool {
                for (auto [u1, u2] : twins) {
                    uint32_t mo = ~((1u << u1) | (1u << u2));
                    if ((ua[u1] & mo) < (ca[u2] & mo)) return false;
                }
                return true;
            };

            vector<pair<int, int>> all_e;
            for (auto& pe : pos_edges) all_e.push_back({pe.u, pe.v});
            for (auto& ze : zero_edges) all_e.push_back(ze);
            int me = all_e.size();
            auto bnb = [&](auto& self_b, int idx, array<uint32_t, 16> ca, array<uint32_t, 16> ua, SqDist csd, SqDist usd, int cls, int cub) -> void {
                loc_nodes++;
                if (cls > max_ls || !twin_ok(ca, ua)) return;
                if (!slv.general_can_violate(csd, &usd, k_out, delta_t, cls + cub, min_D2)) return;
                int nxt = idx;
                while (nxt < me && (!((ua[all_e[nxt].first] >> all_e[nxt].second) & 1) || ((ca[all_e[nxt].first] >> all_e[nxt].second) & 1))) nxt++;
                if (nxt == me) {
                    long long bcard = 0, sumB = 0;
                    for (int u = 0; u < n; ++u) if (csd.ecc[u] == csd.diam) { bcard++; sumB += csd.rsum[u]; }
                    long long den = bcard * (n - 1);
                    long long num = 1LL * delta_t * den + 2LL * sumB - 1LL * (cls + cub) * den;
                    if (num > 0) loc_hits++;
                    return;
                }
                auto [eu, ev] = all_e[nxt];
                int el = slv.edge_sq_loss(ca, csd.sqm, csd.tight_mask, delta_t, eu, ev);
                if (el >= 0) {
                    auto nca = ca; nca[eu] |= (1u << ev); nca[ev] |= (1u << eu);
                    if (twin_ok(nca, ua)) {
                        int nls = slv.exact_ls_capped(nca, abort_k);
                        if (nls <= max_ls) {
                            SqDist ncsd = (el == 0) ? csd : slv.sq_dist(nca, delta_t);
                            if (ncsd.max_deg <= delta_t)
                                self_b(self_b, nxt + 1, nca, ua, ncsd, usd, nls, cub);
                        }
                    }
                }
                auto nua = ua; nua[eu] &= ~(1u << ev); nua[ev] &= ~(1u << eu);
                if (twin_ok(ca, nua)) {
                    self_b(self_b, nxt + 1, ca, nua, csd, slv.sq_dist(nua, 99), cls, slv.exact_b_bip_capped(nua, n + 1));
                }
            };
            bnb(bnb, 0, ca_z, ua_z, csd0, usd0, ls0, ub0);
        };

        array<uint32_t, 16> init_sig{};
        auto dfs_z = [&](auto& self_z, int j, const array<uint32_t, 16>& cur_ca, const array<uint32_t, 16>& cur_sqm, uint32_t cur_tight, uint32_t prev_v2_m, const array<uint32_t, 16>& csig) -> void {
            if (j == k_out) { solve_inner(cur_ca); return; }
            int zj = z0 + j;
            bool force_vm_zero = (min_D2 >= 4 && j == k_out - 1);
            auto run_zp = [&](const array<uint32_t, 16>& sca, const array<uint32_t, 16>& ssqm, uint32_t stight, uint32_t vm, const array<uint32_t, 16>& nsig) {
                if (j == 0 && vm == 0) return;
                if (j > 0 && vm > prev_v2_m) return;
                auto sub_zp = [&](auto& self_p, int p, array<uint32_t, 16> pca, array<uint32_t, 16> psqm, uint32_t ptight, uint32_t zm) -> void {
                    if (p == j) {
                        if (vm == 0 && zm == 0) return;
                        if (k_out == 2 && j == 0) {
                            int dz0 = max(2, popc(psqm[z0]));
                            uint32_t r2 = (1u << z0) | psqm[z0], t = psqm[z0];
                            while (t) { r2 |= psqm[ctz(t)]; t &= t - 1; }
                            int surp = 0;
                            for (int u = 0; u <= m_in; ++u)
                                if (!((r2 >> u) & 1)) { int du = max(2, popc(psqm[u])); if (du < 4) surp += (4 - du); }
                            if (surp <= dz0) return;
                        }
                        self_z(self_z, j + 1, pca, psqm, ptight, vm, nsig);
                        return;
                    }
                    self_p(self_p, p + 1, pca, psqm, ptight, zm);
                    int zp = z0 + p;
                    if (slv.edge_sq_loss(pca, psqm, ptight, delta_t, zp, zj) >= 0) {
                        pca[zp] |= (1u << zj); pca[zj] |= (1u << zp);
                        array<int, 16> ddeg{}; int md = 0, dbe = 0;
                        slv.build_sqm(pca, delta_t, psqm, ddeg, md, dbe, ptight);
                        if (md <= delta_t) self_p(self_p, p + 1, pca, psqm, ptight, zm | (1u << p));
                    }
                };
                sub_zp(sub_zp, 0, sca, ssqm, stight, 0);
            };
            if (force_vm_zero) {
                auto nsig = csig;
                for (int b = 0; b < d2; ++b) nsig[b] <<= 1;
                run_zp(cur_ca, cur_sqm, cur_tight, 0, nsig);
                return;
            }
            auto sub_v2 = [&](auto& self_v, int b, array<uint32_t, 16> sca, array<uint32_t, 16> ssqm, uint32_t stight, uint32_t vm, array<uint32_t, 16> nsig) -> void {
                if (b == d2) { run_zp(sca, ssqm, stight, vm, nsig); return; }
                nsig[b] = csig[b] << 1;
                self_v(self_v, b + 1, sca, ssqm, stight, vm, nsig);
                if (eq_prev[b] && csig[b - 1] == csig[b] && ((nsig[b - 1] & 1u) == 0)) return;
                uint32_t nvm = vm | (1u << b);
                if (j > 0 && (1u << b) > prev_v2_m) return;
                int y = d1 + 1 + b;
                if (slv.edge_sq_loss(sca, ssqm, stight, delta_t, y, zj) >= 0) {
                    sca[y] |= (1u << zj); sca[zj] |= (1u << y);
                    array<int, 16> ddeg{}; int md = 0, dbe = 0;
                    slv.build_sqm(sca, delta_t, ssqm, ddeg, md, dbe, stight);
                    if (md <= delta_t) {
                        nsig[b] = (csig[b] << 1) | 1u;
                        self_v(self_v, b + 1, sca, ssqm, stight, nvm, nsig);
                    }
                }
            };
            sub_v2(sub_v2, 0, cur_ca, cur_sqm, cur_tight, 0, csig);
        };
        dfs_z(dfs_z, 0, base_ca, base_sqm, base_tight, (1u << d2) - 1u, init_sig);
        z_cfg += loc_z; surv_z += loc_sz; nodes += loc_nodes; hits += loc_hits;
    }
    double s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "GEN_SLICE n=" << n << " k_out=" << k_out << " d1=[" << d1_lo << ".." << d1_hi << "] max_ls=" << max_ls
         << " | X_tot=" << items.size() << " Z_cfg=" << z_cfg << " surv_Z=" << surv_z
         << " nodes=" << nodes << " hits=" << hits << " sec=" << fixed << setprecision(3) << s << endl;
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "all";
    if (mode == "k1") {
        int n = stoi(argv[2]), d1 = stoi(argv[3]), max_ls = stoi(argv[4]);
        int cidx = (argc > 5) ? stoi(argv[5]) : 0, nchk = (argc > 6) ? stoi(argv[6]) : 1;
        run_fast_k1(n, d1, max_ls, cidx, nchk);
    } else if (mode == "gen") {
        int n = stoi(argv[2]), k = stoi(argv[3]), dlo = stoi(argv[4]), dhi = stoi(argv[5]), mls = stoi(argv[6]);
        run_general_kout(n, k, dlo, dhi, mls);
    } else if (mode == "all") {
        // 1) n = 13: k_out = 1 (d1 = 4..7, max_ls = 7), k_out = 2 (d1 = 2..9), k_out = 3 (d1 = 2..8)
        for (int d1 = 4; d1 <= 7; ++d1) run_fast_k1(13, d1, 7, 0, 1);
        run_general_kout(13, 2, 2, 9, 11);
        run_general_kout(13, 3, 2, 8, 11);
        // 2) n = 14: k_out = 1 (d1 = 4..8, max_ls = 8), k_out = 2 (d1 = 2..10), k_out = 3 (d1 = 2..9)
        for (int d1 = 8; d1 >= 4; --d1) run_fast_k1(14, d1, 8, 0, 1);
        run_general_kout(14, 2, 2, 10, 12);
        run_general_kout(14, 3, 2, 9, 12);
    }
    return 0;
}
