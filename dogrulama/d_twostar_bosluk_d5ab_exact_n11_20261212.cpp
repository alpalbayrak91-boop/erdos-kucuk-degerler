// OpenMP 6-word fixed BitSet C++17 exhaustive Two-Star + Q_0=[N]\{x} maximal clique census (N=3..11)
// KOL-3 / IS-E272-D (fsporkulubu9@gmail.com, 2026-12-12) — Zero assert, zero ASCII-36
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static inline bool is_ap_mask(uint32_t m) {
    if (m == 0) return false;
    if ((m & (m - 1)) == 0) return true;
    int p1 = __builtin_ctz(m);
    uint32_t m2 = m & (m - 1);
    if ((m2 & (m2 - 1)) == 0) return true;
    int p2 = __builtin_ctz(m2);
    int d = p2 - p1;
    int cur = p2;
    uint32_t rem = m2 & (m2 - 1);
    while (rem) {
        int p = __builtin_ctz(rem);
        if (p - cur != d) return false;
        cur = p;
        rem &= (rem - 1);
    }
    return true;
}

static inline int gcd_int(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

static inline bool is_thin_P(uint32_t pmask) {
    int k = __builtin_popcount(pmask);
    if (k <= 1) return true;
    int first = -1, g = 0;
    uint32_t tmp = pmask;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= (tmp - 1);
        if (first < 0) first = u;
        else g = gcd_int(g, u - first);
    }
    return g >= 2;
}

struct B6 {
    uint64_t w[6];
    inline void clear() { w[0]=w[1]=w[2]=w[3]=w[4]=w[5]=0; }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool empty() const { return (w[0]|w[1]|w[2]|w[3]|w[4]|w[5]) == 0; }
    inline bool intersects(const B6& o) const {
        return ((w[0]&o.w[0]) | (w[1]&o.w[1]) | (w[2]&o.w[2]) | (w[3]&o.w[3]) | (w[4]&o.w[4]) | (w[5]&o.w[5])) != 0;
    }
    inline int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]) +
               __builtin_popcountll(w[3]) + __builtin_popcountll(w[4]) + __builtin_popcountll(w[5]);
    }
};

static inline B6 b6_and(const B6& a, const B6& b) {
    B6 r;
    for (int i = 0; i < 6; ++i) r.w[i] = a.w[i] & b.w[i];
    return r;
}
static inline B6 b6_or(const B6& a, const B6& b) {
    B6 r;
    for (int i = 0; i < 6; ++i) r.w[i] = a.w[i] | b.w[i];
    return r;
}
static inline B6 b6_andnot(const B6& a, const B6& b) {
    B6 r;
    for (int i = 0; i < 6; ++i) r.w[i] = a.w[i] & ~b.w[i];
    return r;
}
static inline int b6_and_pop(const B6& a, const B6& b) {
    return __builtin_popcountll(a.w[0]&b.w[0]) + __builtin_popcountll(a.w[1]&b.w[1]) +
           __builtin_popcountll(a.w[2]&b.w[2]) + __builtin_popcountll(a.w[3]&b.w[3]) +
           __builtin_popcountll(a.w[4]&b.w[4]) + __builtin_popcountll(a.w[5]&b.w[5]);
}

struct Stats {
    long long cliques = 0, rigid_cnt = 0, thin_cnt = 0;
    int max_F = 0, max_F_curved = 0, rigid_max_F = 0, thin_max_F = 0;
    int rigid_max_ss = -999999, thin_max_ss = -999999, thin_max_kpi = 0;
    long long d5a_consec_fail = 0, d5a_zxy_fail = 0, rigid_knon_pos = 0, thin_ss_viol = 0, rigid_ss_viol = 0;
    void merge(const Stats& o) {
        cliques += o.cliques; rigid_cnt += o.rigid_cnt; thin_cnt += o.thin_cnt;
        max_F = max(max_F, o.max_F); max_F_curved = max(max_F_curved, o.max_F_curved);
        rigid_max_F = max(rigid_max_F, o.rigid_max_F); thin_max_F = max(thin_max_F, o.thin_max_F);
        rigid_max_ss = max(rigid_max_ss, o.rigid_max_ss); thin_max_ss = max(thin_max_ss, o.thin_max_ss);
        thin_max_kpi = max(thin_max_kpi, o.thin_max_kpi);
        d5a_consec_fail += o.d5a_consec_fail; d5a_zxy_fail += o.d5a_zxy_fail;
        rigid_knon_pos += o.rigid_knon_pos; thin_ss_viol += o.thin_ss_viol; rigid_ss_viol += o.rigid_ss_viol;
    }
};

void run_N(int N) {
    auto t0 = chrono::steady_clock::now();
    uint32_t tot = 1u << N;
    vector<uint8_t> ap_ok(tot, 0);
    for (uint32_t m = 1; m < tot; ++m) ap_ok[m] = is_ap_mask(m) ? 1 : 0;
    uint32_t full_mask = tot - 1;

    vector<pair<int,int>> pairs;
    for (int x = 0; x < N; ++x) {
        if (x > N - 1 - x) continue;
        for (int y = 0; y < N; ++y) {
            if (y == x || (x == N - 1 - x && y > N - 1 - y)) continue;
            pairs.push_back({x, y});
        }
    }

    Stats global_st;
    #pragma omp parallel
    {
        Stats local_st;
        #pragma omp for schedule(dynamic)
        for (size_t pidx = 0; pidx < pairs.size(); ++pidx) {
            int x = pairs[pidx].first, y = pairs[pidx].second;
            uint32_t bx = 1u << x, by = 1u << y, bxy = bx | by, q0 = full_mask ^ bx;
            vector<uint32_t> cands;
            for (uint32_t m = 1; m < tot; ++m) {
                if (m == bx || m == by || m == bxy || m == q0) continue;
                if (!((m & bx) || (m & by)) || __builtin_popcount(m) < 2 || !ap_ok[m & q0]) continue;
                cands.push_back(m);
            }
            int nc = (int)cands.size();
            if (nc > 384) { cerr << "B6 overflow\n"; exit(1); }
            vector<B6> adj(nc);
            for (int i = 0; i < nc; ++i) adj[i].clear();
            for (int i = 0; i < nc; ++i)
                for (int j = i + 1; j < nc; ++j)
                    if (ap_ok[cands[i] & cands[j]]) { adj[i].set(j); adj[j].set(i); }

            B6 fx_mask; fx_mask.clear();
            for (int i = 0; i < nc; ++i)
                if ((cands[i] & bx) && !(cands[i] & by)) fx_mask.set(i);

            auto pair_bit = [&](int u, int v) -> uint64_t {
                if (u > v) swap(u, v);
                return 1ULL << (u * N - (u * (u + 1)) / 2 + (v - u - 1));
            };
            vector<uint64_t> z_bad_mask(nc, 0), fy_pi_mask(nc, 0);
            vector<uint8_t> is_z(nc, 0), is_z_ap(nc, 0), is_fy(nc, 0);
            vector<int> z_step(nc, 0);

            for (int i = 0; i < nc; ++i) {
                uint32_t m = cands[i];
                if (!(m & bx)) {
                    is_fy[i] = 1;
                    uint32_t cm = q0 ^ m;
                    if (__builtin_popcount(cm) >= 2) {
                        int pts[16], k = 0;
                        while (cm) { pts[k++] = __builtin_ctz(cm); cm &= (cm - 1); }
                        uint64_t pm = 0;
                        for (int a = 0; a < k; ++a)
                            for (int b = a + 1; b < k; ++b) pm |= pair_bit(pts[a], pts[b]);
                        fy_pi_mask[i] = pm;
                    }
                } else if (__builtin_popcount(m) >= 4) {
                    is_z[i] = 1; is_z_ap[i] = ap_ok[m];
                    int pts[16], pa[16], np = 0, npa = 0;
                    uint32_t tmp = m;
                    while (tmp) {
                        int u = __builtin_ctz(tmp); tmp &= (tmp - 1);
                        pts[np++] = u; if (u != x) pa[npa++] = u;
                    }
                    if (is_z_ap[i]) z_step[i] = pts[1] - pts[0];
                    uint64_t bm = 0;
                    for (int a = 0; a < npa; ++a) {
                        for (int b = a + 1; b < npa; ++b) {
                            int t0 = x, t1 = pa[a], t2 = pa[b];
                            if (t0 > t1) swap(t0, t1);
                            if (t1 > t2) swap(t1, t2);
                            if (t0 > t1) swap(t0, t1);
                            if (t2 - t1 != t1 - t0) bm |= pair_bit(pa[a], pa[b]);
                        }
                    }
                    z_bad_mask[i] = bm;
                }
            }
            uint64_t gcd_pair_mask[16] = {0};
            for (int u = 0; u < N; ++u) {
                if (u == x) continue;
                for (int v = u + 1; v < N; ++v) {
                    if (v == x) continue;
                    gcd_pair_mask[gcd_int(abs(u - x), abs(v - x))] |= pair_bit(u, v);
                }
            }

            auto process_clique = [&](const B6& R) {
                local_st.cliques++;
                int fsz = 2 + R.popcount();
                if (fsz > local_st.max_F) local_st.max_F = fsz;
                int my = 1, z_idx[128], nz = 0;
                uint32_t pmask = q0;
                uint64_t pi_mask = 0;
                bool has_curved = false;
                for (int w = 0; w < 6; ++w) {
                    uint64_t word = R.w[w];
                    while (word) {
                        int b = __builtin_ctzll(word); word &= (word - 1);
                        int idx = (w << 6) + b;
                        if (is_fy[idx]) { my++; pmask &= cands[idx]; pi_mask |= fy_pi_mask[idx]; }
                        else if (is_z[idx]) { z_idx[nz++] = idx; if (!is_z_ap[idx]) has_curved = true; }
                    }
                }
                if (has_curved && fsz > local_st.max_F_curved) local_st.max_F_curved = fsz;
                int c_u = __builtin_popcount(q0 ^ pmask), n_pi = __builtin_popcountll(pi_mask);
                uint64_t psd_by_d[16] = {0};
                int sd_cnt[16] = {0}, k_non = 0;
                for (int i = 0; i < nz; ++i) {
                    int idx = z_idx[i];
                    if (is_z_ap[idx]) {
                        int d = z_step[idx]; sd_cnt[d]++; psd_by_d[d] |= (z_bad_mask[idx] & gcd_pair_mask[d]);
                    } else {
                        uint64_t others = 0;
                        for (int j = 0; j < nz; ++j) if (i != j) others |= z_bad_mask[z_idx[j]];
                        uint64_t priv = z_bad_mask[idx] & ~others, shared = z_bad_mask[idx] & others;
                        uint32_t pa_m = cands[idx] ^ bx;
                        int pa[16], r = 0;
                        while (pa_m) { pa[r++] = __builtin_ctz(pa_m); pa_m &= (pa_m - 1); }
                        int da = pa[1] - pa[0];
                        if ((x - pa[0]) % da != 0) {
                            if (shared != 0) local_st.d5a_consec_fail++;
                        } else {
                            for (int j = 0; j + 1 < r; ++j) {
                                uint64_t pb = pair_bit(pa[j], pa[j + 1]);
                                if (!(z_bad_mask[idx] & pb) || (shared & pb)) local_st.d5a_consec_fail++;
                            }
                        }
                        if ((priv & ~pi_mask) == 0) {
                            k_non++;
                            if (cands[idx] & by) local_st.d5a_zxy_fail++;
                        }
                    }
                }
                int k_ap = 0;
                for (int d = 1; d < N; ++d)
                    if (sd_cnt[d] > 0) {
                        int out_pi = __builtin_popcountll(psd_by_d[d] & ~pi_mask);
                        if (sd_cnt[d] > out_pi) k_ap += (sd_cnt[d] - out_pi);
                    }
                int k_pi = k_ap + k_non, ss = (my + k_pi) - (1 + c_u + n_pi);
                if (my >= 2) {
                    if (is_thin_P(pmask)) {
                        local_st.thin_cnt++;
                        local_st.thin_max_F = max(local_st.thin_max_F, fsz);
                        local_st.thin_max_ss = max(local_st.thin_max_ss, ss);
                        local_st.thin_max_kpi = max(local_st.thin_max_kpi, k_pi);
                        if (ss > 0) local_st.thin_ss_viol++;
                    } else {
                        local_st.rigid_cnt++;
                        local_st.rigid_max_F = max(local_st.rigid_max_F, fsz);
                        local_st.rigid_max_ss = max(local_st.rigid_max_ss, ss);
                        if (k_non > 0) local_st.rigid_knon_pos++;
                        if (ss > 0) local_st.rigid_ss_viol++;
                    }
                }
            };

            auto bk = [&](auto& self, B6 R, B6 P, B6 X) -> void {
                if (!R.intersects(fx_mask) && !P.intersects(fx_mask)) return;
                if (P.empty() && X.empty()) { if (R.intersects(fx_mask)) process_clique(R); return; }
                B6 PX = b6_or(P, X);
                int best_u = -1, best_deg = -1;
                for (int w = 0; w < 6; ++w) {
                    uint64_t word = PX.w[w];
                    while (word) {
                        int b = __builtin_ctzll(word); word &= (word - 1);
                        int u = (w << 6) + b, deg = b6_and_pop(P, adj[u]);
                        if (deg > best_deg) { best_deg = deg; best_u = u; }
                    }
                }
                B6 todo = (best_u >= 0) ? b6_andnot(P, adj[best_u]) : P;
                for (int w = 0; w < 6; ++w) {
                    uint64_t word = todo.w[w];
                    while (word) {
                        int b = __builtin_ctzll(word); word &= (word - 1);
                        int v = (w << 6) + b;
                        B6 R2 = R; R2.set(v);
                        self(self, R2, b6_and(P, adj[v]), b6_and(X, adj[v]));
                        P.reset(v); X.set(v);
                    }
                }
            };
            B6 P0, R0, X0; P0.clear(); R0.clear(); X0.clear();
            for (int i = 0; i < nc; ++i) P0.set(i);
            bk(bk, R0, P0, X0);
        }
        #pragma omp critical
        global_st.merge(local_st);
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    int bound = N * (N - 1) / 2 + 1;
    cout << "N=" << setw(2) << N << " (" << fixed << setprecision(2) << dt << "s): "
         << "cliques=" << global_st.cliques << " maxF=" << global_st.max_F << "/" << bound
         << " curved_max=" << global_st.max_F_curved
         << " | d5a_fail=" << global_st.d5a_consec_fail << " zxy_fail=" << global_st.d5a_zxy_fail
         << " | rigid(cnt=" << global_st.rigid_cnt << ",maxF=" << global_st.rigid_max_F
         << ",knon>0=" << global_st.rigid_knon_pos << ",max_ss=" << global_st.rigid_max_ss << ",viol=" << global_st.rigid_ss_viol << ")"
         << " | thin(cnt=" << global_st.thin_cnt << ",maxF=" << global_st.thin_max_F
         << ",max_ss=" << global_st.thin_max_ss << ",viol=" << global_st.thin_ss_viol << ",max_kpi=" << global_st.thin_max_kpi << ")\n" << flush;
    if (global_st.max_F > bound || global_st.d5a_consec_fail > 0 || global_st.d5a_zxy_fail > 0 ||
        global_st.rigid_knon_pos > 0 || global_st.rigid_ss_viol > 0 || global_st.thin_ss_viol > 0) {
        cerr << "VERIFICATION_FAILED\n"; exit(1);
    }
}

int main(int argc, char** argv) {
    int minN = (argc > 1) ? atoi(argv[1]) : 3;
    int maxN = (argc > 2) ? atoi(argv[2]) : 11;
    for (int n = minN; n <= maxN; ++n) run_N(n);
    return 0;
}
