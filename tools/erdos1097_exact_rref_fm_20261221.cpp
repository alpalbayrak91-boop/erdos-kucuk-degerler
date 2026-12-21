// Standalone stack-allocated __int128 exact RREF + rational Fourier-Motzkin verifier
// for Real Erdos Problem #1097 (distinct 3-term AP differences, n = 3..10 exact).
// Zero external dependencies, zero ASCII-36 characters.
// Usage:
//   g++ -O3 -std=c++17 tools/erdos1097_exact_rref_fm_20261221.cpp -o erdos1097_exact
//   ./erdos1097_exact          (verifies n = 3..9 exact in < 1s)
//   ./erdos1097_exact --n10    (verifies n = 3..10 exact, including dual sym=0 and sym=1 on n=10)
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <tuple>
#include <vector>

using i128 = __int128_t;
constexpr int MAXN = 12;

static inline i128 i128_abs(i128 x) { return x < 0 ? -x : x; }
static inline i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

struct Frac {
    i128 num;
    i128 den;
    Frac(i128 n = 0, i128 d = 1) {
        if (d < 0) { n = -n; d = -d; }
        if (n == 0) { num = 0; den = 1; }
        else {
            i128 g = i128_gcd(n, d);
            num = n / g;
            den = d / g;
        }
    }
};

static inline bool operator==(const Frac& a, const Frac& b) { return a.num == b.num && a.den == b.den; }
static inline bool operator<(const Frac& a, const Frac& b) { return a.num * b.den < b.num * a.den; }
static inline bool operator<=(const Frac& a, const Frac& b) { return a.num * b.den <= b.num * a.den; }
static inline bool operator>(const Frac& a, const Frac& b) { return b < a; }
static inline bool operator>=(const Frac& a, const Frac& b) { return b <= a; }
static inline Frac operator+(const Frac& a, const Frac& b) { return Frac(a.num * b.den + b.num * a.den, a.den * b.den); }
static inline Frac operator-(const Frac& a, const Frac& b) { return Frac(a.num * b.den - b.num * a.den, a.den * b.den); }
static inline Frac operator*(const Frac& a, const Frac& b) { return Frac(a.num * b.num, a.den * b.den); }
static inline Frac operator/(const Frac& a, const Frac& b) { return Frac(a.num * b.den, a.den * b.num); }

struct Row {
    int piv;
    i128 den;
    i128 r[MAXN + 1];
};

struct RowSet {
    int cnt = 0;
    Row rows[MAXN];
};

static inline void reduce_arr(i128* v, int len) {
    i128 g = 0;
    for (int i = 0; i < len; ++i) {
        if (v[i] != 0) {
            g = i128_gcd(g, v[i]);
            if (g == 1) return;
        }
    }
    if (g > 1) {
        for (int i = 0; i < len; ++i) v[i] /= g;
    }
}

static inline bool add_eq_fast(int n, const RowSet& in, int i, int j, int k, RowSet& out, bool& grew) {
    i128 cur[MAXN + 1];
    for (int c = 0; c <= n; ++c) cur[c] = 0;
    cur[i] = 1; cur[j] = -2; cur[k] = 1;
    for (int idx = 0; idx < in.cnt; ++idx) {
        const Row& row = in.rows[idx];
        i128 fv = cur[row.piv];
        if (fv != 0) {
            for (int c = 0; c <= n; ++c) cur[c] = row.den * cur[c] - fv * row.r[c];
            reduce_arr(cur, n + 1);
        }
    }
    int piv_new = -1;
    for (int c = 0; c < n; ++c) {
        if (cur[c] != 0) { piv_new = c; break; }
    }
    if (piv_new == -1) {
        if (cur[n] == 0) { out = in; grew = false; return true; }
        return false;
    }
    if (cur[piv_new] < 0) {
        for (int c = 0; c <= n; ++c) cur[c] = -cur[c];
    }
    reduce_arr(cur, n + 1);
    i128 den_new = cur[piv_new];
    out.cnt = 0;
    bool inserted = false;
    Row new_row;
    new_row.piv = piv_new;
    new_row.den = den_new;
    for (int c = 0; c <= n; ++c) new_row.r[c] = cur[c];

    for (int idx = 0; idx < in.cnt; ++idx) {
        const Row& row = in.rows[idx];
        if (!inserted && piv_new < row.piv) {
            out.rows[out.cnt++] = new_row;
            inserted = true;
        }
        i128 fv = row.r[piv_new];
        if (fv != 0) {
            Row nr;
            nr.piv = row.piv;
            for (int c = 0; c <= n; ++c) nr.r[c] = den_new * row.r[c] - fv * cur[c];
            if (nr.r[nr.piv] < 0) {
                for (int c = 0; c <= n; ++c) nr.r[c] = -nr.r[c];
            }
            reduce_arr(nr.r, n + 1);
            nr.den = nr.r[nr.piv];
            out.rows[out.cnt++] = nr;
        } else {
            out.rows[out.cnt++] = row;
        }
    }
    if (!inserted) out.rows[out.cnt++] = new_row;
    grew = true;
    return true;
}

static inline bool fast_order_feasible_mf01(int n, const RowSet& rs) {
    if (rs.cnt == n) {
        for (int c = 0; c < n - 1; ++c) {
            if (rs.rows[c].r[n] * rs.rows[c + 1].den >= rs.rows[c + 1].r[n] * rs.rows[c].den) return false;
        }
        return true;
    }
    if (rs.cnt == n - 1) {
        int piv_idx[MAXN];
        for (int c = 0; c < n; ++c) piv_idx[c] = -1;
        for (int idx = 0; idx < rs.cnt; ++idx) piv_idx[rs.rows[idx].piv] = idx;
        int fc = -1;
        for (int c = 0; c < n; ++c) if (piv_idx[c] == -1) { fc = c; break; }
        bool has_lo = false, has_hi = false;
        i128 lo_num = 0, lo_den = 1;
        i128 hi_num = 0, hi_den = 1;
        for (int c = 0; c < n - 1; ++c) {
            int i0 = piv_idx[c], i1 = piv_idx[c + 1];
            i128 d0 = (i0 >= 0 ? rs.rows[i0].den : 1);
            i128 b0 = (i0 >= 0 ? rs.rows[i0].r[n] : 0);
            i128 a0 = (c == fc ? 1 : (i0 >= 0 ? -rs.rows[i0].r[fc] : 0));
            i128 d1 = (i1 >= 0 ? rs.rows[i1].den : 1);
            i128 b1 = (i1 >= 0 ? rs.rows[i1].r[n] : 0);
            i128 a1 = (c + 1 == fc ? 1 : (i1 >= 0 ? -rs.rows[i1].r[fc] : 0));
            i128 cap_a = a1 * d0 - a0 * d1;
            i128 cap_b = b1 * d0 - b0 * d1;
            if (cap_a == 0) {
                if (cap_b <= 0) return false;
            } else if (cap_a > 0) {
                i128 num = -cap_b, den = cap_a;
                if (!has_lo || num * lo_den > lo_num * den) { lo_num = num; lo_den = den; has_lo = true; }
            } else {
                i128 num = cap_b, den = -cap_a;
                if (!has_hi || num * hi_den < hi_num * den) { hi_num = num; hi_den = den; has_hi = true; }
            }
            if (has_lo && has_hi && lo_num * hi_den >= hi_num * lo_den) return false;
        }
        return true;
    }
    return true;
}

struct FormVec {
    int len;
    i128 v[MAXN + 2];
    bool operator<(const FormVec& o) const {
        for (int i = 0; i < len; ++i) if (v[i] != o.v[i]) return v[i] < o.v[i];
        return false;
    }
    bool operator==(const FormVec& o) const {
        for (int i = 0; i < len; ++i) if (v[i] != o.v[i]) return false;
        return true;
    }
};

static inline int distinct_diff_forms_ub_fast(int n, const RowSet& rs, const std::pair<int, int>* pairs, int npairs) {
    int piv_idx[MAXN];
    for (int c = 0; c < n; ++c) piv_idx[c] = -1;
    for (int idx = 0; idx < rs.cnt; ++idx) piv_idx[rs.rows[idx].piv] = idx;
    int free_cols[MAXN];
    int mf = 0;
    for (int c = 0; c < n; ++c) if (piv_idx[c] == -1) free_cols[mf++] = c;

    for (int c = 0; c < n - 1; ++c) {
        int i0 = piv_idx[c], i1 = piv_idx[c + 1];
        i128 d0 = (i0 >= 0 ? rs.rows[i0].den : 1);
        i128 d1 = (i1 >= 0 ? rs.rows[i1].den : 1);
        bool same_free = true;
        for (int f = 0; f < mf; ++f) {
            int fc = free_cols[f];
            i128 c0 = (c == fc ? 1 : (i0 >= 0 ? -rs.rows[i0].r[fc] : 0));
            i128 c1 = (c + 1 == fc ? 1 : (i1 >= 0 ? -rs.rows[i1].r[fc] : 0));
            if (c0 * d1 != c1 * d0) { same_free = false; break; }
        }
        if (same_free) {
            i128 b0 = (i0 >= 0 ? rs.rows[i0].r[n] : 0);
            i128 b1 = (i1 >= 0 ? rs.rows[i1].r[n] : 0);
            if (b1 * d0 <= b0 * d1) return -1;
        }
    }
    for (int c = 1; c < n - 1; ++c) {
        int ic = piv_idx[c];
        if (ic >= 0) {
            bool all_z = true;
            for (int f = 0; f < mf; ++f) if (rs.rows[ic].r[free_cols[f]] != 0) { all_z = false; break; }
            if (all_z) {
                if (rs.rows[ic].r[n] <= 0 || rs.rows[ic].r[n] >= rs.rows[ic].den) return -1;
            }
        }
    }

    FormVec forms[64];
    int flen = mf + 2;
    for (int p = 0; p < npairs; ++p) {
        int i = pairs[p].first, j = pairs[p].second;
        int ii = piv_idx[i], ij = piv_idx[j];
        i128 di = (ii >= 0 ? rs.rows[ii].den : 1);
        i128 dj = (ij >= 0 ? rs.rows[ij].den : 1);
        FormVec& fv = forms[p];
        fv.len = flen;
        bool all_z = true;
        for (int f = 0; f < mf; ++f) {
            int fc = free_cols[f];
            i128 ci = (i == fc ? 1 : (ii >= 0 ? -rs.rows[ii].r[fc] : 0));
            i128 cj = (j == fc ? 1 : (ij >= 0 ? -rs.rows[ij].r[fc] : 0));
            i128 val = cj * di - ci * dj;
            if (val != 0) all_z = false;
            fv.v[f] = val;
        }
        i128 bi = (ii >= 0 ? rs.rows[ii].r[n] : 0);
        i128 bj = (ij >= 0 ? rs.rows[ij].r[n] : 0);
        i128 bval = bj * di - bi * dj;
        if (all_z && bval <= 0) return -1;
        fv.v[mf] = bval;
        fv.v[mf + 1] = di * dj;
        reduce_arr(fv.v, flen);
    }
    std::sort(forms, forms + npairs);
    int uniq = 0;
    for (int p = 0; p < npairs; ++p) if (p == 0 || !(forms[p] == forms[p - 1])) uniq++;
    return uniq;
}

static bool fm_witness(int n, const RowSet& rs, std::vector<Frac>& xs_out) {
    int piv_idx[MAXN];
    for (int c = 0; c < n; ++c) piv_idx[c] = -1;
    for (int idx = 0; idx < rs.cnt; ++idx) piv_idx[rs.rows[idx].piv] = idx;
    if (rs.cnt == n) {
        if (!fast_order_feasible_mf01(n, rs)) return false;
        xs_out.resize(n);
        for (int c = 0; c < n; ++c) xs_out[c] = Frac(rs.rows[c].r[n], rs.rows[c].den);
        return true;
    }
    std::vector<int> free_cols;
    for (int c = 0; c < n; ++c) if (piv_idx[c] == -1) free_cols.push_back(c);
    int mf = (int)free_cols.size();
    std::vector<Frac> ec(n, Frac(0));
    std::vector<std::vector<Frac>> em(n, std::vector<Frac>(mf, Frac(0)));
    for (int t = 0; t < mf; ++t) em[free_cols[t]][t] = Frac(1);
    for (int c = 0; c < n; ++c) {
        int ic = piv_idx[c];
        if (ic >= 0) {
            ec[c] = Frac(rs.rows[ic].r[n], rs.rows[ic].den);
            for (int t = 0; t < mf; ++t) em[c][t] = Frac(-rs.rows[ic].r[free_cols[t]], rs.rows[ic].den);
        }
    }
    using Ineq = std::pair<std::vector<Frac>, Frac>;
    std::vector<Ineq> cur;
    for (int c = 0; c < n - 1; ++c) {
        std::vector<Frac> dc(mf);
        bool nz = false;
        for (int t = 0; t < mf; ++t) {
            dc[t] = em[c + 1][t] - em[c][t];
            if (!(dc[t] == Frac(0))) nz = true;
        }
        Frac db = ec[c + 1] - ec[c];
        if (!nz) {
            if (db <= Frac(0)) return false;
        } else {
            cur.push_back({std::move(dc), db});
        }
    }
    std::vector<std::vector<Ineq>> history;
    history.push_back(cur);
    for (int vi = mf - 1; vi >= 0; --vi) {
        std::vector<Ineq> pos, neg, nxt;
        for (const auto& [cfs, bv] : cur) {
            Frac av = cfs[vi];
            std::vector<Frac> rem(cfs.begin(), cfs.begin() + vi);
            if (av > Frac(0)) {
                Frac inv = Frac(1) / av;
                for (auto& x : rem) x = Frac(0) - (x * inv);
                pos.push_back({std::move(rem), Frac(0) - (bv * inv)});
            } else if (av < Frac(0)) {
                Frac inv = Frac(1) / (Frac(0) - av);
                for (auto& x : rem) x = x * inv;
                neg.push_back({std::move(rem), bv * inv});
            } else {
                bool nz = false;
                for (const auto& x : rem) if (!(x == Frac(0))) { nz = true; break; }
                if (!nz) {
                    if (bv <= Frac(0)) return false;
                } else {
                    nxt.push_back({std::move(rem), bv});
                }
            }
        }
        for (const auto& [lc, lb] : pos) {
            for (const auto& [uc, ub] : neg) {
                std::vector<Frac> nc(vi);
                bool nz = false;
                for (int t = 0; t < vi; ++t) {
                    nc[t] = uc[t] - lc[t];
                    if (!(nc[t] == Frac(0))) nz = true;
                }
                Frac nb = ub - lb;
                if (!nz) {
                    if (nb <= Frac(0)) return false;
                } else {
                    nxt.push_back({std::move(nc), nb});
                }
            }
        }
        std::sort(nxt.begin(), nxt.end());
        nxt.erase(std::unique(nxt.begin(), nxt.end()), nxt.end());
        cur = std::move(nxt);
        history.push_back(cur);
    }

    static const int primes[] = {101, 103, 107, 109, 113, 127, 131, 137, 139};
    std::vector<Frac> ug;
    for (int vi = 0; vi < mf; ++vi) {
        bool has_lo = false, has_hi = false;
        Frac lo_b(0), hi_b(0);
        for (const auto& [cfs, bv] : history[mf - 1 - vi]) {
            Frac av = cfs[vi];
            if (av == Frac(0)) continue;
            Frac rv = bv;
            for (int t = 0; t < vi; ++t) rv = rv + cfs[t] * ug[t];
            if (av > Frac(0)) {
                Frac bd = (Frac(0) - rv) / av;
                if (!has_lo || bd > lo_b) { lo_b = bd; has_lo = true; }
            } else {
                Frac bd = rv / (Frac(0) - av);
                if (!has_hi || bd < hi_b) { hi_b = bd; has_hi = true; }
            }
        }
        int pw = primes[vi % 9];
        if (has_lo && has_hi) {
            if (lo_b >= hi_b) return false;
            ug.push_back(lo_b + Frac(1, pw) * (hi_b - lo_b));
        } else if (has_lo) {
            ug.push_back(lo_b + Frac(1, pw));
        } else if (has_hi) {
            ug.push_back(hi_b - Frac(1, pw));
        } else {
            ug.push_back(Frac(1, pw));
        }
    }
    xs_out.resize(n);
    for (int c = 0; c < n; ++c) {
        Frac s = ec[c];
        for (int t = 0; t < mf; ++t) s = s + em[c][t] * ug[t];
        xs_out[c] = s;
    }
    for (int c = 0; c < n - 1; ++c) if (!(xs_out[c] < xs_out[c + 1])) return false;
    return true;
}

static inline int count_diffs_mf0_fast(int n, const RowSet& rs) {
    i128 l = 1;
    for (int c = 0; c < n; ++c) l = (l / i128_gcd(l, rs.rows[c].den)) * rs.rows[c].den;
    i128 xs[MAXN];
    for (int c = 0; c < n; ++c) xs[c] = rs.rows[c].r[n] * (l / rs.rows[c].den);
    i128 diffs[64];
    int nd = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            i128 target = xs[j] + (xs[j] - xs[i]);
            if (std::binary_search(xs + j + 1, xs + n, target)) diffs[nd++] = xs[j] - xs[i];
        }
    }
    std::sort(diffs, diffs + nd);
    int uniq = 0;
    for (int i = 0; i < nd; ++i) if (i == 0 || diffs[i] != diffs[i - 1]) uniq++;
    return uniq;
}

static int count_diffs_frac(const std::vector<Frac>& wit) {
    int n = (int)wit.size();
    std::vector<Frac> diffs;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            Frac target = wit[j] + (wit[j] - wit[i]);
            if (std::binary_search(wit.begin() + j + 1, wit.end(), target)) diffs.push_back(wit[j] - wit[i]);
        }
    }
    std::sort(diffs.begin(), diffs.end());
    diffs.erase(std::unique(diffs.begin(), diffs.end()), diffs.end());
    return (int)diffs.size();
}

static std::vector<long long> frac_to_int_witness(const std::vector<Frac>& wit) {
    i128 l = 1;
    for (const auto& q : wit) l = (l / i128_gcd(l, q.den)) * q.den;
    std::vector<long long> res;
    for (const auto& q : wit) res.push_back((long long)(q.num * (l / q.den)));
    return res;
}

struct FastSolver {
    int n;
    bool use_sym;
    std::vector<int> mid_cap;
    std::vector<int> mids;
    std::vector<int> rem_max;
    std::vector<std::vector<std::vector<std::tuple<int, int, int>>>> mid_matchings;
    int best_lb;
    int best_ub_certified;
    std::vector<long long> best_wit;
    long long nodes = 0;

    FastSolver(int n_, bool use_sym_, int init_lb = 0, const std::vector<long long>& init_wit = {})
        : n(n_), use_sym(use_sym_), mid_cap(n_, 0), best_lb(init_lb), best_ub_certified(init_lb), best_wit(init_wit) {
        for (int j = 0; j < n; ++j) mid_cap[j] = std::min(j, n - 1 - j);
        for (int j = 1; j <= n - 2; ++j) mids.push_back(j);
        std::sort(mids.begin(), mids.end(), [&](int a, int b) {
            if (mid_cap[a] != mid_cap[b]) return mid_cap[a] > mid_cap[b];
            int da = std::abs(2 * a - (n - 1)), db = std::abs(2 * b - (n - 1));
            if (da != db) return da < db;
            return a < b;
        });
        rem_max.assign(mids.size() + 1, 0);
        for (int idx = (int)mids.size() - 1; idx >= 0; --idx) rem_max[idx] = rem_max[idx + 1] + mid_cap[mids[idx]];
        mid_matchings.resize(n);
        for (int j = 1; j <= n - 2; ++j) {
            int L = j, R = n - 1 - j;
            int rmax = std::min(L, R);
            mid_matchings[j].push_back({});
            for (int r = 1; r <= rmax; ++r) {
                std::vector<int> lmask(L, 0);
                std::fill(lmask.end() - r, lmask.end(), 1);
                do {
                    std::vector<int> lc;
                    for (int a = 0; a < L; ++a) if (lmask[a]) lc.push_back(a);
                    std::vector<int> rmask(R, 0);
                    std::fill(rmask.end() - r, rmask.end(), 1);
                    do {
                        std::vector<int> rc;
                        for (int b = 0; b < R; ++b) if (rmask[b]) rc.push_back(j + 1 + b);
                        std::vector<std::tuple<int, int, int>> m;
                        for (int idx = 0; idx < r; ++idx) m.push_back({lc[idx], j, rc[r - 1 - idx]});
                        mid_matchings[j].push_back(std::move(m));
                    } while (std::next_permutation(rmask.begin(), rmask.end()));
                } while (std::next_permutation(lmask.begin(), lmask.end()));
            }
            std::sort(mid_matchings[j].begin(), mid_matchings[j].end(),
                      [](const auto& a, const auto& b) { return a.size() > b.size(); });
        }
    }

    void bt(int step, const RowSet& rs, std::pair<int, int>* pairs, int npairs, int* sizes_by_j) {
        nodes++;
        int df_ub = distinct_diff_forms_ub_fast(n, rs, pairs, npairs);
        if (df_ub < 0) return;
        if (df_ub + rem_max[step] <= best_ub_certified) return;

        if (rs.cnt == n) {
            if (fast_order_feasible_mf01(n, rs)) {
                int dc = count_diffs_mf0_fast(n, rs);
                if (dc > best_lb) {
                    best_lb = dc;
                    std::vector<Frac> wit;
                    fm_witness(n, rs, wit);
                    best_wit = frac_to_int_witness(wit);
                }
                if (dc > best_ub_certified) best_ub_certified = dc;
            }
            return;
        }
        if (step == (int)mids.size()) {
            std::vector<Frac> wit;
            if (fm_witness(n, rs, wit)) {
                int dc = count_diffs_frac(wit);
                if (dc > best_lb) {
                    best_lb = dc;
                    best_wit = frac_to_int_witness(wit);
                }
                int leaf_ub = std::max(df_ub, dc);
                if (leaf_ub > best_ub_certified) best_ub_certified = leaf_ub;
            }
            return;
        }

        int j = mids[step];
        int mirror_j = n - 1 - j;
        bool must_bound_mirror = false;
        int mirror_cap = 999;
        if (use_sym && j > mirror_j && sizes_by_j[mirror_j] >= 0) {
            bool all_eq = true;
            for (int s = 0; s < step; ++s) {
                int jprev = mids[s];
                int mprev = n - 1 - jprev;
                if (jprev > mprev && sizes_by_j[jprev] >= 0 && sizes_by_j[mprev] >= 0) {
                    if (sizes_by_j[jprev] != sizes_by_j[mprev]) { all_eq = false; break; }
                }
            }
            if (all_eq) {
                must_bound_mirror = true;
                mirror_cap = sizes_by_j[mirror_j];
            }
        }

        for (const auto& matching : mid_matchings[j]) {
            int mlen = (int)matching.size();
            if (must_bound_mirror && mlen > mirror_cap) continue;
            if (df_ub + mlen + rem_max[step + 1] <= best_ub_certified) break;

            RowSet cur_rs = rs;
            RowSet nxt_rs;
            bool grew_any = false, ok = true;
            for (const auto& [i, mid_j, k] : matching) {
                bool grew = false;
                if (!add_eq_fast(n, cur_rs, i, mid_j, k, nxt_rs, grew)) {
                    ok = false;
                    break;
                }
                cur_rs = nxt_rs;
                if (grew) grew_any = true;
            }
            if (!ok) continue;
            if (grew_any) {
                int mf = n - cur_rs.cnt;
                if (mf <= 1) {
                    if (!fast_order_feasible_mf01(n, cur_rs)) continue;
                } else if (mf == 2) {
                    std::vector<Frac> dummy;
                    if (!fm_witness(n, cur_rs, dummy)) continue;
                }
            }
            for (int idx = 0; idx < mlen; ++idx) {
                pairs[npairs + idx] = {std::get<0>(matching[idx]), std::get<1>(matching[idx])};
            }
            sizes_by_j[j] = mlen;
            bt(step + 1, cur_rs, pairs, npairs + mlen, sizes_by_j);
            sizes_by_j[j] = -1;
        }
    }
};

static int run_case(int n, bool use_sym, int expected, int init_lb = 0, const std::vector<long long>& init_wit = {}) {
    auto t0 = std::chrono::steady_clock::now();
    FastSolver sv(n, use_sym, init_lb, init_wit);
    RowSet init_rs;
    init_rs.cnt = 2;
    init_rs.rows[0].piv = 0; init_rs.rows[0].den = 1;
    init_rs.rows[1].piv = n - 1; init_rs.rows[1].den = 1;
    for (int c = 0; c <= n; ++c) { init_rs.rows[0].r[c] = 0; init_rs.rows[1].r[c] = 0; }
    init_rs.rows[0].r[0] = 1; init_rs.rows[0].r[n] = 0;
    init_rs.rows[1].r[n - 1] = 1; init_rs.rows[1].r[n] = 1;
    std::pair<int, int> pairs[64];
    int sizes_by_j[MAXN];
    for (int c = 0; c < n; ++c) sizes_by_j[c] = -1;
    sv.bt(0, init_rs, pairs, 0, sizes_by_j);
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "n=" << n << " sym=" << use_sym << " : lb=" << sv.best_lb << " ub_cert=" << sv.best_ub_certified
              << " nodes=" << sv.nodes << " time=" << dt << "s\n";
    if (sv.best_lb != expected || sv.best_ub_certified != expected) return 1;
    return 0;
}

int main(int argc, char** argv) {
    bool run10 = (argc > 1 && std::strcmp(argv[1], "--n10") == 0);
    const int expected[] = {0, 0, 0, 1, 2, 3, 4, 6, 8, 10, 13};
    int rc = 0;
    for (int n = 3; n <= 9; ++n) {
        rc |= run_case(n, true, expected[n], 0, {});
    }
    if (run10) {
        rc |= run_case(10, true, 13, 0, {});
        rc |= run_case(10, false, 13, 13, {0, 12, 17, 20, 22, 23, 24, 28, 34, 44});
    }
    return rc;
}
