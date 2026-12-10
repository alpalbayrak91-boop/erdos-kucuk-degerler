// SPDX-License-Identifier: MIT
// KONU-4-ONCU-ARGE-VITRIN | STRAT-A93240B57C | IS-BLG-B13F29A5
// Multi-Bouquet Twin-Leaf Invariance Polya-Multiset Exact Solver for T(n, 3)
// (number of unlabeled trees on n vertices with burning number b(T) = 3,
//  column k = 3 of OEIS A395528; candidate OEIS-50929-6A78E1-1).

#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

using Poly = vector<__int128>;

static string to_str(__int128 x) {
    if (x == 0) return "0";
    string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
        x /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

static __int128 binom_multiset(__int128 w, int c) {
    if (c == 0) return 1;
    if (w == 0) return 0;
    __int128 num = 1;
    for (int i = 0; i < c; ++i) {
        num = num * (w + i) / (i + 1);
    }
    return num;
}

static Poly multiset_power(const Poly& W, int m, int MAXN) {
    vector<Poly> dp(m + 1, Poly(MAXN + 1, 0));
    dp[0][0] = 1;
    for (int s = 1; s <= MAXN; ++s) {
        if (W[s] == 0) continue;
        __int128 ws = W[s];
        vector<__int128> ways(m + 1, 1);
        for (int c = 1; c <= m; ++c) {
            if (c * s > MAXN) { ways[c] = 0; continue; }
            ways[c] = binom_multiset(ws, c);
        }
        for (int k = m; k >= 0; --k) {
            for (int c = 1; k + c <= m; ++c) {
                int ds = c * s;
                if (ds > MAXN || ways[c] == 0) break;
                __int128 wc = ways[c];
                for (int deg = 0; deg + ds <= MAXN; ++deg) {
                    if (dp[k][deg] != 0) {
                        dp[k + c][deg + ds] += dp[k][deg] * wc;
                    }
                }
            }
        }
    }
    return dp[m];
}

static Poly poly_mul(const Poly& A, const Poly& B, int MAXN) {
    Poly C(MAXN + 1, 0);
    for (int i = 0; i <= MAXN; ++i) {
        if (A[i] == 0) continue;
        for (int j = 0; i + j <= MAXN; ++j) {
            if (B[j] != 0) C[i + j] += A[i] * B[j];
        }
    }
    return C;
}

struct RTemplate {
    int min_sz;
    int h;
    vector<pair<int,int>> edges;
    Poly W;
};

static inline bool b_le_3(int n, const uint64_t* N1, const uint64_t* N2) {
    if (n <= 3) return true;
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int u1 = 0; u1 < n; ++u1) {
        uint64_t rem1 = full & ~N2[u1];
        int pc1 = __builtin_popcountll(rem1);
        if (pc1 <= 2) return true;
        int a = __builtin_ctzll(rem1);
        int b = __builtin_ctzll(rem1 & (rem1 - 1ULL));
        uint64_t cand = N1[a] | N1[b];
        while (cand) {
            int u2 = __builtin_ctzll(cand);
            cand &= (cand - 1ULL);
            if (__builtin_popcountll(rem1 & ~N1[u2]) <= 1) return true;
        }
    }
    return false;
}

static inline bool b_le_2(int n, const uint64_t* N1) {
    if (n <= 2) return true;
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int u1 = 0; u1 < n; ++u1) {
        if (__builtin_popcountll(full & ~N1[u1]) <= 1) return true;
    }
    return false;
}

struct PartialGraph {
    int n;
    uint64_t N1[64];
    uint64_t N2[64];
    void init_root_with_tail(int tail_len) {
        n = 1 + tail_len;
        for (int i = 0; i < n; ++i) N1[i] = (1ULL << i);
        for (int i = 0; i < tail_len; ++i) {
            N1[i] |= (1ULL << (i + 1));
            N1[i + 1] |= (1ULL << i);
        }
        recompute_N2();
    }
    void recompute_N2() {
        for (int v = 0; v < n; ++v) {
            uint64_t m = N1[v], m2 = m;
            while (m) {
                int u = __builtin_ctzll(m);
                m &= (m - 1ULL);
                m2 |= N1[u];
            }
            N2[v] = m2;
        }
    }
    void attach_incremental(const RTemplate& rt) {
        int off = n;
        int sz = rt.min_sz;
        for (int i = 0; i < sz; ++i) N1[off + i] = (1ULL << (off + i));
        for (auto [u, v] : rt.edges) {
            int a = off + u, b = off + v;
            N1[a] |= (1ULL << b);
            N1[b] |= (1ULL << a);
        }
        N1[0] |= (1ULL << off);
        N1[off] |= 1ULL;
        n += sz;
        recompute_N2();
    }
};

int main(int argc, char** argv) {
    int MAXN = 45;
    bool json_mode = false;
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--json") json_mode = true;
        else if (arg == "--max-n" && i + 1 < argc) MAXN = atoi(argv[++i]);
        else if (isdigit(static_cast<unsigned char>(arg[0]))) MAXN = atoi(arg.c_str());
    }
    if (MAXN < 5 || MAXN > 58) {
        cerr << "MAXN must be in 5..58\n";
        return 1;
    }
    auto t0 = chrono::steady_clock::now();

    vector<RTemplate> pool;
    vector<vector<int>> by_h(4);
    {
        Poly W0(MAXN + 1, 0);
        W0[1] = 1;
        pool.push_back({1, 0, {}, W0});
        by_h[0].push_back(0);
    }

    for (int target_h = 1; target_h <= 3; ++target_h) {
        int tail_len = target_h + 1;
        int max_rt_sz = MAXN - tail_len;
        if (max_rt_sz < target_h + 1) continue;

        vector<int> cands;
        for (int h = target_h - 1; h >= 1; --h)
            for (int id : by_h[h])
                if (pool[id].min_sz <= max_rt_sz - 1) cands.push_back(id);

        auto emit_with_leaves = [&](const PartialGraph& pg_with_tail, const Poly& prodW, bool has_top_h) {
            int cur_min_sz = pg_with_tail.n - tail_len;
            PartialGraph cur = pg_with_tail;
            for (int L0 = 0; L0 <= 2; ++L0) {
                if (L0 > 0) {
                    if (cur_min_sz + L0 > max_rt_sz) break;
                    cur.attach_incremental(pool[0]);
                }
                bool ok_top = has_top_h || (target_h == 1 && L0 >= 1);
                if (!ok_top) continue;
                if (!b_le_3(cur.n, cur.N1, cur.N2)) continue;

                int final_min_sz = cur_min_sz + L0;
                Poly Wnew(MAXN + 1, 0);
                if (L0 == 0) {
                    for (int s = 0; s + 1 <= max_rt_sz; ++s) Wnew[s + 1] = prodW[s];
                } else if (L0 == 1) {
                    for (int s = 0; s + 2 <= max_rt_sz; ++s) Wnew[s + 2] = prodW[s];
                } else {
                    __int128 pref = 0;
                    for (int deg = 3; deg <= max_rt_sz; ++deg) {
                        pref += prodW[deg - 3];
                        Wnew[deg] = pref;
                    }
                }
                RTemplate rt;
                rt.min_sz = final_min_sz;
                rt.h = target_h;
                rt.W = move(Wnew);
                int nonleaf_cnt = pg_with_tail.n - tail_len;
                for (int v = 0; v < pg_with_tail.n; ++v) {
                    if (v >= 1 && v <= tail_len) continue;
                    int mv = (v == 0) ? 0 : (v - tail_len);
                    uint64_t m = pg_with_tail.N1[v];
                    while (m) {
                        int u = __builtin_ctzll(m);
                        m &= (m - 1ULL);
                        if (u >= 1 && u <= tail_len) continue;
                        if (v < u) {
                            int mu = (u == 0) ? 0 : (u - tail_len);
                            rt.edges.push_back({mv, mu});
                        }
                    }
                }
                for (int l = 0; l < L0; ++l) rt.edges.push_back({0, nonleaf_cnt + l});
                int id = static_cast<int>(pool.size());
                pool.push_back(move(rt));
                by_h[target_h].push_back(id);
            }
        };

        function<void(int, const PartialGraph&, const Poly&, bool)> dfs =
            [&](int start_idx, const PartialGraph& pg, const Poly& prodW, bool has_top_h) {
            emit_with_leaves(pg, prodW, has_top_h);
            int cur_min_sz = pg.n - tail_len;
            int rem_cap = max_rt_sz - cur_min_sz;
            if (rem_cap <= 1) return;
            for (int idx = start_idx; idx < static_cast<int>(cands.size()); ++idx) {
                int cid = cands[idx];
                int c_h = pool[cid].h;
                int c_min_sz = pool[cid].min_sz;
                if (!has_top_h && target_h >= 2 && c_h < target_h - 1) break;
                if (c_min_sz > rem_cap) continue;
                PartialGraph npg = pg;
                for (int m = 1; cur_min_sz + m * c_min_sz <= max_rt_sz; ++m) {
                    npg.attach_incremental(pool[cid]);
                    if (!b_le_3(npg.n, npg.N1, npg.N2)) break;
                    Poly mp = multiset_power(pool[cid].W, m, max_rt_sz);
                    Poly nprod = poly_mul(prodW, mp, max_rt_sz);
                    dfs(idx + 1, npg, nprod, has_top_h || (c_h == target_h - 1));
                }
            }
        };
        PartialGraph init_pg;
        init_pg.init_root_with_tail(tail_len);
        Poly one(max_rt_sz + 1, 0); one[0] = 1;
        dfs(0, init_pg, one, false);
    }

    Poly cnt_b3(MAXN + 1, 0), cnt_b2(MAXN + 1, 0);
    for (int n = 3; n <= MAXN; ++n) cnt_b2[n] += 1;

    vector<int> uni_cands;
    for (int h = 3; h >= 1; --h)
        for (int id : by_h[h])
            if (pool[id].min_sz <= MAXN - 1) uni_cands.push_back(id);

    #pragma omp parallel
    {
        Poly loc_b2(MAXN + 1, 0), loc_b3(MAXN + 1, 0);
        function<void(int, const PartialGraph&, const Poly&, int, int, int)> dfs_uni =
            [&](int start_idx, const PartialGraph& pg, const Poly& prodW, int n_ch, int h1, int h2) {
            if (n_ch >= 2 && h1 == h2) {
                PartialGraph cur = pg;
                for (int L0 = 0; L0 <= 2; ++L0) {
                    if (L0 > 0) {
                        if (pg.n + L0 > MAXN) break;
                        cur.attach_incremental(pool[0]);
                    }
                    if (!b_le_3(cur.n, cur.N1, cur.N2)) continue;
                    bool is_b2 = b_le_2(cur.n, cur.N1);
                    Poly& dst = is_b2 ? loc_b2 : loc_b3;
                    if (L0 == 0) {
                        for (int s = 0; s + 1 <= MAXN; ++s) dst[s + 1] += prodW[s];
                    } else if (L0 == 1) {
                        for (int s = 0; s + 2 <= MAXN; ++s) dst[s + 2] += prodW[s];
                    } else {
                        __int128 pref = 0;
                        for (int deg = 3; deg <= MAXN; ++deg) {
                            pref += prodW[deg - 3];
                            dst[deg] += pref;
                        }
                    }
                }
            }
            int rem_cap = MAXN - pg.n;
            if (rem_cap <= 1) return;
            for (int idx = start_idx; idx < static_cast<int>(uni_cands.size()); ++idx) {
                int cid = uni_cands[idx];
                const RTemplate& crt = pool[cid];
                if (n_ch == 1 && crt.h < h1) break;
                if (crt.min_sz > rem_cap) continue;
                PartialGraph npg = pg;
                for (int m = 1; pg.n + m * crt.min_sz <= MAXN; ++m) {
                    npg.attach_incremental(crt);
                    if (!b_le_3(npg.n, npg.N1, npg.N2)) break;
                    int nn_ch = n_ch + m;
                    int nh1 = (n_ch == 0) ? crt.h : h1;
                    int nh2 = (n_ch == 0) ? ((m >= 2) ? crt.h : -1) : ((n_ch == 1) ? crt.h : h2);
                    if (nn_ch >= 2 && nh1 != nh2) break;
                    Poly mp = multiset_power(crt.W, m, MAXN);
                    Poly nprod = poly_mul(prodW, mp, MAXN);
                    dfs_uni(idx + 1, npg, nprod, nn_ch, nh1, nh2);
                }
            }
        };

        #pragma omp for schedule(dynamic, 1)
        for (int idx0 = 0; idx0 < static_cast<int>(uni_cands.size()); ++idx0) {
            int cid = uni_cands[idx0];
            const RTemplate& crt = pool[cid];
            PartialGraph npg;
            npg.init_root_with_tail(0);
            for (int m = 1; 1 + m * crt.min_sz <= MAXN; ++m) {
                npg.attach_incremental(crt);
                if (!b_le_3(npg.n, npg.N1, npg.N2)) break;
                int nh1 = crt.h;
                int nh2 = (m >= 2) ? crt.h : -1;
                if (m == 1 && npg.n + (crt.h + 1) > MAXN) continue;
                Poly mp = multiset_power(crt.W, m, MAXN);
                dfs_uni(idx0 + 1, npg, mp, m, nh1, nh2);
            }
        }

        for (int h = 0; h <= 3; ++h) {
            const auto& h_ids = by_h[h];
            #pragma omp for schedule(dynamic, 4)
            for (size_t i = 0; i < h_ids.size(); ++i) {
                const RTemplate& r1 = pool[h_ids[i]];
                if (r1.min_sz + (h + 1) > MAXN) continue;
                PartialGraph pg1;
                pg1.n = r1.min_sz;
                for (int v = 0; v < r1.min_sz; ++v) pg1.N1[v] = (1ULL << v);
                for (auto [u, v] : r1.edges) {
                    pg1.N1[u] |= (1ULL << v);
                    pg1.N1[v] |= (1ULL << u);
                }
                if (2 * r1.min_sz <= MAXN) {
                    PartialGraph pg = pg1;
                    pg.attach_incremental(r1);
                    if (b_le_3(pg.n, pg.N1, pg.N2)) {
                        Poly mp2 = multiset_power(r1.W, 2, MAXN);
                        Poly& dst = b_le_2(pg.n, pg.N1) ? loc_b2 : loc_b3;
                        for (int n = 2; n <= MAXN; ++n) dst[n] += mp2[n];
                    }
                }
                for (size_t j = i + 1; j < h_ids.size(); ++j) {
                    const RTemplate& r2 = pool[h_ids[j]];
                    if (r1.min_sz + r2.min_sz > MAXN) continue;
                    PartialGraph pg = pg1;
                    pg.attach_incremental(r2);
                    if (b_le_3(pg.n, pg.N1, pg.N2)) {
                        Poly prod = poly_mul(r1.W, r2.W, MAXN);
                        Poly& dst = b_le_2(pg.n, pg.N1) ? loc_b2 : loc_b3;
                        for (int n = 2; n <= MAXN; ++n) dst[n] += prod[n];
                    }
                }
            }
        }

        #pragma omp critical
        {
            for (int n = 2; n <= MAXN; ++n) {
                cnt_b2[n] += loc_b2[n];
                cnt_b3[n] += loc_b3[n];
            }
        }
    }

    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();
    if (json_mode) {
        cout << "{\"max_n\":" << MAXN
             << ",\"template_count\":" << pool.size()
             << ",\"elapsed_s\":" << fixed << setprecision(4) << elapsed
             << ",\"b2\":[";
        for (int n = 2; n <= MAXN; ++n) {
            if (n > 2) cout << ",";
            cout << to_str(cnt_b2[n]);
        }
        cout << "],\"b3_from_5\":[";
        for (int n = 5; n <= MAXN; ++n) {
            if (n > 5) cout << ",";
            cout << to_str(cnt_b3[n]);
        }
        cout << "]}\n";
    } else {
        for (int n = 5; n <= MAXN; ++n) {
            cout << n << " " << to_str(cnt_b3[n]) << "\n";
        }
    }
    return 0;
}
