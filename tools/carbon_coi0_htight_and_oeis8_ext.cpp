// SPDX-License-Identifier: MIT
// COI=0 Carbon Referee Independent C++17 Extension Verifier
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
// Verifies and extends:
//   1) Fibonacci cube Gamma_n and Lucas cube Lambda_n GF(2) Lights-Out nullities up to n=21
//   2) Unlabeled tree full enumeration up to n=18 (205,004 trees): h_tight, non_rad, gb2

#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <chrono>
#include <unordered_map>
#include <cassert>

using namespace std;

int nullity_word_gauss(vector<vector<uint64_t>>& rows, int num_vars) {
    int W = (num_vars + 63) / 64;
    int M = (int)rows.size();
    int rank = 0;
    for (int col = 0; col < num_vars && rank < M; ++col) {
        int w = col >> 6, b = col & 63;
        int piv = -1;
        for (int r = rank; r < M; ++r) {
            if ((rows[r][w] >> b) & 1ULL) { piv = r; break; }
        }
        if (piv == -1) continue;
        swap(rows[rank], rows[piv]);
        const uint64_t* pr = rows[rank].data();
        for (int r = rank + 1; r < M; ++r) {
            if ((rows[r][w] >> b) & 1ULL) {
                uint64_t* rr = rows[r].data();
                for (int k = w; k < W; ++k) rr[k] ^= pr[k];
            }
        }
        rank++;
    }
    return num_vars - rank;
}

vector<uint32_t> build_fib(int n) {
    if (n == 0) return {0};
    vector<uint32_t> v = {0, 1};
    for (int k = 2; k <= n; ++k) {
        uint32_t bit = 1u << (k - 1), pbit = 1u << (k - 2);
        size_t sz = v.size();
        for (size_t i = 0; i < sz; ++i) {
            if (!(v[i] & pbit)) v.push_back(v[i] | bit);
        }
    }
    return v;
}

int fib_nullity_schur_cpp(int n) {
    if (n <= 5) {
        auto fv = build_fib(n);
        int V = (int)fv.size(), W = (V + 63) / 64;
        unordered_map<uint32_t, int> idx;
        for (int i = 0; i < V; ++i) idx[fv[i]] = i;
        vector<vector<uint64_t>> rows(V, vector<uint64_t>(W, 0));
        for (int i = 0; i < V; ++i) {
            rows[i][i >> 6] |= (1ULL << (i & 63));
            for (int b = 0; b < n; ++b) {
                auto it = idx.find(fv[i] ^ (1u << b));
                if (it != idx.end()) rows[i][it->second >> 6] |= (1ULL << (it->second & 63));
            }
        }
        return nullity_word_gauss(rows, V);
    }
    auto g2 = build_fib(n - 2);
    int F = (int)g2.size(), W = (F + 63) / 64;
    unordered_map<uint32_t, int> idx_z; idx_z.reserve(F * 2);
    for (int i = 0; i < F; ++i) idx_z[g2[i]] = i;
    vector<vector<int>> nei(F);
    for (int i = 0; i < F; ++i) {
        nei[i].push_back(i);
        for (int b = 0; b < n - 2; ++b) {
            auto it = idx_z.find(g2[i] ^ (1u << b));
            if (it != idx_z.end()) nei[i].push_back(it->second);
        }
    }
    vector<vector<uint64_t>> u0(F, vector<uint64_t>(W, 0));
    for (int i = 0; i < F; ++i) for (int j : nei[i]) u0[i][j >> 6] ^= (1ULL << (j & 63));
    vector<vector<uint64_t>> rhs(F, vector<uint64_t>(W, 0));
    for (int i = 0; i < F; ++i) {
        rhs[i][i >> 6] ^= (1ULL << (i & 63));
        for (int j : nei[i]) for (int k = 0; k < W; ++k) rhs[i][k] ^= u0[j][k];
    }
    uint32_t b_nm3 = 1u << (n - 3);
    vector<vector<uint64_t>> constraints;
    unordered_map<uint32_t, int> y_to_i; y_to_i.reserve(F);
    for (int i = 0; i < F; ++i) {
        if (g2[i] & b_nm3) constraints.push_back(rhs[i]);
        else y_to_i[g2[i]] = i;
    }
    for (auto& kv : y_to_i) {
        uint32_t y = kv.first;
        int ii = kv.second;
        vector<uint64_t> acc(W, 0);
        for (int k = 0; k < W; ++k) acc[k] = u0[ii][k] ^ rhs[ii][k];
        for (int b = 0; b < n - 3; ++b) {
            auto it = y_to_i.find(y ^ (1u << b));
            if (it != y_to_i.end()) {
                int jj = it->second;
                for (int k = 0; k < W; ++k) acc[k] ^= rhs[jj][k];
            }
        }
        constraints.push_back(move(acc));
    }
    return nullity_word_gauss(constraints, F);
}

int lucas_nullity_schur_cpp(int n) {
    if (n <= 6) {
        auto fv = build_fib(n);
        vector<uint32_t> lv;
        for (uint32_t m : fv) if (!((m & 1) && ((m >> (n - 1)) & 1))) lv.push_back(m);
        int V = (int)lv.size(), W = (V + 63) / 64;
        unordered_map<uint32_t, int> idx;
        for (int i = 0; i < V; ++i) idx[lv[i]] = i;
        vector<vector<uint64_t>> rows(V, vector<uint64_t>(W, 0));
        for (int i = 0; i < V; ++i) {
            rows[i][i >> 6] |= (1ULL << (i & 63));
            for (int b = 0; b < n; ++b) {
                auto it = idx.find(lv[i] ^ (1u << b));
                if (it != idx.end()) rows[i][it->second >> 6] |= (1ULL << (it->second & 63));
            }
        }
        return nullity_word_gauss(rows, V);
    }
    auto g2 = build_fib(n - 2);
    auto g3 = build_fib(n - 3);
    int F = (int)g2.size(), F3 = (int)g3.size(), W = (F + 63) / 64;
    unordered_map<uint32_t, int> idx_u; idx_u.reserve(F3 * 2);
    for (int i = 0; i < F3; ++i) idx_u[g3[i]] = i;
    vector<vector<uint64_t>> mp(F3, vector<uint64_t>(W, 0));
    for (int i = 0; i < F3; ++i) {
        mp[i][i >> 6] ^= (1ULL << (i & 63));
        for (int b = 0; b < n - 3; ++b) {
            auto it = idx_u.find(g3[i] ^ (1u << b));
            if (it != idx_u.end()) mp[i][it->second >> 6] ^= (1ULL << (it->second & 63));
        }
    }
    unordered_map<uint32_t, int> idx_z; idx_z.reserve(F * 2);
    vector<vector<uint64_t>> xL00(F, vector<uint64_t>(W, 0));
    int nvar = F3;
    for (int i = 0; i < F; ++i) {
        idx_z[g2[i]] = i;
        if ((g2[i] & 1) == 0) xL00[i] = mp[idx_u[g2[i] >> 1]];
        else { xL00[i][nvar >> 6] |= (1ULL << (nvar & 63)); nvar++; }
    }
    assert(nvar == F);
    uint32_t b_nm3 = 1u << (n - 3);
    vector<vector<uint64_t>> constraints;
    unordered_map<uint32_t, vector<uint64_t>> xL01; xL01.reserve(F3 * 2);
    for (int i = 0; i < F; ++i) {
        vector<uint64_t> acc = xL00[i];
        for (int b = 0; b < n - 2; ++b) {
            auto it = idx_z.find(g2[i] ^ (1u << b));
            if (it != idx_z.end()) {
                int j = it->second;
                for (int k = 0; k < W; ++k) acc[k] ^= xL00[j][k];
            }
        }
        if ((g2[i] & 1) == 0) {
            int ui = idx_u[g2[i] >> 1];
            acc[ui >> 6] ^= (1ULL << (ui & 63));
        }
        if (g2[i] & b_nm3) constraints.push_back(move(acc));
        else xL01[g2[i]] = move(acc);
    }
    for (uint32_t y : g3) {
        vector<uint64_t> acc(W, 0);
        const auto& a0 = xL00[idx_z[y]];
        const auto& a1 = xL01[y];
        for (int k = 0; k < W; ++k) acc[k] = a0[k] ^ a1[k];
        for (int b = 0; b < n - 3; ++b) {
            auto it = xL01.find(y ^ (1u << b));
            if (it != xL01.end()) {
                for (int k = 0; k < W; ++k) acc[k] ^= it->second[k];
            }
        }
        constraints.push_back(move(acc));
    }
    return nullity_word_gauss(constraints, F);
}

struct RTree { vector<int> ch; };
vector<RTree> rpool;
vector<vector<int>> r_by_sz;

void build_rt(int msz) {
    rpool = {{}};
    r_by_sz.assign(msz + 1, {});
    r_by_sz[1] = {0};
    for (int n = 2; n <= msz; ++n) {
        vector<int> cur;
        auto dfs = [&](auto& self, int rem, int ms, int mi) -> void {
            if (rem == 0) {
                r_by_sz[n].push_back((int)rpool.size());
                rpool.push_back({cur});
                return;
            }
            for (int s = min(rem, ms); s >= 1; --s) {
                const auto& L = r_by_sz[s];
                for (int i = (s == ms ? mi : 0); i < (int)L.size(); ++i) {
                    cur.push_back(L[i]);
                    self(self, rem - s, s, i);
                    cur.pop_back();
                }
            }
        };
        dfs(dfs, n - 1, n - 1, 0);
    }
}

void attach(int rid, int u, uint32_t* nei, int& nv) {
    for (int cid : rpool[rid].ch) {
        int v = nv++;
        nei[u] |= (1u << v);
        nei[v] |= (1u << u);
        attach(cid, v, nei, nv);
    }
}

int tree_rad(const uint32_t* nei, int n) {
    if (n == 1) return 0;
    uint32_t full = (1u << n) - 1;
    auto farthest = [&](int src, int& out_d) {
        uint32_t vis = 1u << src, front = vis;
        int d = 0, last_v = src;
        while (vis != full) {
            d++;
            uint32_t nxt = 0, tmp = front;
            while (tmp) { nxt |= nei[__builtin_ctz(tmp)]; tmp &= tmp - 1; }
            nxt &= ~vis;
            last_v = __builtin_ctz(nxt);
            vis |= nxt;
            front = nxt;
        }
        out_d = d;
        return last_v;
    };
    int d1 = 0, d2 = 0;
    int u = farthest(0, d1);
    farthest(u, d2);
    return (d2 + 1) / 2;
}

int tree_gb_dp(const uint32_t* nei, int n) {
    if (n == 1) return 1;
    int order[20], ch_head[20], ch_nxt[20], ch_to[20], ec = 0;
    for (int i = 0; i < n; ++i) ch_head[i] = -1;
    order[0] = 0;
    uint32_t vis = 1;
    int qh = 0, qt = 1;
    while (qh < qt) {
        int u = order[qh++];
        uint32_t m = nei[u] & ~vis;
        while (m) {
            int v = __builtin_ctz(m);
            vis |= (1u << v);
            ch_to[ec] = v;
            ch_nxt[ec] = ch_head[u];
            ch_head[u] = ec++;
            order[qt++] = v;
            m &= m - 1;
        }
    }
    int R = n / 2 + 1;
    int W = 2 * R + 1;
    int dp[20][25], nxt[25];
    const int INF = 999;
    for (int idx = n - 1; idx >= 0; --idx) {
        int u = order[idx];
        for (int i = 0; i < W; ++i) dp[u][i] = INF;
        dp[u][-1 + R] = 0;
        for (int f = 1; f <= R; ++f) dp[u][f + R] = f;
        for (int e = ch_head[u]; e != -1; e = ch_nxt[e]) {
            int v = ch_to[e];
            for (int i = 0; i < W; ++i) nxt[i] = INF;
            for (int su = -R; su <= R; ++su) {
                int cu = dp[u][su + R];
                if (cu >= INF) continue;
                int up1 = (su >= 0) ? su : -1;
                int un1 = (su < 0) ? (-su - 1) : -1;
                for (int sv = -R + 1; sv <= R; ++sv) {
                    int cv = dp[v][sv + R];
                    if (cv >= INF) continue;
                    int up2 = (sv >= 1) ? (sv - 1) : -1;
                    int un2 = (sv < 0) ? (-sv) : -1;
                    int up = max(up1, up2), un = max(un1, un2);
                    int ns = (un == -1 || up >= un) ? max(0, up) : -(un + 1);
                    if (ns >= -R) nxt[ns + R] = min(nxt[ns + R], cu + cv);
                }
            }
            for (int i = 0; i < W; ++i) dp[u][i] = nxt[i];
        }
    }
    int ans = INF;
    for (int s = 0; s <= R; ++s) ans = min(ans, dp[0][s + R]);
    return ans;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    cout << "Fib(1..21): ";
    for (int n = 1; n <= 21; ++n) cout << fib_nullity_schur_cpp(n) << (n < 21 ? "," : "\n");
    cout << "Luc(1..21): ";
    for (int n = 1; n <= 21; ++n) cout << lucas_nullity_schur_cpp(n) << (n < 21 ? "," : "\n");
    auto t1 = chrono::steady_clock::now();
    cout << "Cubes_sec: " << chrono::duration<double>(t1 - t0).count() << "\n";

    build_rt(9);
    vector<long long> tc_v, ht_v, nr_v, g2_v;
    for (int n = 1; n <= 18; ++n) {
        long long tc = 0, htc = 0, nrc = 0, g2c = 0;
        auto proc = [&](const uint32_t* nei) {
            tc++;
            int deg[20];
            for (int i = 0; i < n; ++i) deg[i] = __builtin_popcount(nei[i]);
            bool ok = true;
            for (int u = 0; u < n; ++u) {
                int nl = 0, hv = 0;
                uint32_t m = nei[u];
                while (m) {
                    int d = deg[__builtin_ctz(m)];
                    if (d >= 2) nl++;
                    if (d >= 3) hv++;
                    m &= m - 1;
                }
                if ((deg[u] >= 2 && nl >= 3) || hv >= 2) { ok = false; break; }
            }
            if (ok) htc++;
            int rad = tree_rad(nei, n);
            int gb = (rad <= 2) ? (n == 1 ? 1 : rad) : tree_gb_dp(nei, n);
            if (n >= 2 && gb < rad) nrc++;
            if (n >= 4 && gb == 2) g2c++;
        };
        if (n == 1) {
            uint32_t z[1] = {0};
            proc(z);
        } else {
            int ms = (n - 1) / 2;
            vector<int> ch;
            auto dfs = [&](auto& self, int rem, int max_s, int mi) -> void {
                if (rem == 0) {
                    uint32_t nei[20] = {0};
                    int nv = 1;
                    for (int cid : ch) {
                        int u = nv++;
                        nei[0] |= (1u << u);
                        nei[u] |= 1u;
                        attach(cid, u, nei, nv);
                    }
                    proc(nei);
                    return;
                }
                for (int s = min(rem, max_s); s >= 1; --s) {
                    const auto& L = r_by_sz[s];
                    for (int i = (s == max_s ? mi : 0); i < (int)L.size(); ++i) {
                        ch.push_back(L[i]);
                        self(self, rem - s, s, i);
                        ch.pop_back();
                    }
                }
            };
            dfs(dfs, n - 1, ms, 0);
            if (n % 2 == 0) {
                const auto& H = r_by_sz[n / 2];
                for (size_t i = 0; i < H.size(); ++i) {
                    for (size_t j = i; j < H.size(); ++j) {
                        uint32_t nei[20] = {0};
                        nei[0] = 2;
                        nei[1] = 1;
                        int nv = 2;
                        attach(H[i], 0, nei, nv);
                        attach(H[j], 1, nei, nv);
                        proc(nei);
                    }
                }
            }
        }
        tc_v.push_back(tc);
        ht_v.push_back(htc);
        nr_v.push_back(nrc);
        if (n >= 4) g2_v.push_back(g2c);
    }
    auto t2 = chrono::steady_clock::now();
    cout << "Trees_sec: " << chrono::duration<double>(t2 - t1).count() << "\n";
    cout << "A000055(1..18): ";
    for (int i = 0; i < 18; ++i) cout << tc_v[i] << (i < 17 ? "," : "\n");
    cout << "h_tight(1..18): ";
    for (int i = 0; i < 18; ++i) cout << ht_v[i] << (i < 17 ? "," : "\n");
    cout << "non_rad(1..18): ";
    for (int i = 0; i < 18; ++i) cout << nr_v[i] << (i < 17 ? "," : "\n");
    cout << "gb2(4..18): ";
    for (size_t i = 0; i < g2_v.size(); ++i) cout << g2_v[i] << (i + 1 < g2_v.size() ? "," : "\n");
    return 0;
}
