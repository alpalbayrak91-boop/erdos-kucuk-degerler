// Exact C++17 Zero-Private-Kill (ZPK) solver for Erdos #272 dyadic zigzag c=3..8
// Closes c=6 (N=65, 2^64, max|G|=2073), c=7 (N=129, 2^128, max|G|=8245),
// and c=8 (N=257, 2^256, max|G|=32880).
// Account: veira8897 | Packet: FLEX-202612152246-BC8A61 | Date: 2026-12-22
// Compile: g++ -O3 -std=c++17 -Wall -Wextra e272_h4_dyadic_c6_c7_c8_zpk_20261222.cpp -o e272_zpk
// Run: ./e272_zpk 8

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct Mask {
    uint64_t w[5] = {0, 0, 0, 0, 0};
    inline void set(int b) { w[b >> 6] |= (uint64_t(1) << (b & 63)); }
    inline Mask operator&(const Mask& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3], w[4] & o.w[4]}};
    }
    inline bool is_zero() const { return (w[0] | w[1] | w[2] | w[3] | w[4]) == 0; }
};

static inline bool mask_is_nonempty_ap(const Mask& m) {
    int prev = -1, diff = -1, cnt = 0;
    for (int i = 0; i < 5; ++i) {
        uint64_t x = m.w[i];
        while (x) {
            int v = (i << 6) + __builtin_ctzll(x);
            x &= (x - 1);
            if (cnt == 1) diff = v - prev;
            else if (cnt >= 2 && v - prev != diff) return false;
            prev = v;
            ++cnt;
        }
    }
    return cnt >= 1;
}

static inline bool is_3ap(int a, int b, int c) {
    if (a > b) swap(a, b);
    if (b > c) swap(b, c);
    if (a > b) swap(a, b);
    return (b - a) == (c - b);
}

static bool passes_local_ge4_ap_cover(
    const vector<int>& A, int z, const vector<uint8_t>& inC, const vector<int>& pos, int N
) {
    int n = (int)A.size();
    for (int i = 0; i < n; ++i) {
        int x = A[i];
        if (x == z) continue;
        for (int j = i + 1; j < n; ++j) {
            int y = A[j];
            if (y == z) continue;
            if (inC[x] && inC[y]) continue;
            if (is_3ap(z, x, y)) continue;
            int g = std::gcd(abs(x - z), abs(y - z));
            int mn = min({z, x, y}), mx = max({z, x, y});
            bool cov = false;
            for (int f = 1; f * f <= g; ++f) {
                if (g % f != 0) continue;
                int ds[2] = {f, g / f};
                int nd = (f * f == g) ? 1 : 2;
                for (int di = 0; di < nd; ++di) {
                    int d = ds[di];
                    bool all_in = true;
                    for (int v = mn + d; v < mx; v += d) {
                        if (pos[v] < 0) { all_in = false; break; }
                    }
                    if (!all_in) continue;
                    int tot = (mx - mn) / d + 1;
                    if (mn - d >= 1 && pos[mn - d] >= 0) ++tot;
                    if (mx + d <= N && pos[mx + d] >= 0) ++tot;
                    if (tot >= 4) { cov = true; break; }
                }
                if (cov) break;
            }
            if (!cov) return false;
        }
    }
    return true;
}

static void solve_dyadic_zpk(int c) {
    auto t0 = chrono::steady_clock::now();
    int N = (1 << c) + 1;
    int z = (1 << (c - 1)) + 1;
    vector<int> C_list;
    vector<uint8_t> inC(N + 1, 0);
    int pw = 1;
    for (int k = 0; k < c; ++k) {
        int val = z + ((k % 2 == 0) ? pw : -pw);
        C_list.push_back(val);
        inC[val] = 1;
        pw *= 2;
    }
    sort(C_list.begin(), C_list.end());

    vector<int> Q;
    vector<uint8_t> inQ(N + 1, 0);
    for (int x = 1; x <= N; ++x) {
        if (x != z && !inC[x]) { Q.push_back(x); inQ[x] = 1; }
    }

    vector<vector<int>> q_aps;
    q_aps.reserve(Q.size() * Q.size());
    for (int q : Q) q_aps.push_back({q});
    for (size_t i = 0; i < Q.size(); ++i) {
        for (size_t j = i + 1; j < Q.size(); ++j) {
            int d = Q[j] - Q[i];
            vector<int> ap = {Q[i], Q[j]};
            q_aps.push_back(ap);
            int cur = Q[j] + d;
            while (cur <= N && inQ[cur]) {
                ap.push_back(cur);
                q_aps.push_back(ap);
                cur += d;
            }
        }
    }

    int num_c = 1 << c;
    vector<vector<int>> c_subs(num_c);
    for (int m = 0; m < num_c; ++m)
        for (int b = 0; b < c; ++b)
            if ((m >> b) & 1) c_subs[m].push_back(C_list[b]);

    vector<vector<int>> cur_vec;
    vector<Mask> cur_mask;
    uint64_t z_total = 0;
    vector<int> pos(N + 1, -1);
    vector<int> A;
    A.reserve(N);

    for (const auto& p : q_aps) {
        int lp = (int)p.size();
        for (int cm = 0; cm < num_c; ++cm) {
            const auto& s = c_subs[cm];
            if (1 + lp + (int)s.size() < 4) continue;
            ++z_total;
            A.clear();
            A.push_back(z);
            for (int v : p) A.push_back(v);
            for (int v : s) A.push_back(v);
            sort(A.begin(), A.end());
            for (size_t i = 0; i < A.size(); ++i) pos[A[i]] = (int)i;
            bool ok = passes_local_ge4_ap_cover(A, z, inC, pos, N);
            for (int v : A) pos[v] = -1;
            if (ok) {
                cur_vec.push_back(A);
                Mask m;
                for (int v : A) m.set(v);
                cur_mask.push_back(m);
            }
        }
    }

    vector<int> history = {(int)z_total, (int)cur_vec.size()};
    auto compute_kills = [&](const vector<int>& S) {
        vector<pair<int, int>> ks;
        for (size_t i = 0; i < S.size(); ++i) {
            int x = S[i]; if (x == z) continue;
            for (size_t j = i + 1; j < S.size(); ++j) {
                int y = S[j]; if (y == z) continue;
                if (inC[x] && inC[y]) continue;
                if (!is_3ap(z, x, y)) ks.push_back({x, y});
            }
        }
        return ks;
    };

    while (true) {
        int m = (int)cur_vec.size();
        map<pair<int, int>, int> k_to_id;
        vector<vector<int>> k_ids(m);
        for (int i = 0; i < m; ++i) {
            for (auto& p : compute_kills(cur_vec[i])) {
                auto it = k_to_id.find(p);
                int id = (it == k_to_id.end()) ? (int)k_to_id.size() : it->second;
                if (it == k_to_id.end()) k_to_id[p] = id;
                k_ids[i].push_back(id);
            }
        }
        int K = (int)k_to_id.size();
        vector<vector<int>> adj(m);
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                if (mask_is_nonempty_ap(cur_mask[i] & cur_mask[j])) {
                    adj[i].push_back(j); adj[j].push_back(i);
                }
        vector<int> keep;
        vector<uint8_t> shared(K, 0);
        for (int i = 0; i < m; ++i) {
            fill(shared.begin(), shared.end(), 0);
            for (int j : adj[i]) for (int kid : k_ids[j]) shared[kid] = 1;
            bool ok = true;
            for (int kid : k_ids[i]) if (!shared[kid]) { ok = false; break; }
            if (ok) keep.push_back(i);
        }
        if ((int)keep.size() == m) break;
        vector<vector<int>> nv; vector<Mask> nm;
        for (int idx : keep) { nv.push_back(cur_vec[idx]); nm.push_back(cur_mask[idx]); }
        cur_vec.swap(nv); cur_mask.swap(nm);
        history.push_back((int)cur_vec.size());
    }

    int m = (int)cur_vec.size();
    map<pair<int, int>, int> k_to_id;
    vector<__uint128_t> kmask(m, 0);
    for (int i = 0; i < m; ++i) {
        for (auto& p : compute_kills(cur_vec[i])) {
            auto it = k_to_id.find(p);
            int id = (it == k_to_id.end()) ? (int)k_to_id.size() : it->second;
            if (it == k_to_id.end()) k_to_id[p] = id;
            kmask[i] |= ((__uint128_t)1 << id);
        }
    }
    vector<uint64_t> adj_mask(m, 0);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (mask_is_nonempty_ap(cur_mask[i] & cur_mask[j])) {
                adj_mask[i] |= (1ULL << j); adj_mask[j] |= (1ULL << i);
            }
    auto pop128 = [](__uint128_t x) -> int {
        return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
    };
    vector<int> ord(m); iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) {
        int ka = pop128(kmask[a]), kb = pop128(kmask[b]);
        if (ka != kb) return ka < kb;
        return __builtin_popcountll(adj_mask[a]) > __builtin_popcountll(adj_mask[b]);
    });
    vector<Mask> om(m); vector<__uint128_t> okm(m);
    for (int i = 0; i < m; ++i) { om[i] = cur_mask[ord[i]]; okm[i] = kmask[ord[i]]; }
    vector<uint64_t> oadj(m, 0);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (mask_is_nonempty_ap(om[i] & om[j])) {
                oadj[i] |= (1ULL << j); oadj[j] |= (1ULL << i);
            }

    int best_f = 0;
    vector<uint64_t> best_clqs = {0};
    uint64_t nodes = 0;
    auto dfs = [&](auto&& self, uint64_t clq, int sz, uint64_t cand, __uint128_t uk) -> void {
        ++nodes;
        int cf = sz - pop128(uk);
        if (cf > best_f) { best_f = cf; best_clqs = {clq}; }
        else if (cf == best_f) best_clqs.push_back(clq);
        if (cf + __builtin_popcountll(cand) < best_f) return;
        uint64_t cm = cand;
        while (cm) {
            int v = __builtin_ctzll(cm);
            cm &= (cm - 1);
            if (cf + __builtin_popcountll(cm) + 1 < best_f) break;
            self(self, clq | (1ULL << v), sz + 1, cm & oadj[v], uk | okm[v]);
        }
    };
    dfs(dfs, 0, 0, (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL), 0);

    int64_t base = (int64_t)N * (N - 1) / 2 - (int64_t)(c + 1) * c / 2;
    int64_t max_G = base + best_f;
    int64_t loss = (int64_t)N * (N - 1) / 2 - max_G;
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "c=" << c << " N=" << N << " z=" << z << " z_total=" << z_total
         << " core=" << m << " nodes=" << nodes << " best_f=" << best_f
         << " max_G=" << max_G << " loss=" << loss << " #opt_peeled=" << best_clqs.size()
         << " elapsed=" << dt << "s\n";
}

int main(int argc, char** argv) {
    int max_c = (argc > 1) ? stoi(argv[1]) : 8;
    for (int c = 3; c <= max_c; ++c) solve_dyadic_zpk(c);
    return 0;
}
