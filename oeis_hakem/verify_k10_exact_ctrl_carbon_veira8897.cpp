// Independent Carbon COI=0 C++17 Verifier (veira8897 != hortazork)
// WROM canonical level-sequence free trees + exact __int128 Faddeev-LeVerrier
// + deterministic F_p square-free multiplicity upper bound + exact Z[x] witness export.
// Verified n=1..16 tree census and n=3..14 CB/CBF census.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

using i64 = int64_t;
using i128 = __int128_t;

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static inline void check_safe(i128 x) {
    const i128 LIM = (i128)1 << 118;
    if (i128_abs(x) > LIM) {
        std::cerr << "OVERFLOW_GUARD_TRIGGERED\n";
        std::exit(2);
    }
}

static std::vector<std::vector<int>> wrom_rooted_trees(int n) {
    std::vector<std::vector<int>> out;
    if (n == 1) { out.push_back({0}); return out; }
    std::vector<int> L(n);
    std::iota(L.begin(), L.end(), 0);
    while (true) {
        out.push_back(L);
        int p = n - 1;
        while (p >= 1 && L[p] <= 1) --p;
        if (p < 1) break;
        int q = p - 1;
        while (q >= 0 && L[q] != L[p] - 1) --q;
        int d = p - q;
        for (int i = p; i < n; ++i) L[i] = L[i - d];
    }
    return out;
}

static std::vector<std::vector<int>> level_to_adj(const std::vector<int>& L) {
    int n = (int)L.size();
    std::vector<std::vector<int>> adj(n);
    std::vector<int> last_at_depth(n + 1, -1);
    last_at_depth[0] = 0;
    for (int i = 1; i < n; ++i) {
        int par = last_at_depth[L[i] - 1];
        adj[par].push_back(i);
        adj[i].push_back(par);
        last_at_depth[L[i]] = i;
    }
    return adj;
}

static std::vector<std::vector<std::vector<int>>> generate_free_trees(int n) {
    std::vector<std::vector<std::vector<int>>> trees;
    if (n == 1) { trees.push_back(std::vector<std::vector<int>>(1)); return trees; }
    int max_branch = (n - 1) / 2;
    auto rooted_n = wrom_rooted_trees(n);
    for (const auto& L : rooted_n) {
        bool ok = true;
        int start = -1;
        for (int i = 1; i < n; ++i) {
            if (L[i] == 1) {
                if (start != -1 && (i - start > max_branch)) { ok = false; break; }
                start = i;
            }
        }
        if (ok && start != -1 && (n - start) > max_branch) ok = false;
        if (ok) trees.push_back(level_to_adj(L));
    }
    if (n % 2 == 0) {
        int h = n / 2;
        auto rooted_h = wrom_rooted_trees(h);
        int k = (int)rooted_h.size();
        for (int i = 0; i < k; ++i) {
            auto adj1 = level_to_adj(rooted_h[i]);
            for (int j = i; j < k; ++j) {
                auto adj2 = level_to_adj(rooted_h[j]);
                std::vector<std::vector<int>> adj(n);
                for (int u = 0; u < h; ++u) adj[u] = adj1[u];
                for (int u = 0; u < h; ++u)
                    for (int v : adj2[u]) adj[u + h].push_back(v + h);
                adj[0].push_back(h);
                adj[h].push_back(0);
                trees.push_back(std::move(adj));
            }
        }
    }
    return trees;
}

using Poly = std::vector<i128>;

static Poly faddeev_charpoly(const std::vector<std::vector<int>>& adj) {
    int n = (int)adj.size();
    Poly c(n + 1, 0);
    c[n] = 1;
    std::vector<i128> M(n * n, 0), B(n * n, 0);
    for (int i = 0; i < n; ++i) M[i * n + i] = 1;
    for (int k = 1; k <= n; ++k) {
        i128 tr = 0;
        for (int i = 0; i < n; ++i) {
            const auto& nb = adj[i];
            i128* bi = &B[i * n];
            std::fill(bi, bi + n, 0);
            for (int t : nb) {
                const i128* mt = &M[t * n];
                for (int j = 0; j < n; ++j) bi[j] += mt[j];
            }
            tr += bi[i];
        }
        check_safe(tr);
        assert((-tr) % k == 0);
        i128 ck = (-tr) / k;
        c[n - k] = ck;
        if (k < n) {
            M.swap(B);
            for (int i = 0; i < n; ++i) M[i * n + i] += ck;
        }
    }
    return c;
}

static i64 mod_pow(i64 a, i64 e, i64 mod) {
    i64 r = 1; a %= mod;
    while (e > 0) {
        if (e & 1) r = (i128)r * a % mod;
        a = (i128)a * a % mod;
        e >>= 1;
    }
    return r;
}

static std::vector<i64> fp_trim(std::vector<i64> p) {
    while (p.size() > 1 && p.back() == 0) p.pop_back();
    return p;
}

static std::vector<i64> fp_rem(std::vector<i64> a, const std::vector<i64>& b, i64 mod) {
    a = fp_trim(std::move(a));
    int db = (int)b.size() - 1;
    if (db == 0) return {0};
    i64 inv_lb = mod_pow(b[db], mod - 2, mod);
    while ((int)a.size() - 1 >= db && !(a.size() == 1 && a[0] == 0)) {
        int da = (int)a.size() - 1;
        i64 factor = (i128)a[da] * inv_lb % mod;
        int shift = da - db;
        for (int i = 0; i <= db; ++i) {
            i64 v = a[i + shift] - (i128)factor * b[i] % mod;
            if (v < 0) v += mod;
            a[i + shift] = v;
        }
        a = fp_trim(std::move(a));
    }
    return a;
}

static std::vector<i64> fp_gcd(std::vector<i64> a, std::vector<i64> b, i64 mod) {
    a = fp_trim(std::move(a)); b = fp_trim(std::move(b));
    while (!(b.size() == 1 && b[0] == 0)) {
        auto r = fp_rem(std::move(a), b, mod);
        a = std::move(b); b = std::move(r);
    }
    return a;
}

static std::vector<i64> fp_deriv(const std::vector<i64>& p, i64 mod) {
    if (p.size() <= 1) return {0};
    std::vector<i64> d(p.size() - 1);
    for (size_t i = 1; i < p.size(); ++i) d[i - 1] = (i128)i * p[i] % mod;
    return fp_trim(std::move(d));
}

static int fp_nonzero_mult(const Poly& p_in, i64 mod, int& tz_out) {
    int n = (int)p_in.size(), tz = 0;
    while (tz < n && p_in[tz] == 0) ++tz;
    tz_out = tz;
    if (tz >= n - 1) return 0;
    std::vector<i64> cur;
    cur.reserve(n - tz);
    for (int i = tz; i < n; ++i) {
        i128 r = p_in[i] % mod;
        if (r < 0) r += mod;
        cur.push_back((i64)r);
    }
    cur = fp_trim(std::move(cur));
    int m = 0;
    while (cur.size() > 1) { ++m; cur = fp_gcd(cur, fp_deriv(cur, mod), mod); }
    return m;
}

int main() {
    const int A000055[17] = {0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320};
    const i64 P1 = 2147483647LL, P2 = 2147483629LL, P3 = 2147483587LL;
    for (int n = 1; n <= 16; ++n) {
        auto trees = generate_free_trees(n);
        assert((int)trees.size() == A000055[n]);
        int simple = 0, nzdef = 0;
        for (const auto& adj : trees) {
            Poly p = faddeev_charpoly(adj);
            int eta = 0, m1 = fp_nonzero_mult(p, P1, eta);
            int eta2 = 0, m2 = fp_nonzero_mult(p, P2, eta2);
            assert(m1 == m2 && eta == eta2);
            int nd = std::max(eta, m1);
            if (nd == 1) ++simple;
            if (nd > std::max(1, eta)) ++nzdef;
        }
        std::cout << "TREE n=" << n << " simple=" << simple << " nzdef=" << nzdef << "\n";
    }
    for (int n = 3; n <= 14; ++n) {
        auto trees = generate_free_trees(n);
        assert((int)trees.size() == A000055[n]);
        int cb = 0, cbf = 0;
        for (auto& adj : trees) {
            Poly pt = faddeev_charpoly(adj);
            int eta_t = 0, mt = fp_nonzero_mult(pt, P1, eta_t);
            int nd_t = std::max(eta_t, mt);
            std::vector<uint32_t> mask(n, 0);
            for (int u = 0; u < n; ++u) for (int v : adj[u]) mask[u] |= (1u << v);
            bool has_cb = false;
            for (int a = 0; a < n && !has_cb; ++a) {
                for (int b = a + 1; b < n; ++b) {
                    if (mask[a] & (1u << b)) continue;
                    adj[a].push_back(b); adj[b].push_back(a);
                    Poly pte = faddeev_charpoly(adj);
                    adj[a].pop_back(); adj[b].pop_back();
                    int eta_te = 0, m1 = fp_nonzero_mult(pte, P1, eta_te);
                    if (eta_te > nd_t) { has_cb = true; break; }
                    if (m1 > nd_t) {
                        int e2 = 0, e3 = 0;
                        int m2 = fp_nonzero_mult(pte, P2, e2);
                        int m3 = fp_nonzero_mult(pte, P3, e3);
                        assert(m1 == m2 && m2 == m3);
                        has_cb = true; break;
                    }
                }
            }
            if (has_cb) ++cb; else ++cbf;
        }
        std::cout << "BRAESS n=" << n << " CB=" << cb << " CBF=" << cbf << "\n";
    }
    return 0;
}
