#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

static inline int v2_of(u64 x) { return __builtin_ctzll(x); }
static u128 gcd128(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }

static u64 mulmod(u64 a, u64 b, u64 m) { return (u128)a * b % m; }
static u64 powmod(u64 a, u64 d, u64 m) {
    u64 r = 1;
    while (d) { if (d & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); d >>= 1; }
    return r;
}
static bool is_prime_mr(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        if (n % p == 0) return n == p;
    }
    u64 d = n - 1; int s = __builtin_ctzll(d); d >>= s;
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static u64 pollard_brent(u64 n) {
    if ((n & 1) == 0) return 2;
    for (u64 c = 1; c < 64; ++c) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v){ return (mulmod(v, v, n) + c) % n; };
        while (d == 1) {
            x = f(x); y = f(f(y));
            u64 diff = x > y ? x - y : y - x;
            d = std::gcd(diff, n);
        }
        if (d != n) return d;
    }
    return n;
}

vector<uint32_t> spf;
vector<u64> odd_primes;

void init_primes(u64 limit) {
    spf.resize(limit + 1);
    iota(spf.begin(), spf.end(), 0);
    for (u64 i = 2; i * i <= limit; ++i) {
        if (spf[i] == i) {
            for (u64 j = i * i; j <= limit; j += i) if (spf[j] == j) spf[j] = (uint32_t)i;
        }
    }
    for (u64 p = 3; p <= limit; p += 2) if (spf[p] == p) odd_primes.push_back(p);
}

void factorize_odd_64(u64 n, vector<pair<u64,int>>& out) {
    out.clear();
    if (n <= 1) return;
    n >>= __builtin_ctzll(n);
    vector<u64> st;
    if (n > 1) st.push_back(n);
    vector<u64> ps;
    while (!st.empty()) {
        u64 c = st.back(); st.pop_back();
        if (c <= 1) continue;
        if (c < spf.size()) {
            while (c > 1) { ps.push_back(spf[c]); c /= spf[c]; }
        } else if (is_prime_mr(c)) {
            ps.push_back(c);
        } else {
            u64 d = pollard_brent(c);
            st.push_back(d); st.push_back(c / d);
        }
    }
    sort(ps.begin(), ps.end());
    for (u64 p : ps) {
        if (!out.empty() && out.back().first == p) out.back().second++;
        else out.push_back({p, 1});
    }
}

static bool ipow_safe(u64 p, int e, u64& out) {
    u128 v = 1;
    for (int i = 0; i < e; ++i) {
        v *= p;
        if (v > (u128)1000000000000000000ULL) return false;
    }
    out = (u64)v;
    return true;
}

struct ExactTreeSolver {
    int a;
    u64 nodes = 0;
    u64 open_branches = 0;
    u64 max_depth = 0;
    u64 node_limit = 5000000ULL;
    bool hit_limit = false;
    vector<vector<pair<u64,int>>> sols;

    void dfs(int v2_used, u128 c_num, u128 c_den,
             map<u64,int>& fixed, map<u64,int>& opens, map<u64,int>& req,
             unordered_set<u64>& excl, int depth) {
        if (hit_limit) return;
        if (++nodes > node_limit) { hit_limit = true; open_branches++; return; }
        if ((u64)depth > max_depth) max_depth = depth;

        int v2_rem = (a + 1) - v2_used;
        if (v2_rem < (int)opens.size()) return;
        if (c_num > c_den) return;
        if (c_num == c_den) {
            if (v2_rem == 0 && opens.empty()) {
                bool ok = true;
                for (auto& [p, e] : fixed) {
                    auto it = req.find(p);
                    if (it == req.end() || it->second != e) { ok = false; break; }
                }
                if (ok) {
                    vector<pair<u64,int>> s(fixed.begin(), fixed.end());
                    sols.push_back(s);
                }
            }
            return;
        }
        int free_k = v2_rem - (int)opens.size();
        if (v2_rem == 0) return;

        // Upper bound using exact opens + next free_k distinct available odd primes
        long double ub = (long double)c_num / (long double)c_den;
        for (auto& [p, E] : opens) {
            u64 pe;
            if (ipow_safe(p, E, pe)) ub *= (long double)(pe + 1) / (long double)pe;
            else ub *= 1.0L + 1e-18L;
        }
        u64 first_free_p = 0;
        if (free_k > 0) {
            int got = 0;
            for (u64 p : odd_primes) {
                if (fixed.count(p) || opens.count(p) || excl.count(p)) continue;
                if (first_free_p == 0) first_free_p = p;
                ub *= (long double)(p + 1) / (long double)p;
                if (++got == free_k) break;
            }
            if (got < free_k) { open_branches++; return; }
        }
        if (ub < 1.0L - 1e-13L) return;

        // Select smallest candidate between opens (by p^E) and first_free_p
        u64 best_open_p = 0;
        u64 best_open_val = UINT64_MAX;
        for (auto& [p, E] : opens) {
            u64 pe;
            u64 val = ipow_safe(p, E, pe) ? pe : (UINT64_MAX - 1);
            if (val < best_open_val) { best_open_val = val; best_open_p = p; }
        }

        if (best_open_p != 0 && (free_k == 0 || best_open_val <= first_free_p)) {
            int E = opens[best_open_p];
            u64 pe;
            // Branch 1: Fix best_open_p^E || n
            if (ipow_safe(best_open_p, E, pe)) {
                int w = v2_of(pe + 1);
                if (v2_used + w <= a + 1) {
                    u128 nn = c_num * (pe + 1);
                    u128 nd = c_den * pe;
                    if (nn <= nd) {
                        vector<pair<u64,int>> facs;
                        factorize_odd_64((pe + 1) >> w, facs);
                        bool ok = true;
                        for (auto& [r, vr] : facs) {
                            if (excl.count(r) || r == best_open_p) { ok = false; break; }
                            auto itf = fixed.find(r);
                            if (itf != fixed.end()) {
                                int cur_r = req.count(r) ? req[r] : 0;
                                if (cur_r + vr > itf->second) { ok = false; break; }
                            }
                        }
                        if (ok) {
                            auto nfixed = fixed;
                            auto nopens = opens;
                            auto nreq = req;
                            nopens.erase(best_open_p);
                            nfixed[best_open_p] = E;
                            for (auto& [r, vr] : facs) {
                                int nr = (nreq.count(r) ? nreq[r] : 0) + vr;
                                nreq[r] = nr;
                                if (!nfixed.count(r)) {
                                    if (!nopens.count(r) || nopens[r] < nr) nopens[r] = nr;
                                }
                            }
                            u128 g = gcd128(nn, nd);
                            dfs(v2_used + w, nn / g, nd / g, nfixed, nopens, nreq, excl, depth + 1);
                        }
                    }
                }
            } else {
                open_branches++;
            }
            if (hit_limit) return;
            // Branch 2: Bump opens[best_open_p] = E + 1
            opens[best_open_p] = E + 1;
            dfs(v2_used, c_num, c_den, fixed, opens, req, excl, depth + 1);
            opens[best_open_p] = E;
        } else {
            // Branch on first_free_p: include (opens[p] = 1) vs exclude
            opens[first_free_p] = 1;
            dfs(v2_used, c_num, c_den, fixed, opens, req, excl, depth + 1);
            opens.erase(first_free_p);
            if (hit_limit) return;
            excl.insert(first_free_p);
            dfs(v2_used, c_num, c_den, fixed, opens, req, excl, depth + 1);
            excl.erase(first_free_p);
        }
    }
};

int main(int argc, char** argv) {
    init_primes(200000);
    vector<int> targets = {1, 2, 6, 12, 14, 15, 16, 17, 18};
    if (argc > 1) {
        targets.clear();
        for (int i = 1; i < argc; ++i) targets.push_back(atoi(argv[i]));
    }
    for (int a : targets) {
        ExactTreeSolver S;
        S.a = a;
        S.node_limit = (a >= 18 ? 10000000ULL : 2000000ULL);
        u64 init_odd = (1ULL << a) + 1;
        vector<pair<u64,int>> f0;
        factorize_odd_64(init_odd, f0);
        map<u64,int> fixed, opens, req;
        unordered_set<u64> excl;
        for (auto& [p, e] : f0) {
            req[p] = e;
            opens[p] = e;
        }
        if (a <= 240 && !opens.count(3)) {
            opens[3] = 1; // 3 | n unconditionally proved for a <= 240
        }
        u128 c_num = init_odd, c_den = (u128)1 << (a + 1);
        auto t0 = chrono::steady_clock::now();
        S.dfs(0, c_num, c_den, fixed, opens, req, excl, 0);
        auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
        cout << "a=" << a << " nodes=" << S.nodes << " max_depth=" << S.max_depth
             << " open=" << S.open_branches << " hit_limit=" << S.hit_limit
             << " sols=" << S.sols.size() << " ms=" << ms << endl;
        for (auto& s : S.sols) {
            cout << "  SOL: 2^" << a;
            for (auto& [p, e] : s) cout << " * " << p << "^" << e;
            cout << endl;
        }
    }
    return 0;
}
