#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

static u128 gcd_u128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

static u64 isqrt64(u64 x) {
    u64 r = (u64)sqrtl((long double)x);
    while ((u128)(r + 1) * (r + 1) <= x) r++;
    while ((u128)r * r > x) r--;
    return r;
}

static u64 icbrt64(u64 x) {
    u64 r = (u64)cbrtl((long double)x);
    while ((u128)(r + 1) * (r + 1) * (r + 1) <= x) r++;
    while ((u128)r * r * r > x) r--;
    return r;
}

// Fast Meissel-Lehmer prime counting function pi(x)
namespace Lehmer {
    const int MAX_SIEVE = 5000000; // 5e6 -> supports exact pi(x) up to (5e6)^2 = 2.5e13
    const int PHI_N = 100;
    const int PHI_M = 100000;
    vector<int> primes;
    vector<int> pi_tbl;
    int phi_dp[PHI_N][PHI_M];

    void init() {
        vector<uint8_t> comp(MAX_SIEVE + 1, 0);
        pi_tbl.assign(MAX_SIEVE + 1, 0);
        int cnt = 0;
        for (int i = 2; i <= MAX_SIEVE; ++i) {
            if (!comp[i]) {
                primes.push_back(i);
                cnt++;
                if ((u64)i * i <= MAX_SIEVE) {
                    for (int j = i * i; j <= MAX_SIEVE; j += i) comp[j] = 1;
                }
            }
            pi_tbl[i] = cnt;
        }
        for (int m = 0; m < PHI_M; ++m) phi_dp[0][m] = m;
        for (int n = 1; n < PHI_N; ++n) {
            int p = primes[n - 1];
            for (int m = 0; m < PHI_M; ++m) {
                phi_dp[n][m] = phi_dp[n - 1][m] - phi_dp[n - 1][m / p];
            }
        }
    }

    u64 phi(u64 x, int a) {
        if (a == 0) return x;
        if (a < PHI_N && x < PHI_M) return (u64)phi_dp[a][x];
        if (x <= (u64)primes[a - 1]) return 1;
        if (x <= MAX_SIEVE && (u64)primes[a - 1] * primes[a - 1] >= x) {
            return (u64)(pi_tbl[x] - a + 1);
        }
        return phi(x, a - 1) - phi(x / primes[a - 1], a - 1);
    }

    u64 pi(u64 x) {
        if (x <= MAX_SIEVE) return (u64)pi_tbl[x];
        int a = (int)pi(isqrt64(isqrt64(x)));
        int b = (int)pi(isqrt64(x));
        int c = (int)pi(icbrt64(x));
        u64 sum = phi(x, a) + (u64)(b + a - 2) * (u64)(b - a + 1) / 2;
        for (int i = a + 1; i <= b; ++i) {
            u64 w = x / primes[i - 1];
            sum -= pi(w);
            if (i <= c) {
                int lim = (int)pi(isqrt64(w));
                for (int j = i; j <= lim; ++j) {
                    sum -= pi(w / primes[j - 1]) - (u64)(j - 1);
                }
            }
        }
        return sum;
    }

    // Exact prime-power counting function Pi_pp(x) = sum_{m >= 1} pi(floor(x^{1/m}))
    u64 pi_pp(u64 x) {
        if (x < 2) return 0;
        u64 res = pi(x);
        // m = 2
        res += pi(isqrt64(x));
        // m >= 3
        for (int m = 3; m <= 63; ++m) {
            u64 r = (u64)powl((long double)x, 1.0L / m);
            auto ipow_le = [&](u64 b) -> bool {
                u128 v = 1;
                for (int i = 0; i < m; ++i) {
                    v *= b;
                    if (v > x) return false;
                }
                return true;
            };
            while (ipow_le(r + 1)) r++;
            while (r > 0 && !ipow_le(r)) r--;
            if (r < 2) break;
            res += pi(r);
        }
        return res;
    }
}

struct PP { u64 q; uint32_t p; };
vector<PP> pps;
vector<u64> qlist;

void build_pps(u64 limit) {
    vector<uint8_t> is_comp(limit + 1, 0);
    for (u64 i = 2; i * i <= limit; ++i) {
        if (!is_comp[i]) {
            for (u64 j = i * i; j <= limit; j += i) is_comp[j] = 1;
        }
    }
    for (u64 p = 2; p <= limit; ++p) {
        if (!is_comp[p]) {
            u128 pe = p;
            while (pe <= limit) {
                pps.push_back({(u64)pe, (uint32_t)p});
                pe *= p;
            }
        }
    }
    sort(pps.begin(), pps.end(), [](const PP& a, const PP& b){ return a.q < b.q; });
    qlist.resize(pps.size());
    for (size_t i = 0; i < pps.size(); ++i) qlist[i] = pps[i].q;
}

static bool ipow_ge(u128 num_a, u128 den_b, u64 q, int rem) {
    u128 lhs = num_a, rhs = 2 * den_b;
    for (int i = 0; i < rem; ++i) {
        if (lhs > ((~(u128)0) / (q + 1)) || rhs > ((~(u128)0) / q)) {
            long double ld_l = (long double)lhs * powl((long double)(q + 1), rem - i);
            long double ld_r = (long double)rhs * powl((long double)q, rem - i);
            return ld_l >= ld_r * (1.0L - 1e-16L);
        }
        lhs *= (q + 1);
        rhs *= q;
    }
    return lhs >= rhs;
}

// Fast Miller-Rabin for 64-bit UPN check on large q_hi
static u64 mulmod(u64 a, u64 b, u64 m) { return (u128)a * b % m; }
static u64 powmod(u64 a, u64 d, u64 m) {
    u64 r = 1;
    while (d) { if (d & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); d >>= 1; }
    return r;
}
static bool is_prime_64(u64 n) {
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
static bool is_prime_power_64(u64 q, u64& base_p) {
    if (q < 2) return false;
    if (is_prime_64(q)) { base_p = q; return true; }
    for (int m = 2; m <= 63; ++m) {
        u64 r = (u64)llround(powl((long double)q, 1.0L / m));
        for (long long d = -1; d <= 1; ++d) {
            if ((long long)r + d < 2) continue;
            u64 b = (u64)((long long)r + d);
            u128 pw = 1;
            for (int i = 0; i < m; ++i) { pw *= b; if (pw > q) break; }
            if (pw == q && is_prime_64(b)) { base_p = b; return true; }
        }
    }
    return false;
}

struct Stats {
    u128 total = 0;
    u64 upns = 0;
    u64 prefixes = 0;
    u64 max_q_hi = 0;
    u64 lehmer_calls = 0;
    u64 prefix_ovf = 0;
};

u64 used_primes[16];
int used_cnt = 0;

inline bool is_used(u64 p) {
    for (int i = 0; i < used_cnt; ++i) if (used_primes[i] == p) return true;
    return false;
}

unordered_map<u64, u64> pi_pp_cache;
u64 cached_pi_pp(u64 x) {
    auto it = pi_pp_cache.find(x);
    if (it != pi_pp_cache.end()) return it->second;
    u64 v = Lehmer::pi_pp(x);
    pi_pp_cache[x] = v;
    return v;
}

void dfs(size_t idx, int rem, u128 A, u128 B, Stats& st, u64 pp_limit) {
    if (A >= 2 * B) return;
    if (rem == 1) {
        st.prefixes++;
        u128 diff = 2 * B - A;
        u128 q_hi_128 = A / diff;
        if (q_hi_128 > (u128)UINT64_MAX) { st.prefix_ovf++; return; }
        u64 q_hi = (u64)q_hi_128;
        if (q_hi > st.max_q_hi) st.max_q_hi = q_hi;
        if (idx >= pps.size() || q_hi < qlist[idx]) return;

        u64 cnt = 0;
        if (q_hi <= pp_limit) {
            size_t end_i = upper_bound(qlist.begin() + idx, qlist.end(), q_hi) - qlist.begin();
            cnt = end_i - idx;
        } else {
            st.lehmer_calls++;
            // Number of prime powers in [qlist[idx], q_hi] = Pi_pp(q_hi) - idx
            // Because qlist[0..idx-1] are ALL prime powers < qlist[idx]!
            u64 total_up_to_qhi = cached_pi_pp(q_hi);
            cnt = total_up_to_qhi - (u64)idx;
        }
        for (int i = 0; i < used_cnt; ++i) {
            u64 p = used_primes[i];
            u128 pe = p;
            while (pe <= q_hi) {
                if (pe >= qlist[idx]) cnt--;
                pe *= p;
            }
        }
        st.total += cnt;
        if (A % diff == 0 && q_hi >= qlist[idx]) {
            u64 bp = 0;
            if (is_prime_power_64(q_hi, bp) && !is_used(bp)) {
                st.upns++;
            }
        }
        return;
    }

    u128 ua = A, ub = B;
    int got = 0;
    for (size_t j = idx; j < pps.size() && got < rem; ++j) {
        if (is_used(pps[j].p)) continue;
        u64 qj = pps[j].q;
        if (ua > ((~(u128)0) / (qj + 1)) || ub > ((~(u128)0) / qj)) {
            long double la = (long double)ua, lb = (long double)ub;
            for (size_t jj = j; jj < pps.size() && got < rem; ++jj) {
                if (is_used(pps[jj].p)) continue;
                la *= (long double)(pps[jj].q + 1);
                lb *= (long double)pps[jj].q;
                got++;
            }
            if (got < rem || la < 2.0L * lb * (1.0L - 1e-15L)) return;
            goto pass_ub;
        }
        ua *= (qj + 1);
        ub *= qj;
        got++;
    }
    if (got < rem || ua < 2 * ub) return;
pass_ub:
    long double ratio = (2.0L * (long double)B) / (long double)A;
    long double root = powl(ratio, 1.0L / rem);
    u64 q_max = (root <= 1.0L) ? 0 : (u64)(1.0L / (root - 1.0L)) + 4;
    while (q_max >= 2 && !ipow_ge(A, B, q_max, rem)) q_max--;
    if (idx >= pps.size() || q_max < qlist[idx]) return;
    if (q_max > pp_limit) {
        st.prefix_ovf++;
        return;
    }
    size_t end_i = upper_bound(qlist.begin() + idx, qlist.end(), q_max) - qlist.begin();
    for (size_t j = idx; j < end_i; ++j) {
        uint32_t pj = pps[j].p;
        if (is_used(pj)) continue;
        u64 qj = pps[j].q;
        u128 an = A * (qj + 1);
        u128 bn = B * qj;
        if (an >= 2 * bn) continue;
        u128 g = gcd_u128(an, bn);
        used_primes[used_cnt++] = pj;
        dfs(j + 1, rem - 1, an / g, bn / g, st, pp_limit);
        used_cnt--;
    }
}

void print_u128(u128 v) {
    if (v == 0) { cout << "0"; return; }
    string s;
    while (v > 0) { s.push_back('0' + (int)(v % 10)); v /= 10; }
    reverse(s.begin(), s.end());
    cout << s;
}

int main() {
    auto t_init = chrono::steady_clock::now();
    Lehmer::init();
    u64 limit = 5000000;
    build_pps(limit);
    // Self-check Lehmer::pi against known exact values:
    // pi(10^6)=78498, pi(10^7)=664579, pi(10^8)=5761455, pi(10^9)=50847534, pi(10^10)=455052511
    u64 p6 = Lehmer::pi(1000000ULL);
    u64 p7 = Lehmer::pi(10000000ULL);
    u64 p8 = Lehmer::pi(100000000ULL);
    u64 p9 = Lehmer::pi(1000000000ULL);
    u64 p10 = Lehmer::pi(10000000000ULL);
    cout << "lehmer_check pi(1e6..1e10)=" << p6 << "," << p7 << "," << p8 << "," << p9 << "," << p10 << endl;
    if (p6 != 78498 || p7 != 664579 || p8 != 5761455 || p9 != 50847534 || p10 != 455052511) {
        cerr << "LEHMER SELF-CHECK FAILED!" << endl;
        return 1;
    }
    // Also cross-check Pi_pp(5000000) == pps.size()
    u64 pp5m = Lehmer::pi_pp(limit);
    cout << "pi_pp(5e6)=" << pp5m << " pps.size()=" << pps.size() << endl;
    if (pp5m != pps.size()) {
        cerr << "PI_PP SELF-CHECK FAILED!" << endl;
        return 1;
    }
    auto init_ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t_init).count();
    cout << "init_ms=" << init_ms << endl;

    for (int k = 1; k <= 7; ++k) {
        Stats st;
        auto t0 = chrono::steady_clock::now();
        if (k >= 2) dfs(0, k, 1, 1, st, limit);
        auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
        cout << "k=" << k << " P_unit="; print_u128(st.total);
        cout << " upns=" << st.upns << " abund="; print_u128(st.total - st.upns);
        cout << " prefixes=" << st.prefixes << " max_q_hi=" << st.max_q_hi
             << " lehmer_calls=" << st.lehmer_calls << " prefix_ovf=" << st.prefix_ovf
             << " ms=" << ms << endl;
    }
    return 0;
}
