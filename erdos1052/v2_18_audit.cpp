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
struct OPP { u64 q; u64 p; int e; int w; };
vector<OPP> opp;

void init_tables(u64 limit) {
    spf.resize(limit + 1);
    iota(spf.begin(), spf.end(), 0);
    for (u64 i = 2; i * i <= limit; ++i) {
        if (spf[i] == i) {
            for (u64 j = i * i; j <= limit; j += i) if (spf[j] == j) spf[j] = (uint32_t)i;
        }
    }
    for (u64 p = 3; p <= limit; p += 2) {
        if (spf[p] == p) {
            u128 val = p;
            int e = 1;
            while (val <= limit) {
                opp.push_back({(u64)val, p, e, v2_of((u64)val + 1)});
                val *= p; e++;
            }
        }
    }
    sort(opp.begin(), opp.end(), [](const OPP& a, const OPP& b){ return a.q < b.q; });
}

void factorize_odd(u64 n, vector<pair<u64,int>>& out) {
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

bool odd_prime_power(u64 q, u64& p_out, int& e_out) {
    if (q < 3 || (q & 1) == 0) return false;
    if (q < spf.size()) {
        u64 p = spf[q], t = q; int e = 0;
        while (t % p == 0) { t /= p; e++; }
        if (t == 1) { p_out = p; e_out = e; return true; }
        return false;
    }
    if (is_prime_mr(q)) { p_out = q; e_out = 1; return true; }
    int max_e = 63 - __builtin_clzll(q);
    for (int e = 2; e <= max_e; ++e) {
        u64 r = (u64)llround(pow((long double)q, 1.0L / e));
        for (long long d = -1; d <= 1; ++d) {
            if ((long long)r + d < 3) continue;
            u64 cand = (u64)((long long)r + d);
            if ((cand & 1) == 0) continue;
            u128 pw = 1;
            for (int i = 0; i < e; ++i) { pw *= cand; if (pw > q) break; }
            if (pw == q && is_prime_mr(cand)) { p_out = cand; e_out = e; return true; }
        }
    }
    return false;
}

struct Solver {
    int a;
    u64 opp_limit;
    u64 nodes = 0;
    u64 open_branches = 0;
    u64 open_by_qmax = 0;
    u64 max_open_qmax = 0;
    u64 node_limit = 5000000ULL;
    bool hit_limit = false;
    vector<vector<pair<u64,int>>> sols;
    unordered_set<u64> used_p;
    vector<pair<u64,int>> chosen;

    void try_step(size_t next_idx, u64 qj, u64 pj, int ej, int wj, int v2_rem,
                  u128 c_num, u128 c_den, const map<u64,int>& req_map, const map<u64,int>& def_map) {
        if (wj > v2_rem || used_p.count(pj)) return;
        auto it_req = req_map.find(pj);
        int req_e = (it_req == req_map.end()) ? 0 : it_req->second;
        if (req_e > ej) return;
        int rem_req = (int)req_map.size() - (it_req != req_map.end() ? 1 : 0);
        if (rem_req > v2_rem - wj) return;
        u128 nn = c_num * (qj + 1);
        u128 nd = c_den * qj;
        if (nn > nd || (v2_rem > wj && nn == nd)) return;

        vector<pair<u64,int>> facs;
        factorize_odd((qj + 1) >> wj, facs);
        int new_reqs = 0;
        for (auto [fp, fe] : facs) {
            if (used_p.count(fp)) {
                auto itd = def_map.find(fp);
                if (itd == def_map.end() || fe > itd->second) return;
            } else if (fp == pj) {
                if (fe > ej - req_e) return;
            } else if (!req_map.count(fp)) {
                new_reqs++;
            }
        }
        if (rem_req + new_reqs > v2_rem - wj) return;

        map<u64,int> nreq = req_map;
        map<u64,int> ndef = def_map;
        if (it_req != req_map.end()) nreq.erase(pj);
        if (ej > req_e) ndef[pj] = ej - req_e;
        for (auto [fp, fe] : facs) {
            if (used_p.count(fp) || fp == pj) {
                int rd = ndef[fp] - fe;
                if (rd == 0) ndef.erase(fp); else ndef[fp] = rd;
            } else {
                nreq[fp] += fe;
            }
        }
        u128 g = gcd128(nn, nd);
        used_p.insert(pj);
        chosen.push_back({pj, ej});
        dfs(next_idx, qj + 1, v2_rem - wj, nn / g, nd / g, nreq, ndef);
        chosen.pop_back();
        used_p.erase(pj);
    }

    void dfs(size_t idx, u64 min_q, int v2_rem, u128 c_num, u128 c_den,
             const map<u64,int>& req_map, const map<u64,int>& def_map) {
        if (hit_limit) return;
        if (++nodes > node_limit) { hit_limit = true; open_branches++; return; }
        if (v2_rem == 0) {
            if (req_map.empty() && def_map.empty() && c_num == c_den) {
                auto s = chosen; sort(s.begin(), s.end());
                sols.push_back(s);
            }
            return;
        }
        if (c_num >= c_den || (int)req_map.size() > v2_rem) return;
        u128 diff = c_den - c_num;
        if (v2_rem == 1) {
            if (c_num % diff == 0) {
                u128 q128 = c_num / diff;
                if (q128 <= UINT64_MAX) {
                    u64 q = (u64)q128;
                    if (q >= min_q && (q & 1) == 1 && v2_of(q + 1) == 1) {
                        u64 p; int e;
                        if (odd_prime_power(q, p, e) && !used_p.count(p)) {
                            if (req_map.empty() || (req_map.size() == 1 && req_map.count(p) && e >= max(1, req_map.at(p)))) {
                                auto it_r = req_map.find(p);
                                int req_e = (it_r == req_map.end()) ? 0 : it_r->second;
                                vector<pair<u64,int>> facs;
                                factorize_odd((q + 1) >> 1, facs);
                                map<u64,int> ndef = def_map;
                                if (e > req_e) ndef[p] = e - req_e;
                                bool ok = true;
                                for (auto [fp, fe] : facs) {
                                    auto itd = ndef.find(fp);
                                    if (itd == ndef.end() || itd->second < fe) { ok = false; break; }
                                    itd->second -= fe;
                                    if (itd->second == 0) ndef.erase(itd);
                                }
                                if (ok && ndef.empty()) {
                                    auto s = chosen; s.push_back({p, e}); sort(s.begin(), s.end());
                                    sols.push_back(s);
                                }
                            }
                        }
                    }
                }
            }
            return;
        }

        long double ub_ld = (long double)c_num / (long double)c_den;
        for (auto [rp, re] : req_map) {
            u128 qrp = 1; int e = max(1, re);
            for (int i = 0; i < e; ++i) qrp *= rp;
            while (qrp < min_q) qrp *= rp;
            ub_ld *= (long double)(qrp + 1) / (long double)qrp;
        }
        while (idx < opp.size() && opp[idx].q < min_q) idx++;
        int free_slots = v2_rem - (int)req_map.size();
        if (free_slots > 0) {
            int rem_need = free_slots;
            unordered_set<u64> seen_tmp;
            for (size_t j = idx; j < opp.size() && rem_need > 0; ++j) {
                u64 pj = opp[j].p;
                if (used_p.count(pj) || req_map.count(pj) || seen_tmp.count(pj)) continue;
                seen_tmp.insert(pj);
                ub_ld *= (long double)(opp[j].q + 1) / (long double)opp[j].q;
                rem_need--;
            }
            if (rem_need > 0) { open_branches++; return; }
        }
        if (ub_ld < 1.0L - 1e-13L) return;

        long double ratio = (long double)c_den / (long double)c_num;
        long double r_root = powl(ratio, 1.0L / v2_rem);
        if (r_root <= 1.0L) return;
        u64 q_max = (u64)(1.0L / (r_root - 1.0L)) + 6;
        if (q_max < min_q) return;

        u64 q_max_free = 0;
        if (free_slots > 0) {
            long double req_ub = (long double)c_num / (long double)c_den;
            for (auto [rp, re] : req_map) {
                u128 qrp = 1; int e = max(1, re);
                for (int i = 0; i < e; ++i) qrp *= rp;
                while (qrp < min_q) qrp *= rp;
                req_ub *= (long double)(qrp + 1) / (long double)qrp;
            }
            if (req_ub >= 1.0L - 1e-14L) q_max_free = q_max;
            else {
                long double r_free = powl(1.0L / req_ub, 1.0L / free_slots);
                q_max_free = min(q_max, (u64)(1.0L / (r_free - 1.0L)) + 6);
            }
        }
        if (free_slots > 0 && q_max_free > opp_limit) {
            open_branches++;
            open_by_qmax++;
            if (q_max_free > max_open_qmax) max_open_qmax = q_max_free;
            return;
        }

        vector<OPP> req_cands;
        for (auto [rp, re] : req_map) {
            int e = max(1, re);
            u128 pw = 1;
            for (int i = 0; i < e; ++i) pw *= rp;
            while (pw < min_q) { pw *= rp; e++; }
            int max_w = v2_rem - ((int)req_map.size() - 1);
            while (pw <= q_max) {
                int wv = v2_of((u64)pw + 1);
                if (wv <= max_w) req_cands.push_back({(u64)pw, rp, e, wv});
                if (pw > q_max / rp) break;
                pw *= rp; e++;
            }
        }
        sort(req_cands.begin(), req_cands.end(), [](const OPP& x, const OPP& y){ return x.q < y.q; });

        size_t ri = 0, ji = idx;
        while (ri < req_cands.size() || (free_slots > 0 && ji < opp.size() && opp[ji].q <= q_max_free)) {
            bool take_req = false;
            if (ri < req_cands.size()) {
                if (!(free_slots > 0 && ji < opp.size() && opp[ji].q <= q_max_free)) take_req = true;
                else if (req_cands[ri].q <= opp[ji].q) take_req = true;
            }
            if (take_req) {
                auto c = req_cands[ri++];
                while (ji < opp.size() && opp[ji].q <= c.q) ji++;
                try_step(ji, c.q, c.p, c.e, c.w, v2_rem, c_num, c_den, req_map, def_map);
            } else {
                auto c = opp[ji++];
                if (req_map.count(c.p)) continue;
                try_step(ji, c.q, c.p, c.e, c.w, v2_rem, c_num, c_den, req_map, def_map);
            }
            if (hit_limit) return;
        }
    }
};

int main() {
    u64 lim = 2500000;
    init_tables(lim);
    for (int a : {1, 2, 6, 15, 17, 18}) {
        Solver S; S.a = a; S.opp_limit = lim;
        S.node_limit = (a == 18 ? 3000000ULL : 2000000ULL);
        u64 init_odd = (1ULL << a) + 1;
        vector<pair<u64,int>> f0;
        factorize_odd(init_odd, f0);
        map<u64,int> req_init;
        for (auto [p, e] : f0) req_init[p] = e;
        if (!req_init.count(3)) req_init[3] = 0;
        u128 c_num = init_odd, c_den = (u128)1 << (a + 1);
        auto t0 = chrono::steady_clock::now();
        S.dfs(0, 3, a + 1, c_num, c_den, req_init, {});
        auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
        cout << "a=" << a << " nodes=" << S.nodes << " open=" << S.open_branches
             << " open_qmax=" << S.open_by_qmax << " max_open_qmax=" << S.max_open_qmax
             << " hit_limit=" << S.hit_limit << " sols=" << S.sols.size() << " ms=" << ms << endl;
        for (auto& s : S.sols) {
            cout << "  SOL: 2^" << a;
            for (auto [p, e] : s) cout << " * " << p << "^" << e;
            cout << endl;
        }
    }
    return 0;
}
