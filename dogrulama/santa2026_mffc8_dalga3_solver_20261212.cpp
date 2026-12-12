// SPDX-License-Identifier: MIT
// AlpLab KONU-4-ONCU-ARGE-VITRIN | IS-SANTA-01 Dalga-3 | 2026-12-12
// Account: fsporkulubu9@gmail.com | Package: KOMUTAN-DALGA-20261212-10-fsporkulubu9
// MFFC>=8 Priority 1-Output <=7-Op Mont64 Pollard-Rho MITM + 1-Node-Pinned 7->6 Sub-Cone Reduction
// + 18.0s Steady-Clock-Capped 2-Output Pair-MFFC MITM + Atomic-MFFC Spill-Free <=48-Reg Scheduler.
// Strictly zero ASCII-36 bytes.

#include <algorithm>
#include <atomic>
#include <bitset>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using i64 = int64_t;
using u64 = uint64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int YAZMAC = 48;
static constexpr int MAX_DAG = 512;
using BitSet = bitset<MAX_DAG>;

struct DagNode {
    i64 val;
    char op;
    int a;
    int b;
};

struct ProgStep {
    char op;
    int ra, rb, rd;
};

static inline bool eval_op(char op, i64 a, i64 b, i64 sinir, i64& out) {
    if (a < 1 || b < 1) return false;
    if (op == '+') {
        i128 r = (i128)a + b;
        if (r > sinir) return false;
        out = (i64)r;
        return true;
    }
    if (op == '-') {
        if (a <= b) return false;
        out = a - b;
        return out <= sinir;
    }
    if (op == '*') {
        i128 r = (i128)a * b;
        if (r < 1 || r > sinir) return false;
        out = (i64)r;
        return true;
    }
    if (op == '/') {
        if (a % b != 0) return false;
        out = a / b;
        return out >= 1 && out <= sinir;
    }
    return false;
}

static inline void add_inv(i64 T, i64 Y, i64 sinir, vector<i64>& req) {
    if (Y < 1 || T < 1) return;
    if (T > Y) req.push_back(T - Y);
    if ((i128)T + Y <= sinir) req.push_back(T + Y);
    if (Y > T) req.push_back(Y - T);
    if (T % Y == 0) req.push_back(T / Y);
    if ((i128)T * Y <= sinir) req.push_back(T * Y);
    if (Y % T == 0) {
        i64 x = Y / T;
        if (x >= 1 && Y / x == T) req.push_back(x);
    }
}

static inline u64 splitmix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline i64 exact_isqrt(i64 val) {
    if (val <= 0) return -1;
    i64 sq = (i64)round(sqrt((long double)val));
    while (sq > 0 && (i128)sq * sq > val) --sq;
    while ((i128)(sq + 1) * (sq + 1) <= val) ++sq;
    return ((i128)sq * sq == val) ? sq : -1;
}

// Stack-resident open-addressed hash map for O(1) zero-heap KBN derivation lookups
struct FlatMap {
    static constexpr int CAP = 1024;
    static constexpr int MASK = CAP - 1;
    i64 keys[CAP];
    int vals[CAP];
    void clear() { memset(keys, 0, sizeof(keys)); }
    inline void put(i64 k, int v) {
        uint32_t h = (uint32_t)splitmix64((u64)k) & MASK;
        while (keys[h] != 0 && keys[h] != k) h = (h + 1) & MASK;
        keys[h] = k;
        vals[h] = v;
    }
    inline int get(i64 k) const {
        if (k <= 0) return -1;
        uint32_t h = (uint32_t)splitmix64((u64)k) & MASK;
        while (keys[h] != 0) {
            if (keys[h] == k) return vals[h];
            h = (h + 1) & MASK;
        }
        return -1;
    }
};

// 64-bit Montgomery multiplication + deterministic Miller-Rabin + Brent-Pollard Rho
struct Mont64 {
    u64 n, n_inv, r2;
    explicit Mont64(u64 mod) : n(mod) {
        u64 inv = mod;
        for (int i = 0; i < 5; ++i) inv *= 2 - mod * inv;
        n_inv = ~inv + 1;
        r2 = (u64)(((u128)1 << 64) % mod);
        r2 = (u64)((u128)r2 * r2 % mod);
    }
    inline u64 reduce(u128 t) const {
        u64 m = (u64)t * n_inv;
        u64 u = (u64)((t + (u128)m * n) >> 64);
        return u >= n ? u - n : u;
    }
    inline u64 mul(u64 a, u64 b) const { return reduce((u128)a * b); }
    inline u64 to_mont(u64 a) const { return reduce((u128)(a % n) * r2); }
    inline u64 add(u64 a, u64 b) const { u64 s = a + b; return s >= n ? s - n : s; }
};

static u64 gcd64(u64 a, u64 b) {
    if (!a) return b;
    if (!b) return a;
    int shift = __builtin_ctzll(a | b);
    a >>= __builtin_ctzll(a);
    do {
        b >>= __builtin_ctzll(b);
        if (a > b) swap(a, b);
        b -= a;
    } while (b);
    return a << shift;
}

static bool is_prime64(u64 n) {
    if (n < 2) return false;
    if (!(n & 1)) return n == 2;
    if (n % 3 == 0) return n == 3;
    if (n % 5 == 0) return n == 5;
    Mont64 M(n);
    u64 one = M.reduce(M.r2), nm1 = M.to_mont(n - 1);
    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 base = M.to_mont(a), x = one, e = d;
        while (e) {
            if (e & 1) x = M.mul(x, base);
            base = M.mul(base, base);
            e >>= 1;
        }
        if (x == one || x == nm1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = M.mul(x, x);
            if (x == nm1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static u64 pollard_rho_mont(u64 n) {
    if (!(n & 1)) return 2;
    Mont64 M(n);
    u64 one = M.reduce(M.r2);
    for (u64 c_raw = 1; ; ++c_raw) {
        u64 c = M.to_mont(c_raw), x = M.to_mont(2), y = x, d = 1, q = one, xs = x;
        const u64 step = 128;
        auto f = [&](u64 v) { return M.add(M.mul(v, v), c); };
        for (u64 r = 1; d == 1; r <<= 1) {
            x = y;
            for (u64 i = 0; i < r; ++i) y = f(y);
            for (u64 k = 0; k < r && d == 1; k += step) {
                xs = y;
                u64 lim = min(step, r - k);
                for (u64 i = 0; i < lim; ++i) {
                    y = f(y);
                    q = M.mul(q, x > y ? x - y : y - x);
                }
                d = gcd64(M.reduce(q), n);
            }
        }
        if (d == n) {
            do {
                xs = f(xs);
                d = gcd64(M.reduce(x > xs ? x - xs : xs - x), n);
            } while (d == 1);
        }
        if (d != n) return d;
    }
}

static constexpr u64 SMALL_P[] = {
    2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
    211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,
    313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,
    443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,
    587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,
    719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,
    859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997
};

static void factor_rec(u64 n, vector<u64>& pf) {
    if (n <= 1) return;
    if (is_prime64(n)) { pf.push_back(n); return; }
    u64 d = pollard_rho_mont(n);
    factor_rec(d, pf);
    factor_rec(n / d, pf);
}

// Zero-heap-contention thread-reusable divisor generator
static void get_divisors_buf(u64 n, vector<u64>& pf, vector<u64>& divs, bool skip_prime = false) {
    pf.clear();
    divs.clear();
    if (n == 0) return;
    for (u64 p : SMALL_P) {
        if (p * p > n) break;
        while (n % p == 0) { pf.push_back(p); n /= p; }
    }
    if (n > 1) {
        if (skip_prime && pf.empty() && is_prime64(n)) return;
        factor_rec(n, pf);
    }
    if (skip_prime && pf.size() <= 1) return;
    sort(pf.begin(), pf.end());
    divs.push_back(1);
    for (size_t i = 0; i < pf.size(); ) {
        size_t j = i;
        while (j < pf.size() && pf[j] == pf[i]) ++j;
        size_t sz = divs.size();
        u64 cur = 1;
        for (size_t e = 0; e < j - i; ++e) {
            cur *= pf[i];
            for (size_t k = 0; k < sz; ++k) divs.push_back(divs[k] * cur);
        }
        i = j;
    }
}

struct P1Entry {
    i64 val;
    char op;
    int a, b;
    bool operator<(const P1Entry& o) const { return val < o.val; }
};

static inline const P1Entry* find_p1(const vector<P1Entry>& p1_vec, i64 val) {
    if (val < 1) return nullptr;
    auto it = lower_bound(p1_vec.begin(), p1_vec.end(), P1Entry{val, '+', 0, 0});
    if (it != p1_vec.end() && it->val == val) return &(*it);
    return nullptr;
}

struct Solver {
    int ns = 0;
    int nregs = YAZMAC;
    i64 sinir = 0;
    vector<i64> bas;
    unordered_set<i64> hedef;

    void build_ancestors(const vector<DagNode>& nodes, vector<BitSet>& anc) const {
        int n = (int)nodes.size();
        anc.assign(n, BitSet());
        for (int i = 0; i < n; ++i) anc[i].set(i);
        for (int i = ns; i < n; ++i) {
            anc[i] |= anc[nodes[i].a];
            anc[i] |= anc[nodes[i].b];
        }
    }

    vector<int> unique_target_nodes(const vector<DagNode>& nodes) const {
        int n = (int)nodes.size();
        vector<int> t_nodes;
        unordered_set<i64> seen_t;
        for (int i = ns; i < n; ++i) {
            if (hedef.count(nodes[i].val) && seen_t.insert(nodes[i].val).second) {
                t_nodes.push_back(i);
            }
        }
        return t_nodes;
    }

    vector<DagNode> dce_prune(const vector<DagNode>& nodes) const {
        int n = (int)nodes.size();
        vector<char> needed(n, 0);
        for (int i = 0; i < ns; ++i) needed[i] = 1;
        unordered_set<i64> seen_t;
        for (int i = ns; i < n; ++i) {
            if (hedef.count(nodes[i].val) && seen_t.insert(nodes[i].val).second) needed[i] = 1;
        }
        for (int i = n - 1; i >= ns; --i) {
            if (needed[i]) {
                if (nodes[i].a >= 0 && nodes[i].a < n) needed[nodes[i].a] = 1;
                if (nodes[i].b >= 0 && nodes[i].b < n) needed[nodes[i].b] = 1;
            }
        }
        vector<int> remap(n, -1);
        vector<DagNode> out;
        out.reserve(n);
        for (int i = 0; i < n; ++i) {
            if (!needed[i]) continue;
            remap[i] = (int)out.size();
            if (i < ns) out.push_back({nodes[i].val, 'S', -1, -1});
            else out.push_back({nodes[i].val, nodes[i].op, remap[nodes[i].a], remap[nodes[i].b]});
        }
        return out;
    }

    // =========================================================================
    // ENGINE S: Spill-Free Register-Aware Explicit-DAG Scheduler (16 Policies)
    // =========================================================================
    bool allocate_registers_ex(const vector<DagNode>& nodes, vector<ProgStep>& prog, int& min_free_out) const {
        int n = (int)nodes.size();
        min_free_out = 0;
        for (int i = ns; i < n; ++i) {
            if (nodes[i].a < 0 || nodes[i].a >= i || nodes[i].b < 0 || nodes[i].b >= i) return false;
            i64 vc = 0;
            if (!eval_op(nodes[i].op, nodes[nodes[i].a].val, nodes[nodes[i].b].val, sinir, vc) || vc != nodes[i].val) return false;
        }
        vector<int> son(n, -1);
        for (int t = ns; t < n; ++t) {
            son[nodes[t].a] = max(son[nodes[t].a], t);
            son[nodes[t].b] = max(son[nodes[t].b], t);
        }
        vector<int> yer(n, -1), bos;
        bos.reserve(nregs);
        for (int r = nregs - 1; r >= ns; --r) bos.push_back(r);
        for (int i = 0; i < ns; ++i) {
            yer[i] = i;
            if (son[i] < ns) bos.push_back(i);
        }
        min_free_out = (int)bos.size();
        prog.clear();
        prog.reserve(n - ns);
        for (int t = ns; t < n; ++t) {
            int ia = nodes[t].a, ib = nodes[t].b;
            int ra = yer[ia], rb = yer[ib];
            if (son[ia] == t) bos.push_back(ra);
            if (ib != ia && son[ib] == t) bos.push_back(rb);
            if (bos.empty()) { min_free_out = 0; return false; }
            min_free_out = min(min_free_out, (int)bos.size());
            int rd = bos.back();
            bos.pop_back();
            yer[t] = rd;
            prog.push_back({nodes[t].op, ra, rb, rd});
            if (son[t] <= t) bos.push_back(rd);
        }
        unordered_set<i64> rem = hedef;
        for (int t = ns; t < n; ++t) rem.erase(nodes[t].val);
        return rem.empty();
    }

    bool allocate_registers(const vector<DagNode>& nodes, vector<ProgStep>& prog) const {
        int mf = 0;
        return allocate_registers_ex(nodes, prog, mf);
    }

    bool schedule_and_allocate(const vector<DagNode>& raw_dag, vector<DagNode>& scheduled, vector<ProgStep>& prog) const {
        if (allocate_registers(raw_dag, prog)) { scheduled = raw_dag; return true; }
        int n = (int)raw_dag.size();
        if (n > MAX_DAG) return false;

        vector<int> base_indeg(n, 0), base_out(n, 0);
        vector<vector<int>> children(n);
        for (int i = ns; i < n; ++i) {
            int a = raw_dag[i].a, b = raw_dag[i].b;
            if (a < 0 || a >= n || b < 0 || b >= n || a == i || b == i) return false;
            children[a].push_back(i); base_out[a]++; base_indeg[i]++;
            if (b != a) { children[b].push_back(i); base_out[b]++; base_indeg[i]++; }
        }

        vector<int> q_ind = base_indeg, topo;
        topo.reserve(n);
        for (int i = 0; i < ns; ++i) topo.push_back(i);
        for (int i = ns; i < n; ++i) if (q_ind[i] == 0) topo.push_back(i);
        for (size_t qi = 0; qi < topo.size(); ++qi) {
            int u = topo[qi];
            for (int ch : children[u]) if (--q_ind[ch] == 0) topo.push_back(ch);
        }
        if ((int)topo.size() != n) return false;

        vector<int> su(n, 1);
        for (int ti = (int)topo.size() - 1; ti >= ns; --ti) {
            int u = topo[ti];
            int a = raw_dag[u].a, b = raw_dag[u].b;
            int sa = su[a], sb = su[b];
            su[u] = (sa == sb) ? (sa + 1) : max(sa, sb);
        }

        auto eval_order_peak = [&](const vector<int>& ord, int& out_peak, int& out_cnt, int& out_tp) {
            int pos_arr[MAX_DAG];
            int son_arr[MAX_DAG];
            char alive_arr[MAX_DAG];
            for (int i = 0; i < n; ++i) { pos_arr[ord[i]] = i; son_arr[i] = -1; alive_arr[i] = 0; }
            for (int idx = ns; idx < n; ++idx) {
                int u = ord[idx];
                int pa = pos_arr[raw_dag[u].a], pb = pos_arr[raw_dag[u].b];
                if (idx > son_arr[pa]) son_arr[pa] = idx;
                if (idx > son_arr[pb]) son_arr[pb] = idx;
            }
            int live = 0;
            for (int i = 0; i < ns; ++i) {
                if (son_arr[i] >= ns) { alive_arr[i] = 1; live++; }
            }
            int peak = live, cnt = 0, tp = ns;
            for (int idx = ns; idx < n; ++idx) {
                int u = ord[idx];
                int pa = pos_arr[raw_dag[u].a], pb = pos_arr[raw_dag[u].b];
                if (alive_arr[pa] && son_arr[pa] == idx) { alive_arr[pa] = 0; live--; }
                if (pb != pa && alive_arr[pb] && son_arr[pb] == idx) { alive_arr[pb] = 0; live--; }
                int used = live + 1;
                if (used > peak) { peak = used; cnt = 1; tp = idx; }
                else if (used == peak) { cnt++; }
                if (son_arr[idx] > idx) { alive_arr[idx] = 1; live++; }
            }
            out_peak = peak; out_cnt = cnt; out_tp = tp;
        };

        auto materialize_order = [&](const vector<int>& ord) -> bool {
            vector<int> remap(n, -1);
            scheduled.clear();
            scheduled.reserve(n);
            for (int idx = 0; idx < n; ++idx) {
                int old_i = ord[idx];
                remap[old_i] = idx;
                if (idx < ns) scheduled.push_back({raw_dag[old_i].val, 'S', -1, -1});
                else scheduled.push_back({raw_dag[old_i].val, raw_dag[old_i].op, remap[raw_dag[old_i].a], remap[raw_dag[old_i].b]});
            }
            auto pruned = dce_prune(scheduled);
            if (allocate_registers(pruned, prog)) {
                scheduled = move(pruned);
                return true;
            }
            return false;
        };

        vector<int> best_seed_ord = topo;
        int best_seed_p = 9999, best_seed_c = 9999, dummy_tp = ns;
        eval_order_peak(topo, best_seed_p, best_seed_c, dummy_tp);
        if (best_seed_p <= nregs && materialize_order(topo)) return true;

        bool natural_topo = true;
        for (int i = ns; i < n; ++i) {
            if (raw_dag[i].a >= i || raw_dag[i].b >= i) { natural_topo = false; break; }
        }
        vector<int> base_seq(n);
        if (natural_topo) {
            for (int i = 0; i < n; ++i) base_seq[i] = i;
            int npk, ncnt, ntp;
            eval_order_peak(base_seq, npk, ncnt, ntp);
            if (npk <= nregs && materialize_order(base_seq)) return true;
            if (make_pair(npk, ncnt) < make_pair(best_seed_p, best_seed_c)) {
                best_seed_p = npk; best_seed_c = ncnt; best_seed_ord = base_seq;
            }
        } else {
            base_seq = topo;
        }

        vector<vector<int>> sa_seeds;
        sa_seeds.push_back(base_seq);

        for (int tail_k : {5, 6, 7, 8, 9, 11, 14}) {
            if (n - ns > tail_k) {
                vector<int> sp_ord;
                sp_ord.reserve(n);
                int cut = n - tail_k;
                vector<int> pos_sp(n, -1);
                for (int ti = 0; ti < n; ++ti) {
                    int u = base_seq[ti];
                    if (u < cut) {
                        pos_sp[u] = (int)sp_ord.size();
                        sp_ord.push_back(u);
                    }
                }
                bool ok_sp = true;
                for (int ti = 0; ti < n; ++ti) {
                    int u = base_seq[ti];
                    if (u >= cut) {
                        int pa = pos_sp[raw_dag[u].a], pb = pos_sp[raw_dag[u].b];
                        if (pa < 0 || pb < 0) { ok_sp = false; break; }
                        int ins = max(pa, pb) + 1;
                        sp_ord.insert(sp_ord.begin() + ins, u);
                        for (int k = 0; k < (int)sp_ord.size(); ++k) pos_sp[sp_ord[k]] = k;
                    }
                }
                if (ok_sp && (int)sp_ord.size() == n) {
                    int spk, scnt, stp;
                    eval_order_peak(sp_ord, spk, scnt, stp);
                    if (spk <= nregs && materialize_order(sp_ord)) return true;
                    if (make_pair(spk, scnt) < make_pair(best_seed_p, best_seed_c)) {
                        best_seed_p = spk; best_seed_c = scnt; best_seed_ord = sp_ord;
                    }
                    sa_seeds.push_back(move(sp_ord));
                }
            }
        }

        for (int pol = 0; pol < 16; ++pol) {
            vector<int> indeg = base_indeg, out_rem = base_out, placed_at(n, 0);
            vector<int> order, ready;
            order.reserve(n);
            for (int i = 0; i < ns; ++i) { order.push_back(i); placed_at[i] = i; for (int ch : children[i]) --indeg[ch]; }
            for (int i = ns; i < n; ++i) if (indeg[i] == 0) ready.push_back(i);
            u64 rstate = 0x517cc1b727220a95ULL ^ ((u64)pol * 0x9e3779b97f4a7c15ULL);

            while (!ready.empty()) {
                int best_pos = 0;
                long long best_score = -9000000000000000LL;
                for (int ri = 0; ri < (int)ready.size(); ++ri) {
                    int v = ready[ri];
                    int a = raw_dag[v].a, b = raw_dag[v].b;
                    int freed = (out_rem[a] == 1 ? 1 : 0) + (b != a && out_rem[b] == 1 ? 1 : 0);
                    int kept = (out_rem[v] > 0 ? 1 : 0);
                    int delta = kept - freed;
                    int par_loc = max(placed_at[a], placed_at[b]);
                    int almost_free = (out_rem[a] == 2 ? 1 : 0) + (b != a && out_rem[b] == 2 ? 1 : 0);
                    long long sc = 0;
                    if (delta < 0) {
                        sc = 1000000000LL - (long long)delta * 10000000LL + par_loc;
                    } else if (pol < 8) {
                        switch (pol) {
                            case 0: sc = -delta * 100000LL + par_loc * 60LL + almost_free * 500LL - out_rem[v] * 80LL - v; break;
                            case 1: sc = -delta * 100000LL + par_loc * 120LL - su[v] * 200LL - out_rem[v] * 40LL; break;
                            case 2: sc = freed * 40000LL - kept * 30000LL - (out_rem[v] > 2 ? 10000LL : 0) - v; break;
                            case 3: sc = freed * 60000LL - kept * 20000LL + par_loc * 30LL - out_rem[v] * 500LL; break;
                            case 4: sc = -delta * 100000LL - v * 10LL; break;
                            case 5: sc = -delta * 100000LL + v * 10LL; break;
                            case 6: sc = -delta * 80000LL + almost_free * 5000LL + par_loc * 50LL; break;
                            case 7: sc = -delta * 120000LL - out_rem[v] * 2000LL - su[v] * 100LL + par_loc * 20LL; break;
                        }
                    } else {
                        rstate = splitmix64(rstate + (u64)v);
                        sc = -delta * 100000LL + par_loc * 40LL + almost_free * 400LL + (long long)(rstate & 2047ULL);
                    }
                    if (sc > best_score) { best_score = sc; best_pos = ri; }
                }
                int pick = ready[best_pos];
                ready[best_pos] = ready.back();
                ready.pop_back();
                placed_at[pick] = (int)order.size();
                order.push_back(pick);
                int a = raw_dag[pick].a, b = raw_dag[pick].b;
                out_rem[a]--;
                if (b != a) out_rem[b]--;
                for (int ch : children[pick]) if (--indeg[ch] == 0) ready.push_back(ch);
            }

            int pk = 9999, pcnt = 9999, ptp = ns;
            eval_order_peak(order, pk, pcnt, ptp);
            if (pk <= nregs && materialize_order(order)) return true;
            if (make_pair(pk, pcnt) < make_pair(best_seed_p, best_seed_c)) {
                best_seed_p = pk; best_seed_c = pcnt; best_seed_ord = order;
            }
            if (pol < 2) sa_seeds.push_back(move(order));
        }

        if (best_seed_p <= nregs + 5) {
            vector<int> t_nodes = unique_target_nodes(raw_dag);
            vector<int> mffc_roots;
            vector<BitSet> mffc_sets;
            for (int ti = ns; ti < n; ++ti) {
                int v = topo[ti];
                if (!hedef.count(raw_dag[v].val) && children[v].size() == 1) continue;
                vector<char> needed(n, 0);
                for (int t0 : t_nodes) needed[t0] = 1;
                for (int k = n - 1; k >= ns; --k) {
                    int u = topo[k];
                    if (!needed[u] || u == v) continue;
                    needed[raw_dag[u].a] = 1; needed[raw_dag[u].b] = 1;
                }
                BitSet cset;
                cset.set(v);
                int sz = 1;
                for (int u = ns; u < n; ++u) if (u != v && !needed[u]) { cset.set(u); sz++; }
                if (sz >= 1 && sz <= 24) {
                    mffc_roots.push_back(v);
                    mffc_sets.push_back(cset);
                }
            }

            sa_seeds.push_back(best_seed_ord);
            sort(sa_seeds.begin(), sa_seeds.end(), [&](const vector<int>& a, const vector<int>& b) {
                int pa, ca, ta, pb, cb, tb;
                eval_order_peak(a, pa, ca, ta);
                eval_order_peak(b, pb, cb, tb);
                return make_pair(pa, ca) < make_pair(pb, cb);
            });
            vector<int> cand, block, rem;
            cand.reserve(n); block.reserve(32); rem.reserve(n);
            int pos_cur[MAX_DAG], rpos[MAX_DAG];

            int seeds_tried = 0;
            for (size_t sidx = 0; sidx < sa_seeds.size() && seeds_tried < 5; ++sidx) {
                bool dup = false;
                for (size_t prev = 0; prev < sidx; ++prev) if (sa_seeds[prev] == sa_seeds[sidx]) { dup = true; break; }
                if (dup) continue;
                int sp0, sc0, stp0;
                eval_order_peak(sa_seeds[sidx], sp0, sc0, stp0);
                if (sp0 > nregs + 5) continue;
                seeds_tried++;

                vector<int> cur = sa_seeds[sidx], best_loc = sa_seeds[sidx];
                int cur_p = sp0, cur_c = sc0;
                int best_lp = sp0, best_lc = sc0;
                int uphill_age = 0;
                u64 rng_s = 0x202612129e3779b9ULL ^ ((u64)n * 131ULL + sidx * 0x9e3779b97f4a7c15ULL);
                auto next_u32 = [&]() -> uint32_t { rng_s = splitmix64(rng_s); return (uint32_t)rng_s; };

                for (int it = 0; it < 16000; ++it) {
                    for (int idx = 0; idx < n; ++idx) pos_cur[cur[idx]] = idx;
                    bool made = false;
                    if (!mffc_roots.empty() && (next_u32() % 100) < 45) {
                        int mi = (int)(next_u32() % mffc_roots.size());
                        int v = mffc_roots[mi];
                        const BitSet& cset = mffc_sets[mi];
                        block.clear(); rem.clear();
                        for (int idx = 0; idx < n; ++idx) {
                            int u = cur[idx];
                            if (cset.test(u)) block.push_back(u);
                            else { rpos[u] = (int)rem.size(); rem.push_back(u); }
                        }
                        int lo_r = ns;
                        for (int u : block) {
                            int pa = raw_dag[u].a, pb = raw_dag[u].b;
                            if (!cset.test(pa) && rpos[pa] + 1 > lo_r) lo_r = rpos[pa] + 1;
                            if (!cset.test(pb) && rpos[pb] + 1 > lo_r) lo_r = rpos[pb] + 1;
                        }
                        int hi_r = (int)rem.size();
                        for (int ch : children[v]) {
                            if (!cset.test(ch) && rpos[ch] < hi_r) hi_r = rpos[ch];
                        }
                        if (lo_r <= hi_r) {
                            uint32_t r = next_u32() % 100;
                            int ins = (r < 45) ? lo_r : ((r < 85) ? hi_r : (lo_r + (int)(next_u32() % (hi_r - lo_r + 1))));
                            cand.clear();
                            cand.insert(cand.end(), rem.begin(), rem.begin() + ins);
                            cand.insert(cand.end(), block.begin(), block.end());
                            cand.insert(cand.end(), rem.begin() + ins, rem.end());
                            made = true;
                        }
                    } else {
                        int pick_idx = ns + (int)(next_u32() % (n - ns));
                        int u = cur[pick_idx];
                        int lo = max({ns, pos_cur[raw_dag[u].a] + 1, pos_cur[raw_dag[u].b] + 1});
                        int hi = n - 1;
                        for (int ch : children[u]) if (pos_cur[ch] - 1 < hi) hi = pos_cur[ch] - 1;
                        if (lo < hi) {
                            uint32_t r = next_u32() % 100;
                            int np = (r < 45) ? hi : ((r < 85) ? lo : (lo + (int)(next_u32() % (hi - lo + 1))));
                            if (np != pick_idx) {
                                cand = cur;
                                cand.erase(cand.begin() + pick_idx);
                                cand.insert(cand.begin() + np, u);
                                made = true;
                            }
                        }
                    }
                    if (!made) continue;
                    int p2, c2, tp2;
                    eval_order_peak(cand, p2, c2, tp2);
                    if (p2 <= nregs && materialize_order(cand)) return true;
                    bool acc = false;
                    if (make_pair(p2, c2) <= make_pair(cur_p, cur_c)) acc = true;
                    else if (p2 == cur_p && c2 <= cur_c + 2 && (next_u32() % 100) < 15) acc = true;
                    else if (p2 == best_lp + 1 && best_lp == nregs + 1 && cur_c <= 2 && (next_u32() % 1000) < 8) acc = true;
                    if (acc) {
                        cur.swap(cand);
                        cur_p = p2; cur_c = c2;
                        if (make_pair(p2, c2) < make_pair(best_lp, best_lc)) {
                            best_lp = p2; best_lc = c2; best_loc = cur;
                            uphill_age = 0;
                        }
                    }
                    if (cur_p > best_lp || cur_c > best_lc + 4) {
                        if (++uphill_age > 35) {
                            cur = best_loc; cur_p = best_lp; cur_c = best_lc; uphill_age = 0;
                        }
                    }
                }
            }
        }
        return false;
    }

    bool find_derivation_flat(i64 c, const FlatMap& fmap, const vector<pair<i64, int>>& avail_vec, char& op_out, int& ia_out, int& ib_out) const {
        for (int idx = (int)avail_vec.size() - 1; idx >= 0; --idx) {
            i64 a = avail_vec[idx].first;
            int ia = avail_vec[idx].second;
            if (c > a) { int j = fmap.get(c - a); if (j >= 0) { op_out = '+'; ia_out = ia; ib_out = j; return true; } }
            if ((i128)c + a <= sinir) { int j = fmap.get(c + a); if (j >= 0) { op_out = '-'; ia_out = j; ib_out = ia; return true; } }
            if (a > c) { int j = fmap.get(a - c); if (j >= 0) { op_out = '-'; ia_out = ia; ib_out = j; return true; } }
            if (a > 0 && c % a == 0) { int j = fmap.get(c / a); if (j >= 0) { op_out = '*'; ia_out = ia; ib_out = j; return true; } }
            if ((i128)c * a <= sinir) { int j = fmap.get(c * a); if (j >= 0) { op_out = '/'; ia_out = j; ib_out = ia; return true; } }
            if (c > 0 && a % c == 0) {
                i64 q = a / c;
                if (q >= 1 && a / q == c) {
                    int j = fmap.get(q);
                    if (j >= 0) { op_out = '/'; ia_out = ia; ib_out = j; return true; }
                }
            }
        }
        return false;
    }

    // =========================================================================
    // ENGINE A: Bitset-Unfrozen Global Steiner Dominator
    // =========================================================================
    bool global_steiner_pass(vector<DagNode>& cur, long long& steiner_checked, bool full_mode = true) const {
        int n = (int)cur.size();
        if (n > MAX_DAG) return false;
        vector<BitSet> anc;
        build_ancestors(cur, anc);

        FlatMap val2idx;
        val2idx.clear();
        for (int i = 0; i < n; ++i) val2idx.put(cur[i].val, i);

        auto build_pool = [&](int c, int ex1, int ex2, int ex3, FlatMap& fm, vector<pair<i64, int>>& vec) {
            fm.clear();
            vec.clear();
            for (int u = 0; u < n; ++u) {
                if (u == ex1 || u == ex2 || u == ex3) continue;
                if (c >= 0 && anc[u].test(c)) continue;
                if (ex1 >= 0 && anc[u].test(ex1)) continue;
                if (ex2 >= 0 && anc[u].test(ex2)) continue;
                if (ex3 >= 0 && anc[u].test(ex3)) continue;
                fm.put(cur[u].val, u);
                vec.push_back({cur[u].val, u});
            }
        };

        FlatMap fm;
        vector<pair<i64, int>> pvec;
        pvec.reserve(n);
        for (int x = ns; x < n; ++x) {
            if (hedef.count(cur[x].val)) continue;
            vector<int> cons;
            for (int i = x + 1; i < n; ++i) if (cur[i].a == x || cur[i].b == x) cons.push_back(i);
            bool ok = true;
            vector<DagNode> trial = cur;
            for (int c : cons) {
                build_pool(c, x, -1, -1, fm, pvec);
                char op; int ia, ib;
                if (!find_derivation_flat(cur[c].val, fm, pvec, op, ia, ib)) { ok = false; break; }
                trial[c] = {cur[c].val, op, ia, ib};
            }
            if (ok) {
                trial[x] = {1, '/', 0, 0};
                vector<DagNode> sched; vector<ProgStep> prog;
                if (schedule_and_allocate(trial, sched, prog) && sched.size() < cur.size()) {
                    cur = move(sched);
                    return true;
                }
            }
        }

        vector<P1Entry> p1_raw;
        p1_raw.reserve(n * n * 2);
        for (int i = 0; i < n; ++i) {
            for (int j = i; j < n; ++j) {
                i64 a = cur[i].val, b = cur[j].val, c;
                if (eval_op('+', a, b, sinir, c) && val2idx.get(c) < 0) p1_raw.push_back({c, '+', i, j});
                if (eval_op('*', a, b, sinir, c) && val2idx.get(c) < 0) p1_raw.push_back({c, '*', i, j});
                if (a > b && eval_op('-', a, b, sinir, c) && val2idx.get(c) < 0) p1_raw.push_back({c, '-', i, j});
                if (b > a && eval_op('-', b, a, sinir, c) && val2idx.get(c) < 0) p1_raw.push_back({c, '-', j, i});
                if (eval_op('/', a, b, sinir, c) && val2idx.get(c) < 0) p1_raw.push_back({c, '/', i, j});
                if (i != j && eval_op('/', b, a, sinir, c) && val2idx.get(c) < 0) p1_raw.push_back({c, '/', j, i});
            }
        }
        sort(p1_raw.begin(), p1_raw.end());
        vector<P1Entry> p1_tab;
        p1_tab.reserve(p1_raw.size());
        for (size_t i = 0; i < p1_raw.size(); ) {
            size_t j = i;
            int kept = 0;
            while (j < p1_raw.size() && p1_raw[j].val == p1_raw[i].val) {
                if (kept < 4) { p1_tab.push_back(p1_raw[j]); kept++; }
                ++j;
            }
            i = j;
        }
        vector<P1Entry>().swap(p1_raw);

        auto has_p1 = [&](i64 z) -> bool {
            auto it = lower_bound(p1_tab.begin(), p1_tab.end(), P1Entry{z, '+', 0, 0});
            return it != p1_tab.end() && it->val == z;
        };

        auto try_replace_pair_with_p1 = [&](int x1, int x2) -> bool {
            vector<int> cons;
            for (int i = ns; i < n; ++i) {
                if (i == x1 || i == x2) continue;
                if (cur[i].a == x1 || cur[i].b == x1 || cur[i].a == x2 || cur[i].b == x2) cons.push_back(i);
            }
            if (cons.empty() || cons.size() > 6) return false;
            vector<int> hard_cons;
            for (int c : cons) {
                build_pool(c, x1, x2, -1, fm, pvec);
                char op; int ia, ib;
                if (!find_derivation_flat(cur[c].val, fm, pvec, op, ia, ib)) hard_cons.push_back(c);
            }
            if (hard_cons.empty()) {
                vector<DagNode> trial = cur;
                for (int c : cons) {
                    build_pool(c, x1, x2, -1, fm, pvec);
                    char op; int ia, ib;
                    find_derivation_flat(cur[c].val, fm, pvec, op, ia, ib);
                    trial[c] = {cur[c].val, op, ia, ib};
                }
                trial[x1] = {1, '/', 0, 0}; trial[x2] = {1, '/', 0, 0};
                vector<DagNode> sched; vector<ProgStep> prog;
                if (schedule_and_allocate(trial, sched, prog) && sched.size() < cur.size()) { cur = move(sched); return true; }
                return false;
            }
            vector<i64> cands, tmp;
            for (size_t hi = 0; hi < hard_cons.size(); ++hi) {
                int c = hard_cons[hi];
                build_pool(c, x1, x2, -1, fm, pvec);
                vector<i64> cur_z;
                for (auto& pr : pvec) {
                    tmp.clear(); add_inv(cur[c].val, pr.first, sinir, tmp);
                    for (i64 z : tmp) if (has_p1(z)) cur_z.push_back(z);
                }
                if (cur[c].val % 2 == 0 && has_p1(cur[c].val / 2)) cur_z.push_back(cur[c].val / 2);
                sort(cur_z.begin(), cur_z.end());
                cur_z.erase(unique(cur_z.begin(), cur_z.end()), cur_z.end());
                if (hi == 0) cands = move(cur_z);
                else {
                    vector<i64> inter;
                    set_intersection(cands.begin(), cands.end(), cur_z.begin(), cur_z.end(), back_inserter(inter));
                    cands = move(inter);
                }
                if (cands.empty()) return false;
            }
            for (i64 z : cands) {
                steiner_checked++;
                auto it = lower_bound(p1_tab.begin(), p1_tab.end(), P1Entry{z, '+', 0, 0});
                for (; it != p1_tab.end() && it->val == z; ++it) {
                    if (it->a == x1 || it->b == x1 || it->a == x2 || it->b == x2) continue;
                    if (anc[it->a].test(x1) || anc[it->b].test(x1) || anc[it->a].test(x2) || anc[it->b].test(x2)) continue;
                    bool cyc = false;
                    for (int c : hard_cons) if (anc[it->a].test(c) || anc[it->b].test(c)) { cyc = true; break; }
                    if (cyc) continue;

                    vector<DagNode> trial = cur;
                    int z_idx = (int)trial.size();
                    trial.push_back({z, it->op, it->a, it->b});
                    bool all_ok = true;
                    for (int c : cons) {
                        build_pool(c, x1, x2, -1, fm, pvec);
                        if (!anc[it->a].test(c) && !anc[it->b].test(c)) {
                            fm.put(z, z_idx); pvec.push_back({z, z_idx});
                        }
                        char cop; int ca, cb;
                        if (!find_derivation_flat(cur[c].val, fm, pvec, cop, ca, cb)) { all_ok = false; break; }
                        trial[c] = {cur[c].val, cop, ca, cb};
                    }
                    if (!all_ok) continue;
                    trial[x1] = {1, '/', 0, 0};
                    trial[x2] = {1, '/', 0, 0};
                    vector<DagNode> sched; vector<ProgStep> prog;
                    if (schedule_and_allocate(trial, sched, prog) && sched.size() < cur.size()) {
                        cur = move(sched);
                        return true;
                    }
                }
            }
            return false;
        };

        vector<int> odeg(n, 0);
        for (int i = ns; i < n; ++i) { odeg[cur[i].a]++; if (cur[i].b != cur[i].a) odeg[cur[i].b]++; }
        for (int y = ns; y < n; ++y) {
            int pa = cur[y].a, pb = cur[y].b;
            if (!hedef.count(cur[y].val) && odeg[y] <= 4) {
                if (pa >= ns && odeg[pa] <= 4 && !hedef.count(cur[pa].val) && try_replace_pair_with_p1(pa, y)) return true;
                if (pb >= ns && pb != pa && odeg[pb] <= 4 && !hedef.count(cur[pb].val) && try_replace_pair_with_p1(pb, y)) return true;
            }
            if (pa >= ns && pb >= ns && pa != pb && odeg[pa] <= 3 && odeg[pb] <= 3 && !hedef.count(cur[pa].val) && !hedef.count(cur[pb].val)) {
                if (try_replace_pair_with_p1(pa, pb)) return true;
            }
        }

        vector<pair<i64, int>> z_hits;
        z_hits.reserve(8192);
        vector<pair<int, i64>> zero_swaps;
        vector<i64> tmp;
        for (int x = ns; x < n; ++x) {
            if (hedef.count(cur[x].val)) continue;
            vector<int> cons;
            for (int i = x + 1; i < n; ++i) if (cur[i].a == x || cur[i].b == x) cons.push_back(i);
            if (cons.empty() || cons.size() > 5) continue;
            vector<int> hard_cons;
            for (int c : cons) {
                build_pool(c, x, -1, -1, fm, pvec);
                char op; int ia, ib;
                if (!find_derivation_flat(cur[c].val, fm, pvec, op, ia, ib)) hard_cons.push_back(c);
            }
            if (hard_cons.empty()) continue;
            vector<i64> cands;
            for (size_t hi = 0; hi < hard_cons.size(); ++hi) {
                int c = hard_cons[hi];
                build_pool(c, x, -1, -1, fm, pvec);
                vector<i64> cur_z;
                for (auto& pr : pvec) {
                    tmp.clear(); add_inv(cur[c].val, pr.first, sinir, tmp);
                    for (i64 z : tmp) if (has_p1(z)) cur_z.push_back(z);
                }
                if (cur[c].val % 2 == 0 && has_p1(cur[c].val / 2)) cur_z.push_back(cur[c].val / 2);
                sort(cur_z.begin(), cur_z.end());
                cur_z.erase(unique(cur_z.begin(), cur_z.end()), cur_z.end());
                if (hi == 0) cands = move(cur_z);
                else {
                    vector<i64> inter;
                    set_intersection(cands.begin(), cands.end(), cur_z.begin(), cur_z.end(), back_inserter(inter));
                    cands = move(inter);
                }
                if (cands.empty()) break;
            }
            for (i64 z : cands) {
                auto it = lower_bound(p1_tab.begin(), p1_tab.end(), P1Entry{z, '+', 0, 0});
                bool ok_def = false;
                for (; it != p1_tab.end() && it->val == z; ++it) {
                    if (anc[it->a].test(x) || anc[it->b].test(x)) continue;
                    bool cyc = false;
                    for (int c : hard_cons) if (anc[it->a].test(c) || anc[it->b].test(c)) { cyc = true; break; }
                    if (!cyc) { ok_def = true; break; }
                }
                if (ok_def) {
                    z_hits.push_back({z, x});
                    if (full_mode && zero_swaps.size() < 6 && cons.size() <= 2) zero_swaps.push_back({x, z});
                    steiner_checked++;
                }
            }
        }
        sort(z_hits.begin(), z_hits.end());
        for (size_t i = 0; i < z_hits.size(); ) {
            size_t j = i;
            while (j < z_hits.size() && z_hits[j].first == z_hits[i].first) ++j;
            if (j - i >= 2) {
                for (size_t a = i; a < j; ++a) {
                    for (size_t b = a + 1; b < j; ++b) {
                        if (try_replace_pair_with_p1(z_hits[a].second, z_hits[b].second)) return true;
                    }
                }
            }
            i = j;
        }

        if (full_mode) {
            for (int x3 = ns; x3 < n; ++x3) {
                if (hedef.count(cur[x3].val)) continue;
                vector<pair<int, int>> pairs_12;
                int pa = cur[x3].a, pb = cur[x3].b;
                if (pa >= ns && pb >= ns && pa != pb && !hedef.count(cur[pa].val) && !hedef.count(cur[pb].val))
                    pairs_12.push_back({pa, pb});
                for (int x2 : {pa, pb}) {
                    if (x2 >= ns && !hedef.count(cur[x2].val)) {
                        for (int x1 : {cur[x2].a, cur[x2].b}) {
                            if (x1 >= ns && x1 != x2 && x1 != x3 && !hedef.count(cur[x1].val))
                                pairs_12.push_back({x1, x2});
                        }
                    }
                }
                for (auto [x1, x2] : pairs_12) {
                    vector<int> cons;
                    for (int i = ns; i < n; ++i) {
                        if (i == x1 || i == x2 || i == x3) continue;
                        if (cur[i].a == x1 || cur[i].b == x1 || cur[i].a == x2 || cur[i].b == x2 || cur[i].a == x3 || cur[i].b == x3)
                            cons.push_back(i);
                    }
                    if (cons.empty() || cons.size() > 4) continue;
                    vector<int> hard_cons;
                    for (int c : cons) {
                        build_pool(c, x1, x2, x3, fm, pvec);
                        char op; int ia, ib;
                        if (!find_derivation_flat(cur[c].val, fm, pvec, op, ia, ib)) hard_cons.push_back(c);
                    }
                    if (hard_cons.size() == 2) {
                        vector<i64> zlist[2];
                        for (int hi = 0; hi < 2; ++hi) {
                            int c = hard_cons[hi];
                            build_pool(c, x1, x2, x3, fm, pvec);
                            for (auto& pr : pvec) {
                                tmp.clear(); add_inv(cur[c].val, pr.first, sinir, tmp);
                                for (i64 z : tmp) if (has_p1(z)) zlist[hi].push_back(z);
                            }
                            sort(zlist[hi].begin(), zlist[hi].end());
                            zlist[hi].erase(unique(zlist[hi].begin(), zlist[hi].end()), zlist[hi].end());
                        }
                        if (!zlist[0].empty() && !zlist[1].empty()) {
                            P1Entry d0{'?', '?', -1, -1}, d1{'?', '?', -1, -1};
                            for (i64 z0 : zlist[0]) {
                                auto it = lower_bound(p1_tab.begin(), p1_tab.end(), P1Entry{z0, '+', 0, 0});
                                for (; it != p1_tab.end() && it->val == z0; ++it) {
                                    if (it->a == x1 || it->a == x2 || it->a == x3 || it->b == x1 || it->b == x2 || it->b == x3) continue;
                                    if (anc[it->a].test(x1) || anc[it->b].test(x1) || anc[it->a].test(x2) || anc[it->b].test(x2) || anc[it->a].test(x3) || anc[it->b].test(x3)) continue;
                                    if (!anc[it->a].test(hard_cons[0]) && !anc[it->b].test(hard_cons[0])) { d0 = *it; break; }
                                }
                                if (d0.a >= 0) break;
                            }
                            for (i64 z1 : zlist[1]) {
                                auto it = lower_bound(p1_tab.begin(), p1_tab.end(), P1Entry{z1, '+', 0, 0});
                                for (; it != p1_tab.end() && it->val == z1; ++it) {
                                    if (it->a == x1 || it->a == x2 || it->a == x3 || it->b == x1 || it->b == x2 || it->b == x3) continue;
                                    if (anc[it->a].test(x1) || anc[it->b].test(x1) || anc[it->a].test(x2) || anc[it->b].test(x2) || anc[it->a].test(x3) || anc[it->b].test(x3)) continue;
                                    if (!anc[it->a].test(hard_cons[1]) && !anc[it->b].test(hard_cons[1])) { d1 = *it; break; }
                                }
                                if (d1.a >= 0) break;
                            }
                            if (d0.a >= 0 && d1.a >= 0) {
                                vector<DagNode> trial = cur;
                                int i0 = (int)trial.size(); trial.push_back({d0.val, d0.op, d0.a, d0.b});
                                int i1 = (int)trial.size(); trial.push_back({d1.val, d1.op, d1.a, d1.b});
                                bool all_ok = true;
                                for (int c : cons) {
                                    build_pool(c, x1, x2, x3, fm, pvec);
                                    if (!anc[d0.a].test(c) && !anc[d0.b].test(c)) { fm.put(d0.val, i0); pvec.push_back({d0.val, i0}); }
                                    if (!anc[d1.a].test(c) && !anc[d1.b].test(c)) { fm.put(d1.val, i1); pvec.push_back({d1.val, i1}); }
                                    char cop; int ca, cb;
                                    if (!find_derivation_flat(cur[c].val, fm, pvec, cop, ca, cb)) { all_ok = false; break; }
                                    trial[c] = {cur[c].val, cop, ca, cb};
                                }
                                if (all_ok) {
                                    trial[x1] = {1, '/', 0, 0}; trial[x2] = {1, '/', 0, 0}; trial[x3] = {1, '/', 0, 0};
                                    vector<DagNode> sched; vector<ProgStep> prog;
                                    if (schedule_and_allocate(trial, sched, prog) && sched.size() < cur.size()) { cur = move(sched); return true; }
                                }
                            }
                        }
                    }
                }
            }

            int lim = min((int)zero_swaps.size(), 6);
            for (int si = 0; si < lim; ++si) {
                int x1 = zero_swaps[si].first;
                i64 z1 = zero_swaps[si].second;
                auto it = lower_bound(p1_tab.begin(), p1_tab.end(), P1Entry{z1, '+', 0, 0});
                for (; it != p1_tab.end() && it->val == z1; ++it) {
                    if (it->a == x1 || it->b == x1 || anc[it->a].test(x1) || anc[it->b].test(x1)) continue;
                    vector<DagNode> trial = cur;
                    int zi = (int)trial.size();
                    trial.push_back({z1, it->op, it->a, it->b});
                    bool all_ok = true;
                    for (int c = ns; c < n; ++c) {
                        if (c == x1) continue;
                        if (cur[c].a == x1 || cur[c].b == x1) {
                            build_pool(c, x1, -1, -1, fm, pvec);
                            if (!anc[it->a].test(c) && !anc[it->b].test(c)) { fm.put(z1, zi); pvec.push_back({z1, zi}); }
                            char cop; int ca, cb;
                            if (!find_derivation_flat(cur[c].val, fm, pvec, cop, ca, cb)) { all_ok = false; break; }
                            trial[c] = {cur[c].val, cop, ca, cb};
                        }
                    }
                    if (!all_ok) continue;
                    trial[x1] = {1, '/', 0, 0};
                    vector<DagNode> sched; vector<ProgStep> prog;
                    if (schedule_and_allocate(trial, sched, prog) && sched.size() == cur.size()) {
                        if (global_steiner_pass(sched, steiner_checked, false) && sched.size() < cur.size()) {
                            cur = move(sched); return true;
                        }
                    }
                    break;
                }
            }
        }
        return false;
    }

    // =========================================================================
    // Fast Zero-Heap Sorted-P1 Inverse-Lookup Sub-DAG Emitters (P2, P3, R2)
    // =========================================================================
    int emit_p2_val(i64 val, const vector<i64>& B, const vector<P1Entry>& p1_vec,
                    vector<DagNode>& g, unordered_map<i64, int>& vmap) const {
        auto it0 = vmap.find(val);
        if (it0 != vmap.end()) return it0->second;
        for (const auto& kv : vmap) {
            i64 va = kv.first; int ia = kv.second;
            for (char op : {'+', '-', '*', '/'}) {
                i64 vb = -1;
                if (op == '+' && val > va) vb = val - va;
                else if (op == '-' && va > val) vb = va - val;
                else if (op == '*' && va > 0 && val % va == 0) vb = val / va;
                else if (op == '/' && val > 0 && va % val == 0 && va / val > 0 && va / (va / val) == val) vb = va / val;
                if (vb >= 1) {
                    auto itb = vmap.find(vb);
                    if (itb != vmap.end()) {
                        i64 chk = 0;
                        if (eval_op(op, va, vb, sinir, chk) && chk == val) {
                            int idx = (int)g.size();
                            g.push_back({val, op, ia, itb->second});
                            vmap[val] = idx; return idx;
                        }
                    }
                }
            }
        }
        const P1Entry* pe = find_p1(p1_vec, val);
        if (pe != nullptr) {
            int idx = (int)g.size();
            g.push_back({val, pe->op, pe->a, pe->b});
            vmap[val] = idx; return idx;
        }
        if (val % 2 == 0 && find_p1(p1_vec, val / 2) != nullptr) {
            int iz = emit_p2_val(val / 2, B, p1_vec, g, vmap);
            if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, '+', iz, iz}); vmap[val] = iv; return iv; }
        }
        i64 sq = exact_isqrt(val);
        if (sq >= 1 && find_p1(p1_vec, sq) != nullptr) {
            int iz = emit_p2_val(sq, B, p1_vec, g, vmap);
            if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, '*', iz, iz}); vmap[val] = iv; return iv; }
        }
        vector<i64> tmp;
        for (i64 b : B) {
            int ib = vmap[b];
            tmp.clear(); add_inv(val, b, sinir, tmp);
            for (i64 z : tmp) {
                if (find_p1(p1_vec, z) == nullptr && !vmap.count(z)) continue;
                for (char op : {'+', '*', '-', '/'}) {
                    i64 chk = 0;
                    if (eval_op(op, z, b, sinir, chk) && chk == val) {
                        int iz = emit_p2_val(z, B, p1_vec, g, vmap);
                        if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, op, iz, ib}); vmap[val] = iv; return iv; }
                    }
                    if ((op == '-' || op == '/') && eval_op(op, b, z, sinir, chk) && chk == val) {
                        int iz = emit_p2_val(z, B, p1_vec, g, vmap);
                        if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, op, ib, iz}); vmap[val] = iv; return iv; }
                    }
                }
            }
        }
        return -1;
    }

    template <typename InP2Fn>
    int emit_p3_val(i64 val, const vector<i64>& B, const vector<P1Entry>& p1_vec, const InP2Fn& in_P2,
                    vector<DagNode>& g, unordered_map<i64, int>& vmap) const {
        auto it0 = vmap.find(val);
        if (it0 != vmap.end()) return it0->second;
        if (in_P2(val)) {
            int i2 = emit_p2_val(val, B, p1_vec, g, vmap);
            if (i2 >= 0) return i2;
        }
        if (val % 2 == 0 && in_P2(val / 2)) {
            int iz = emit_p2_val(val / 2, B, p1_vec, g, vmap);
            if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, '+', iz, iz}); vmap[val] = iv; return iv; }
        }
        i64 sq = exact_isqrt(val);
        if (sq >= 1 && in_P2(sq)) {
            int iz = emit_p2_val(sq, B, p1_vec, g, vmap);
            if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, '*', iz, iz}); vmap[val] = iv; return iv; }
        }
        vector<i64> tmp;
        for (i64 b : B) {
            int ib = vmap[b];
            tmp.clear(); add_inv(val, b, sinir, tmp);
            for (i64 z : tmp) {
                if (!in_P2(z)) continue;
                for (char op : {'+', '*', '-', '/'}) {
                    i64 chk = 0;
                    if (eval_op(op, z, b, sinir, chk) && chk == val) {
                        int iz = emit_p2_val(z, B, p1_vec, g, vmap);
                        if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, op, iz, ib}); vmap[val] = iv; return iv; }
                    }
                    if ((op == '-' || op == '/') && eval_op(op, b, z, sinir, chk) && chk == val) {
                        int iz = emit_p2_val(z, B, p1_vec, g, vmap);
                        if (iz >= 0) { int iv = (int)g.size(); g.push_back({val, op, ib, iz}); vmap[val] = iv; return iv; }
                    }
                }
            }
        }
        vector<u64> pf, divs;
        get_divisors_buf((u64)val, pf, divs, true);
        for (u64 du : divs) {
            i64 d = (i64)du, q = val / d;
            if (d <= 1 || d > q) continue;
            if (find_p1(p1_vec, d) != nullptr && find_p1(p1_vec, q) != nullptr) {
                int id = emit_p2_val(d, B, p1_vec, g, vmap);
                int iq = emit_p2_val(q, B, p1_vec, g, vmap);
                if (id >= 0 && iq >= 0) {
                    int iv = (int)g.size(); g.push_back({val, '*', id, iq}); vmap[val] = iv; return iv;
                }
            }
        }
        return -1;
    }

    bool emit_r2_to_T(i64 u_val, int iu, i64 T, const vector<i64>& B, const vector<P1Entry>& p1_vec,
                      vector<DagNode>& g, unordered_map<i64, int>& vmap, int& it_out) const {
        if (u_val == T) { it_out = iu; return true; }
        for (i64 b : B) {
            int ib = vmap[b];
            for (char op : {'+', '*', '-', '/'}) {
                i64 chk = 0;
                if (eval_op(op, u_val, b, sinir, chk) && chk == T) {
                    it_out = (int)g.size(); g.push_back({T, op, iu, ib}); vmap[T] = it_out; return true;
                }
                if ((op == '-' || op == '/') && eval_op(op, b, u_val, sinir, chk) && chk == T) {
                    it_out = (int)g.size(); g.push_back({T, op, ib, iu}); vmap[T] = it_out; return true;
                }
            }
        }
        // 2 ops via doubling or squaring u_val then 1 op with B
        for (char self_op : {'+', '*'}) {
            i64 u2 = 0;
            if (!eval_op(self_op, u_val, u_val, sinir, u2)) continue;
            if (u2 == T) {
                it_out = (int)g.size(); g.push_back({T, self_op, iu, iu}); vmap[T] = it_out; return true;
            }
            for (i64 b : B) {
                int ib = vmap[b];
                for (char op2 : {'+', '*', '-', '/'}) {
                    i64 chk = 0;
                    if (eval_op(op2, u2, b, sinir, chk) && chk == T) {
                        int iu2 = vmap.count(u2) ? vmap[u2] : (int)g.size();
                        if (!vmap.count(u2)) { g.push_back({u2, self_op, iu, iu}); vmap[u2] = iu2; }
                        it_out = (int)g.size(); g.push_back({T, op2, iu2, ib}); vmap[T] = it_out; return true;
                    }
                    if ((op2 == '-' || op2 == '/') && eval_op(op2, b, u2, sinir, chk) && chk == T) {
                        int iu2 = vmap.count(u2) ? vmap[u2] : (int)g.size();
                        if (!vmap.count(u2)) { g.push_back({u2, self_op, iu, iu}); vmap[u2] = iu2; }
                        it_out = (int)g.size(); g.push_back({T, op2, ib, iu2}); vmap[T] = it_out; return true;
                    }
                }
            }
        }
        vector<i64> cands;
        add_inv(T, u_val, sinir, cands);
        for (i64 p1 : cands) {
            if (find_p1(p1_vec, p1) != nullptr || vmap.count(p1)) {
                for (char op : {'+', '*', '-', '/'}) {
                    i64 chk = 0;
                    if (eval_op(op, u_val, p1, sinir, chk) && chk == T) {
                        int ip = emit_p2_val(p1, B, p1_vec, g, vmap);
                        if (ip >= 0) { it_out = (int)g.size(); g.push_back({T, op, iu, ip}); vmap[T] = it_out; return true; }
                    }
                    if ((op == '-' || op == '/') && eval_op(op, p1, u_val, sinir, chk) && chk == T) {
                        int ip = emit_p2_val(p1, B, p1_vec, g, vmap);
                        if (ip >= 0) { it_out = (int)g.size(); g.push_back({T, op, ip, iu}); vmap[T] = it_out; return true; }
                    }
                }
            }
        }
        for (i64 b1 : B) {
            int ib1 = vmap[b1];
            for (char op1 : {'+', '*', '-', '/'}) {
                for (int rev1 = 0; rev1 < 2; ++rev1) {
                    if (rev1 == 1 && op1 != '-' && op1 != '/') continue;
                    i64 r1 = 0;
                    if (!eval_op(op1, rev1 ? b1 : u_val, rev1 ? u_val : b1, sinir, r1)) continue;
                    for (i64 b2 : B) {
                        int ib2 = vmap[b2];
                        for (char op2 : {'+', '*', '-', '/'}) {
                            i64 chk = 0;
                            if (eval_op(op2, r1, b2, sinir, chk) && chk == T) {
                                int ir1 = vmap.count(r1) ? vmap[r1] : (int)g.size();
                                if (!vmap.count(r1)) { g.push_back({r1, op1, rev1 ? ib1 : iu, rev1 ? iu : ib1}); vmap[r1] = ir1; }
                                it_out = (int)g.size(); g.push_back({T, op2, ir1, ib2}); vmap[T] = it_out; return true;
                            }
                            if ((op2 == '-' || op2 == '/') && eval_op(op2, b2, r1, sinir, chk) && chk == T) {
                                int ir1 = vmap.count(r1) ? vmap[r1] : (int)g.size();
                                if (!vmap.count(r1)) { g.push_back({r1, op1, rev1 ? ib1 : iu, rev1 ? iu : ib1}); vmap[r1] = ir1; }
                                it_out = (int)g.size(); g.push_back({T, op2, ib2, ir1}); vmap[T] = it_out; return true;
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    // =========================================================================
    // ENGINE B-1 (FIRST PRIORITY): Single-Output Post-Dominator MFFC MITM
    //   - Direct <=7-Op Mont64 Pollard-Rho Divisor-MITM on MFFC >= 8
    //   - 1-Node-Pinned (Top & Bottom Leaf) 7 -> 6 Sub-Cone Reduction on MFFC == 8
    //   - 2-Node-Branch-Pinned 6 -> 5 Sub-Cone Reduction on MFFC == 8
    //   - Full <=6-Op Mont64 MITM on MFFC == 7
    // =========================================================================
    bool solve_cone_mitm(
        vector<DagNode>& cur,
        const vector<BitSet>& anc,
        int v,
        const unordered_set<int>& mffc,
        int max_ops,
        const char* tag,
        long long& mitm_evals,
        chrono::steady_clock::time_point deadline
    ) const {
        int n = (int)cur.size();
        int ec = (int)mffc.size();
        i64 T = cur[v].val;

        vector<DagNode> g_base;
        g_base.reserve(n);
        vector<int> rmap(n, -1);
        unordered_map<i64, int> vmap_base;
        vmap_base.reserve(n * 2);
        vector<i64> B;
        B.reserve(n);
        for (int i = 0; i < n; ++i) {
            if (mffc.count(i)) continue;
            int ni = (int)g_base.size();
            rmap[i] = ni;
            if (i < ns) g_base.push_back({cur[i].val, 'S', -1, -1});
            else g_base.push_back({cur[i].val, cur[i].op, rmap[cur[i].a], rmap[cur[i].b]});
            if (!anc[i].test(v)) {
                if (!vmap_base.count(cur[i].val)) {
                    vmap_base[cur[i].val] = ni;
                    B.push_back(cur[i].val);
                }
            }
        }
        sort(B.begin(), B.end());
        int nb = (int)B.size();
        if (nb == 0) return false;

        // Build sorted zero-heap P1Entry table and sorted P1 values
        vector<P1Entry> p1_raw;
        p1_raw.reserve((size_t)nb * nb * 2);
        for (int i = 0; i < nb; ++i) {
            i64 a = B[i];
            int ia = vmap_base[a];
            for (int j = i; j < nb; ++j) {
                i64 b = B[j], c;
                int ib = vmap_base[b];
                if (eval_op('+', a, b, sinir, c) && !binary_search(B.begin(), B.end(), c)) p1_raw.push_back({c, '+', ia, ib});
                if (eval_op('*', a, b, sinir, c) && !binary_search(B.begin(), B.end(), c)) p1_raw.push_back({c, '*', ia, ib});
                if (b > a && eval_op('-', b, a, sinir, c) && !binary_search(B.begin(), B.end(), c)) p1_raw.push_back({c, '-', ib, ia});
                if (eval_op('/', b, a, sinir, c) && !binary_search(B.begin(), B.end(), c)) p1_raw.push_back({c, '/', ib, ia});
                if (i != j && eval_op('/', a, b, sinir, c) && !binary_search(B.begin(), B.end(), c)) p1_raw.push_back({c, '/', ia, ib});
            }
        }
        sort(p1_raw.begin(), p1_raw.end());
        vector<P1Entry> p1_vec;
        vector<i64> P1;
        p1_vec.reserve(p1_raw.size());
        P1.reserve(p1_raw.size());
        for (size_t i = 0; i < p1_raw.size(); ) {
            p1_vec.push_back(p1_raw[i]);
            P1.push_back(p1_raw[i].val);
            size_t j = i + 1;
            while (j < p1_raw.size() && p1_raw[j].val == p1_raw[i].val) ++j;
            i = j;
        }
        vector<P1Entry>().swap(p1_raw);
        mitm_evals += (long long)P1.size();

        // Build full sorted P2 in parallel
        int nth = omp_get_max_threads();
        vector<vector<i64>> p2t(nth);
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            auto& loc = p2t[tid];
            loc.reserve((P1.size() * (size_t)nb * 3) / max(1, nth) + 8192);
            #pragma omp for schedule(dynamic, 256)
            for (size_t idx = 0; idx < P1.size(); ++idx) {
                i64 z = P1[idx], c;
                loc.push_back(z);
                if (eval_op('+', z, z, sinir, c)) loc.push_back(c);
                if (eval_op('*', z, z, sinir, c)) loc.push_back(c);
                for (int j = 0; j < nb; ++j) {
                    i64 b = B[j];
                    if (eval_op('+', z, b, sinir, c)) loc.push_back(c);
                    if (eval_op('*', z, b, sinir, c)) loc.push_back(c);
                    if (z > b) loc.push_back(z - b);
                    else if (b > z) loc.push_back(b - z);
                    if (z % b == 0) loc.push_back(z / b);
                    if (b % z == 0) loc.push_back(b / z);
                }
            }
            sort(loc.begin(), loc.end());
            loc.erase(unique(loc.begin(), loc.end()), loc.end());
        }
        p2t.push_back(B);
        while (p2t.size() > 1) {
            vector<vector<i64>> nxt((p2t.size() + 1) / 2);
            #pragma omp parallel for schedule(static, 1)
            for (size_t mi = 0; mi < p2t.size() / 2; ++mi) {
                const auto& va = p2t[2 * mi]; const auto& vb = p2t[2 * mi + 1];
                auto& out = nxt[mi]; out.reserve(va.size() + vb.size());
                set_union(va.begin(), va.end(), vb.begin(), vb.end(), back_inserter(out));
                vector<i64>().swap(p2t[2 * mi]); vector<i64>().swap(p2t[2 * mi + 1]);
            }
            if (p2t.size() & 1) nxt.back() = move(p2t.back());
            p2t = move(nxt);
        }
        vector<i64> P2 = move(p2t[0]);
        mitm_evals += (long long)P2.size();
        if (P2.empty()) return false;

        const u64 BMASK = (1ULL << 28) - 1;
        vector<u64> bloom(1ULL << 22, 0);
        for (i64 x : P2) {
            u64 hv = splitmix64((u64)x);
            bloom[(hv & BMASK) >> 6] |= 1ULL << (hv & 63);
            bloom[((hv >> 32) & BMASK) >> 6] |= 1ULL << (((hv >> 32) & BMASK) & 63);
        }
        auto in_P2 = [&](i64 x) -> bool {
            if (x < 1 || x > sinir) return false;
            u64 hv = splitmix64((u64)x);
            if (!(bloom[(hv & BMASK) >> 6] & (1ULL << (hv & 63)))) return false;
            u64 b2 = (hv >> 32) & BMASK;
            if (!(bloom[b2 >> 6] & (1ULL << (b2 & 63)))) return false;
            return binary_search(P2.begin(), P2.end(), x);
        };
        auto in_P1 = [&](i64 x) -> bool {
            return x >= 1 && x <= sinir && binary_search(P1.begin(), P1.end(), x);
        };
        auto is_p3_quick = [&](i64 x, vector<i64>& tmp_buf, vector<u64>& pf_buf, vector<u64>& div_buf) -> bool {
            if (x < 1 || x > sinir) return false;
            if (in_P2(x)) return true;
            if (x % 2 == 0 && in_P2(x / 2)) return true;
            i64 sq = exact_isqrt(x);
            if (sq >= 1 && in_P2(sq)) return true;
            for (int bi = 0; bi < nb; ++bi) {
                tmp_buf.clear(); add_inv(x, B[bi], sinir, tmp_buf);
                for (i64 z : tmp_buf) if (in_P2(z)) return true;
            }
            get_divisors_buf((u64)x, pf_buf, div_buf, true);
            for (u64 du : div_buf) {
                i64 d = (i64)du, q = x / d;
                if (d <= 1 || d > q) continue;
                if (in_P1(d) && in_P1(q)) return true;
            }
            return false;
        };

        vector<i64> R1;
        for (i64 b : B) add_inv(T, b, sinir, R1);
        sort(R1.begin(), R1.end());
        R1.erase(unique(R1.begin(), R1.end()), R1.end());

        vector<i64> R2;
        R2.reserve(P1.size() * 3 + R1.size() * (size_t)nb * 3);
        for (i64 r1 : R1) {
            if (r1 % 2 == 0) R2.push_back(r1 / 2);
            i64 sq = exact_isqrt(r1);
            if (sq >= 1) R2.push_back(sq);
            for (i64 b : B) add_inv(r1, b, sinir, R2);
        }
        for (i64 p1 : P1) add_inv(T, p1, sinir, R2);
        if (T % 2 == 0) R2.push_back(T / 2);
        { i64 sqT = exact_isqrt(T); if (sqT >= 1) R2.push_back(sqT); }
        sort(R2.begin(), R2.end());
        R2.erase(unique(R2.begin(), R2.end()), R2.end());

        struct MitmHit {
            string kind;
            i64 u, a, b;
            char op;
        };
        vector<MitmHit> hits;
        atomic<int> hit_cnt(0);
        const int MAX_HITS = 28;
        mutex hmtx;
        auto record_hit = [&](const char* knd, i64 u_v, i64 a_v, i64 b_v, char op_v) {
            if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS) return;
            lock_guard<mutex> lk(hmtx);
            if ((int)hits.size() >= MAX_HITS) return;
            for (const auto& eh : hits) {
                if (eh.u == u_v && eh.a == a_v && eh.b == b_v && eh.kind == knd) return;
            }
            hits.push_back({knd, u_v, a_v, b_v, op_v});
            hit_cnt.store((int)hits.size(), memory_order_relaxed);
        };

        // 1) <= 4 ops: T in P2, R1 cap P2, R2 cap P2
        if (in_P2(T)) record_hit("R2_DIRECT", T, 0, 0, '+');
        for (i64 x : R1) if (in_P2(x)) record_hit("R2_DIRECT", x, 0, 0, '+');
        if (max_ops >= 4) {
            for (i64 x : R2) {
                if (in_P2(x)) {
                    record_hit("R2_DIRECT", x, 0, 0, '+');
                    if (hit_cnt.load() >= MAX_HITS) break;
                }
            }
            mitm_evals += (long long)R2.size();
        }

        // 2) 5 ops: P2 +-*/ P2 = T  AND  (P2 op B) in R2
        if (hit_cnt.load() < MAX_HITS && max_ops >= 5) {
            size_t l = 0, h = P2.size() - 1;
            while (l <= h && hit_cnt.load() < MAX_HITS) {
                i128 s = (i128)P2[l] + P2[h];
                if (s == T) { record_hit("5_P2_OP_P2", T, P2[l], P2[h], '+'); ++l; }
                else if (s < T) ++l; else { if (h == 0) break; --h; }
            }
            l = 0; h = 0;
            while (h < P2.size() && hit_cnt.load() < MAX_HITS) {
                i64 d = P2[h] - P2[l];
                if (d == T) { record_hit("5_P2_OP_P2", T, P2[h], P2[l], '-'); ++h; }
                else if (d < T) ++h; else ++l;
            }
            {
                vector<u64> pfT, divsT;
                get_divisors_buf((u64)T, pfT, divsT, false);
                for (u64 du : divsT) {
                    i64 d = (i64)du, q = T / d;
                    if (d <= 1 || d > q) continue;
                    if (in_P2(d) && in_P2(q)) record_hit("5_P2_OP_P2", T, d, q, '*');
                    else if (max_ops >= 7 && hit_cnt.load() < MAX_HITS) {
                        vector<i64> tb;
                        vector<u64> pfb, dvb;
                        if (is_p3_quick(d, tb, pfb, dvb) && is_p3_quick(q, tb, pfb, dvb)) {
                            record_hit("7_P3_MUL_P3_EQ_T", T, d, q, '*');
                        }
                    }
                }
            }
            if (hit_cnt.load() < MAX_HITS && T > 1) {
                i64 max_d = sinir / T;
                size_t lim_k = upper_bound(P2.begin(), P2.end(), max_d) - P2.begin();
                for (size_t k = 0; k < lim_k && hit_cnt.load() < MAX_HITS; ++k) {
                    if (in_P2(T * P2[k])) record_hit("5_P2_OP_P2", T, T * P2[k], P2[k], '/');
                }
                mitm_evals += (long long)lim_k;
            }
            if (hit_cnt.load() < MAX_HITS && chrono::steady_clock::now() < deadline) {
                // Fast (P2 op B) in R2 across full R2 with thread-local buffer
                size_t r2_step5 = (sinir < (1LL << 56)) ? 1 : max<size_t>(1, R2.size() / 12000);
                #pragma omp parallel
                {
                    vector<i64> tmp;
                    tmp.reserve(16);
                    #pragma omp for schedule(dynamic, 1024)
                    for (size_t ri = 0; ri < R2.size(); ri += r2_step5) {
                        if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS) continue;
                        i64 r2 = R2[ri];
                        for (int bi = 0; bi < nb; ++bi) {
                            tmp.clear(); add_inv(r2, B[bi], sinir, tmp);
                            for (i64 w : tmp) {
                                if (in_P2(w)) {
                                    record_hit("5_P2_OP_B_IN_R2", r2, w, B[bi], '*');
                                    break;
                                }
                            }
                            if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS) break;
                        }
                    }
                }
                mitm_evals += (long long)(R2.size() / r2_step5) * nb;
            }
        }

        // 3) 6 ops & 7 ops: Zero-Heap Mont64 Pollard-Rho Divisor MITM + Dyadic (P2*B)+-P2 + (P2+-P2) in R1
        if (hit_cnt.load() < MAX_HITS && max_ops >= 6 && chrono::steady_clock::now() < deadline) {
            // 6-I & 7-IV: P2 * P2 in R1 (6 ops) AND P3 * P2 in R1 (7 ops when max_ops >= 7)
            #pragma omp parallel
            {
                vector<u64> pf, divs, pfb, dvb;
                vector<i64> tb;
                pf.reserve(64); divs.reserve(256); pfb.reserve(64); dvb.reserve(256); tb.reserve(16);
                #pragma omp for schedule(dynamic, 16)
                for (size_t ri = 0; ri < R1.size(); ++ri) {
                    if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS) continue;
                    i64 u = R1[ri]; if (u < 2) continue;
                    get_divisors_buf((u64)u, pf, divs, true);
                    for (u64 du : divs) {
                        i64 d = (i64)du, q = u / d; if (d <= 1 || d > q) continue;
                        bool dp2 = in_P2(d), qp2 = in_P2(q);
                        if (dp2 && qp2) {
                            record_hit("PROD_IN_R2", u, d, q, '*');
                            break;
                        } else if (max_ops >= 7 && (dp2 || qp2)) {
                            i64 p2_part = dp2 ? d : q;
                            i64 other = dp2 ? q : d;
                            if (is_p3_quick(other, tb, pfb, dvb)) {
                                record_hit("7_P3_MUL_P2_IN_R1", u, p2_part, other, '*');
                                break;
                            }
                        }
                    }
                }
            }
            mitm_evals += (long long)R1.size() * 32;

            // 6-II & 7-I: Mont64 Pollard-Rho Divisor MITM on R2 (zero thread-heap allocation, 60% slice budget)
            if (hit_cnt.load() < MAX_HITS && chrono::steady_clock::now() < deadline) {
                auto now_r2 = chrono::steady_clock::now();
                double rem_r2_sec = chrono::duration<double>(deadline - now_r2).count();
                auto r2_dl = now_r2 + chrono::duration_cast<chrono::steady_clock::duration>(chrono::duration<double>(max(0.5, rem_r2_sec * 0.60)));
                size_t stride = (max_ops >= 7 || R2.size() <= 160000) ? 1 : max<size_t>(1, R2.size() / 120000);
                atomic<long long> r2_factored(0);
                atomic<bool> stop_r2(false);
                #pragma omp parallel
                {
                    vector<u64> pf, divs;
                    pf.reserve(64); divs.reserve(256);
                    long long loc_cnt = 0;
                    #pragma omp for schedule(dynamic, 512)
                    for (size_t idx = 0; idx < R2.size(); idx += stride) {
                        if (stop_r2.load(memory_order_relaxed) || hit_cnt.load(memory_order_relaxed) >= MAX_HITS) continue;
                        if ((++loc_cnt & 511LL) == 0 && chrono::steady_clock::now() >= r2_dl) {
                            stop_r2.store(true, memory_order_relaxed);
                            continue;
                        }
                        i64 u = R2[idx]; if (u < 4) continue;
                        get_divisors_buf((u64)u, pf, divs, true);
                        for (u64 du : divs) {
                            i64 d = (i64)du, q = u / d; if (d <= 1 || d > q) continue;
                            if ((in_P1(d) && in_P2(q)) || (in_P2(d) && in_P1(q))) {
                                record_hit("PROD_IN_R2", u, d, q, '*');
                            } else if (in_P2(d) && in_P2(q)) {
                                record_hit("PROD_IN_R2", u, d, q, '*');
                            }
                        }
                    }
                    r2_factored.fetch_add(loc_cnt, memory_order_relaxed);
                }
                mitm_evals += r2_factored.load() * 24;
            }

            // 6-III: Complete Zero-Division (P2 * B) +- P2 = T and P2 - (P2 * B) = T
            if (hit_cnt.load() == 0 && chrono::steady_clock::now() < deadline) {
                atomic<long long> mul_b_evals(0);
                #pragma omp parallel
                {
                    long long loc_e = 0;
                    #pragma omp for schedule(dynamic, 1)
                    for (int bi = 0; bi < nb; ++bi) {
                        if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS || chrono::steady_clock::now() >= deadline) continue;
                        i64 b = B[bi]; if (b <= 1) continue;
                        i64 hi_x = sinir / b;
                        size_t k1 = upper_bound(P2.begin(), P2.end(), hi_x) - P2.begin();
                        loc_e += (long long)k1;
                        for (size_t k = 0; k < k1; ++k) {
                            if ((k & 65535) == 0 && chrono::steady_clock::now() >= deadline) break;
                            i64 prod = P2[k] * b;
                            if ((T > prod && in_P2(T - prod)) || (prod > T && in_P2(prod - T)) || ((i128)T + prod <= sinir && in_P2(T + prod))) {
                                record_hit("6_P2_MUL_B_PM_P2", prod, P2[k], b, '*');
                                if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS) break;
                            }
                        }
                    }
                    mul_b_evals.fetch_add(loc_e, memory_order_relaxed);
                }
                mitm_evals += mul_b_evals.load();
            }

            // 6-IV: (P2 +- P2) in R1
            if (hit_cnt.load() == 0 && !R1.empty() && chrono::steady_clock::now() < deadline) {
                size_t r1_cap = (P2.size() > 4000000) ? 24 : 64;
                size_t r1_stride = max<size_t>(1, R1.size() / r1_cap);
                #pragma omp parallel for schedule(dynamic, 1)
                for (size_t ri = 0; ri < R1.size(); ri += r1_stride) {
                    if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS || chrono::steady_clock::now() >= deadline) continue;
                    i64 r = R1[ri];
                    if ((i128)P2.back() * 2 >= r) {
                        i64 min_l = (r > P2.back()) ? (r - P2.back()) : 1;
                        size_t l = lower_bound(P2.begin(), P2.end(), min_l) - P2.begin(), h = P2.size() - 1;
                        size_t st1 = 0; while (l <= h) {
                            if (((++st1) & 65535) == 0 && chrono::steady_clock::now() >= deadline) break;
                            i128 s = (i128)P2[l] + P2[h];
                            if (s == r) { record_hit("SUMDIFF_IN_R2", r, P2[l], P2[h], '+'); break; }
                            if (s < r) ++l; else { if (h == 0) break; --h; }
                        }
                    }
                    if (hit_cnt.load(memory_order_relaxed) < MAX_HITS && P2.back() > r) {
                        size_t l = 0, h = lower_bound(P2.begin(), P2.end(), r + 1) - P2.begin();
                        size_t st2 = 0; while (h < P2.size()) {
                            if (((++st2) & 65535) == 0 && chrono::steady_clock::now() >= deadline) break;
                            i64 d = P2[h] - P2[l];
                            if (d == r) { record_hit("SUMDIFF_IN_R2", r, P2[h], P2[l], '-'); break; }
                            if (d < r) ++h; else ++l;
                        }
                    }
                }
                mitm_evals += (long long)(R1.size() / r1_stride) * (long long)P2.size();
            }
        }

        // 4) Additional 7-Op checks when max_ops >= 7: wide (P2*P1)+-P2 and (P2+-P2) in R2_div
        if (hit_cnt.load() == 0 && max_ops >= 7 && chrono::steady_clock::now() < deadline) {
            i64 min_y = max<i64>(500000LL, sinir / 500000LL);
            atomic<long long> p1_mul_evals(0);
            #pragma omp parallel
            {
                long long loc_e = 0;
                #pragma omp for schedule(dynamic, 64)
                for (size_t yi = 0; yi < P1.size(); ++yi) {
                    if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS || ((yi & 63) == 0 && chrono::steady_clock::now() >= deadline)) continue;
                    i64 y = P1[yi]; if (y < min_y) continue;
                    i64 hi_x = sinir / y;
                    size_t k1 = upper_bound(P2.begin(), P2.end(), hi_x) - P2.begin();
                    loc_e += (long long)k1;
                    for (size_t k = 0; k < k1; ++k) {
                        if ((k & 65535) == 0 && chrono::steady_clock::now() >= deadline) break;
                        i64 prod = P2[k] * y;
                        if ((T > prod && in_P2(T - prod)) || (prod > T && in_P2(prod - T)) || ((i128)T + prod <= sinir && in_P2(T + prod))) {
                            record_hit("7_P2_MUL_P1_PM_P2", prod, P2[k], y, '*');
                            if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS) break;
                        }
                    }
                }
                p1_mul_evals.fetch_add(loc_e, memory_order_relaxed);
            }
            mitm_evals += p1_mul_evals.load();

            if (hit_cnt.load() < MAX_HITS && chrono::steady_clock::now() < deadline) {
                vector<i64> r2_div;
                for (i64 r1 : R1) for (i64 b : B) if (b > 1 && r1 % b == 0) r2_div.push_back(r1 / b);
                for (i64 p1 : P1) if (p1 > 1 && T % p1 == 0) r2_div.push_back(T / p1);
                sort(r2_div.begin(), r2_div.end());
                r2_div.erase(unique(r2_div.begin(), r2_div.end()), r2_div.end());
                size_t rd_stride = max<size_t>(1, r2_div.size() / 48);
                #pragma omp parallel for schedule(dynamic, 1)
                for (size_t ri = 0; ri < r2_div.size(); ri += rd_stride) {
                    if (hit_cnt.load(memory_order_relaxed) >= MAX_HITS || chrono::steady_clock::now() >= deadline) continue;
                    i64 r = r2_div[ri];
                    if ((i128)P2.back() * 2 >= r) {
                        i64 min_l = (r > P2.back()) ? (r - P2.back()) : 1;
                        size_t l = lower_bound(P2.begin(), P2.end(), min_l) - P2.begin(), h = P2.size() - 1;
                        size_t st1 = 0; while (l <= h) {
                            if (((++st1) & 65535) == 0 && chrono::steady_clock::now() >= deadline) break;
                            i128 s = (i128)P2[l] + P2[h];
                            if (s == r) { record_hit("SUMDIFF_IN_R2", r, P2[l], P2[h], '+'); break; }
                            if (s < r) ++l; else { if (h == 0) break; --h; }
                        }
                    }
                    if (hit_cnt.load(memory_order_relaxed) < MAX_HITS && P2.back() > r) {
                        size_t l = 0, h = lower_bound(P2.begin(), P2.end(), r + 1) - P2.begin();
                        size_t st2 = 0; while (h < P2.size()) {
                            if (((++st2) & 65535) == 0 && chrono::steady_clock::now() >= deadline) break;
                            i64 d = P2[h] - P2[l];
                            if (d == r) { record_hit("SUMDIFF_IN_R2", r, P2[h], P2[l], '-'); break; }
                            if (d < r) ++h; else ++l;
                        }
                    }
                }
                if (!r2_div.empty()) mitm_evals += (long long)((r2_div.size() + rd_stride - 1) / rd_stride) * (long long)P2.size();
            }
        }

        vector<DagNode> best_cone_sched;
        for (const auto& h : hits) {
            const string& hit_kind = h.kind;
            i64 hit_u = h.u, hit_a = h.a, hit_b = h.b;
            char hit_op = h.op;
            auto g_try = g_base;
            auto vm_try = vmap_base;
            int it_new = -1;
            bool rec_ok = false;

            if (hit_kind == "R2_DIRECT") {
                int iu = emit_p2_val(hit_u, B, p1_vec, g_try, vm_try);
                if (iu >= 0 && emit_r2_to_T(hit_u, iu, T, B, p1_vec, g_try, vm_try, it_new)) rec_ok = true;
            } else if (hit_kind == "5_P2_OP_P2") {
                int ia = emit_p2_val(hit_a, B, p1_vec, g_try, vm_try);
                int ib = emit_p2_val(hit_b, B, p1_vec, g_try, vm_try);
                if (ia >= 0 && ib >= 0) {
                    it_new = (int)g_try.size();
                    g_try.push_back({T, hit_op, ia, ib});
                    vm_try[T] = it_new;
                    rec_ok = true;
                }
            } else if (hit_kind == "7_P3_MUL_P3_EQ_T") {
                int ia = emit_p3_val(hit_a, B, p1_vec, in_P2, g_try, vm_try);
                int ib = emit_p3_val(hit_b, B, p1_vec, in_P2, g_try, vm_try);
                if (ia >= 0 && ib >= 0) {
                    it_new = (int)g_try.size();
                    g_try.push_back({T, '*', ia, ib});
                    vm_try[T] = it_new;
                    rec_ok = true;
                }
            } else if (hit_kind == "7_P3_MUL_P2_IN_R1") {
                int ia = emit_p2_val(hit_a, B, p1_vec, g_try, vm_try);
                int ib = emit_p3_val(hit_b, B, p1_vec, in_P2, g_try, vm_try);
                if (ia >= 0 && ib >= 0) {
                    int iu = vm_try.count(hit_u) ? vm_try[hit_u] : (int)g_try.size();
                    if (!vm_try.count(hit_u)) { g_try.push_back({hit_u, '*', ia, ib}); vm_try[hit_u] = iu; }
                    if (emit_r2_to_T(hit_u, iu, T, B, p1_vec, g_try, vm_try, it_new)) rec_ok = true;
                }
            } else if (hit_kind == "5_P2_OP_B_IN_R2") {
                int ia = emit_p2_val(hit_a, B, p1_vec, g_try, vm_try);
                int ib = vm_try[hit_b];
                if (ia >= 0) {
                    int iu = -1;
                    for (char op : {'+', '*', '-', '/'}) {
                        i64 chk = 0;
                        if (eval_op(op, hit_a, hit_b, sinir, chk) && chk == hit_u) {
                            iu = (int)g_try.size(); g_try.push_back({hit_u, op, ia, ib}); vm_try[hit_u] = iu; break;
                        }
                        if ((op == '-' || op == '/') && eval_op(op, hit_b, hit_a, sinir, chk) && chk == hit_u) {
                            iu = (int)g_try.size(); g_try.push_back({hit_u, op, ib, ia}); vm_try[hit_u] = iu; break;
                        }
                    }
                    if (iu >= 0 && emit_r2_to_T(hit_u, iu, T, B, p1_vec, g_try, vm_try, it_new)) rec_ok = true;
                }
            } else if (hit_kind == "PROD_IN_R2") {
                int ia = emit_p2_val(hit_a, B, p1_vec, g_try, vm_try);
                int ib = emit_p2_val(hit_b, B, p1_vec, g_try, vm_try);
                if (ia >= 0 && ib >= 0) {
                    int iu = vm_try.count(hit_u) ? vm_try[hit_u] : (int)g_try.size();
                    if (!vm_try.count(hit_u)) { g_try.push_back({hit_u, '*', ia, ib}); vm_try[hit_u] = iu; }
                    if (emit_r2_to_T(hit_u, iu, T, B, p1_vec, g_try, vm_try, it_new)) rec_ok = true;
                }
            } else if (hit_kind == "SUMDIFF_IN_R2") {
                int ia = emit_p2_val(hit_a, B, p1_vec, g_try, vm_try);
                int ib = emit_p2_val(hit_b, B, p1_vec, g_try, vm_try);
                if (ia >= 0 && ib >= 0) {
                    int iu = vm_try.count(hit_u) ? vm_try[hit_u] : (int)g_try.size();
                    if (!vm_try.count(hit_u)) { g_try.push_back({hit_u, hit_op, ia, ib}); vm_try[hit_u] = iu; }
                    if (emit_r2_to_T(hit_u, iu, T, B, p1_vec, g_try, vm_try, it_new)) rec_ok = true;
                }
            } else if (hit_kind == "6_P2_MUL_B_PM_P2" || hit_kind == "7_P2_MUL_P1_PM_P2") {
                int ia = emit_p2_val(hit_a, B, p1_vec, g_try, vm_try);
                int ib = emit_p2_val(hit_b, B, p1_vec, g_try, vm_try);
                if (ia >= 0 && ib >= 0) {
                    int iu = vm_try.count(hit_u) ? vm_try[hit_u] : (int)g_try.size();
                    if (!vm_try.count(hit_u)) { g_try.push_back({hit_u, '*', ia, ib}); vm_try[hit_u] = iu; }
                    i64 rem_v = (T > hit_u && in_P2(T - hit_u)) ? (T - hit_u) : ((hit_u > T && in_P2(hit_u - T)) ? (hit_u - T) : (T + hit_u));
                    int ir = emit_p2_val(rem_v, B, p1_vec, g_try, vm_try);
                    if (ir >= 0) {
                        i64 chk = 0;
                        if (T > hit_u && eval_op('+', hit_u, rem_v, sinir, chk) && chk == T) {
                            it_new = (int)g_try.size(); g_try.push_back({T, '+', iu, ir}); rec_ok = true;
                        } else if (hit_u > T && eval_op('-', hit_u, rem_v, sinir, chk) && chk == T) {
                            it_new = (int)g_try.size(); g_try.push_back({T, '-', iu, ir}); rec_ok = true;
                        } else if (rem_v > hit_u && eval_op('-', rem_v, hit_u, sinir, chk) && chk == T) {
                            it_new = (int)g_try.size(); g_try.push_back({T, '-', ir, iu}); rec_ok = true;
                        }
                    }
                }
            }

            if (rec_ok && it_new >= 0) {
                vector<int> rmap_loc = rmap;
                rmap_loc[v] = it_new;
                for (int i = ns; i < n; ++i) {
                    if (mffc.count(i)) continue;
                    int gi = rmap_loc[i];
                    g_try[gi].a = rmap_loc[cur[i].a];
                    g_try[gi].b = rmap_loc[cur[i].b];
                }
                auto pruned = dce_prune(g_try);
                size_t target_lt = best_cone_sched.empty() ? cur.size() : best_cone_sched.size();
                if (pruned.size() < target_lt) {
                    cerr << "[ENGINE-B1] Candidate HIT mode=" << tag << " kind=" << hit_kind
                         << " node=" << v << " ec=" << ec << " T=" << T << " u=" << hit_u
                         << " a=" << hit_a << " b=" << hit_b << " dag_ops=" << (pruned.size() - ns) << endl;
                    vector<DagNode> sched; vector<ProgStep> prog;
                    if (schedule_and_allocate(pruned, sched, prog) && sched.size() < target_lt) {
                        best_cone_sched = move(sched);
                    }
                }
            }
        }
        if (!best_cone_sched.empty()) {
            cerr << "[ENGINE-B1] Confirmed reduction (" << tag << "): " << (cur.size() - ns)
                 << " -> " << (best_cone_sched.size() - ns) << endl;
            cur = move(best_cone_sched);
            return true;
        }

        // Zero-rebuild internal subcone telescope (sz_w in 3..6) reusing P1, P2, and L3 Bloom
        if (ec >= 7 && string(tag).rfind("DIRECT_", 0) == 0 && chrono::steady_clock::now() < deadline) {
            for (int w : mffc) {
                if (w == v || w < ns) continue;
                unordered_set<int> reach_v = {v};
                vector<int> st_w = {v};
                while (!st_w.empty()) {
                    int u = st_w.back(); st_w.pop_back();
                    for (int par : {cur[u].a, cur[u].b}) {
                        if (par != w && mffc.count(par) && reach_v.insert(par).second) st_w.push_back(par);
                    }
                }
                unordered_set<int> m_w;
                for (int u : mffc) if (!reach_v.count(u)) m_w.insert(u);
                int sz_w = (int)m_w.size();
                if (sz_w < 3 || sz_w > 6) continue;
                int mw_ops = sz_w - 1;
                i64 Tw = cur[w].val;
                bool pre_hit = in_P2(Tw);
                vector<i64> r1_w;
                if (!pre_hit && mw_ops >= 3) {
                    for (i64 b : B) add_inv(Tw, b, sinir, r1_w);
                    sort(r1_w.begin(), r1_w.end());
                    r1_w.erase(unique(r1_w.begin(), r1_w.end()), r1_w.end());
                    for (i64 x : r1_w) if (in_P2(x)) { pre_hit = true; break; }
                }
                if (!pre_hit && mw_ops >= 4) {
                    vector<i64> r2_w;
                    for (i64 r1 : r1_w) for (i64 b : B) add_inv(r1, b, sinir, r2_w);
                    for (i64 p1 : P1) add_inv(Tw, p1, sinir, r2_w);
                    for (i64 x : r2_w) if (in_P2(x)) { pre_hit = true; break; }
                }
                if (!pre_hit && mw_ops >= 5) {
                    size_t l = 0, h = P2.size() - 1;
                    while (l <= h) {
                        i128 sm = (i128)P2[l] + P2[h];
                        if (sm == Tw) { pre_hit = true; break; }
                        if (sm < Tw) ++l; else { if (h == 0) break; --h; }
                    }
                    if (!pre_hit) {
                        l = 0; h = 0;
                        while (h < P2.size()) {
                            i64 df = P2[h] - P2[l];
                            if (df == Tw) { pre_hit = true; break; }
                            if (df < Tw) ++h; else ++l;
                        }
                    }
                    if (!pre_hit) {
                        vector<u64> pfw, dvw;
                        get_divisors_buf((u64)Tw, pfw, dvw, true);
                        for (u64 du : dvw) {
                            i64 d = (i64)du, q = Tw / d;
                            if (d > 1 && d <= q && in_P2(d) && in_P2(q)) { pre_hit = true; break; }
                        }
                    }
                }
                if (pre_hit) {
                    if (solve_cone_mitm(cur, anc, w, m_w, mw_ops, "SUBCONE_TELESCOPE", mitm_evals, deadline)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    bool mffc_mitm_pass(
        vector<DagNode>& cur,
        long long& cones_tested,
        long long& mffc8_cones_tested,
        long long& mffc7_cones_tested,
        long long& pinned_subcones_tested,
        long long& mitm_evals,
        chrono::steady_clock::time_point single_deadline
    ) const {
        int n = (int)cur.size();
        if (n > MAX_DAG) return false;
        vector<BitSet> anc;
        build_ancestors(cur, anc);
        vector<int> t_nodes = unique_target_nodes(cur);
        unordered_set<int> t_set(t_nodes.begin(), t_nodes.end());

        vector<int> use_cnt(n, 0);
        for (int u = ns; u < n; ++u) {
            use_cnt[cur[u].a]++;
            if (cur[u].b != cur[u].a) use_cnt[cur[u].b]++;
        }

        struct ConeInfo {
            int ec;
            int hidden_gain;
            int v;
            vector<int> mffc_vec;
        };
        vector<ConeInfo> cones;
        for (int v = ns; v < n; ++v) {
            vector<char> needed(n, 0);
            for (int t0 : t_nodes) if (t0 != v) needed[t0] = 1;
            for (int i = n - 1; i >= ns; --i) {
                if (!needed[i] || i == v) continue;
                needed[cur[i].a] = 1; needed[cur[i].b] = 1;
            }
            vector<int> mv = {v};
            for (int u = ns; u < v; ++u) if (!needed[u]) mv.push_back(u);
            int ec = (int)mv.size();

            // Compute naive single-fanout cone size to prioritize diamond-fanout hidden cones
            unordered_set<int> naive_s = {v};
            vector<int> q = {v};
            while (!q.empty()) {
                int u = q.back(); q.pop_back();
                for (int p : {cur[u].a, cur[u].b}) {
                    if (p >= ns && !t_set.count(p) && use_cnt[p] == 1 && naive_s.insert(p).second) {
                        q.push_back(p);
                    }
                }
            }
            int hgain = ec - (int)naive_s.size();

            bool is_60b = (sinir >= (1LL << 56));
            bool is_50b = (sinir >= (1LL << 46) && !is_60b);
            if ((is_60b && (ec >= 7 || (ec == 6 && hgain > 0))) ||
                (is_50b && ec >= 6) ||
                (!is_60b && !is_50b && ec >= 5)) {
                cones.push_back({ec, hgain, v, move(mv)});
            }
        }
        sort(cones.begin(), cones.end(), [](const ConeInfo& a, const ConeInfo& b) {
            if (a.ec != b.ec) return a.ec > b.ec;
            if (a.hidden_gain != b.hidden_gain) return a.hidden_gain > b.hidden_gain;
            return a.v > b.v;
        });

        auto slice_dl = [&](double max_slice_sec, double share_of_rem) {
            auto now_c = chrono::steady_clock::now();
            double rem_s = max(0.0, chrono::duration<double>(single_deadline - now_c).count());
            double give_s = min(max_slice_sec, rem_s * share_of_rem);
            return now_c + chrono::duration_cast<chrono::steady_clock::duration>(chrono::duration<double>(give_s));
        };

        int total_ec8 = 0;
        for (const auto& ci : cones) if (ci.ec >= 8) total_ec8++;

        unordered_set<int> tested_direct_roots;
        int rem_ec8 = total_ec8;
        // Wave 1: Direct <= (ec - 1)-op Mont64 MITM on ALL ec >= 8 cones first (reserving >=50% budget for Wave 2 pinned 7->6)
        for (const auto& ci : cones) {
            if (ci.ec < 8) continue;
            if (chrono::steady_clock::now() >= single_deadline) break;
            int v = ci.v;
            if (!tested_direct_roots.insert(v).second) continue;
            unordered_set<int> mffc(ci.mffc_vec.begin(), ci.mffc_vec.end());
            cones_tested++;
            mffc8_cones_tested++;
            double share = 0.48 / max(1, rem_ec8);
            rem_ec8--;
            auto c_dl = slice_dl(22.0, share);
            if (solve_cone_mitm(cur, anc, v, mffc, ci.ec - 1, "DIRECT_8_TO_7", mitm_evals, c_dl)) {
                return true;
            }
        }

        // Wave 2: 1-Node-Pinned 7 -> 6 (Top & Bottom Leaf) and 2-Node-Branch 6 -> 5 on ALL ec == 8 cones
        struct PinJob {
            int root;
            unordered_set<int> m_sub;
            int max_ops;
            const char* tag;
            bool is_top;
        };
        vector<PinJob> pin_jobs;
        for (const auto& ci : cones) {
            if (ci.ec != 8) continue;
            int v = ci.v;
            unordered_set<int> mffc(ci.mffc_vec.begin(), ci.mffc_vec.end());
            int pa = cur[v].a, pb = cur[v].b;
            if (mffc.count(pa) ^ mffc.count(pb)) {
                int w = mffc.count(pa) ? pa : pb;
                if (tested_direct_roots.insert(w).second) {
                    unordered_set<int> m_top = mffc;
                    m_top.erase(v);
                    pin_jobs.push_back({w, move(m_top), 6, "TOP_PIN1_7_TO_6", true});
                }
            }
            vector<int> leaf_pins;
            for (int u_pin : ci.mffc_vec) {
                if (u_pin == v) continue;
                if (!mffc.count(cur[u_pin].a) && !mffc.count(cur[u_pin].b)) leaf_pins.push_back(u_pin);
            }
            sort(leaf_pins.begin(), leaf_pins.end());
            for (int u_pin : leaf_pins) {
                unordered_set<int> m_bot = mffc;
                m_bot.erase(u_pin);
                pin_jobs.push_back({v, move(m_bot), 6, "BOT_PIN1_7_TO_6", false});
            }
            for (int u_mid : ci.mffc_vec) {
                if (u_mid == v) continue;
                int ma = cur[u_mid].a, mb = cur[u_mid].b;
                int u_leaf = -1;
                if (mffc.count(ma) && !mffc.count(mb) && !mffc.count(cur[ma].a) && !mffc.count(cur[ma].b)) u_leaf = ma;
                else if (mffc.count(mb) && !mffc.count(ma) && !mffc.count(cur[mb].a) && !mffc.count(cur[mb].b)) u_leaf = mb;
                if (u_leaf >= 0) {
                    int lcons = 0;
                    for (int w : ci.mffc_vec) if (cur[w].a == u_leaf || cur[w].b == u_leaf) lcons++;
                    if (lcons == 1) {
                        unordered_set<int> m_pin2 = mffc;
                        m_pin2.erase(u_leaf);
                        m_pin2.erase(u_mid);
                        pin_jobs.push_back({v, move(m_pin2), 5, "BOT_PIN2_6_TO_5", false});
                    }
                }
            }
        }
        int rem_pins = (int)pin_jobs.size();
        for (const auto& pj : pin_jobs) {
            if (chrono::steady_clock::now() >= single_deadline) break;
            if (pj.is_top) { cones_tested++; mffc7_cones_tested++; }
            pinned_subcones_tested++;
            double share = 0.78 / max(1, rem_pins);
            rem_pins--;
            auto p_dl = slice_dl(pj.max_ops == 6 ? 8.5 : 4.0, share);
            if (solve_cone_mitm(cur, anc, pj.root, pj.m_sub, pj.max_ops, pj.tag, mitm_evals, p_dl)) {
                return true;
            }
        }

        // Wave 3: Direct <= (ec - 1)-op Mont64 MITM on ALL remaining standalone ec == 7 (and hidden ec == 6) cones
        int rem_w3 = 0;
        for (const auto& ci : cones) if (ci.ec < 8 && !tested_direct_roots.count(ci.v)) rem_w3++;
        for (const auto& ci : cones) {
            if (ci.ec >= 8) continue;
            if (chrono::steady_clock::now() >= single_deadline) break;
            int v = ci.v;
            if (!tested_direct_roots.insert(v).second) continue;
            unordered_set<int> mffc(ci.mffc_vec.begin(), ci.mffc_vec.end());
            cones_tested++;
            if (ci.ec == 7) mffc7_cones_tested++;
            double share = 1.0 / max(1, rem_w3);
            rem_w3--;
            auto w3_dl = slice_dl(14.0, share);
            if (solve_cone_mitm(cur, anc, v, mffc, ci.ec - 1, "DIRECT_MFFC", mitm_evals, w3_dl)) {
                return true;
            }
        }
        return false;
    }

    // =========================================================================
    // ENGINE B-2 (SECOND PRIORITY, STRICT 18.0s INTERNAL DEADLINE):
    //   2-Output Pair-MFFC Bidirectional MITM
    // =========================================================================
    bool pair_mffc_mitm_pass(
        vector<DagNode>& cur,
        long long& pairs_tested,
        long long& mitm_evals,
        bool& pair_cap_hit,
        chrono::steady_clock::time_point pair_deadline
    ) const {
        if (chrono::steady_clock::now() >= pair_deadline) {
            pair_cap_hit = true;
            return false;
        }
        int n = (int)cur.size();
        if (n > MAX_DAG) return false;
        vector<BitSet> anc;
        build_ancestors(cur, anc);
        vector<int> t_nodes = unique_target_nodes(cur);

        int nt = (int)t_nodes.size();
        vector<int> single_ec(nt, 0);
        for (int ti = 0; ti < nt; ++ti) {
            int v = t_nodes[ti];
            vector<char> needed(n, 0);
            for (int t0 : t_nodes) if (t0 != v) needed[t0] = 1;
            for (int i = n - 1; i >= ns; --i) {
                if (!needed[i] || i == v) continue;
                needed[cur[i].a] = 1; needed[cur[i].b] = 1;
            }
            int sz = 1;
            for (int u = ns; u < v; ++u) if (!needed[u]) sz++;
            single_ec[ti] = sz;
        }

        struct PairCand { int score, v1, v2, ec12; };
        vector<PairCand> cands;
        for (int i = 0; i < nt; ++i) {
            for (int j = i + 1; j < nt; ++j) {
                int v1 = t_nodes[i], v2 = t_nodes[j];
                if (anc[v1].test(v2) || anc[v2].test(v1)) continue;
                vector<char> needed(n, 0);
                for (int t0 : t_nodes) if (t0 != v1 && t0 != v2) needed[t0] = 1;
                for (int u = n - 1; u >= ns; --u) {
                    if (!needed[u] || u == v1 || u == v2) continue;
                    needed[cur[u].a] = 1; needed[cur[u].b] = 1;
                }
                int ec12 = 2;
                for (int u = ns; u < n; ++u) if (u != v1 && u != v2 && !needed[u]) ec12++;
                int shared_priv = ec12 - (single_ec[i] + single_ec[j]);
                if (ec12 >= 5 && (shared_priv > 0 || (sinir < (1LL << 54) && ec12 >= 6))) {
                    cands.push_back({shared_priv * 100 + ec12, v1, v2, ec12});
                }
            }
        }
        sort(cands.begin(), cands.end(), [](const PairCand& a, const PairCand& b) { return a.score > b.score; });
        int lim = min((int)cands.size(), 18);

        for (int ci = 0; ci < lim; ++ci) {
            if (chrono::steady_clock::now() >= pair_deadline) {
                pair_cap_hit = true;
                return false;
            }
            int v1 = cands[ci].v1, v2 = cands[ci].v2;
            vector<char> needed(n, 0);
            for (int t0 : t_nodes) if (t0 != v1 && t0 != v2) needed[t0] = 1;
            for (int u = n - 1; u >= ns; --u) {
                if (!needed[u] || u == v1 || u == v2) continue;
                needed[cur[u].a] = 1; needed[cur[u].b] = 1;
            }
            unordered_set<int> mffc12 = {v1, v2};
            for (int u = ns; u < n; ++u) if (!needed[u]) mffc12.insert(u);
            int ec12 = (int)mffc12.size();
            if (ec12 < 5) continue;
            pairs_tested++;

            vector<i64> B;
            vector<int> rmap(n, -1);
            vector<DagNode> g_base;
            unordered_map<i64, int> vmap_base;
            vmap_base.reserve(n * 2);
            for (int i = 0; i < n; ++i) {
                if (mffc12.count(i)) continue;
                int ni = (int)g_base.size();
                rmap[i] = ni;
                if (i < ns) g_base.push_back({cur[i].val, 'S', -1, -1});
                else g_base.push_back({cur[i].val, cur[i].op, rmap[cur[i].a], rmap[cur[i].b]});
                if (!anc[i].test(v1) && !anc[i].test(v2)) {
                    if (!vmap_base.count(cur[i].val)) {
                        vmap_base[cur[i].val] = ni;
                        B.push_back(cur[i].val);
                    }
                }
            }
            sort(B.begin(), B.end());
            int nb = (int)B.size();
            i64 T1 = cur[v1].val, T2 = cur[v2].val;

            vector<i64> r1_1, r2_1, r1_2, r2_2;
            for (i64 b : B) { add_inv(T1, b, sinir, r1_1); add_inv(T2, b, sinir, r1_2); }
            sort(r1_1.begin(), r1_1.end()); r1_1.erase(unique(r1_1.begin(), r1_1.end()), r1_1.end());
            sort(r1_2.begin(), r1_2.end()); r1_2.erase(unique(r1_2.begin(), r1_2.end()), r1_2.end());
            for (i64 r : r1_1) for (i64 b : B) add_inv(r, b, sinir, r2_1);
            for (i64 r : r1_2) for (i64 b : B) add_inv(r, b, sinir, r2_2);
            for (i64 r : r1_1) r2_1.push_back(r);
            for (i64 r : r1_2) r2_2.push_back(r);
            sort(r2_1.begin(), r2_1.end()); r2_1.erase(unique(r2_1.begin(), r2_1.end()), r2_1.end());
            sort(r2_2.begin(), r2_2.end()); r2_2.erase(unique(r2_2.begin(), r2_2.end()), r2_2.end());

            vector<i64> common;
            set_intersection(r2_1.begin(), r2_1.end(), r2_2.begin(), r2_2.end(), back_inserter(common));
            mitm_evals += (long long)(r2_1.size() + r2_2.size());
            if (common.empty()) continue;

            if (chrono::steady_clock::now() >= pair_deadline) {
                pair_cap_hit = true;
                return false;
            }

            // Sorted zero-heap P1 table instead of std::unordered_map
            vector<P1Entry> p1_raw;
            p1_raw.reserve((size_t)nb * nb * 2);
            for (int i = 0; i < nb; ++i) {
                i64 a = B[i];
                int ia = vmap_base[a];
                for (int j = i; j < nb; ++j) {
                    i64 b = B[j], c;
                    int ib = vmap_base[b];
                    if (eval_op('+', a, b, sinir, c) && !vmap_base.count(c)) p1_raw.push_back({c, '+', ia, ib});
                    if (eval_op('*', a, b, sinir, c) && !vmap_base.count(c)) p1_raw.push_back({c, '*', ia, ib});
                    if (b > a && eval_op('-', b, a, sinir, c) && !vmap_base.count(c)) p1_raw.push_back({c, '-', ib, ia});
                    if (eval_op('/', b, a, sinir, c) && !vmap_base.count(c)) p1_raw.push_back({c, '/', ib, ia});
                    if (i != j && eval_op('/', a, b, sinir, c) && !vmap_base.count(c)) p1_raw.push_back({c, '/', ia, ib});
                }
            }
            sort(p1_raw.begin(), p1_raw.end());
            vector<P1Entry> p1_vec;
            p1_vec.reserve(p1_raw.size());
            for (size_t i = 0; i < p1_raw.size(); ) {
                p1_vec.push_back(p1_raw[i]);
                size_t j = i + 1;
                while (j < p1_raw.size() && p1_raw[j].val == p1_raw[i].val) ++j;
                i = j;
            }
            vector<P1Entry>().swap(p1_raw);

            for (size_t zi = 0; zi < common.size(); ++zi) {
                if ((zi & 15) == 0 && chrono::steady_clock::now() >= pair_deadline) {
                    pair_cap_hit = true;
                    return false;
                }
                i64 Z = common[zi];
                int d1 = binary_search(r1_1.begin(), r1_1.end(), Z) ? 1 : 2;
                int d2 = binary_search(r1_2.begin(), r1_2.end(), Z) ? 1 : 2;
                int max_z_cost = ec12 - 1 - d1 - d2;
                if (max_z_cost < 0) continue;
                auto g_try = g_base;
                auto vm_try = vmap_base;
                int iz = -1;
                if (vm_try.count(Z)) iz = vm_try[Z];
                else if (max_z_cost >= 1 && find_p1(p1_vec, Z) != nullptr) iz = emit_p2_val(Z, B, p1_vec, g_try, vm_try);
                else if (max_z_cost >= 2) iz = emit_p2_val(Z, B, p1_vec, g_try, vm_try);
                if (iz < 0) continue;
                int it1 = -1, it2 = -1;
                if (!emit_r2_to_T(Z, iz, T1, B, p1_vec, g_try, vm_try, it1)) continue;
                if (!emit_r2_to_T(Z, iz, T2, B, p1_vec, g_try, vm_try, it2)) continue;
                rmap[v1] = it1;
                rmap[v2] = it2;
                for (int i = ns; i < n; ++i) {
                    if (mffc12.count(i)) continue;
                    int gi = rmap[i];
                    g_try[gi].a = rmap[cur[i].a];
                    g_try[gi].b = rmap[cur[i].b];
                }
                auto pruned = dce_prune(g_try);
                vector<DagNode> sched; vector<ProgStep> prog;
                if (pruned.size() < cur.size() && schedule_and_allocate(pruned, sched, prog)) {
                    cerr << "[ENGINE-B2-PAIR] Pair-MFFC improved DAG from " << (cur.size() - ns)
                         << " to " << (sched.size() - ns) << " via Z=" << Z << endl;
                    cur = move(sched);
                    return true;
                }
            }
        }
        return false;
    }

    // =========================================================================
    // ENGINE C: Unfrozen Multi-Target Block-KBN + Depth-2 MITM Chain Repair
    // =========================================================================
    bool block_kbn_step(vector<DagNode>& cur, mt19937_64& rng, bool& shrunk, bool& plateau, long long& d2_bridges) const {
        shrunk = false;
        plateau = false;
        int n = (int)cur.size();
        if (n > MAX_DAG - 16) return false;
        vector<int> yard, targets;
        for (int i = ns; i < n; ++i) {
            if (hedef.count(cur[i].val)) targets.push_back(i);
            else yard.push_back(i);
        }
        if (yard.empty()) return false;

        const int ks[8] = {1, 2, 2, 3, 3, 4, 4, 5};
        int k = min((int)yard.size(), ks[rng() % 8]);
        unordered_set<int> sil;
        int mode = (int)(rng() % 4);

        if (mode == 0 || mode == 2) {
            int cek = yard[rng() % yard.size()];
            sil.insert(cek);
            vector<int> q = {cek};
            for (size_t qi = 0; qi < q.size() && (int)sil.size() < k; ++qi) {
                int u = q[qi];
                int pa = cur[u].a, pb = cur[u].b;
                if (pa >= ns && !hedef.count(cur[pa].val) && (int)sil.size() < k && sil.insert(pa).second) q.push_back(pa);
                if (pb >= ns && !hedef.count(cur[pb].val) && (int)sil.size() < k && sil.insert(pb).second) q.push_back(pb);
                for (int i = u + 1; i < n && (int)sil.size() < k; ++i) {
                    if ((cur[i].a == u || cur[i].b == u) && !hedef.count(cur[i].val)) {
                        if (sil.insert(i).second) q.push_back(i);
                    }
                }
            }
        } else if (mode == 1 && targets.size() >= 2) {
            int t1 = targets[rng() % targets.size()];
            int t2 = targets[rng() % targets.size()];
            for (int t0 : {t1, t2}) {
                int cur_u = t0;
                for (int step = 0; step < 3 && (int)sil.size() < k; ++step) {
                    int pa = cur[cur_u].a, pb = cur[cur_u].b;
                    int pick = ((rng() & 1) ? pa : pb);
                    if (pick < ns || hedef.count(cur[pick].val)) pick = (pick == pa ? pb : pa);
                    if (pick >= ns && !hedef.count(cur[pick].val)) {
                        sil.insert(pick);
                        cur_u = pick;
                    } else break;
                }
            }
        }
        if ((int)sil.size() < k) {
            int cek = sil.empty() ? yard[rng() % yard.size()] : *sil.begin();
            vector<pair<double, int>> ds;
            uniform_real_distribution<double> ud(0.0, 5.0);
            for (int y : yard) if (!sil.count(y)) ds.push_back({abs(y - cek) + ud(rng), y});
            sort(ds.begin(), ds.end());
            for (auto& pr : ds) { if ((int)sil.size() >= k) break; sil.insert(pr.second); }
        }

        vector<int> remap(n, -1);
        vector<DagNode> work;
        work.reserve(n + k);
        for (int i = 0; i < n; ++i) {
            if (sil.count(i)) continue;
            remap[i] = (int)work.size();
            if (i < ns) work.push_back(cur[i]);
            else {
                int na = remap[cur[i].a], nb = remap[cur[i].b];
                if (na >= 0 && nb >= 0) work.push_back({cur[i].val, cur[i].op, na, nb});
                else work.push_back({cur[i].val, '?', -2, -2});
            }
        }

        auto recompute_work_anc = [&](vector<BitSet>& wanc) {
            int wn = (int)work.size();
            wanc.assign(wn, BitSet());
            for (int i = 0; i < wn; ++i) wanc[i].set(i);
            bool chg = true;
            while (chg) {
                chg = false;
                for (int i = ns; i < wn; ++i) {
                    if (work[i].a < 0) continue;
                    BitSet merged = wanc[i] | wanc[work[i].a] | wanc[work[i].b];
                    if (merged != wanc[i]) { wanc[i] = merged; chg = true; }
                }
            }
        };

        int added = 0, max_add = (int)sil.size();
        FlatMap fm, all_fm;
        vector<pair<i64, int>> pvec;
        vector<BitSet> wanc;

        while (true) {
            recompute_work_anc(wanc);
            int wn = (int)work.size();
            all_fm.clear();
            for (int i = 0; i < wn; ++i) all_fm.put(work[i].val, i);

            bool fixed_zero = false;
            vector<int> broken;
            for (int i = ns; i < wn; ++i) {
                if (work[i].a != -2) continue;
                fm.clear(); pvec.clear();
                for (int u = 0; u < wn; ++u) {
                    if (u == i || work[u].a == -2) continue;
                    if (wanc[u].test(i)) continue;
                    fm.put(work[u].val, u);
                    pvec.push_back({work[u].val, u});
                }
                char op; int ia, ib;
                if (find_derivation_flat(work[i].val, fm, pvec, op, ia, ib)) {
                    work[i] = {work[i].val, op, ia, ib};
                    fixed_zero = true;
                    break;
                } else {
                    broken.push_back(i);
                }
            }
            if (fixed_zero) continue;
            if (broken.empty()) break;
            if (added >= max_add) return false;

            int fb = broken[0];
            fm.clear(); pvec.clear();
            for (int u = 0; u < wn; ++u) {
                if (u == fb || work[u].a == -2 || wanc[u].test(fb)) continue;
                fm.put(work[u].val, u);
                pvec.push_back({work[u].val, u});
            }
            i64 c0 = work[fb].val;
            vector<i64> cands, tmp;
            cands.reserve(pvec.size() * 4 + 4);
            for (auto& pr : pvec) add_inv(c0, pr.first, sinir, cands);
            if (c0 % 2 == 0) cands.push_back(c0 / 2);
            sort(cands.begin(), cands.end());
            cands.erase(unique(cands.begin(), cands.end()), cands.end());
            shuffle(cands.begin(), cands.end(), rng);

            i64 best_z = -1; char bz_op = '+'; int bz_a = -1, bz_b = -1, best_sc = -1;
            int lim = min((int)cands.size(), 1800);
            for (int ci = 0; ci < lim; ++ci) {
                i64 z = cands[ci];
                if (z < 1 || z > sinir || all_fm.get(z) >= 0) continue;
                char zop; int za, zb;
                if (!find_derivation_flat(z, fm, pvec, zop, za, zb)) continue;
                int sc = 1;
                for (size_t bi = 1; bi < broken.size() && bi <= 6; ++bi) {
                    int jb = broken[bi];
                    if (wanc[za].test(jb) || wanc[zb].test(jb)) continue;
                    i64 cj = work[jb].val;
                    tmp.clear(); add_inv(cj, z, sinir, tmp);
                    for (i64 req : tmp) {
                        int ru = all_fm.get(req);
                        if (req == z || (ru >= 0 && ru != jb && !wanc[ru].test(jb))) { sc++; break; }
                    }
                }
                if (sc > best_sc) {
                    best_sc = sc; best_z = z; bz_op = zop; bz_a = za; bz_b = zb;
                    if (sc == 1 + min((int)broken.size() - 1, 6)) break;
                }
            }

            if (best_z >= 0) {
                work.push_back({best_z, bz_op, bz_a, bz_b});
                added++;
                continue;
            }

            if (added + 2 <= max_add) {
                bool bridged = false;
                int lim2 = min((int)cands.size(), 160);
                for (int ci = 0; ci < lim2 && !bridged; ++ci) {
                    i64 z2 = cands[ci];
                    if (z2 < 1 || z2 > sinir || all_fm.get(z2) >= 0) continue;
                    tmp.clear();
                    for (auto& pr : pvec) add_inv(z2, pr.first, sinir, tmp);
                    if (z2 % 2 == 0) tmp.push_back(z2 / 2);
                    for (i64 z1 : tmp) {
                        if (z1 < 1 || z1 > sinir || z1 == z2 || all_fm.get(z1) >= 0) continue;
                        char op1; int a1, b1;
                        if (!find_derivation_flat(z1, fm, pvec, op1, a1, b1)) continue;
                        int iz1 = (int)work.size();
                        work.push_back({z1, op1, a1, b1});
                        fm.put(z1, iz1); pvec.push_back({z1, iz1});
                        char op2; int a2, b2;
                        if (find_derivation_flat(z2, fm, pvec, op2, a2, b2)) {
                            work.push_back({z2, op2, a2, b2});
                            added += 2;
                            d2_bridges++;
                            bridged = true;
                            break;
                        } else {
                            work.pop_back();
                            return false;
                        }
                    }
                }
                if (bridged) continue;
            }
            return false;
        }

        vector<DagNode> sched; vector<ProgStep> prog;
        if (!schedule_and_allocate(work, sched, prog)) return false;
        int diff = (int)sched.size() - (int)cur.size();
        if (diff > 0) return false;
        if (diff < 0) { cur = move(sched); shrunk = true; return true; }
        if ((rng() % 100) < 35) { cur = move(sched); plateau = true; return true; }
        return false;
    }
};

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    double kbn_seconds = 4.0;
    u64 base_seed = 20261212ULL;
    int run_mitm = 1;
    double pair_cap_seconds = 18.0;
    double single_mitm_cap_seconds = 65.0;
    if (argc >= 2) kbn_seconds = stod(argv[1]);
    if (argc >= 3) base_seed = stoull(argv[2]);
    if (argc >= 4) run_mitm = stoi(argv[3]);
    if (argc >= 5) pair_cap_seconds = min(18.0, stod(argv[4]));
    if (argc >= 6) single_mitm_cap_seconds = stod(argv[5]);

    Solver S;
    int nt, nsteps;
    if (!(cin >> S.ns >> nt >> nsteps >> S.sinir)) return 1;
    S.bas.resize(S.ns);
    unordered_set<i64> bas_set;
    for (int i = 0; i < S.ns; ++i) { cin >> S.bas[i]; bas_set.insert(S.bas[i]); }
    for (int i = 0; i < nt; ++i) { i64 t; cin >> t; if (!bas_set.count(t)) S.hedef.insert(t); }

    vector<i64> rval(YAZMAC, -1);
    vector<int> ridx(YAZMAC, -1);
    vector<DagNode> init_dag;
    for (int i = 0; i < S.ns; ++i) { rval[i] = S.bas[i]; ridx[i] = i; init_dag.push_back({S.bas[i], 'S', -1, -1}); }
    for (int k = 0; k < nsteps; ++k) {
        char op; int ra, rb, rd;
        cin >> op >> ra >> rb >> rd;
        i64 vc = 0;
        if (!eval_op(op, rval[ra], rval[rb], S.sinir, vc)) return 2;
        int idx = S.ns + k;
        init_dag.push_back({vc, op, ridx[ra], ridx[rb]});
        rval[rd] = vc; ridx[rd] = idx;
    }

    auto t0 = chrono::steady_clock::now();
    vector<DagNode> best_dag = S.dce_prune(init_dag);
    long long steiner_checked = 0, cones_tested = 0, pairs_tested = 0, mitm_evals = 0, d2_bridges = 0;
    long long mffc8_cones_tested = 0, mffc7_cones_tested = 0, pinned_subcones_tested = 0;
    bool pair_cap_hit = false;
    double single_mitm_sec = 0.0, pair_mitm_sec = 0.0;

    // Engine A: Bitset-Unfrozen Global Steiner (1-for-0, k-for-1, Parent-Child, Sibling-Pair, 3-for-2)
    while (S.global_steiner_pass(best_dag, steiner_checked, true)) {
        cerr << "[ENGINE-A] Global Steiner improved DAG to " << (best_dag.size() - S.ns) << endl;
    }

    // Engine B (DALGA-3 FIX):
    //   1) FIRST: S.mffc_mitm_pass (1-Output Post-Dominator MFFC >= 8 -> <=7 + 1-Node-Pinned 7->6 + MFFC == 7 -> <=6)
    //   2) SECOND: S.pair_mffc_mitm_pass with strict std::chrono::steady_clock 18.0s internal ceiling
    if (run_mitm != 0) {
        auto t_s0 = chrono::steady_clock::now();
        auto single_deadline = t_s0 + chrono::duration_cast<chrono::steady_clock::duration>(chrono::duration<double>(single_mitm_cap_seconds));
        while (S.mffc_mitm_pass(best_dag, cones_tested, mffc8_cones_tested, mffc7_cones_tested, pinned_subcones_tested, mitm_evals, single_deadline)) {
            while (S.global_steiner_pass(best_dag, steiner_checked, true)) {}
        }
        single_mitm_sec = chrono::duration<double>(chrono::steady_clock::now() - t_s0).count();

        auto t_p0 = chrono::steady_clock::now();
        auto pair_deadline = t_p0 + chrono::duration_cast<chrono::steady_clock::duration>(chrono::duration<double>(pair_cap_seconds));
        while (S.pair_mffc_mitm_pass(best_dag, pairs_tested, mitm_evals, pair_cap_hit, pair_deadline)) {
            while (S.global_steiner_pass(best_dag, steiner_checked, true)) {}
            auto extra_single_dl = chrono::steady_clock::now() + chrono::seconds(20);
            while (S.mffc_mitm_pass(best_dag, cones_tested, mffc8_cones_tested, mffc7_cones_tested, pinned_subcones_tested, mitm_evals, extra_single_dl)) {
                while (S.global_steiner_pass(best_dag, steiner_checked, true)) {}
            }
        }
        pair_mitm_sec = chrono::duration<double>(chrono::steady_clock::now() - t_p0).count();
    }

    // Engine C: Multi-Seed Parallel Unfrozen Explicit-DAG Block-KBN + Depth-2 MITM Bridges
    atomic<long long> total_iters(0), total_plateaus(0);
    if (kbn_seconds > 0.01) {
        int nseeds = min(8, max(1, omp_get_max_threads()));
        mutex best_mtx;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int si = 0; si < nseeds; ++si) {
            mt19937_64 rng(base_seed + (u64)si * 0x9e3779b97f4a7c15ULL);
            vector<DagNode> cur;
            { lock_guard<mutex> lk(best_mtx); cur = best_dag; }
            auto ts = chrono::steady_clock::now();
            long long loc_it = 0, loc_pl = 0, loc_st = 0, loc_d2 = 0;
            while (chrono::duration<double>(chrono::steady_clock::now() - ts).count() < kbn_seconds) {
                loc_it++;
                bool sh = false, pl = false;
                if (S.block_kbn_step(cur, rng, sh, pl, loc_d2)) {
                    if (sh) {
                        while (S.global_steiner_pass(cur, loc_st, false)) {}
                        lock_guard<mutex> lk(best_mtx);
                        if (cur.size() < best_dag.size()) {
                            best_dag = cur;
                            cerr << "[ENGINE-C] Seed " << si << " improved DAG to " << (best_dag.size() - S.ns) << endl;
                        }
                    } else if (pl) {
                        loc_pl++;
                        if (loc_pl % 50 == 0) {
                            if (S.global_steiner_pass(cur, loc_st, false)) {
                                lock_guard<mutex> lk(best_mtx);
                                if (cur.size() < best_dag.size()) {
                                    best_dag = cur;
                                    cerr << "[ENGINE-C+A] Plateau Steiner seed " << si << " improved DAG to " << (best_dag.size() - S.ns) << endl;
                                }
                            } else {
                                lock_guard<mutex> lk(best_mtx);
                                if (best_dag.size() < cur.size()) cur = best_dag;
                            }
                        }
                    }
                }
            }
            total_iters += loc_it;
            total_plateaus += loc_pl;
            #pragma omp atomic
            steiner_checked += loc_st;
            #pragma omp atomic
            d2_bridges += loc_d2;
        }
    }

    while (S.global_steiner_pass(best_dag, steiner_checked, true)) {}

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    vector<DagNode> final_sched;
    vector<ProgStep> best_prog;
    bool ok = S.schedule_and_allocate(best_dag, final_sched, best_prog);
    int min_free = 0;
    if (ok) S.allocate_registers_ex(final_sched, best_prog, min_free);

    cout << "STATS iters=" << total_iters.load()
         << " plateaus=" << total_plateaus.load()
         << " d2_bridges=" << d2_bridges
         << " steiner_checked=" << steiner_checked
         << " pairs_tested=" << pairs_tested
         << " cones_tested=" << cones_tested
         << " mffc8_cones_tested=" << mffc8_cones_tested
         << " mffc7_cones_tested=" << mffc7_cones_tested
         << " pinned_subcones_tested=" << pinned_subcones_tested
         << " mitm_evals=" << mitm_evals
         << " min_free_reg=" << min_free
         << " pair_cap_hit=" << (pair_cap_hit ? 1 : 0)
         << " single_mitm_sec=" << single_mitm_sec
         << " pair_mitm_sec=" << pair_mitm_sec
         << " sec=" << dt
         << " len=" << (ok ? (int)best_prog.size() : -1) << "\n";
    if (ok) {
        for (auto& st : best_prog) {
            cout << st.op << " " << st.ra << " " << st.rb << " " << st.rd << "\n";
        }
    }
    return ok ? 0 : 3;
}
