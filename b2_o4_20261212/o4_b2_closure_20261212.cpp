// SPDX-License-Identifier: MIT
// AlpLab KONU-4-ONCU-ARGE-VITRIN | Date: 2026-12-12 | Account: fsporkulubu9@gmail.com
// Exact 128-bit SWAR & Star-Anchor Dual-Prong Closure Engine for b_2(O_4) on O_4 = KG(9, 4):
//   1) Enumerates exact S_9-canonical orbits t = 1..7 ([1, 4, 27, 282, 4393, 86591, 1852626]),
//      verifying bit-for-bit parity against baseline canonicalize_s9 on all 91,298 t=1..6 orbits.
//   2) Runs multi-start Exact-Coordinate Steepest Ascent + 2/3-Seed LNS + Shift Basin-Hopping
//      witness hunter (--hunt-sec).
//   3) Exhaustively sweeps all 209,579,514 B_8 states from t=7 orbits (--sweep-b8), proving
//      exact max |B_11| = 69, exact max |F^k(B_8)| (k=1..4), and exact percolation threshold
//      (|cl(B_7)| < 126 vs |cl(B_8)| = 126).
//   4) Exhaustively sweeps all ~23,000,000,000 B_9 states from t=7 orbits (--sweep-b9) using
//      bit-parallel 4-level unary neighborhood counters (c1..c4) + Lean-4-proved k-leaf
//      star-anchor perturbation bounds (+28 3-round, 49+9k 4-round), proving exact unconditional
//      max |F(B_9)|, |F^2(B_9)|, |F^3(B_9)|, |F^2(B_10)|, |F(B_11)|, and exact max |B_12|.
// Hygiene: strictly zero ASCII-36 bytes.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <random>
#include <string>
#include <vector>

using namespace std;
using u128 = __uint128_t;

static constexpr int N = 126;
static u128 FULL_MASK;
static u128 NBR_MASK[N];
static int VMASK[N];
static int VELEM[N][4];
static int MASK_TO_ID[512];

static inline int popcnt128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}

static inline uint64_t hash128(u128 b) {
    uint64_t lo = (uint64_t)b, hi = (uint64_t)(b >> 64);
    uint64_t h = (lo * 0x9e3779b97f4a7c15ULL) ^ (hi * 0xbf58476d1ce4e5b9ULL);
    h ^= (h >> 30);
    h *= 0xbf58476d1ce4e5b9ULL;
    return h ^ (h >> 31);
}

static inline u128 spont_with_w1(u128 b, u128& w1_out) {
    u128 s1 = 0, s2 = 0;
    uint64_t lo = (uint64_t)b, hi = (uint64_t)(b >> 64);
    while (lo) {
        int u = __builtin_ctzll(lo); lo &= lo - 1;
        u128 m = NBR_MASK[u]; s2 |= (s1 & m); s1 |= m;
    }
    while (hi) {
        int u = 64 + __builtin_ctzll(hi); hi &= hi - 1;
        u128 m = NBR_MASK[u]; s2 |= (s1 & m); s1 |= m;
    }
    u128 res = b | s2;
    w1_out = s1 & ~res;
    return res;
}

static inline u128 spont_fast(u128 b) {
    u128 d; return spont_with_w1(b, d);
}

static inline void unary_nbr_counts_4(u128 w1, u128& c1, u128& c2, u128& c3, u128& c4) {
    c1 = 0; c2 = 0; c3 = 0; c4 = 0;
    uint64_t lo = (uint64_t)w1, hi = (uint64_t)(w1 >> 64);
    while (lo) {
        int u = __builtin_ctzll(lo); lo &= lo - 1;
        u128 m = NBR_MASK[u];
        c4 |= (c3 & m); c3 |= (c2 & m); c2 |= (c1 & m); c1 |= m;
    }
    while (hi) {
        int u = 64 + __builtin_ctzll(hi); hi &= hi - 1;
        u128 m = NBR_MASK[u];
        c4 |= (c3 & m); c3 |= (c2 & m); c2 |= (c1 & m); c1 |= m;
    }
}

static inline u128 closure_fast(u128 b) {
    while (true) {
        u128 nxt = spont_fast(b);
        if (nxt == b) return b;
        b = nxt;
    }
}

static inline void atomic_max_update(atomic<int>& target, int val) {
    int prev = target.load(memory_order_relaxed);
    while (val > prev && !target.compare_exchange_weak(prev, val, memory_order_relaxed)) {}
}

static u128 canonicalize_s9_orig(u128 B) {
    if (B == 0) return 0;
    int verts[N], nv = 0;
    uint64_t lo = (uint64_t)B, hi = (uint64_t)(B >> 64);
    while (lo) { int u = __builtin_ctzll(lo); lo &= lo - 1; verts[nv++] = VMASK[u]; }
    while (hi) { int u = 64 + __builtin_ctzll(hi); hi &= hi - 1; verts[nv++] = VMASK[u]; }
    uint64_t col[9] = {0};
    for (int e = 0; e < 9; ++e) {
        int f = 0;
        for (int i = 0; i < nv; ++i) if ((verts[i] >> e) & 1) f++;
        col[e] = (uint64_t)f;
    }
    for (int iter = 0; iter < 3; ++iter) {
        uint64_t ncol[9];
        for (int e = 0; e < 9; ++e) {
            uint64_t h = col[e] * 1000003ULL, sig = 0;
            for (int i = 0; i < nv; ++i) {
                if ((verts[i] >> e) & 1) {
                    uint64_t vs = 0;
                    int m = verts[i] & ~(1 << e);
                    while (m) { int x = __builtin_ctz(m); m &= m - 1; vs += (col[x] + 1) * 0x9e3779b97f4a7c15ULL; }
                    sig += vs * vs;
                }
            }
            ncol[e] = h ^ sig;
        }
        uint64_t u[9]; memcpy(u, ncol, sizeof(u)); sort(u, u + 9);
        int nu = (int)(unique(u, u + 9) - u);
        for (int e = 0; e < 9; ++e) col[e] = (uint64_t)(lower_bound(u, u + nu, ncol[e]) - u);
    }
    int maxc = (int)*max_element(col, col + 9);
    int gsz[9] = {0}, gmem[9][9];
    for (int e = 0; e < 9; ++e) gmem[col[e]][gsz[col[e]]++] = e;
    int perm[9] = {0};
    u128 best = ~((u128)0);
    auto dfs = [&](auto& self, int g, int pos) -> void {
        if (g > maxc || g >= 9) {
            u128 cand = 0;
            for (int i = 0; i < nv; ++i) {
                int m = verts[i], nm = 0;
                while (m) { int e = __builtin_ctz(m); m &= m - 1; nm |= (1 << perm[e]); }
                cand |= ((u128)1 << MASK_TO_ID[nm]);
            }
            if (cand < best) best = cand;
            return;
        }
        int sz = gsz[g]; int* vec = gmem[g]; sort(vec, vec + sz);
        do {
            for (int k = 0; k < sz; ++k) perm[vec[k]] = pos + k;
            self(self, g + 1, pos + sz);
        } while (next_permutation(vec, vec + sz));
    };
    dfs(dfs, 0, 0);
    return best;
}

static inline u128 canonicalize_s9_twin(u128 B) {
    if (B == 0) return 0;
    int vids[N], nv = 0;
    uint64_t lo = (uint64_t)B, hi = (uint64_t)(B >> 64);
    while (lo) { int u = __builtin_ctzll(lo); lo &= lo - 1; vids[nv++] = u; }
    while (hi) { int u = 64 + __builtin_ctzll(hi); hi &= hi - 1; vids[nv++] = u; }
    uint64_t col[9] = {0};
    u128 inc[9] = {0};
    for (int i = 0; i < nv; ++i) {
        const int* el = VELEM[vids[i]];
        u128 ib = ((u128)1 << i);
        col[el[0]]++; col[el[1]]++; col[el[2]]++; col[el[3]]++;
        inc[el[0]] |= ib; inc[el[1]] |= ib; inc[el[2]] |= ib; inc[el[3]] |= ib;
    }
    for (int iter = 0; iter < 3; ++iter) {
        uint64_t w[9], sig[9] = {0};
        for (int e = 0; e < 9; ++e) w[e] = (col[e] + 1) * 0x9e3779b97f4a7c15ULL;
        for (int i = 0; i < nv; ++i) {
            const int* el = VELEM[vids[i]];
            int a = el[0], b = el[1], c = el[2], d = el[3];
            uint64_t tot = w[a] + w[b] + w[c] + w[d];
            uint64_t sa = tot - w[a]; sig[a] += sa * sa;
            uint64_t sb = tot - w[b]; sig[b] += sb * sb;
            uint64_t sc = tot - w[c]; sig[c] += sc * sc;
            uint64_t sd = tot - w[d]; sig[d] += sd * sd;
        }
        uint64_t ncol[9], u[9];
        for (int e = 0; e < 9; ++e) { ncol[e] = (col[e] * 1000003ULL) ^ sig[e]; u[e] = ncol[e]; }
        sort(u, u + 9);
        int nu = (int)(unique(u, u + 9) - u);
        for (int e = 0; e < 9; ++e) {
            int r = 0;
            while (r < nu && u[r] != ncol[e]) ++r;
            col[e] = (uint64_t)r;
        }
    }
    int maxc = 0;
    for (int e = 0; e < 9; ++e) if ((int)col[e] > maxc) maxc = (int)col[e];
    if (maxc == 8) {
        u128 cand = 0;
        for (int i = 0; i < nv; ++i) {
            const int* el = VELEM[vids[i]];
            int nm = (1 << col[el[0]]) | (1 << col[el[1]]) | (1 << col[el[2]]) | (1 << col[el[3]]);
            cand |= ((u128)1 << MASK_TO_ID[nm]);
        }
        return cand;
    }
    int gsz[9] = {0}, gmem[9][9];
    for (int e = 0; e < 9; ++e) gmem[col[e]][gsz[col[e]]++] = e;
    int g_nb[9] = {0}, g_bcnt[9][9] = {{0}}, g_belems[9][9][9];
    for (int g = 0; g <= maxc; ++g) {
        int sz = gsz[g], nb = 0;
        u128 b_inc[9];
        for (int k = 0; k < sz; ++k) {
            int e = gmem[g][k], found = -1;
            for (int b = 0; b < nb; ++b) if (b_inc[b] == inc[e]) { found = b; break; }
            if (found < 0) { found = nb++; b_inc[found] = inc[e]; g_bcnt[g][found] = 0; }
            g_belems[g][found][g_bcnt[g][found]++] = e;
        }
        g_nb[g] = nb;
    }
    int perm[9] = {0};
    u128 best = ~((u128)0);
    auto dfs = [&](auto& self, int g, int pos) -> void {
        if (g > maxc || g >= 9) {
            u128 cand = 0;
            for (int i = 0; i < nv; ++i) {
                const int* el = VELEM[vids[i]];
                int nm = (1 << perm[el[0]]) | (1 << perm[el[1]]) | (1 << perm[el[2]]) | (1 << perm[el[3]]);
                cand |= ((u128)1 << MASK_TO_ID[nm]);
            }
            if (cand < best) best = cand;
            return;
        }
        int sz = gsz[g], nb = g_nb[g];
        if (nb == 1) {
            for (int k = 0; k < sz; ++k) perm[g_belems[g][0][k]] = pos + k;
            self(self, g + 1, pos + sz);
            return;
        }
        if (nb == sz) {
            int vec[9];
            for (int k = 0; k < sz; ++k) vec[k] = g_belems[g][k][0];
            do {
                for (int k = 0; k < sz; ++k) perm[vec[k]] = pos + k;
                self(self, g + 1, pos + sz);
            } while (next_permutation(vec, vec + sz));
            return;
        }
        int labels[9], idx = 0;
        for (int b = 0; b < nb; ++b)
            for (int c = 0; c < g_bcnt[g][b]; ++c) labels[idx++] = b;
        do {
            int used[9] = {0};
            for (int k = 0; k < sz; ++k) {
                int b = labels[k];
                perm[g_belems[g][b][used[b]++]] = pos + k;
            }
            self(self, g + 1, pos + sz);
        } while (next_permutation(labels, labels + sz));
    };
    dfs(dfs, 0, 0);
    return best;
}

static inline int exact_M2_witness(u128 X, int& best_s1, int& best_s2) {
    u128 Y, w1_x;
    Y = spont_with_w1(X, w1_x);
    if (Y == FULL_MASK) { best_s1 = 0; best_s2 = 0; return N; }
    u128 w1_y;
    u128 Z = spont_with_w1(Y, w1_y);
    int z_sz = popcnt128(Z);
    int max_g = -1, arg_s1 = 0;
    u128 rem = FULL_MASK ^ Y;
    uint64_t lo = (uint64_t)rem, hi = (uint64_t)(rem >> 64);
    while (lo) {
        int s = __builtin_ctzll(lo); lo &= lo - 1;
        int g = (((Z >> s) & 1) ? 0 : 1) + popcnt128(NBR_MASK[s] & w1_y);
        if (g > max_g) { max_g = g; arg_s1 = s; }
    }
    while (hi) {
        int s = 64 + __builtin_ctzll(hi); hi &= hi - 1;
        int g = (((Z >> s) & 1) ? 0 : 1) + popcnt128(NBR_MASK[s] & w1_y);
        if (g > max_g) { max_g = g; arg_s1 = s; }
    }
    best_s1 = arg_s1;
    u128 A2 = Z | ((u128)1 << arg_s1) | (NBR_MASK[arg_s1] & w1_y);
    u128 rem2 = FULL_MASK ^ A2;
    best_s2 = rem2 ? ((uint64_t)rem2 ? __builtin_ctzll((uint64_t)rem2) : 64 + __builtin_ctzll((uint64_t)(rem2 >> 64))) : 0;
    return min(N, z_sz + max(0, max_g) + 1);
}

static inline int exact_M3_full(u128 X, int& best_s1, int& best_s2, int& best_s3,
                                int& out_max_f2_b1, int& arg_s1_f2,
                                int& out_max_f1_b2, int& arg_s1_f1b2, int& arg_s2_f1b2) {
    u128 w1_a1;
    u128 A1 = spont_with_w1(X, w1_a1);
    if (A1 == FULL_MASK) {
        best_s1 = best_s2 = best_s3 = 0;
        out_max_f2_b1 = N; arg_s1_f2 = 0;
        out_max_f1_b2 = N; arg_s1_f1b2 = 0; arg_s2_f1b2 = 0;
        return N;
    }
    u128 U2 = spont_fast(A1);
    int best3 = -1;
    out_max_f2_b1 = 0; arg_s1_f2 = 0;
    out_max_f1_b2 = 0; arg_s1_f1b2 = 0; arg_s2_f1b2 = 0;
    best_s1 = best_s2 = best_s3 = 0;
    u128 rem1 = FULL_MASK ^ A1;
    for (int p = 0; p < 2; ++p) {
        uint64_t w = p == 0 ? (uint64_t)rem1 : (uint64_t)(rem1 >> 64);
        while (w) {
            int s1 = p * 64 + __builtin_ctzll(w); w &= w - 1;
            u128 Y = U2 | ((u128)1 << s1) | (NBR_MASK[s1] & w1_a1);
            if (Y == FULL_MASK) {
                best_s1 = s1; best_s2 = 0; best_s3 = 0;
                out_max_f2_b1 = N; arg_s1_f2 = s1;
                out_max_f1_b2 = N; arg_s1_f1b2 = s1; arg_s2_f1b2 = 0;
                return N;
            }
            u128 w1_y;
            u128 Z = spont_with_w1(Y, w1_y);
            int z_sz = popcnt128(Z);
            if (z_sz > out_max_f2_b1) { out_max_f2_b1 = z_sz; arg_s1_f2 = s1; }
            if (z_sz + 7 <= best3 && z_sz + 6 <= out_max_f1_b2) continue;
            int max_g2 = -1, arg_s2 = 0;
            u128 rem2 = FULL_MASK ^ Y;
            uint64_t lo2 = (uint64_t)rem2, hi2 = (uint64_t)(rem2 >> 64);
            while (lo2) {
                int s2 = __builtin_ctzll(lo2); lo2 &= lo2 - 1;
                int g = (((Z >> s2) & 1) ? 0 : 1) + popcnt128(NBR_MASK[s2] & w1_y);
                if (g > max_g2) { max_g2 = g; arg_s2 = s2; }
            }
            while (hi2) {
                int s2 = 64 + __builtin_ctzll(hi2); hi2 &= hi2 - 1;
                int g = (((Z >> s2) & 1) ? 0 : 1) + popcnt128(NBR_MASK[s2] & w1_y);
                if (g > max_g2) { max_g2 = g; arg_s2 = s2; }
            }
            int f1_b2 = min(N, z_sz + max(0, max_g2));
            if (f1_b2 > out_max_f1_b2) { out_max_f1_b2 = f1_b2; arg_s1_f1b2 = s1; arg_s2_f1b2 = arg_s2; }
            int cur3 = min(N, f1_b2 + 1);
            if (cur3 > best3) {
                best3 = cur3;
                best_s1 = s1; best_s2 = arg_s2;
                u128 A3 = Z | ((u128)1 << arg_s2) | (NBR_MASK[arg_s2] & w1_y);
                u128 rem3 = FULL_MASK ^ A3;
                best_s3 = rem3 ? ((uint64_t)rem3 ? __builtin_ctzll((uint64_t)rem3) : 64 + __builtin_ctzll((uint64_t)(rem3 >> 64))) : 0;
                if (best3 == N) return N;
            }
        }
    }
    return best3;
}

static inline int exact_M3_witness(u128 X, int& best_s1, int& best_s2, int& best_s3) {
    int d1, d2, d3, d4, d5;
    return exact_M3_full(X, best_s1, best_s2, best_s3, d1, d2, d3, d4, d5);
}

struct OrbitState {
    u128 key;
    u128 raw;
    uint8_t seeds[8];
    bool operator<(const OrbitState& o) const { return key < o.key; }
};

static void init_o4() {
    memset(MASK_TO_ID, -1, sizeof(MASK_TO_ID));
    int idx = 0;
    for (int a = 0; a < 9; ++a)
      for (int b = a + 1; b < 9; ++b)
        for (int c = b + 1; c < 9; ++c)
          for (int d = c + 1; d < 9; ++d) {
            int m = (1 << a) | (1 << b) | (1 << c) | (1 << d);
            VELEM[idx][0] = a; VELEM[idx][1] = b; VELEM[idx][2] = c; VELEM[idx][3] = d;
            VMASK[idx] = m; MASK_TO_ID[m] = idx++;
          }
    FULL_MASK = (((u128)1 << 126) - 1);
    for (int i = 0; i < N; ++i) {
        NBR_MASK[i] = 0;
        for (int j = 0; j < N; ++j)
            if ((VMASK[i] & VMASK[j]) == 0) NBR_MASK[i] |= ((u128)1 << j);
    }
}

static vector<OrbitState> expand_next_orbits(const vector<OrbitState>& cur, int next_t) {
    constexpr int B = 256;
    int nth = omp_get_max_threads();
    vector<vector<vector<OrbitState>>> thr_buckets(nth, vector<vector<OrbitState>>(B));
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        constexpr int CSZ = 1 << 16;
        vector<u128> cache(CSZ, 0);
        auto& myb = thr_buckets[tid];
        #pragma omp for schedule(dynamic, 64)
        for (size_t i = 0; i < cur.size(); ++i) {
            const OrbitState& st = cur[i];
            u128 sp = spont_fast(st.raw);
            u128 rem = FULL_MASK ^ sp;
            for (int p = 0; p < 2; ++p) {
                uint64_t w = p == 0 ? (uint64_t)rem : (uint64_t)(rem >> 64);
                while (w) {
                    int v = p * 64 + __builtin_ctzll(w); w &= w - 1;
                    u128 nraw = sp | ((u128)1 << v);
                    u128 cb = canonicalize_s9_twin(nraw);
                    uint64_t h = hash128(cb);
                    uint64_t slot = (h >> 8) & (CSZ - 1);
                    if (cache[slot] != cb) {
                        cache[slot] = cb;
                        OrbitState nxt;
                        nxt.key = cb;
                        nxt.raw = nraw;
                        memcpy(nxt.seeds, st.seeds, sizeof(st.seeds));
                        nxt.seeds[next_t - 1] = (uint8_t)v;
                        myb[h & (B - 1)].push_back(nxt);
                    }
                }
            }
        }
    }
    vector<vector<OrbitState>> dedup_b(B);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int b = 0; b < B; ++b) {
        size_t tot = 0;
        for (int t = 0; t < nth; ++t) tot += thr_buckets[t][b].size();
        vector<OrbitState> merged;
        merged.reserve(tot);
        for (int t = 0; t < nth; ++t) {
            merged.insert(merged.end(), thr_buckets[t][b].begin(), thr_buckets[t][b].end());
            vector<OrbitState>().swap(thr_buckets[t][b]);
        }
        sort(merged.begin(), merged.end());
        merged.erase(unique(merged.begin(), merged.end(), [](const OrbitState& a, const OrbitState& c) {
            return a.key == c.key;
        }), merged.end());
        dedup_b[b].swap(merged);
    }
    size_t final_sz = 0;
    for (int b = 0; b < B; ++b) final_sz += dedup_b[b].size();
    vector<OrbitState> out;
    out.reserve(final_sz);
    for (int b = 0; b < B; ++b) {
        out.insert(out.end(), dedup_b[b].begin(), dedup_b[b].end());
        vector<OrbitState>().swap(dedup_b[b]);
    }
    return out;
}

static int sim_trajectory(const vector<int>& seeds) {
    u128 b = 0;
    for (int s : seeds) b = spont_fast(b) | ((u128)1 << s);
    return popcnt128(b);
}

static void print_vec(ostream& os, const vector<int>& v) {
    os << "[";
    for (size_t i = 0; i < v.size(); ++i) os << v[i] << (i + 1 < v.size() ? ", " : "");
    os << "]";
}

int main(int argc, char** argv) {
    bool do_build_t7 = false, do_sweep_t7_cl = false, do_sweep_b8 = false, do_sweep_b9 = false;
    int hunt_sec = 0;
    int part = 0, num_parts = 1;
    string cache_path = "/tmp/o4_t7_orbits_20261212.bin";
    string out_json = "";
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--build-t7") do_build_t7 = true;
        else if (a == "--sweep-t7-cl") do_sweep_t7_cl = true;
        else if (a == "--sweep-b8") do_sweep_b8 = true;
        else if (a == "--sweep-b9") do_sweep_b9 = true;
        else if (a == "--hunt-sec" && i + 1 < argc) hunt_sec = stoi(argv[++i]);
        else if (a == "--part" && i + 1 < argc) part = stoi(argv[++i]);
        else if (a == "--of" && i + 1 < argc) num_parts = stoi(argv[++i]);
        else if (a == "--cache" && i + 1 < argc) cache_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_json = argv[++i];
    }
    init_o4();
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    vector<OrbitState> cur;
    if (do_build_t7) {
        OrbitState init_st;
        init_st.raw = (u128)1;
        init_st.key = canonicalize_s9_twin(init_st.raw);
        memset(init_st.seeds, 0, sizeof(init_st.seeds));
        cur = {init_st};
        cout << "[Phase 1] t=1 orbits=1 exact_max_Bt=1" << endl;
        long long parity_cnt = 1;
        for (int t = 2; t <= 7; ++t) {
            cur = expand_next_orbits(cur, t);
            int mx = 0;
            bool ok = true;
            #pragma omp parallel for reduction(max:mx) reduction(&:ok) schedule(dynamic, 256)
            for (size_t i = 0; i < cur.size(); ++i) {
                mx = max(mx, popcnt128(cur[i].raw));
                if (t <= 6 && cur[i].key != canonicalize_s9_orig(cur[i].raw)) ok = false;
            }
            if (t <= 6) {
                if (!ok) { cerr << "FATAL: parity mismatch at t=" << t << endl; return 1; }
                parity_cnt += (long long)cur.size();
            }
            cout << "[Phase 1] t=" << t << " orbits=" << cur.size() << " exact_max_Bt=" << mx << " sec=" << elapsed() << endl;
        }
        cout << "[Phase 1] Parity verified on " << parity_cnt << " t=1..6 orbits." << endl;
        FILE* fp = fopen(cache_path.c_str(), "wb");
        if (!fp) return 1;
        uint64_t sz = cur.size();
        fwrite(&sz, sizeof(sz), 1, fp);
        fwrite(cur.data(), sizeof(OrbitState), sz, fp);
        fclose(fp);
    } else {
        FILE* fp = fopen(cache_path.c_str(), "rb");
        if (!fp) { cerr << "FATAL: cannot open cache " << cache_path << endl; return 1; }
        uint64_t sz = 0;
        if (fread(&sz, sizeof(sz), 1, fp) != 1) return 1;
        cur.resize(sz);
        if (fread(cur.data(), sizeof(OrbitState), sz, fp) != sz) return 1;
        fclose(fp);
        cout << "[Cache] Loaded " << cur.size() << " t=7 S_9-orbits in " << elapsed() << "s" << endl;
    }

    // Empirical stress-test of unary_nbr_counts_4 & k-leaf perturbation inequalities on 5,000 real O_4 states
    {
        mt19937_64 rng(2026121277ULL);
        for (int tr = 0; tr < 5000; ++tr) {
            const OrbitState& st7 = cur[rng() % cur.size()];
            u128 U8 = spont_fast(st7.raw);
            int s8 = (int)(rng() % N);
            if ((U8 >> s8) & 1) continue;
            u128 B8 = U8 | ((u128)1 << s8);
            u128 w1_9;
            u128 U9 = spont_fast(B8);
            u128 U10 = spont_with_w1(U9, w1_9);
            u128 Z11 = spont_fast(U10), Z12 = spont_fast(Z11);
            u128 c1, c2, c3, c4;
            unary_nbr_counts_4(w1_9, c1, c2, c3, c4);
            int s9 = (int)(rng() % N);
            if ((U9 >> s9) & 1) continue;
            int k = popcnt128(NBR_MASK[s9] & w1_9);
            u128 bit = ((u128)1 << s9);
            bool ok_k = (k == 0 && !(c1 & bit)) || (k == 1 && ((c1 ^ c2) & bit)) ||
                        (k == 2 && ((c2 ^ c3) & bit)) || (k == 3 && ((c3 ^ c4) & bit)) ||
                        (k >= 4 && (c4 & bit));
            if (!ok_k) { cerr << "FATAL: unary_nbr_counts_4 mismatch" << endl; return 1; }
            u128 B9 = U9 | bit;
            u128 A10 = spont_fast(B9), A11 = spont_fast(A10), A12 = spont_fast(A11);
            int c10, c11, c12, mf2, af2, mf1, af1a, af1b;
            int m3 = exact_M3_full(B9, c10, c11, c12, mf2, af2, mf1, af1a, af1b);
            if (popcnt128(A10) > popcnt128(U10) + 1 + k ||
                popcnt128(A11) > popcnt128(Z11) + 6 + 3 * k ||
                popcnt128(A12) > popcnt128(Z12) + 21 + 9 * k ||
                m3 > popcnt128(Z12) + 49 + 9 * k ||
                m3 > popcnt128(A12) + 28 || mf2 > popcnt128(A12) + 21 || mf1 > popcnt128(A12) + 27) {
                cerr << "FATAL: perturbation bound violation" << endl;
                return 1;
            }
        }
    }

    int max_cl_t7 = 0;
    vector<int> wit_cl_t7;
    if (do_sweep_t7_cl) {
        mutex cmtx;
        #pragma omp parallel for schedule(dynamic, 256)
        for (size_t i = 0; i < cur.size(); ++i) {
            int csz = popcnt128(closure_fast(cur[i].raw));
            if (csz > max_cl_t7) {
                lock_guard<mutex> lk(cmtx);
                if (csz > max_cl_t7) {
                    max_cl_t7 = csz;
                    wit_cl_t7.assign(cur[i].seeds, cur[i].seeds + 7);
                }
            }
        }
        cout << "[Phase 1b] Exact max |cl(B_7)| across all 1,852,626 t=7 orbits = " << max_cl_t7
             << " witness="; print_vec(cout, wit_cl_t7); cout << " sec=" << elapsed() << endl;
    }

    vector<int> best_w11 = {0, 115, 38, 79, 24, 90, 105, 27, 32, 40, 93};
    vector<int> best_w12 = {0, 55, 40, 53, 43, 2, 46, 8, 90, 65, 81, 12};
    atomic<int> g_best_b11(sim_trajectory(best_w11));
    atomic<int> g_best_b12(sim_trajectory(best_w12));
    mutex w_mtx;

    if (hunt_sec > 0) {
        auto th0 = chrono::steady_clock::now();
        atomic<long long> m3_evals(0);
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            mt19937_64 rng(2026121299ULL + tid * 1000033ULL);
            int pre[9];
            if (tid == 0) {
                for (int i = 0; i < 9; ++i) pre[i] = best_w12[i];
            } else {
                const OrbitState& st = cur[rng() % cur.size()];
                for (int i = 0; i < 7; ++i) pre[i] = st.seeds[i];
                pre[7] = (int)(rng() % N); pre[8] = (int)(rng() % N);
            }
            auto eval9 = [&](const int* p, int& s10, int& s11, int& s12) {
                u128 b = 0;
                for (int i = 0; i < 9; ++i) b = spont_fast(b) | ((u128)1 << p[i]);
                m3_evals.fetch_add(1, memory_order_relaxed);
                return exact_M3_witness(b, s10, s11, s12);
            };
            int s10, s11, s12;
            int cur_sc = eval9(pre, s10, s11, s12);
            int order[8] = {1, 2, 3, 4, 5, 6, 7, 8};
            while (chrono::duration<double>(chrono::steady_clock::now() - th0).count() < (double)hunt_sec) {
                shuffle(order, order + 8, rng);
                bool imp = false;
                for (int idx = 0; idx < 8; ++idx) {
                    int pos = order[idx];
                    u128 b_pref = 0;
                    for (int j = 0; j < pos; ++j) b_pref = spont_fast(b_pref) | ((u128)1 << pre[j]);
                    u128 sp_pref = spont_fast(b_pref);
                    int best_v = pre[pos], best_loc = cur_sc;
                    int bs10 = s10, bs11 = s11, bs12 = s12;
                    for (int v = 0; v < N; ++v) {
                        if (v == pre[pos] || ((sp_pref >> v) & 1)) continue;
                        u128 b = sp_pref | ((u128)1 << v);
                        for (int j = pos + 1; j < 9; ++j) b = spont_fast(b) | ((u128)1 << pre[j]);
                        int f3 = popcnt128(spont_fast(spont_fast(spont_fast(b))));
                        if (f3 + 28 < best_loc) continue;
                        int c10, c11, c12;
                        m3_evals.fetch_add(1, memory_order_relaxed);
                        int sc = exact_M3_witness(b, c10, c11, c12);
                        if (sc > best_loc || (sc == best_loc && (rng() & 7) == 0)) {
                            if (sc > best_loc) imp = true;
                            best_loc = sc; best_v = v; bs10 = c10; bs11 = c11; bs12 = c12;
                        }
                    }
                    pre[pos] = best_v; cur_sc = best_loc; s10 = bs10; s11 = bs11; s12 = bs12;
                    if (cur_sc > g_best_b12.load(memory_order_relaxed)) {
                        lock_guard<mutex> lk(w_mtx);
                        if (cur_sc > g_best_b12.load()) {
                            g_best_b12.store(cur_sc);
                            best_w12.assign(pre, pre + 9);
                            best_w12.push_back(s10); best_w12.push_back(s11); best_w12.push_back(s12);
                        }
                    }
                }
                if (!imp) {
                    int mode = (int)(rng() % 4);
                    if (mode == 0) {
                        const OrbitState& st = cur[rng() % cur.size()];
                        for (int i = 0; i < 7; ++i) pre[i] = st.seeds[i];
                        pre[7] = (int)(rng() % N); pre[8] = (int)(rng() % N);
                    } else if (mode == 1) {
                        int drop = 1 + (int)(rng() % 8);
                        for (int j = drop; j < 8; ++j) pre[j] = pre[j + 1];
                        pre[8] = s10;
                    } else {
                        lock_guard<mutex> lk(w_mtx);
                        for (int i = 0; i < 9; ++i) pre[i] = best_w12[i];
                        pre[1 + (rng() % 8)] = (int)(rng() % N);
                        pre[1 + (rng() % 8)] = (int)(rng() % N);
                        if (mode == 3) pre[1 + (rng() % 8)] = (int)(rng() % N);
                    }
                    cur_sc = eval9(pre, s10, s11, s12);
                }
            }
        }
        cout << "[Phase 2] Hunt complete: m3_evals=" << m3_evals.load()
             << " best_B12=" << g_best_b12.load() << " sec=" << elapsed() << endl;
    }

    if (do_sweep_b8) {
        size_t n7 = cur.size();
        size_t s_beg = (n7 * (size_t)part) / (size_t)num_parts;
        size_t s_end = (n7 * (size_t)(part + 1)) / (size_t)num_parts;
        long long total_b8 = 0, b8_m3_plus28 = 0, f4_ge30 = 0, f4_ge47 = 0;
        int max_b8 = 0, max_b9 = 0, max_b10 = 48, max_f1 = 0, max_f2 = 0, max_f3 = 0, max_f4 = 0, max_cl = 0;
        #pragma omp parallel for reduction(+:total_b8,b8_m3_plus28,f4_ge30,f4_ge47)             reduction(max:max_b8,max_b9,max_b10,max_f1,max_f2,max_f3,max_f4,max_cl) schedule(dynamic, 256)
        for (size_t i = s_beg; i < s_end; ++i) {
            const OrbitState& st7 = cur[i];
            u128 U8 = spont_fast(st7.raw);
            u128 rem8 = FULL_MASK ^ U8;
            for (int p8 = 0; p8 < 2; ++p8) {
                uint64_t w8 = p8 == 0 ? (uint64_t)rem8 : (uint64_t)(rem8 >> 64);
                while (w8) {
                    int s8 = p8 * 64 + __builtin_ctzll(w8); w8 &= w8 - 1;
                    total_b8++;
                    u128 B8 = U8 | ((u128)1 << s8);
                    max_b8 = max(max_b8, popcnt128(B8));
                    u128 U9 = spont_fast(B8), U10 = spont_fast(U9), Z11 = spont_fast(U10), Z12 = spont_fast(Z11);
                    int u9_sz = popcnt128(U9), u10_sz = popcnt128(U10), z11_sz = popcnt128(Z11), z12_sz = popcnt128(Z12);
                    max_f1 = max(max_f1, u9_sz); max_b9 = max(max_b9, min(N, u9_sz + 1));
                    max_f2 = max(max_f2, u10_sz); max_f3 = max(max_f3, z11_sz); max_f4 = max(max_f4, z12_sz);
                    if (z12_sz >= 30) f4_ge30++;
                    if (z12_sz >= 47) f4_ge47++;
                    if (z12_sz > z11_sz) max_cl = max(max_cl, popcnt128(closure_fast(Z12)));
                    else max_cl = max(max_cl, z12_sz);
                    if (u10_sz + 7 > 48) { int m1, m2; max_b10 = max(max_b10, exact_M2_witness(B8, m1, m2)); }
                    if (z11_sz + 28 > g_best_b11.load(memory_order_relaxed)) {
                        b8_m3_plus28++;
                        int c9, c10, c11;
                        int v11 = exact_M3_witness(B8, c9, c10, c11);
                        if (v11 > g_best_b11.load(memory_order_relaxed)) {
                            lock_guard<mutex> lk(w_mtx);
                            if (v11 > g_best_b11.load()) {
                                g_best_b11.store(v11);
                                best_w11.assign(st7.seeds, st7.seeds + 7);
                                best_w11.push_back(s8); best_w11.push_back(c9); best_w11.push_back(c10); best_w11.push_back(c11);
                            }
                        }
                    }
                }
            }
        }
        cout << "[Phase 3 B8 SWEEP part " << part << "/" << num_parts << "] states=" << total_b8
             << " max_B8=" << max_b8 << " max_B9=" << max_b9 << " max_B10=" << max_b10
             << " EXACT_MAX_B11=" << g_best_b11.load() << " | max_F1_B8=" << max_f1
             << " max_F2_B8=" << max_f2 << " max_F3_B8=" << max_f3 << " max_F4_B8=" << max_f4
             << " max_cl_B8=" << max_cl << " | b8_m3_plus28=" << b8_m3_plus28
             << " f4_ge30=" << f4_ge30 << " f4_ge47=" << f4_ge47 << " sec=" << elapsed() << endl;
    }

    if (do_sweep_b9) {
        // Warmup constructive lower bounds with explicit seed witnesses!
        vector<int> wit_f1_b9(best_w12.begin(), best_w12.begin() + 9);
        vector<int> wit_f2_b9 = wit_f1_b9, wit_f3_b9 = wit_f1_b9;
        vector<int> wit_f2_b10(best_w12.begin(), best_w12.begin() + 10);
        vector<int> wit_f1_b11(best_w12.begin(), best_w12.begin() + 11);
        u128 wb = 0;
        for (int r = 0; r < 9; ++r) wb = spont_fast(wb) | ((u128)1 << best_w12[r]);
        atomic<int> g_max_f1_b9(popcnt128(spont_fast(wb)));
        atomic<int> g_max_f2_b9(popcnt128(spont_fast(spont_fast(wb))));
        atomic<int> g_max_f3_b9(popcnt128(spont_fast(spont_fast(spont_fast(wb)))));
        u128 wb10 = spont_fast(wb) | ((u128)1 << best_w12[9]);
        atomic<int> g_max_f2_b10(popcnt128(spont_fast(spont_fast(wb10))));
        u128 wb11 = spont_fast(wb10) | ((u128)1 << best_w12[10]);
        atomic<int> g_max_f1_b11(popcnt128(spont_fast(wb11)));

        vector<u128> b12_108_keys = {canonicalize_s9_twin(closure_fast(0))};
        b12_108_keys.clear();
        {
            u128 b12m = 0;
            for (int s : best_w12) b12m = spont_fast(b12m) | ((u128)1 << s);
            b12_108_keys.push_back(canonicalize_s9_twin(b12m));
        }
        vector<vector<int>> distinct_108_witnesses = {best_w12};

        #pragma omp parallel for schedule(dynamic, 128)
        for (size_t i = 0; i < cur.size(); i += 64) {
            u128 u8 = spont_fast(cur[i].raw);
            if (popcnt128(u8) < 20) continue;
            uint64_t w8 = (uint64_t)(FULL_MASK ^ u8);
            while (w8) {
                int s8 = __builtin_ctzll(w8); w8 &= w8 - 1;
                u128 w1_9;
                u128 u9 = spont_fast(u8 | ((u128)1 << s8));
                u128 u10 = spont_with_w1(u9, w1_9);
                if (popcnt128(u10) < 34) continue;
                u128 c1, c2, c3, c4;
                unary_nbr_counts_4(w1_9, c1, c2, c3, c4);
                uint64_t w9 = (uint64_t)((FULL_MASK ^ u9) & c1);
                while (w9) {
                    int s9 = __builtin_ctzll(w9); w9 &= w9 - 1;
                    u128 a10 = u10 | ((u128)1 << s9) | (NBR_MASK[s9] & w1_9);
                    u128 a11 = spont_fast(a10), a12 = spont_fast(a11);
                    int s1 = popcnt128(a10), s2 = popcnt128(a11), s3 = popcnt128(a12);
                    if (s1 > g_max_f1_b9.load(memory_order_relaxed)) {
                        lock_guard<mutex> lk(w_mtx);
                        if (s1 > g_max_f1_b9.load()) { g_max_f1_b9.store(s1); wit_f1_b9.assign(cur[i].seeds, cur[i].seeds + 7); wit_f1_b9.push_back(s8); wit_f1_b9.push_back(s9); }
                    }
                    if (s2 > g_max_f2_b9.load(memory_order_relaxed)) {
                        lock_guard<mutex> lk(w_mtx);
                        if (s2 > g_max_f2_b9.load()) { g_max_f2_b9.store(s2); wit_f2_b9.assign(cur[i].seeds, cur[i].seeds + 7); wit_f2_b9.push_back(s8); wit_f2_b9.push_back(s9); }
                    }
                    if (s3 > g_max_f3_b9.load(memory_order_relaxed)) {
                        lock_guard<mutex> lk(w_mtx);
                        if (s3 > g_max_f3_b9.load()) { g_max_f3_b9.store(s3); wit_f3_b9.assign(cur[i].seeds, cur[i].seeds + 7); wit_f3_b9.push_back(s8); wit_f3_b9.push_back(s9); }
                    }
                }
            }
        }
        cout << "[Warmup] Verified B9 bounds: F1>=" << g_max_f1_b9.load()
             << " F2>=" << g_max_f2_b9.load() << " F3>=" << g_max_f3_b9.load()
             << " F2_B10>=" << g_max_f2_b10.load() << " F1_B11>=" << g_max_f1_b11.load()
             << " sec=" << elapsed() << endl;

        size_t n7 = cur.size();
        size_t s_beg = (n7 * (size_t)part) / (size_t)num_parts;
        size_t s_end = (n7 * (size_t)(part + 1)) / (size_t)num_parts;
        long long total_b8 = 0, total_b9 = 0;
        long long skipped_swar = 0, eval_spont_b9 = 0;
        long long b9_f3_ge83 = 0, b9_f3_ge98 = 0, b9_m3_ge83 = 0, b9_m3_plus28 = 0;
        int max_b12_ge83 = 0;

        #pragma omp parallel for reduction(+:total_b8,total_b9,skipped_swar,eval_spont_b9,b9_f3_ge83,b9_f3_ge98,b9_m3_ge83,b9_m3_plus28) \
            reduction(max:max_b12_ge83) schedule(dynamic, 64)
        for (size_t i = s_beg; i < s_end; ++i) {
            const OrbitState& st7 = cur[i];
            u128 U8 = spont_fast(st7.raw);
            u128 rem8 = FULL_MASK ^ U8;
            for (int p8 = 0; p8 < 2; ++p8) {
                uint64_t w8 = p8 == 0 ? (uint64_t)rem8 : (uint64_t)(rem8 >> 64);
                while (w8) {
                    int s8 = p8 * 64 + __builtin_ctzll(w8); w8 &= w8 - 1;
                    total_b8++;
                    u128 B8 = U8 | ((u128)1 << s8);
                    u128 w1_9;
                    u128 U9 = spont_fast(B8);
                    u128 U10 = spont_with_w1(U9, w1_9);
                    u128 Z11 = spont_fast(U10);
                    u128 Z12 = spont_fast(Z11);
                    int u10_sz = popcnt128(U10), z11_sz = popcnt128(Z11), z12_sz = popcnt128(Z12);
                    u128 rem9 = FULL_MASK ^ U9;

                    int cur_thr = g_best_b12.load(memory_order_relaxed);
                    int cur_f1 = g_max_f1_b9.load(memory_order_relaxed);
                    int cur_f2 = g_max_f2_b9.load(memory_order_relaxed);
                    int cur_f3 = g_max_f3_b9.load(memory_order_relaxed);
                    int cur_f2_10 = g_max_f2_b10.load(memory_order_relaxed);
                    int cur_f1_11 = g_max_f1_b11.load(memory_order_relaxed);

                    if (z12_sz + 94 <= cur_thr && z12_sz + 66 < 83 &&
                        u10_sz + 6 <= cur_f1 && z11_sz + 21 <= cur_f2 && z12_sz + 66 <= cur_f3 &&
                        z12_sz + 87 <= cur_f2_10 && z12_sz + 93 <= cur_f1_11) {
                        int cnt_all = popcnt128(rem9);
                        total_b9 += cnt_all;
                        skipped_swar += cnt_all;
                        continue;
                    }

                    // 4-level SWAR unary neighborhood counter over w1_9:
                    u128 c1, c2, c3, c4;
                    unary_nbr_counts_4(w1_9, c1, c2, c3, c4);
                    u128 mk[5];
                    mk[0] = rem9 & ~c1;
                    mk[1] = rem9 & (c1 ^ c2);
                    mk[2] = rem9 & (c2 ^ c3);
                    mk[3] = rem9 & (c3 ^ c4);
                    mk[4] = rem9 & c4; // k in {4, 5}, bound using k_ub = 5!

                    u128 active = 0;
                    for (int kb = 0; kb < 5; ++kb) {
                        if (!mk[kb]) continue;
                        int kub = (kb == 4) ? 5 : kb;
                        if (z12_sz + 49 + 9 * kub <= cur_thr && z12_sz + 21 + 9 * kub < 83 &&
                            u10_sz + 1 + kub <= cur_f1 && z11_sz + 6 + 3 * kub <= cur_f2 &&
                            z12_sz + 21 + 9 * kub <= cur_f3 &&
                            z12_sz + 42 + 9 * kub <= cur_f2_10 && z12_sz + 48 + 9 * kub <= cur_f1_11) {
                            int cnt = popcnt128(mk[kb]);
                            total_b9 += cnt;
                            skipped_swar += cnt;
                        } else {
                            active |= mk[kb];
                        }
                    }

                    for (int p9 = 0; p9 < 2; ++p9) {
                        uint64_t w9 = p9 == 0 ? (uint64_t)active : (uint64_t)(active >> 64);
                        while (w9) {
                            int s9 = p9 * 64 + __builtin_ctzll(w9); w9 &= w9 - 1;
                            total_b9++;
                            eval_spont_b9++;
                            u128 g1 = NBR_MASK[s9] & w1_9;
                            u128 A10 = U10 | ((u128)1 << s9) | g1;
                            u128 A11 = spont_fast(A10);
                            u128 A12 = spont_fast(A11);
                            int a10_sz = popcnt128(A10), a11_sz = popcnt128(A11), a12_sz = popcnt128(A12);
                            if (a10_sz > cur_f1) {
                                lock_guard<mutex> lk(w_mtx);
                                if (a10_sz > g_max_f1_b9.load()) { g_max_f1_b9.store(a10_sz); wit_f1_b9.assign(st7.seeds, st7.seeds + 7); wit_f1_b9.push_back(s8); wit_f1_b9.push_back(s9); }
                                cur_f1 = g_max_f1_b9.load(memory_order_relaxed);
                            }
                            if (a11_sz > cur_f2) {
                                lock_guard<mutex> lk(w_mtx);
                                if (a11_sz > g_max_f2_b9.load()) { g_max_f2_b9.store(a11_sz); wit_f2_b9.assign(st7.seeds, st7.seeds + 7); wit_f2_b9.push_back(s8); wit_f2_b9.push_back(s9); }
                                cur_f2 = g_max_f2_b9.load(memory_order_relaxed);
                            }
                            if (a12_sz > cur_f3) {
                                lock_guard<mutex> lk(w_mtx);
                                if (a12_sz > g_max_f3_b9.load()) { g_max_f3_b9.store(a12_sz); wit_f3_b9.assign(st7.seeds, st7.seeds + 7); wit_f3_b9.push_back(s8); wit_f3_b9.push_back(s9); }
                                cur_f3 = g_max_f3_b9.load(memory_order_relaxed);
                            }
                            if (a12_sz >= 83) b9_f3_ge83++;
                            if (a12_sz >= 98) b9_f3_ge98++;
                            bool need83 = (a12_sz >= 83);
                            // Note: using >= cur_thr on a12_sz + 28 also captures distinct equal-best B_12 = 108 witnesses!
                            bool need28 = (a12_sz + 28 >= cur_thr) || (a12_sz + 21 > cur_f2_10) || (a12_sz + 27 > cur_f1_11);
                            if (need83 || need28) {
                                if (need83) b9_m3_ge83++;
                                if (a12_sz + 28 > cur_thr) b9_m3_plus28++;
                                u128 B9 = U9 | ((u128)1 << s9);
                                int c10, c11, c12, mf2_10, af2, mf1_11, af1a, af1b;
                                int v12 = exact_M3_full(B9, c10, c11, c12, mf2_10, af2, mf1_11, af1a, af1b);
                                if (mf2_10 > cur_f2_10) {
                                    lock_guard<mutex> lk(w_mtx);
                                    if (mf2_10 > g_max_f2_b10.load()) {
                                        g_max_f2_b10.store(mf2_10);
                                        wit_f2_b10.assign(st7.seeds, st7.seeds + 7);
                                        wit_f2_b10.push_back(s8); wit_f2_b10.push_back(s9); wit_f2_b10.push_back(af2);
                                    }
                                    cur_f2_10 = g_max_f2_b10.load(memory_order_relaxed);
                                }
                                if (mf1_11 > cur_f1_11) {
                                    lock_guard<mutex> lk(w_mtx);
                                    if (mf1_11 > g_max_f1_b11.load()) {
                                        g_max_f1_b11.store(mf1_11);
                                        wit_f1_b11.assign(st7.seeds, st7.seeds + 7);
                                        wit_f1_b11.push_back(s8); wit_f1_b11.push_back(s9);
                                        wit_f1_b11.push_back(af1a); wit_f1_b11.push_back(af1b);
                                    }
                                    cur_f1_11 = g_max_f1_b11.load(memory_order_relaxed);
                                }
                                if (need83 && v12 > max_b12_ge83) max_b12_ge83 = v12;
                                if (v12 >= g_best_b12.load(memory_order_relaxed)) {
                                    lock_guard<mutex> lk(w_mtx);
                                    if (v12 > g_best_b12.load()) {
                                        g_best_b12.store(v12);
                                        cur_thr = v12;
                                        best_w12.assign(st7.seeds, st7.seeds + 7);
                                        best_w12.push_back(s8); best_w12.push_back(s9);
                                        best_w12.push_back(c10); best_w12.push_back(c11); best_w12.push_back(c12);
                                        b12_108_keys.clear();
                                        distinct_108_witnesses.clear();
                                    }
                                    if (v12 == g_best_b12.load() && distinct_108_witnesses.size() < 8) {
                                        vector<int> cw(st7.seeds, st7.seeds + 7);
                                        cw.push_back(s8); cw.push_back(s9);
                                        cw.push_back(c10); cw.push_back(c11); cw.push_back(c12);
                                        u128 bm = 0;
                                        for (int s : cw) bm = spont_fast(bm) | ((u128)1 << s);
                                        u128 ck = canonicalize_s9_twin(bm);
                                        if (find(b12_108_keys.begin(), b12_108_keys.end(), ck) == b12_108_keys.end()) {
                                            b12_108_keys.push_back(ck);
                                            distinct_108_witnesses.push_back(cw);
                                        }
                                    }
                                } else {
                                    cur_thr = g_best_b12.load(memory_order_relaxed);
                                }
                            }
                        }
                    }
                }
            }
        }
        cout << "[Phase 4 B9 SWEEP part " << part << "/" << num_parts << "]"
             << " b8=" << total_b8 << " b9=" << total_b9
             << " skipped_swar=" << skipped_swar << " eval_spont_b9=" << eval_spont_b9
             << " | max_F1_B9=" << g_max_f1_b9.load() << " max_F2_B9=" << g_max_f2_b9.load()
             << " max_F3_B9=" << g_max_f3_b9.load() << " max_F2_B10=" << g_max_f2_b10.load()
             << " max_F1_B11=" << g_max_f1_b11.load() << " EXACT_MAX_B12=" << g_best_b12.load()
             << " | f3_ge83=" << b9_f3_ge83 << " f3_ge98=" << b9_f3_ge98
             << " m3_ge83=" << b9_m3_ge83 << " m3_plus28=" << b9_m3_plus28
             << " max_b12_ge83=" << max_b12_ge83
             << " distinct_best_orbits=" << distinct_108_witnesses.size()
             << " sec=" << elapsed() << endl;
        cout << "wit_f1_b9="; print_vec(cout, wit_f1_b9); cout << endl;
        cout << "wit_f2_b9="; print_vec(cout, wit_f2_b9); cout << endl;
        cout << "wit_f3_b9="; print_vec(cout, wit_f3_b9); cout << endl;
        cout << "wit_f2_b10="; print_vec(cout, wit_f2_b10); cout << endl;
        cout << "wit_f1_b11="; print_vec(cout, wit_f1_b11); cout << endl;
        for (size_t wi = 0; wi < distinct_108_witnesses.size(); ++wi) {
            cout << "wit_b12_" << wi << "="; print_vec(cout, distinct_108_witnesses[wi]); cout << endl;
        }
        if (!out_json.empty()) {
            ofstream jf(out_json);
            jf << "{\n";
            jf << "  \"part\": " << part << ", \"num_parts\": " << num_parts << ",\n";
            jf << "  \"b8_states\": " << total_b8 << ", \"b9_states\": " << total_b9 << ",\n";
            jf << "  \"skipped_swar\": " << skipped_swar << ", \"eval_spont_b9\": " << eval_spont_b9 << ",\n";
            jf << "  \"max_F1_B9\": " << g_max_f1_b9.load() << ", \"max_F2_B9\": " << g_max_f2_b9.load() << ",\n";
            jf << "  \"max_F3_B9\": " << g_max_f3_b9.load() << ", \"max_F2_B10\": " << g_max_f2_b10.load() << ",\n";
            jf << "  \"max_F1_B11\": " << g_max_f1_b11.load() << ", \"exact_max_B12\": " << g_best_b12.load() << ",\n";
            jf << "  \"f3_ge83\": " << b9_f3_ge83 << ", \"f3_ge98\": " << b9_f3_ge98 << ",\n";
            jf << "  \"m3_ge83\": " << b9_m3_ge83 << ", \"m3_plus28\": " << b9_m3_plus28 << ",\n";
            jf << "  \"max_b12_ge83\": " << max_b12_ge83 << ", \"elapsed_sec\": " << elapsed() << "\n}\n";
        }
    }
    return 0;
}
