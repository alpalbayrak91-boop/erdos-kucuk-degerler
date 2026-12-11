#!/usr/bin/env python3
"""
STRAT-7A2C17EFC3 (v26): Shannon Capacity C7^5 (>= 368 target) on Colab Pro/Ultra
New methods vs v1..v25:
  Stage 1: 8-Thread C++17 OpenMP NuMVC/DLS + Exact 3-Ejection Residual Branch-and-Bound MIS
           (when hitting a 1-conflict 368 pair (u1,u2), ejects {u1,u2,w} and runs exact B&B
           on the unblocked residual free graph U to pack >=4 codewords directly).
  Stage 2a: Diagonal Hyperplane 2-Layer Slab CP-SAT:
            frees 2 consecutive diagonal hyperplanes (sum(a_k * x_k) mod 7 in {r0, r1})
            transverse to all coordinate-axis slabs tested in v24/v25.
  Stage 2b: Cross-Basin Aut(C7^5)-Aligned Path-Relinking CP-SAT:
            aligns distinct-spectrum 367-codes under Aut(C7^5) (permutations, shifts, reflections)
            to maximize |A cap g(B)|, freezes the intersection, and solves the residual via CP-SAT.
Outputs verified JSON between ===JSON_START=== and ===JSON_END===.
"""

import hashlib
import json
import os
import platform
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter

T0 = time.time()

try:
    import ortools
    from ortools.sat.python import cp_model
except ImportError:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "ortools"])
    import ortools
    from ortools.sat.python import cp_model

V24_SEED_367 = [
    [0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],
    [0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],
    [0,1,6,2,4],[0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],
    [0,2,5,2,6],[0,2,6,0,3],[0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],
    [0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],[0,4,0,3,0],[0,4,1,0,4],[0,4,2,2,1],[0,4,3,6,5],
    [0,4,4,1,2],[0,4,5,3,6],[0,4,6,0,3],[0,5,0,1,6],[0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],
    [0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,5,2],[0,6,0,1,4],[0,6,1,3,1],[0,6,2,0,5],
    [0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],[1,0,1,6,1],
    [1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,4,2,5],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],
    [1,1,1,4,0],[1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],
    [1,2,0,0,1],[1,2,1,4,5],[1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],
    [1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],[1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],
    [1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],[1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],
    [1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],[1,5,4,4,2],[1,5,5,1,5],
    [1,5,5,6,6],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],[1,6,4,2,0],[1,6,5,6,4],
    [1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],[2,0,4,5,0],
    [2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,5,5],
    [2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],
    [2,2,4,3,4],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],
    [2,3,3,6,5],[2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],
    [2,4,3,0,0],[2,4,4,4,4],[2,4,5,6,1],[2,5,0,4,1],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],
    [2,5,3,5,6],[2,5,4,2,2],[2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,0,4,6],[2,6,1,6,3],
    [2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],[2,6,6,0,2],[3,0,0,0,5],[3,0,1,2,2],
    [3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],[3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],
    [3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],[3,2,0,3,2],[3,2,1,5,0],
    [3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,5,3,2],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],
    [3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],
    [3,4,1,6,0],[3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,4,6,2,5],
    [3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],[3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],
    [3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],[3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],
    [3,6,6,5,3],[4,0,0,3,6],[4,0,0,5,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],[4,0,4,1,1],
    [4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],
    [4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],
    [4,2,4,4,6],[4,2,4,6,5],[4,2,5,1,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],
    [4,3,2,5,3],[4,3,4,0,0],[4,3,4,4,4],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],
    [4,4,3,3,1],[4,4,4,0,5],[4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],
    [4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],[4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],
    [4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],[4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],
    [5,0,0,1,0],[5,0,1,5,4],[5,0,2,0,1],[5,0,3,4,5],[5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],
    [5,1,0,1,5],[5,1,1,3,2],[5,1,2,5,0],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],[5,1,6,4,2],
    [5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],[5,2,5,6,3],
    [5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,2,6,0],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],
    [5,4,0,0,4],[5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],
    [5,4,6,3,0],[5,5,0,5,3],[5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],
    [5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],[5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],
    [5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],[6,0,3,2,0],[6,0,3,2,5],[6,0,4,6,4],
    [6,0,5,1,1],[6,0,6,4,5],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],
    [6,1,4,4,3],[6,1,5,6,0],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],
    [6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],
    [6,3,4,0,0],[6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,4,1],[6,4,2,4,6],
    [6,4,4,3,1],[6,4,5,5,6],[6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,4],[6,5,2,2,6],[6,5,3,6,3],
    [6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],[6,6,0,3,3],[6,6,1,5,1],[6,6,3,4,2],
    [6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0]
]

SMOKE = ("--smoke" in sys.argv)
BUDGET_CPP_STAGE1 = 3.0 if SMOKE else 50.0
BUDGET_DIAG_SLAB = 2.5 if SMOKE else 42.0
BUDGET_PATH_RELINK = 2.5 if SMOKE else 28.0


def tuple_to_id(t):
    return (((t[0]*7 + t[1])*7 + t[2])*7 + t[3])*7 + t[4]


def id_to_tuple(v):
    res = [0]*5
    for i in range(4, -1, -1):
        res[i] = v % 7
        v //= 7
    return res


def verify_c7_5_code(codewords, check_cliques=True):
    ids = sorted({tuple_to_id(c) for c in codewords})
    if len(ids) != len(codewords):
        return {"ok": False, "reason": "duplicate_codewords"}
    pts = [id_to_tuple(v) for v in ids]
    conflicts = 0
    n = len(pts)
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            adj = True
            for k in range(5):
                d = abs(a[k] - b[k])
                if d > 1 and d < 6:
                    adj = False
                    break
            if adj:
                conflicts += 1
    in_set = bytearray(16807)
    for v in ids:
        in_set[v] = 1
    clique_violations = 0
    if check_cliques:
        for c0 in range(7):
            for c1 in range(7):
                for c2 in range(7):
                    for c3 in range(7):
                        for c4 in range(7):
                            cnt = 0
                            for m in range(32):
                                v = (((((c0 + (m & 1)) % 7)*7 + ((c1 + ((m >> 1) & 1)) % 7))*7 +
                                      ((c2 + ((m >> 2) & 1)) % 7))*7 + ((c3 + ((m >> 3) & 1)) % 7))*7 + ((c4 + ((m >> 4) & 1)) % 7)
                                cnt += in_set[v]
                            if cnt > 1:
                                clique_violations += 1
    lee_hist = Counter()
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            prof = tuple(sorted(min(abs(a[k] - b[k]), 7 - abs(a[k] - b[k])) for k in range(5)))
            lee_hist[prof] += 1
    spec_str = json.dumps(sorted(lee_hist.items()), separators=(",", ":"))
    spec_hash = hashlib.sha256(spec_str.encode()).hexdigest()[:16]
    canon_str = json.dumps(pts, separators=(",", ":"))
    sha = hashlib.sha256(canon_str.encode()).hexdigest()
    return {
        "ok": (conflicts == 0 and clique_violations == 0),
        "size": n,
        "conflicts": conflicts,
        "clique_violations": clique_violations,
        "theta_lb": round(n ** 0.2, 8),
        "lee_spectrum_sha256_16": spec_hash,
        "sha256": sha,
    }


CPP_CODE = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 16807;
static constexpr int DEG = 242;
static int ADJ[N][DEG];
static int COORDS[N][5];

inline bool is_adj_c7_5(int u, int v) {
    if (u == v) return false;
    for (int k = 0; k < 5; ++k) {
        int d = abs(COORDS[u][k] - COORDS[v][k]);
        if (d > 1 && d < 6) return false;
    }
    return true;
}

void build_graph() {
    for (int v = 0; v < N; ++v) {
        int x = v;
        for (int k = 4; k >= 0; --k) { COORDS[v][k] = x % 7; x /= 7; }
    }
    for (int v = 0; v < N; ++v) {
        int idx = 0;
        for (int d0 = -1; d0 <= 1; ++d0)
        for (int d1 = -1; d1 <= 1; ++d1)
        for (int d2 = -1; d2 <= 1; ++d2)
        for (int d3 = -1; d3 <= 1; ++d3)
        for (int d4 = -1; d4 <= 1; ++d4) {
            if (d0==0 && d1==0 && d2==0 && d3==0 && d4==0) continue;
            int u = ((((COORDS[v][0]+d0+7)%7)*7 + (COORDS[v][1]+d1+7)%7)*7 + (COORDS[v][2]+d2+7)%7)*7;
            u = (u + (COORDS[v][3]+d3+7)%7)*7 + (COORDS[v][4]+d4+7)%7;
            ADJ[v][idx++] = u;
        }
    }
}

struct XorShift64 {
    uint64_t s;
    XorShift64(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        return s = x;
    }
    inline int randint(int lo, int hi) { return lo + (int)(next() % (uint64_t)(hi - lo + 1)); }
};

// Exact branch-and-bound MIS on small residual free graph U (|U| <= 64)
bool exact_mis_ge_k(const vector<int>& U, int target_k, vector<int>& chosen_out) {
    int m = (int)U.size();
    if (m < target_k || m > 64) return false;
    uint64_t non_adj[64];
    uint64_t all_m = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    for (int i = 0; i < m; ++i) {
        uint64_t na = all_m & ~(1ULL << i);
        for (int j = 0; j < m; ++j) {
            if (i != j && is_adj_c7_5(U[i], U[j])) na &= ~(1ULL << j);
        }
        non_adj[i] = na;
    }
    vector<int> cur;
    cur.reserve(target_k);
    function<bool(uint64_t, int)> dfs = [&](uint64_t cand, int need) -> bool {
        if (need == 0) return true;
        if (__builtin_popcountll(cand) < need) return false;
        uint64_t mm = cand;
        while (mm) {
            if (__builtin_popcountll(mm) < need) break;
            int v = __builtin_ctzll(mm);
            mm &= mm - 1;
            cur.push_back(U[v]);
            if (dfs(mm & non_adj[v], need - 1)) return true;
            cur.pop_back();
        }
        return false;
    };
    if (dfs(all_m, target_k)) {
        chosen_out = cur;
        return true;
    }
    return false;
}

int main(int argc, char** argv) {
    double budget_sec = atof(argv[1]);
    string seed_file = argv[2];
    string out_file = argv[3];

    build_graph();

    vector<int> seed_v24;
    {
        ifstream fin(seed_file);
        int x;
        while (fin >> x) seed_v24.push_back(x);
    }

    int nthreads = omp_get_max_threads();
    double t_start = omp_get_wtime();

    long long total_steps = 0;
    long long total_3eject_bb = 0;
    long long one_conf_368_hits = 0;
    int global_found_368 = 0;
    vector<int> found_368_set;
    vector<vector<int>> pooled_367;
    set<uint64_t> seen_367_hashes;

    auto hash_vec = [](const vector<int>& s) -> uint64_t {
        vector<int> tmp = s;
        sort(tmp.begin(), tmp.end());
        uint64_t h = 1469598103934665603ULL;
        for (int x : tmp) { h ^= (uint64_t)(x + 1); h *= 1099511628211ULL; }
        return h;
    };

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        XorShift64 rng(0x9E3779B97F4A7C15ULL ^ (uint64_t)(tid + 1) * 1315423911ULL);
        vector<uint8_t> in_s(N, 0);
        vector<int> deg_in(N, 0);
        vector<int> tabu(N, 0);
        vector<int> vweight(N, 1);
        vector<int> cur;
        cur.reserve(370);

        auto load_seed = [&](const vector<int>& base, int perturb_k) {
            fill(in_s.begin(), in_s.end(), 0);
            fill(deg_in.begin(), deg_in.end(), 0);
            cur.clear();
            for (int v : base) {
                in_s[v] = 1;
                cur.push_back(v);
                for (int j = 0; j < DEG; ++j) deg_in[ADJ[v][j]]++;
            }
            if (perturb_k > 0 && (int)cur.size() > perturb_k) {
                int center = cur[rng.randint(0, (int)cur.size() - 1)];
                vector<pair<int,int>> dists;
                dists.reserve(cur.size());
                for (int v : cur) {
                    int d = 0;
                    for (int k = 0; k < 5; ++k) {
                        int df = abs(COORDS[v][k] - COORDS[center][k]);
                        d += min(df, 7 - df);
                    }
                    dists.push_back({d, v});
                }
                sort(dists.begin(), dists.end());
                for (int i = 0; i < perturb_k; ++i) {
                    int v = dists[i].second;
                    in_s[v] = 0;
                    for (int j = 0; j < DEG; ++j) deg_in[ADJ[v][j]]--;
                }
                cur.erase(remove_if(cur.begin(), cur.end(), [&](int v){ return !in_s[v]; }), cur.end());
            }
            while ((int)cur.size() < 368) {
                int best_v = -1, best_c = 1e9;
                for (int tries = 0; tries < 700; ++tries) {
                    int v = rng.randint(0, N - 1);
                    if (in_s[v]) continue;
                    if (deg_in[v] < best_c) {
                        best_c = deg_in[v];
                        best_v = v;
                        if (best_c == 0) break;
                    }
                }
                if (best_v < 0) {
                    for (int v = 0; v < N; ++v) if (!in_s[v]) { best_v = v; break; }
                }
                in_s[best_v] = 1;
                cur.push_back(best_v);
                for (int j = 0; j < DEG; ++j) deg_in[ADJ[best_v][j]]++;
            }
        };

        auto compute_conflicts = [&]() -> int {
            int c = 0;
            for (int v : cur) c += deg_in[v];
            return c / 2;
        };

        load_seed(seed_v24, (tid % 4) * 10);
        int conf = compute_conflicts();
        int step = 0, stag = 0;
        long long loc_steps = 0, loc_3eject = 0, loc_1conf = 0;

        while (omp_get_wtime() - t_start < budget_sec && !global_found_368) {
            step++;
            loc_steps++;

            if (conf == 0 && (int)cur.size() >= 368) {
                #pragma omp critical
                {
                    if (!global_found_368) {
                        global_found_368 = 1;
                        found_368_set = cur;
                    }
                }
                break;
            }

            if (conf == 1) {
                loc_1conf++;
                int u1 = -1, u2 = -1;
                for (int v : cur) {
                    if (deg_in[v] > 0) { if (u1 < 0) u1 = v; else { u2 = v; break; } }
                }
                if (u1 >= 0 && u2 >= 0) {
                    bool want_save = false;
                    #pragma omp critical
                    { if ((int)pooled_367.size() < 48) want_save = true; }
                    if (want_save) {
                        vector<int> s367;
                        s367.reserve(367);
                        for (int v : cur) if (v != u1) s367.push_back(v);
                        uint64_t h367 = hash_vec(s367);
                        #pragma omp critical
                        {
                            if ((int)pooled_367.size() < 48 && seen_367_hashes.insert(h367).second) {
                                pooled_367.push_back(s367);
                            }
                        }
                    }
                    vweight[u1] = min(vweight[u1] + 1, 64);
                    vweight[u2] = min(vweight[u2] + 1, 64);

                    // NEW v26: Exact 3-Ejection Residual Branch-and-Bound MIS (every 12th 1-conf hit)
                    if ((loc_1conf % 12) == 0) {
                        loc_3eject++;
                        // Pick closest 3rd vertex w in cur to {u1, u2}
                        int best_w = -1, best_d = 999;
                        for (int i = 0; i < (int)cur.size(); ++i) {
                            int vv = cur[i];
                            if (vv == u1 || vv == u2) continue;
                            int d1 = 0, d2 = 0;
                            for (int k = 0; k < 5; ++k) {
                                int f1 = abs(COORDS[vv][k] - COORDS[u1][k]); d1 += min(f1, 7 - f1);
                                int f2 = abs(COORDS[vv][k] - COORDS[u2][k]); d2 += min(f2, 7 - f2);
                            }
                            int dm = min(d1, d2);
                            if (dm < best_d || (dm == best_d && (rng.next() & 3) == 0)) {
                                best_d = dm; best_w = vv;
                            }
                        }
                        if (best_w >= 0) {
                            // Temporarily remove u1, u2, best_w and find all unblocked vertices in N[u1] U N[u2] U N[best_w]
                            int trio[3] = {u1, u2, best_w};
                            for (int t = 0; t < 3; ++t) {
                                int tv = trio[t];
                                in_s[tv] = 0;
                                for (int j = 0; j < DEG; ++j) deg_in[ADJ[tv][j]]--;
                            }
                            vector<int> U;
                            U.reserve(64);
                            vector<uint8_t> seen_u(N, 0);
                            for (int t = 0; t < 3; ++t) {
                                int tv = trio[t];
                                if (deg_in[tv] == 0 && !seen_u[tv]) { seen_u[tv] = 1; U.push_back(tv); }
                                for (int j = 0; j < DEG; ++j) {
                                    int nb = ADJ[tv][j];
                                    if (!in_s[nb] && deg_in[nb] == 0 && !seen_u[nb]) {
                                        seen_u[nb] = 1;
                                        U.push_back(nb);
                                    }
                                }
                            }
                            vector<int> packed;
                            if ((int)U.size() >= 3 && (int)U.size() <= 64 && exact_mis_ge_k(U, 3, packed)) {
                                // Found 3 independent vertices replacing {u1,u2,best_w} -> 368 with 0 conflicts!
                                vector<int> sol368;
                                sol368.reserve(368);
                                for (int v : cur) if (v != u1 && v != u2 && v != best_w) sol368.push_back(v);
                                for (int pv : packed) sol368.push_back(pv);
                                #pragma omp critical
                                {
                                    if (!global_found_368) {
                                        global_found_368 = 1;
                                        found_368_set = sol368;
                                    }
                                }
                                break;
                            }
                            // Restore trio
                            for (int t = 0; t < 3; ++t) {
                                int tv = trio[t];
                                in_s[tv] = 1;
                                for (int j = 0; j < DEG; ++j) deg_in[ADJ[tv][j]]++;
                            }
                        }
                    }
                }
            }

            int rem_idx = -1, max_score = -1, ties = 0;
            for (int i = 0; i < (int)cur.size(); ++i) {
                int v = cur[i];
                int d = deg_in[v];
                if (d == 0) continue;
                if (tabu[v] > step && conf > 1) continue;
                int sc = d * 16 + vweight[v];
                if (sc > max_score) { max_score = sc; rem_idx = i; ties = 1; }
                else if (sc == max_score) { ties++; if (rng.randint(1, ties) == 1) rem_idx = i; }
            }
            if (rem_idx < 0) {
                for (int i = 0; i < (int)cur.size(); ++i) if (deg_in[cur[i]] > 0) { rem_idx = i; break; }
            }
            if (rem_idx < 0) break;
            int v_out = cur[rem_idx];
            in_s[v_out] = 0;
            conf -= deg_in[v_out];
            for (int j = 0; j < DEG; ++j) deg_in[ADJ[v_out][j]]--;
            cur[rem_idx] = cur.back(); cur.pop_back();

            int best_in = -1, best_score = 1e9, in_ties = 0;
            for (int j = 0; j < DEG; ++j) {
                int u = ADJ[v_out][j];
                if (in_s[u]) continue;
                if (tabu[u] > step && conf + deg_in[u] > 0) continue;
                int sc = deg_in[u] * 16 + (vweight[u] >> 2);
                if (sc < best_score) { best_score = sc; best_in = u; in_ties = 1; }
                else if (sc == best_score) { in_ties++; if (rng.randint(1, in_ties) == 1) best_in = u; }
            }
            for (int t = 0; t < 48; ++t) {
                int u = rng.randint(0, N - 1);
                if (in_s[u] || u == v_out) continue;
                if (tabu[u] > step && conf + deg_in[u] > 0) continue;
                int sc = deg_in[u] * 16 + (vweight[u] >> 2);
                if (sc < best_score) { best_score = sc; best_in = u; in_ties = 1; }
                else if (sc == best_score) { in_ties++; if (rng.randint(1, in_ties) == 1) best_in = u; }
            }
            if (best_in < 0) best_in = v_out;
            in_s[best_in] = 1;
            cur.push_back(best_in);
            conf += deg_in[best_in];
            for (int j = 0; j < DEG; ++j) deg_in[ADJ[best_in][j]]++;
            tabu[v_out] = step + rng.randint(8, 24);

            if (conf <= 1) stag = 0;
            else stag++;
            if ((step & 4095) == 0) {
                for (int v = 0; v < N; ++v) if (vweight[v] > 1) vweight[v] = (vweight[v] + 1) >> 1;
            }
            if (stag > 15000) {
                load_seed(seed_v24, rng.randint(14, 38));
                conf = compute_conflicts();
                stag = 0;
            }
        }
        #pragma omp critical
        {
            total_steps += loc_steps;
            total_3eject_bb += loc_3eject;
            one_conf_368_hits += loc_1conf;
        }
    }
    double elapsed_s = omp_get_wtime() - t_start;

    ofstream fout(out_file);
    fout << "{\n";
    fout << "  \"threads\": " << nthreads << ",\n";
    fout << "  \"elapsed_s\": " << elapsed_s << ",\n";
    fout << "  \"total_steps\": " << total_steps << ",\n";
    fout << "  \"total_3eject_bb\": " << total_3eject_bb << ",\n";
    fout << "  \"one_conf_368_hits\": " << one_conf_368_hits << ",\n";
    fout << "  \"found_368\": " << (global_found_368 ? "true" : "false") << ",\n";
    fout << "  \"pooled_367_count\": " << pooled_367.size() << ",\n";
    fout << "  \"found_368_ids\": [";
    for (size_t i = 0; i < found_368_set.size(); ++i) fout << (i?",":"") << found_368_set[i];
    fout << "],\n";
    fout << "  \"pooled_367\": [\n";
    for (size_t i = 0; i < pooled_367.size(); ++i) {
        fout << "    [";
        for (size_t j = 0; j < pooled_367[i].size(); ++j) fout << (j?",":"") << pooled_367[i][j];
        fout << "]" << (i+1<pooled_367.size()?",":"") << "\n";
    }
    fout << "  ]\n}\n";
    return 0;
}
"""


def build_cliques_for_subset(U_list):
    clique_members = {}
    for v in U_list:
        c = id_to_tuple(v)
        for m in range(32):
            a0 = (c[0] - (m & 1)) % 7
            a1 = (c[1] - ((m >> 1) & 1)) % 7
            a2 = (c[2] - ((m >> 2) & 1)) % 7
            a3 = (c[3] - ((m >> 3) & 1)) % 7
            a4 = (c[4] - ((m >> 4) & 1)) % 7
            aid = (((a0*7 + a1)*7 + a2)*7 + a3)*7 + a4
            if aid in clique_members:
                clique_members[aid].append(v)
            else:
                clique_members[aid] = [v]
    return [verts for verts in clique_members.values() if len(verts) >= 2]


def solve_hole_cpsat(fixed_ids, target_in_hole, time_limit_s, workers):
    blocked = bytearray(16807)
    for fv in fixed_ids:
        fc = id_to_tuple(fv)
        for d0 in (-1, 0, 1):
            x0 = (fc[0] + d0) % 7
            for d1 in (-1, 0, 1):
                x1 = (fc[1] + d1) % 7
                for d2 in (-1, 0, 1):
                    x2 = (fc[2] + d2) % 7
                    for d3 in (-1, 0, 1):
                        x3 = (fc[3] + d3) % 7
                        for d4 in (-1, 0, 1):
                            x4 = (fc[4] + d4) % 7
                            blocked[(((x0*7 + x1)*7 + x2)*7 + x3)*7 + x4] = 1
    U = [v for v in range(16807) if not blocked[v]]
    cliques = build_cliques_for_subset(U)
    model = cp_model.CpModel()
    x = {v: model.NewBoolVar(f"x_{v}") for v in U}
    for clq in cliques:
        model.Add(sum(x[v] for v in clq) <= 1)
    model.Add(sum(x[v] for v in U) >= target_in_hole)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = max(1.0, time_limit_s)
    solver.parameters.num_search_workers = workers
    ts = time.time()
    status = solver.Solve(model)
    ws = round(time.time() - ts, 4)
    sname = solver.StatusName(status)
    chosen = [v for v in U if solver.Value(x[v]) == 1] if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return status, sname, len(U), len(cliques), ws, chosen


def run_diagonal_hyperplane_slab_cpsat(seed_367_ids, budget_s, workers):
    """
    Stage 2a (NEW in v26): Diagonal Hyperplane 2-Layer Slab CP-SAT.
    Frees all codewords with (sum(w_k * x_k) mod 7) in {r0, (r0+1)%7}.
    Completely transverse to coordinate-axis slabs tested in v24/v25.
    """
    t_start = time.time()
    weight_vecs = [
        (1, 1, 1, 1, 1),
        (1, 1, 1, 1, 2),
        (1, 1, 1, 2, 3),
        (1, 2, 3, 4, 5),
        (1, 1, 2, 2, 3),
        (1, 2, 1, 2, 1),
    ] if not SMOKE else [(1, 1, 1, 1, 1)]
    residues = range(7) if not SMOKE else [0]
    logs = []
    found_368 = None
    infeasible_cnt = 0
    timeout_cnt = 0

    for wv in weight_vecs:
        for r0 in residues:
            if time.time() - t_start >= budget_s or found_368 is not None:
                break
            r1 = (r0 + 1) % 7
            fixed = []
            for v in seed_367_ids:
                c = id_to_tuple(v)
                val = (wv[0]*c[0] + wv[1]*c[1] + wv[2]*c[2] + wv[3]*c[3] + wv[4]*c[4]) % 7
                if val not in (r0, r1):
                    fixed.append(v)
            removed_cnt = len(seed_367_ids) - len(fixed)
            target = removed_cnt + 1
            rem_time = min(4.5 if not SMOKE else 1.5, budget_s - (time.time() - t_start))
            status, sname, u_sz, clq_sz, ws, chosen = solve_hole_cpsat(fixed, target, rem_time, workers)
            logs.append({
                "weights": list(wv),
                "free_residues": [r0, r1],
                "fixed_size": len(fixed),
                "removed_from_367": removed_cnt,
                "U_size": u_sz,
                "cliques_32": clq_sz,
                "target_in_slab": target,
                "status": sname,
                "wall_s": ws,
            })
            if chosen is not None:
                found_368 = fixed + chosen
                break
            elif status == cp_model.INFEASIBLE:
                infeasible_cnt += 1
            else:
                timeout_cnt += 1

    return {
        "elapsed_s": round(time.time() - t_start, 3),
        "diagonal_slabs_tested": len(logs),
        "infeasible_368_slabs": infeasible_cnt,
        "timeout_slabs": timeout_cnt,
        "found_368": found_368 is not None,
        "found_368_ids": found_368 if found_368 is not None else [],
        "logs_sample": logs[:25],
    }


def apply_aut_c7_5(ids_list, perm, signs, shifts):
    out = []
    for v in ids_list:
        c = id_to_tuple(v)
        nc = [(signs[k] * c[perm[k]] + shifts[k]) % 7 for k in range(5)]
        out.append(tuple_to_id(nc))
    return out


def run_cross_basin_path_relinking_cpsat(seed_a_ids, diverse_367_list, budget_s, workers):
    """
    Stage 2b (NEW in v26): Cross-Basin Aut(C7^5)-Aligned Path-Relinking CP-SAT.
    Aligns diverse 367-codes B onto A under Aut(C7^5), freezes A cap g(B) (or a core of size
    >= 280 from A + A cap g(B)), and solves the exact residual for >= 368.
    """
    t_start = time.time()
    rng = random.Random(20261210)
    set_a = set(seed_a_ids)
    logs = []
    found_368 = None
    infeasible_cnt = 0
    timeout_cnt = 0

    candidates = diverse_367_list[:10] if not SMOKE else diverse_367_list[:1]
    for idx_b, b_ids in enumerate(candidates):
        if time.time() - t_start >= budget_s or found_368 is not None:
            break
        # Sample 120 random Aut(C7^5) elements to find highest overlap with A
        best_inter = []
        trials = 15 if SMOKE else 120
        for _ in range(trials):
            perm = list(range(5))
            rng.shuffle(perm)
            signs = [rng.choice((-1, 1)) for _ in range(5)]
            shifts = [rng.randint(0, 6) for _ in range(5)]
            gb = apply_aut_c7_5(b_ids, perm, signs, shifts)
            inter = [v for v in gb if v in set_a]
            if len(inter) > len(best_inter) and len(inter) < 367:
                best_inter = inter
        # Ensure fixed size is in [285, 325] so residual CP-SAT is sharp & solvable
        fixed = list(best_inter)
        if len(fixed) < 285:
            extra = [v for v in seed_a_ids if v not in set(fixed)]
            rng.shuffle(extra)
            fixed.extend(extra[:(285 - len(fixed))])
        elif len(fixed) > 325:
            rng.shuffle(fixed)
            fixed = fixed[:310]
        target = 368 - len(fixed)
        rem_time = min(5.5 if not SMOKE else 1.5, budget_s - (time.time() - t_start))
        status, sname, u_sz, clq_sz, ws, chosen = solve_hole_cpsat(fixed, target, rem_time, workers)
        logs.append({
            "pair_idx": idx_b,
            "raw_aut_overlap": len(best_inter),
            "fixed_size": len(fixed),
            "U_size": u_sz,
            "cliques_32": clq_sz,
            "target_in_residual": target,
            "status": sname,
            "wall_s": ws,
        })
        if chosen is not None:
            found_368 = fixed + chosen
            break
        elif status == cp_model.INFEASIBLE:
            infeasible_cnt += 1
        else:
            timeout_cnt += 1

    return {
        "elapsed_s": round(time.time() - t_start, 3),
        "relink_instances_tested": len(logs),
        "infeasible_368_relinks": infeasible_cnt,
        "timeout_relinks": timeout_cnt,
        "found_368": found_368 is not None,
        "found_368_ids": found_368 if found_368 is not None else [],
        "logs": logs,
    }


def main():
    cpus = os.cpu_count() or 2
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as tmpd:
        cpp_path = os.path.join(tmpd, "shannon_v26.cpp")
        bin_path = os.path.join(tmpd, "shannon_v26")
        seed_path = os.path.join(tmpd, "seed.txt")
        out_path = os.path.join(tmpd, "cpp_out.json")

        with open(cpp_path, "w") as f:
            f.write(CPP_CODE)
        with open(seed_path, "w") as f:
            for c in V24_SEED_367:
                f.write(f"{tuple_to_id(c)}\n")

        subprocess.check_call(["g++", "-O3", "-fopenmp", "-std=c++17", cpp_path, "-o", bin_path])
        subprocess.check_call([bin_path, str(BUDGET_CPP_STAGE1), seed_path, out_path])
        with open(out_path) as f:
            cpp_res = json.load(f)

    v24_v = verify_c7_5_code(V24_SEED_367)
    known_spectra = {v24_v["lee_spectrum_sha256_16"]}
    new_non_iso = []
    diverse_ids_pool = []
    for s_ids in cpp_res["pooled_367"]:
        pts = [id_to_tuple(v) for v in s_ids]
        vr = verify_c7_5_code(pts, check_cliques=False)
        if vr["ok"] and vr["size"] == 367 and vr["lee_spectrum_sha256_16"] not in known_spectra:
            known_spectra.add(vr["lee_spectrum_sha256_16"])
            diverse_ids_pool.append(s_ids)
            new_non_iso.append({
                "size": vr["size"],
                "lee_spectrum_sha256_16": vr["lee_spectrum_sha256_16"],
                "sha256": vr["sha256"],
                "theta_lb": vr["theta_lb"],
                "codewords": pts if len(new_non_iso) < 1 else None,
            })

    seed_ids = [tuple_to_id(c) for c in (new_non_iso[0]["codewords"] if new_non_iso and new_non_iso[0]["codewords"] else V24_SEED_367)]
    diag_res = run_diagonal_hyperplane_slab_cpsat(seed_ids, BUDGET_DIAG_SLAB, min(cpus, 8))
    relink_res = run_cross_basin_path_relinking_cpsat(seed_ids, diverse_ids_pool, BUDGET_PATH_RELINK, min(cpus, 8))

    if cpp_res["found_368"]:
        best_ids = cpp_res["found_368_ids"]
    elif diag_res["found_368"]:
        best_ids = diag_res["found_368_ids"]
    elif relink_res["found_368"]:
        best_ids = relink_res["found_368_ids"]
    else:
        best_ids = seed_ids

    best_pts = [id_to_tuple(v) for v in sorted(best_ids)]
    best_ver = verify_c7_5_code(best_pts)
    best_ver["codewords"] = best_pts

    payload = {
        "paket": "STRAT-7A2C17EFC3",
        "task": "Shannon_C7_5_target_368_v26_Exact3EjectBB_DiagHyperplaneSlab_AutPathRelinkCPSAT",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "host": platform.node(),
        "cpus": cpus,
        "ortools_version": ortools.__version__,
        "smoke_mode": SMOKE,
        "total_elapsed_s": round(time.time() - T0, 3),
        "target_368_reached": bool(best_ver["ok"] and best_ver["size"] >= 368),
        "target_status": "DOGRULANDI" if (best_ver["ok"] and best_ver["size"] >= 368) else "DOGRULANMADI",
        "stage1_dls_3eject_bb": {
            k: cpp_res[k]
            for k in ["threads", "elapsed_s", "total_steps", "total_3eject_bb", "one_conf_368_hits", "found_368", "pooled_367_count"]
        },
        "stage2a_diagonal_hyperplane_slab_cpsat": {k: v for k, v in diag_res.items() if k != "found_368_ids"},
        "stage2b_cross_basin_path_relinking_cpsat": {k: v for k, v in relink_res.items() if k != "found_368_ids"},
        "new_non_isomorphic_367_count": len(new_non_iso),
        "new_non_isomorphic_367_spectra": [
            {k: v for k, v in item.items() if k != "codewords"} for item in new_non_iso
        ],
        "best_witness": best_ver,
    }
    print("===JSON_START===")
    print(json.dumps(payload, separators=(",", ":")))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
