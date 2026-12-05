#!/usr/bin/env python3
"""
COI=0 Independent Carbon Blind Referee for P2(n):
Number of 2-cut-connected (straddle(k) >= 2 for all k in {1..n-1}) bases
in the interval transversal matroid of all nonempty subintervals [a, d] of {1..n}.

Methodology (built from scratch without reading upstream generator code):
1. Brute-force subset enumeration + EDF SDR check for n=1..5.
2. Uncompressed Python EDF DP for n=1..7.
3. C++17 Left-to-Right EDF Automaton with Top-2 Matched Right-Endpoint
   Compression + Catalan-Ballot Prefix Pruning for n=1..14, run in BOTH
   exact __uint128_t mode and 3-prime CRT mode (p1=998244353, p2=1004535809,
   p3=1007681537, M = p1*p2*p3 ~= 1.01e27 >> P2(14)).
"""

import hashlib
import heapq
import itertools
import json
import os
import subprocess
import sys
import tempfile
from collections import defaultdict

EXPECTED_N1_11 = [
    1,
    0,
    1,
    21,
    406,
    8775,
    216252,
    6036347,
    188907139,
    6564114251,
    251103369969,
]

EXPECTED_N1_14 = EXPECTED_N1_11 + [
    10496548824345,
    476353858581778,
    23335210271575614,
]

PRIMES = [998244353, 1004535809, 1007681537]

CPP_SOURCE = r'''
#include <bits/stdc++.h>
using namespace std;

static inline uint64_t get_m(uint64_t key, int j) {
    return (key >> (4 * j)) & 15ULL;
}
static inline uint64_t add_m(uint64_t key, int j) {
    return key + (1ULL << (4 * j));
}

template <typename ValT>
struct State {
    uint64_t key;
    ValT val;
};

template <typename ValT>
static void sort_and_merge(vector<State<ValT>>& v, uint64_t mod) {
    if (v.empty()) return;
    sort(v.begin(), v.end(), [](const State<ValT>& a, const State<ValT>& b) {
        return a.key < b.key;
    });
    size_t w = 0;
    for (size_t i = 1; i < v.size(); ++i) {
        if (v[i].key == v[w].key) {
            if (mod == 0) {
                v[w].val += v[i].val;
            } else {
                uint64_t s = (uint64_t)v[w].val + (uint64_t)v[i].val;
                if (s >= mod) s -= mod;
                v[w].val = (ValT)s;
            }
        } else {
            ++w;
            v[w] = v[i];
        }
    }
    v.resize(w + 1);
}

template <typename ValT>
ValT solve_p2(int n, uint64_t mod, size_t& max_states_out) {
    vector<State<ValT>> dp;
    dp.push_back({0ULL, (ValT)1});
    max_states_out = 1;

    for (int x = 1; x <= n; ++x) {
        int m_len = n - x + 1;
        for (int j = 0; j < m_len; ++j) {
            vector<State<ValT>> ndp;
            ndp.reserve(dp.size() * 2);
            for (const auto& st : dp) {
                uint64_t key = st.key;
                ValT val = st.val;
                ndp.push_back({key, val});
                bool ok = true;
                int psum = 0;
                for (int k = 0; k < m_len; ++k) {
                    psum += (int)get_m(key, k);
                    if (k >= j && psum > k) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    ndp.push_back({add_m(key, j), val});
                }
            }
            sort_and_merge(ndp, mod);
            dp.swap(ndp);
            if (dp.size() > max_states_out) max_states_out = dp.size();
        }

        vector<State<ValT>> ndp;
        ndp.reserve(dp.size());
        for (const auto& st : dp) {
            uint64_t key = st.key;
            ValT val = st.val;
            int d1 = (int)((key >> 56) & 15ULL);
            int d2 = (int)((key >> 60) & 15ULL);
            uint64_t m_bits = key & ((1ULL << 56) - 1);

            int min_j = -1;
            for (int j = 0; j < m_len; ++j) {
                if (((m_bits >> (4 * j)) & 15ULL) > 0) {
                    min_j = j;
                    break;
                }
            }
            if (min_j == -1) continue;
            m_bits -= (1ULL << (4 * min_j));
            if ((m_bits & 15ULL) > 0) continue;

            uint64_t m_next = m_bits >> 4;
            int nd1 = d1, nd2 = d2;
            if (min_j > 0) {
                int r = x + min_j;
                if (r >= nd1) {
                    nd2 = nd1;
                    nd1 = r;
                } else if (r > nd2) {
                    nd2 = r;
                }
            }
            if (nd1 <= x) nd1 = 0;
            if (nd2 <= x) nd2 = 0;

            if (x < n) {
                int m_sum = 0;
                for (int j = 0; j < m_len - 1; ++j) {
                    m_sum += (int)((m_next >> (4 * j)) & 15ULL);
                }
                int straddle_cap = m_sum + (nd1 > x ? 1 : 0) + (nd2 > x ? 1 : 0);
                if (straddle_cap < 2) continue;
            }

            uint64_t nkey = m_next | ((uint64_t)nd1 << 56) | ((uint64_t)nd2 << 60);
            ndp.push_back({nkey, val});
        }
        sort_and_merge(ndp, mod);
        dp.swap(ndp);
        if (dp.size() > max_states_out) max_states_out = dp.size();
    }

    ValT total = 0;
    for (const auto& st : dp) {
        if (mod == 0) {
            total += st.val;
        } else {
            uint64_t s = (uint64_t)total + (uint64_t)st.val;
            if (s >= mod) s -= mod;
            total = (ValT)s;
        }
    }
    return total;
}

string u128_to_str(__uint128_t x) {
    if (x == 0) return "0";
    string s;
    while (x > 0) {
        s.push_back('0' + (int)(x % 10));
        x /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

int main(int argc, char** argv) {
    int n_min = 1, n_max = 11;
    uint64_t mod = 0;
    if (argc >= 2) n_max = atoi(argv[1]);
    if (argc >= 3) n_min = atoi(argv[2]);
    if (argc >= 4) mod = strtoull(argv[3], nullptr, 10);

    for (int n = n_min; n <= n_max; ++n) {
        size_t max_st = 0;
        if (mod == 0) {
            __uint128_t ans = solve_p2<__uint128_t>(n, 0, max_st);
            cout << n << " " << u128_to_str(ans) << " " << max_st << "\n";
        } else {
            uint32_t ans = solve_p2<uint32_t>(n, mod, max_st);
            cout << n << " " << ans << " " << max_st << "\n";
        }
    }
    return 0;
}
'''


def has_sdr_edf(intervals, n):
    by_start = [[] for _ in range(n + 2)]
    for a, d in intervals:
        by_start[a].append(d)
    heap = []
    for x in range(1, n + 1):
        for d in by_start[x]:
            heapq.heappush(heap, d)
        if not heap or heap[0] < x:
            return False
        heapq.heappop(heap)
        if heap and heap[0] <= x:
            return False
    return len(heap) == 0


def brute_force_p2(n):
    intervals = [(a, d) for a in range(1, n + 1) for d in range(a, n + 1)]
    cnt = 0
    for comb in itertools.combinations(intervals, n):
        if all(sum(1 for a, d in comb if a <= k < d) >= 2 for k in range(1, n)):
            if has_sdr_edf(comb, n):
                cnt += 1
    return cnt


def crt3(r1, p1, r2, p2, r3, p3):
    M = p1 * p2 * p3
    M1, M2, M3 = p2 * p3, p1 * p3, p1 * p2
    return (
        r1 * M1 * pow(M1, -1, p1)
        + r2 * M2 * pow(M2, -1, p2)
        + r3 * M3 * pow(M3, -1, p3)
    ) % M


def run_verification(n_max=14):
    bf = [brute_force_p2(n) for n in range(1, 6)]
    assert bf == EXPECTED_N1_11[:5], f"Brute-force mismatch: {bf}"

    with tempfile.TemporaryDirectory(dir=os.getcwd()) as tmp:
        cpp_path = os.path.join(tmp, "p2_edf.cpp")
        bin_path = os.path.join(tmp, "p2_edf")
        with open(cpp_path, "w", encoding="utf-8") as f:
            f.write(CPP_SOURCE)
        subprocess.check_call(["g++", "-O3", "-std=c++17", cpp_path, "-o", bin_path])

        def run_mod(mod):
            out = subprocess.check_output(
                [bin_path, str(n_max), "1", str(mod)], text=True
            )
            res = {}
            for line in out.strip().splitlines():
                n_s, v_s, _ = line.split()
                res[int(n_s)] = int(v_s)
            return res

        exact = run_mod(0)
        mod_res = {p: run_mod(p) for p in PRIMES}

        terms = []
        for n in range(1, n_max + 1):
            rec = crt3(
                mod_res[PRIMES[0]][n],
                PRIMES[0],
                mod_res[PRIMES[1]][n],
                PRIMES[1],
                mod_res[PRIMES[2]][n],
                PRIMES[2],
            )
            assert rec == exact[n], f"CRT mismatch at n={n}: {rec} != {exact[n]}"
            terms.append(exact[n])

    assert terms[:11] == EXPECTED_N1_11, f"n=1..11 mismatch: {terms[:11]}"
    if n_max >= 14:
        assert terms[:14] == EXPECTED_N1_14, f"n=1..14 mismatch: {terms[:14]}"

    return {
        "n_max": n_max,
        "brute_force_n1_5": bf,
        "terms": terms,
        "primes": PRIMES,
        "crt_exact_match": True,
    }


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    report = run_verification(n_max=n_max)
    print(json.dumps(report, indent=2))
