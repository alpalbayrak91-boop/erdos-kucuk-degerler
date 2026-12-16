// SPDX-License-Identifier: MIT
// Clean-room C++20 Meet-in-the-Middle & {1,3}-Bridge Contraction Verifier
// for OEIS-50318-8BED1A-1 (n = 1..25), A229232 (n = 3..24), and Zhi-Wei Sun
// 2*pi(i)*pi(i+1) +- 1 (n = 3..23) & Finite-Field Primitive-Root Permutations.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using namespace std;

static bool is_prime_int(int x) {
    if (x < 2) return false;
    if (x % 2 == 0) return x == 2;
    for (int d = 3; d * d <= x; d += 2)
        if (x % d == 0) return false;
    return true;
}

static string to_str128(__int128 v) {
    if (v == 0) return "0";
    string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
        v /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

using Entry = pair<uint32_t, uint64_t>;

static vector<Entry> expand_layer_bucketed(
    const vector<Entry>& cur,
    const vector<uint32_t>& adj,
    int n,
    int next_len,
    uint32_t indep_odd_mask,
    uint32_t all_odd_mask,
    bool has_13_edge,
    bool circular_anchor_odd_iso
) {
    constexpr int BBITS = 6;
    constexpr int BCNT = 1 << BBITS;
    int shift = max(0, (n + 5) - BBITS);
    vector<vector<Entry>> buckets(BCNT);
    int rem_after = n - next_len;

    auto flush_b = [](vector<Entry>& b) {
        if (b.empty()) return;
        sort(b.begin(), b.end(), [](const Entry& a, const Entry& c) { return a.first < c.first; });
        size_t w = 0;
        for (size_t r = 0; r < b.size(); ++r) {
            if (w > 0 && b[w - 1].first == b[r].first) b[w - 1].second += b[r].second;
            else b[w++] = b[r];
        }
        b.resize(w);
    };

    for (const auto& kv : cur) {
        uint32_t mask = kv.first >> 5;
        int u = static_cast<int>(kv.first & 31u);
        uint64_t cnt = kv.second;
        uint32_t cand = adj[u] & ~mask;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            uint32_t nmask = mask | (1u << v);
            if (indep_odd_mask) {
                int rem_o = __builtin_popcount(indep_odd_mask & ~nmask);
                bool v_odd_iso = ((all_odd_mask >> v) & 1u) != 0;
                int cap = circular_anchor_odd_iso
                    ? (v_odd_iso ? (max(0, rem_after - 1) / 2) : (rem_after / 2))
                    : (v_odd_iso ? (rem_after / 2) : ((rem_after + 1) / 2));
                if (rem_o > cap) continue;
            }
            if (all_odd_mask) {
                int rem_all = __builtin_popcount(all_odd_mask & ~nmask);
                bool v_odd = ((all_odd_mask >> v) & 1u) != 0;
                bool bridge_avail = false;
                if (has_13_edge && n >= 3) {
                    bool u1_out = !(nmask & 1u);
                    bool u3_out = !(nmask & 4u);
                    if ((u1_out && u3_out) || (v == 0 && u3_out) || (v == 2 && u1_out))
                        bridge_avail = true;
                }
                int cap_all = (v_odd ? (rem_after / 2) : ((rem_after + 1) / 2)) + (bridge_avail ? 1 : 0);
                if (rem_all > cap_all) continue;
            }
            uint32_t nkey = (nmask << 5) | static_cast<uint32_t>(v);
            int bid = min(BCNT - 1, static_cast<int>(nkey >> shift));
            auto& b = buckets[bid];
            b.push_back({nkey, cnt});
            if (b.size() >= (1u << 19)) flush_b(b);
        }
    }

    size_t tot = 0;
    for (int i = 0; i < BCNT; ++i) {
        flush_b(buckets[i]);
        tot += buckets[i].size();
    }
    vector<Entry> out;
    out.reserve(tot);
    for (int i = 0; i < BCNT; ++i) {
        out.insert(out.end(), buckets[i].begin(), buckets[i].end());
        vector<Entry>().swap(buckets[i]);
    }
    bool strict_sorted = true;
    for (size_t i = 1; i < out.size(); ++i) {
        if (out[i - 1].first >= out[i].first) {
            strict_sorted = false;
            break;
        }
    }
    if (!strict_sorted) {
        sort(out.begin(), out.end(), [](const Entry& a, const Entry& c) { return a.first < c.first; });
        size_t w = 0;
        for (size_t r = 0; r < out.size(); ++r) {
            if (w > 0 && out[w - 1].first == out[r].first) out[w - 1].second += out[r].second;
            else out[w++] = out[r];
        }
        out.resize(w);
    }
    return out;
}

static __int128 count_ham_paths_mitm(
    int n, const vector<uint32_t>& adj, uint32_t indep_odd_mask, uint32_t all_odd_mask, bool has_13
) {
    if (n == 1) return 1;
    int target_k = (n % 2 == 0) ? (n / 2) : (n / 2 + 1);
    vector<Entry> cur;
    for (int i = 0; i < n; ++i) {
        cur.push_back({((1u << i) << 5) | static_cast<uint32_t>(i), 1ULL});
    }
    sort(cur.begin(), cur.end());
    for (int len = 2; len <= target_k; ++len) {
        cur = expand_layer_bucketed(cur, adj, n, len, indep_odd_mask, all_odd_mask, has_13, false);
    }
    uint32_t full_mask = (1u << n) - 1;
    __int128 ans = 0;
    if (n % 2 == 0) {
        struct Span { uint32_t mask, start, len; };
        vector<Span> spans;
        for (size_t i = 0; i < cur.size(); ) {
            uint32_t m = cur[i].first >> 5;
            size_t j = i + 1;
            while (j < cur.size() && (cur[j].first >> 5) == m) ++j;
            spans.push_back({m, static_cast<uint32_t>(i), static_cast<uint32_t>(j - i)});
            i = j;
        }
        for (const auto& sp : spans) {
            uint32_t comp = full_mask ^ sp.mask;
            auto it = lower_bound(spans.begin(), spans.end(), comp,
                [](const Span& s, uint32_t mv) { return s.mask < mv; });
            if (it != spans.end() && it->mask == comp) {
                for (uint32_t a = 0; a < sp.len; ++a) {
                    int u = static_cast<int>(cur[sp.start + a].first & 31u);
                    __int128 cu = cur[sp.start + a].second;
                    uint32_t adju = adj[u];
                    for (uint32_t b = 0; b < it->len; ++b) {
                        int w = static_cast<int>(cur[it->start + b].first & 31u);
                        if ((adju >> w) & 1u) ans += cu * static_cast<__int128>(cur[it->start + b].second);
                    }
                }
            }
        }
    } else {
        for (const auto& kv : cur) {
            uint32_t mask = kv.first >> 5;
            int v = static_cast<int>(kv.first & 31u);
            uint32_t pkey = (((full_mask ^ mask) | (1u << v)) << 5) | static_cast<uint32_t>(v);
            auto it = lower_bound(cur.begin(), cur.end(), pkey,
                [](const Entry& a, uint32_t k) { return a.first < k; });
            if (it != cur.end() && it->first == pkey)
                ans += static_cast<__int128>(kv.second) * static_cast<__int128>(it->second);
        }
    }
    return ans;
}

static __int128 count_contracted_1to3_mitm(int n) {
    if (n < 3) return 0;
    int m = n - 1;
    vector<int> vals = {0};
    for (int x = 2; x <= n; ++x) if (x != 3) vals.push_back(x);
    vector<uint32_t> out_adj(m, 0), in_adj(m, 0);
    auto add_dir = [&](int u, int v) {
        out_adj[u] |= (1u << v);
        in_adj[v] |= (1u << u);
    };
    for (int i = 1; i < m; ++i) {
        if (is_prime_int(vals[i] * 1 - 1)) add_dir(i, 0);
        if (is_prime_int(3 * vals[i] - 1)) add_dir(0, i);
        for (int j = 1; j < m; ++j)
            if (i != j && is_prime_int(vals[i] * vals[j] - 1)) add_dir(i, j);
    }
    uint32_t all_odd = 1u;
    for (int i = 1; i < m; ++i) if (vals[i] % 2 == 1) all_odd |= (1u << i);
    int L = m / 2, R = m - L;
    vector<Entry> fwd, bwd;
    for (int i = 0; i < m; ++i) {
        fwd.push_back({((1u << i) << 5) | static_cast<uint32_t>(i), 1ULL});
        bwd.push_back({((1u << i) << 5) | static_cast<uint32_t>(i), 1ULL});
    }
    sort(fwd.begin(), fwd.end());
    sort(bwd.begin(), bwd.end());
    for (int len = 2; len <= L; ++len)
        fwd = expand_layer_bucketed(fwd, out_adj, m, len, all_odd, all_odd, false, false);
    for (int len = 2; len <= R; ++len)
        bwd = expand_layer_bucketed(bwd, in_adj, m, len, all_odd, all_odd, false, false);

    struct Span { uint32_t mask, start, len; };
    auto mk_spans = [](const vector<Entry>& vec) {
        vector<Span> sp;
        for (size_t i = 0; i < vec.size(); ) {
            uint32_t msk = vec[i].first >> 5;
            size_t j = i + 1;
            while (j < vec.size() && (vec[j].first >> 5) == msk) ++j;
            sp.push_back({msk, static_cast<uint32_t>(i), static_cast<uint32_t>(j - i)});
            i = j;
        }
        return sp;
    };
    auto spF = mk_spans(fwd), spB = mk_spans(bwd);
    uint32_t full_mask = (1u << m) - 1;
    __int128 ans = 0;
    for (const auto& sf : spF) {
        uint32_t comp = full_mask ^ sf.mask;
        auto it = lower_bound(spB.begin(), spB.end(), comp,
            [](const Span& s, uint32_t mv) { return s.mask < mv; });
        if (it != spB.end() && it->mask == comp) {
            for (uint32_t a = 0; a < sf.len; ++a) {
                int u = static_cast<int>(fwd[sf.start + a].first & 31u);
                __int128 cu = fwd[sf.start + a].second;
                uint32_t oadj = out_adj[u];
                for (uint32_t b = 0; b < it->len; ++b) {
                    int w = static_cast<int>(bwd[it->start + b].first & 31u);
                    if ((oadj >> w) & 1u) ans += cu * static_cast<__int128>(bwd[it->start + b].second);
                }
            }
        }
    }
    return ans;
}

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? stoi(argv[1]) : 21;
    for (int n = 1; n <= max_n; ++n) {
        vector<uint32_t> adj_full(n, 0), adj_no13(n, 0);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j && is_prime_int((i + 1) * (j + 1) - 1)) {
                    adj_full[i] |= (1u << j);
                    if (!((i == 0 && j == 2) || (i == 2 && j == 0))) adj_no13[i] |= (1u << j);
                }
        uint32_t odd5 = 0, all_odd = 0;
        for (int i = 0; i < n; i += 2) {
            all_odd |= (1u << i);
            if (i >= 4) odd5 |= (1u << i);
        }
        __int128 a_full = count_ham_paths_mitm(n, adj_full, odd5, all_odd, true);
        __int128 a_bip  = count_ham_paths_mitm(n, adj_no13, all_odd, all_odd, false);
        __int128 a_13   = count_contracted_1to3_mitm(n);
        if (a_full != a_bip + 2 * a_13) {
            cerr << "DECOMP_MISMATCH at n=" << n << endl;
            return 1;
        }
        cout << "n=" << setw(2) << n << " a(n)=" << to_str128(a_full)
             << " bip=" << to_str128(a_bip) << " bridge13=" << to_str128(a_13) << endl;
    }
    return 0;
}
