// Exact __int128 census of Mean Connected Induced Subgraph Order Single-Chord Paradox
// on unlabeled free trees (n = 3..18), with Method-B unicyclic DP cross-check.
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
// Package: FLEX-202612051155-9F9815 (KONU-10-DISIPLINLERARASI-BILIM)
// Build: g++ -O3 -std=c++20 k10_mean_conn_subgraph_chord_paradox_n18.cpp -o k10_a_anti_n18

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

using i128 = __int128_t;

struct ChildRef {
    int size;
    int idx;
};

using RootedTree = std::vector<ChildRef>;
static std::vector<std::vector<RootedTree>> rooted_cache;

static void build_rooted(int max_n) {
    rooted_cache.assign(max_n + 1, {});
    rooted_cache[1].push_back({});
    for (int n = 2; n <= max_n; ++n) {
        std::vector<ChildRef> acc;
        auto gen = [&](auto&& self, int rem, int max_s, int max_i) -> void {
            if (rem == 0) {
                rooted_cache[n].push_back(acc);
                return;
            }
            int s_hi = std::min(rem, max_s);
            for (int s = s_hi; s >= 1; --s) {
                int hi = (s == max_s) ? max_i : (int)rooted_cache[s].size() - 1;
                for (int idx = hi; idx >= 0; --idx) {
                    acc.push_back({s, idx});
                    self(self, rem - s, s, idx);
                    acc.pop_back();
                }
            }
        };
        gen(gen, n - 1, n - 1, (int)rooted_cache[n - 1].size() - 1);
    }
}

static int emit_rooted(int size, int idx, int offset, std::vector<std::vector<int>>& adj) {
    int root = offset;
    int nxt = offset + 1;
    for (const auto& ch : rooted_cache[size][idx]) {
        adj[root].push_back(nxt);
        adj[nxt].push_back(root);
        nxt = emit_rooted(ch.size, ch.idx, nxt, adj);
    }
    return nxt;
}

static std::pair<i128, i128> unicyclic_full_dp(const std::vector<std::vector<int>>& adj, int u0, int v0) {
    int n = (int)adj.size();
    std::vector<int> prev(n, -1), q;
    q.reserve(n);
    prev[u0] = -2;
    q.push_back(u0);
    for (size_t qi = 0; qi < q.size(); ++qi) {
        int u = q[qi];
        if (u == v0) break;
        for (int v : adj[u]) {
            if (prev[v] == -1) { prev[v] = u; q.push_back(v); }
        }
    }
    std::vector<int> path;
    for (int cur = v0; cur != -2; cur = prev[cur]) path.push_back(cur);
    std::reverse(path.begin(), path.end());
    int L = (int)path.size();
    std::vector<char> in_cycle(n, 0);
    for (int c : path) in_cycle[c] = 1;

    i128 out_cnt = 0, out_sum = 0;
    std::vector<i128> A(L), B(L), dpc(n), dps(n);
    std::vector<int> par(n, -1), order;
    order.reserve(n);

    for (int idx = 0; idx < L; ++idx) {
        int c = path[idx];
        order.clear();
        par[c] = -2;
        order.push_back(c);
        for (size_t oi = 0; oi < order.size(); ++oi) {
            int u = order[oi];
            for (int v : adj[u]) {
                if (par[v] == -1 && !in_cycle[v]) { par[v] = u; order.push_back(v); }
            }
        }
        for (int oi = (int)order.size() - 1; oi >= 0; --oi) {
            int u = order[oi];
            i128 cnt = 1, tot = 1;
            for (int v : adj[u]) {
                if (par[v] == u) {
                    i128 cv = dpc[v], sv = dps[v];
                    tot = tot * (1 + cv) + cnt * sv;
                    cnt = cnt * (1 + cv);
                }
            }
            dpc[u] = cnt; dps[u] = tot;
            if (u != c) { out_cnt += cnt; out_sum += tot; }
        }
        A[idx] = dpc[c]; B[idx] = dps[c];
        for (int u : order) par[u] = -1;
    }
    i128 total_cnt = out_cnt, total_sum = out_sum;
    i128 fc_cnt = 1, fc_sum = 0;
    for (int i = 0; i < L; ++i) { fc_sum = fc_sum * A[i] + fc_cnt * B[i]; fc_cnt = fc_cnt * A[i]; }
    total_cnt += fc_cnt; total_sum += fc_sum;
    for (int i = 0; i < L; ++i) {
        i128 arc_cnt = 1, arc_sum = 0;
        for (int step = 0; step < L - 1; ++step) {
            int j = (i + step) % L;
            arc_sum = arc_sum * A[j] + arc_cnt * B[j];
            arc_cnt = arc_cnt * A[j];
            total_cnt += arc_cnt; total_sum += arc_sum;
        }
    }
    return {total_cnt, total_sum};
}

struct TreeResult { i128 c0, s0; int dec_chords, inc_chords, eq_chords; };

static TreeResult analyze_tree_fast(const std::vector<std::vector<int>>& adj) {
    int n = (int)adj.size();
    int parent[32], depth[32], order[32];
    for (int i = 0; i < n; ++i) parent[i] = -1;
    int ord_len = 0; order[ord_len++] = 0; parent[0] = -2; depth[0] = 0;
    for (int oi = 0; oi < ord_len; ++oi) {
        int u = order[oi];
        for (int v : adj[u]) if (parent[v] == -1) { parent[v] = u; depth[v] = depth[u] + 1; order[ord_len++] = v; }
    }
    i128 down_c[32], down_s[32];
    for (int i = 0; i < n; ++i) { down_c[i] = 1; down_s[i] = 1; }
    for (int oi = ord_len - 1; oi >= 0; --oi) {
        int u = order[oi], p = parent[u];
        if (p >= 0) {
            down_s[p] = down_s[p] * (1 + down_c[u]) + down_c[p] * down_s[u];
            down_c[p] = down_c[p] * (1 + down_c[u]);
        }
    }
    i128 c0 = 0, s0 = 0;
    for (int i = 0; i < n; ++i) { c0 += down_c[i]; s0 += down_s[i]; }

    i128 up_c[32] = {0}, up_s[32] = {0};
    int children[32];
    i128 pref_c[33], pref_s[33], suff_c[33], suff_s[33];
    for (int oi = 0; oi < ord_len; ++oi) {
        int u = order[oi], k = 0;
        for (int v : adj[u]) if (parent[v] == u) children[k++] = v;
        if (k == 0) continue;
        pref_c[0] = 1; pref_s[0] = 0;
        for (int i = 0; i < k; ++i) {
            int v = children[i];
            pref_s[i + 1] = pref_s[i] * (1 + down_c[v]) + pref_c[i] * down_s[v];
            pref_c[i + 1] = pref_c[i] * (1 + down_c[v]);
        }
        suff_c[k] = 1; suff_s[k] = 0;
        for (int i = k - 1; i >= 0; --i) {
            int v = children[i];
            suff_s[i] = suff_s[i + 1] * (1 + down_c[v]) + suff_c[i + 1] * down_s[v];
            suff_c[i] = suff_c[i + 1] * (1 + down_c[v]);
        }
        i128 base_c = 1, base_s = 1;
        if (parent[u] >= 0) {
            base_s = base_s * (1 + up_c[u]) + base_c * up_s[u];
            base_c = base_c * (1 + up_c[u]);
        }
        for (int i = 0; i < k; ++i) {
            int v = children[i];
            i128 c1 = base_c * pref_c[i], s1 = base_s * pref_c[i] + base_c * pref_s[i];
            up_c[v] = c1 * suff_c[i + 1];
            up_s[v] = s1 * suff_c[i + 1] + c1 * suff_s[i + 1];
        }
    }
    uint32_t adj_mask[32] = {0};
    for (int u = 0; u < n; ++u) for (int v : adj[u]) adj_mask[u] |= (1u << v);

    int dec_chords = 0, inc_chords = 0, eq_chords = 0;
    int pa[32], pb[32], path[32];
    i128 A[32], B[32], pc[32], ps[32], qc[32], qs[32], qpc[32], qps[32];
    for (int u0 = 0; u0 < n; ++u0) {
        for (int v0 = u0 + 1; v0 < n; ++v0) {
            if (adj_mask[u0] & (1u << v0)) continue;
            int a = u0, b = v0, na = 0, nb = 0;
            pa[na++] = a; pb[nb++] = b;
            while (a != b) {
                if (depth[a] > depth[b]) pa[na++] = (a = parent[a]);
                else if (depth[b] > depth[a]) pb[nb++] = (b = parent[b]);
                else { pa[na++] = (a = parent[a]); pb[nb++] = (b = parent[b]); }
            }
            int L = 0;
            for (int i = 0; i < na; ++i) path[L++] = pa[i];
            for (int i = nb - 2; i >= 0; --i) path[L++] = pb[i];
            for (int i = 0; i < L; ++i) {
                int c = path[i], n1 = i > 0 ? path[i - 1] : -1, n2 = i + 1 < L ? path[i + 1] : -1;
                i128 ac = 1, bs = 1;
                for (int nbv : adj[c]) if (nbv != n1 && nbv != n2) {
                    i128 cv = (parent[nbv] == c) ? down_c[nbv] : up_c[c];
                    i128 sv = (parent[nbv] == c) ? down_s[nbv] : up_s[c];
                    bs = bs * (1 + cv) + ac * sv; ac = ac * (1 + cv);
                }
                A[i] = ac; B[i] = bs;
            }
            int m = L - 2;
            i128 cc = 1, cs = 0;
            for (int r = 0; r < m; ++r) { cs = cs * A[r] + cc * B[r]; cc = cc * A[r]; pc[r] = cc; ps[r] = cs; }
            cc = 1; cs = 0;
            for (int s = 0; s < m; ++s) { int idx = L - 1 - s; cs = cs * A[idx] + cc * B[idx]; cc = cc * A[idx]; qc[s] = cc; qs[s] = cs; }
            qpc[0] = qc[0]; qps[0] = qs[0];
            for (int s = 1; s < m; ++s) { qpc[s] = qpc[s - 1] + qc[s]; qps[s] = qps[s - 1] + qs[s]; }
            i128 dn = 0, ds = 0;
            for (int r = 0; r < m; ++r) {
                int lim = m - 1 - r;
                dn += pc[r] * qpc[lim];
                ds += ps[r] * qpc[lim] + pc[r] * qps[lim];
            }
            i128 lhs = ds * c0, rhs = s0 * dn;
            if (lhs < rhs) ++dec_chords;
            else if (lhs > rhs) ++inc_chords;
            else ++eq_chords;
        }
    }
    return {c0, s0, dec_chords, inc_chords, eq_chords};
}

static void cross_check_tree(const std::vector<std::vector<int>>& adj, const TreeResult& fast_res) {
    int n = (int)adj.size();
    uint32_t adj_mask[32] = {0};
    for (int u = 0; u < n; ++u) for (int v : adj[u]) adj_mask[u] |= (1u << v);
    int dc = 0, ic = 0, ec = 0;
    for (int u0 = 0; u0 < n; ++u0) {
        for (int v0 = u0 + 1; v0 < n; ++v0) {
            if (adj_mask[u0] & (1u << v0)) continue;
            auto [c1, s1] = unicyclic_full_dp(adj, u0, v0);
            i128 lhs = (s1 - fast_res.s0) * fast_res.c0, rhs = fast_res.s0 * (c1 - fast_res.c0);
            if (lhs < rhs) ++dc; else if (lhs > rhs) ++ic; else ++ec;
        }
    }
    assert(dc == fast_res.dec_chords && ic == fast_res.inc_chords && ec == fast_res.eq_chords);
}

int main() {
    const int N_MAX = 18;
    build_rooted(N_MAX / 2);
    std::cout << "n,trees,monotone,has_paradox,strictly_anti,has_neutral,dec_chords,inc_chords,eq_chords,checked_methodB,elapsed_s\n";
    for (int n = 3; n <= N_MAX; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        long long total_trees = 0, monotone_trees = 0, has_paradox_trees = 0;
        long long strictly_anti = 0, has_neutral = 0, total_dec = 0, total_inc = 0, total_eq = 0, checked_b = 0;
        auto process_tree = [&](const std::vector<std::vector<int>>& adj) {
            ++total_trees;
            auto r = analyze_tree_fast(adj);
            total_dec += r.dec_chords; total_inc += r.inc_chords; total_eq += r.eq_chords;
            if (r.dec_chords == 0) ++monotone_trees; else ++has_paradox_trees;
            bool is_anti = (r.inc_chords == 0 && r.eq_chords == 0 && r.dec_chords > 0);
            if (is_anti) ++strictly_anti;
            if (r.eq_chords > 0) ++has_neutral;
            if (n <= 10 || (n <= 17 && (is_anti || r.dec_chords == 0 || r.eq_chords > 0))) {
                cross_check_tree(adj, r); ++checked_b;
            }
        };
        int half = (n - 1) / 2;
        std::vector<ChildRef> acc;
        auto gen_uni = [&](auto&& self, int rem, int max_s, int max_i) -> void {
            if (rem == 0) {
                std::vector<std::vector<int>> adj(n);
                int nxt = 1;
                for (const auto& ch : acc) {
                    adj[0].push_back(nxt); adj[nxt].push_back(0);
                    nxt = emit_rooted(ch.size, ch.idx, nxt, adj);
                }
                assert(nxt == n); process_tree(adj); return;
            }
            int s_hi = std::min(rem, max_s);
            for (int s = s_hi; s >= 1; --s) {
                int hi = (s == max_s) ? max_i : (int)rooted_cache[s].size() - 1;
                for (int idx = hi; idx >= 0; --idx) {
                    acc.push_back({s, idx}); self(self, rem - s, s, idx); acc.pop_back();
                }
            }
        };
        gen_uni(gen_uni, n - 1, half, (int)rooted_cache[half].size() - 1);
        if (n % 2 == 0) {
            int m = n / 2, k = (int)rooted_cache[m].size();
            for (int i = 0; i < k; ++i) {
                for (int j = i; j < k; ++j) {
                    std::vector<std::vector<int>> adj(n);
                    int nxt1 = emit_rooted(m, i, 0, adj);
                    int nxt2 = emit_rooted(m, j, nxt1, adj);
                    assert(nxt2 == n); adj[0].push_back(nxt1); adj[nxt1].push_back(0);
                    process_tree(adj);
                }
            }
        }
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << n << "," << total_trees << "," << monotone_trees << "," << has_paradox_trees << ","
                  << strictly_anti << "," << has_neutral << "," << total_dec << "," << total_inc << ","
                  << total_eq << "," << checked_b << "," << elapsed << std::endl;
    }
    return 0;
}
