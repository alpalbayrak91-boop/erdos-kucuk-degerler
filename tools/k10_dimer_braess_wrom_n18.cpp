#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using i128 = __int128_t;

// WROM (Wright-Richmond-Odlyzko-McKay 1986) / Beyer-Hedetniemi (1980) level-sequence generator
static vector<vector<int>> wrom_rooted_trees(int n) {
    vector<vector<int>> res;
    if (n <= 0) return res;
    vector<int> L(n + 1, 0);
    for (int i = 1; i <= n; ++i) L[i] = i - 1;
    res.push_back(vector<int>(L.begin() + 1, L.end()));
    if (n <= 2) return res;
    while (true) {
        int p = n;
        while (p >= 1 && L[p] <= 1) --p;
        if (p < 1) break;
        int q = p - 1;
        while (L[q] != L[p] - 1) --q;
        int diff = p - q;
        for (int i = p; i <= n; ++i) L[i] = L[i - diff];
        res.push_back(vector<int>(L.begin() + 1, L.end()));
    }
    return res;
}

static vector<vector<int>> level_seq_to_adj(const vector<int>& L) {
    int n = (int)L.size();
    vector<vector<int>> adj(n);
    vector<int> last_at_depth(n + 1, -1);
    last_at_depth[0] = 0;
    for (int i = 1; i < n; ++i) {
        int d = L[i];
        int p = last_at_depth[d - 1];
        adj[p].push_back(i);
        adj[i].push_back(p);
        last_at_depth[d] = i;
    }
    return adj;
}

static string ahu_rooted(const vector<vector<int>>& adj, int u, int p) {
    vector<string> ch;
    for (int v : adj[u]) {
        if (v != p) ch.push_back(ahu_rooted(adj, v, u));
    }
    sort(ch.begin(), ch.end());
    string s = "(";
    for (const auto& c : ch) s += c;
    s += ")";
    return s;
}

static string ahu_free_tree(const vector<vector<int>>& adj) {
    int n = (int)adj.size();
    if (n == 1) return "()";
    vector<int> deg(n), q;
    for (int i = 0; i < n; ++i) {
        deg[i] = (int)adj[i].size();
        if (deg[i] <= 1) q.push_back(i);
    }
    int rem = n;
    while (rem > 2) {
        rem -= (int)q.size();
        vector<int> nq;
        for (int u : q) {
            for (int v : adj[u]) {
                if (--deg[v] == 1) nq.push_back(v);
            }
        }
        q.swap(nq);
    }
    if (q.size() == 1) return ahu_rooted(adj, q[0], -1);
    string s1 = ahu_rooted(adj, q[0], -1);
    string s2 = ahu_rooted(adj, q[1], -1);
    return (s1 < s2) ? s1 : s2;
}

static vector<vector<vector<int>>> gen_free_trees_wrom(int n, const vector<vector<vector<int>>>& rooted) {
    vector<vector<vector<int>>> trees;
    int half = (n - 1) / 2;
    vector<pair<int, int>> cur;
    auto bt = [&](auto&& self, int rem, int max_s, int max_idx) -> void {
        if (rem == 0) {
            vector<vector<int>> adj(1);
            for (auto [s, idx] : cur) {
                const auto& L = rooted[s][idx];
                int off = (int)adj.size();
                adj.resize(off + s);
                adj[0].push_back(off);
                adj[off].push_back(0);
                vector<int> last_at_depth(s + 1, -1);
                last_at_depth[0] = off;
                for (int i = 1; i < s; ++i) {
                    int d = L[i];
                    int p = last_at_depth[d - 1];
                    adj[p].push_back(off + i);
                    adj[off + i].push_back(p);
                    last_at_depth[d] = off + i;
                }
            }
            trees.push_back(move(adj));
            return;
        }
        int up_s = min(rem, max_s);
        for (int s = up_s; s >= 1; --s) {
            int hi = (s == max_s) ? max_idx : (int)rooted[s].size() - 1;
            for (int i = hi; i >= 0; --i) {
                cur.push_back({s, i});
                self(self, rem - s, s, i);
                cur.pop_back();
            }
        }
    };
    bt(bt, n - 1, half, (int)rooted[half].size() - 1);

    if (n % 2 == 0) {
        int h = n / 2;
        int cnt = (int)rooted[h].size();
        for (int i = 0; i < cnt; ++i) {
            auto a1 = level_seq_to_adj(rooted[h][i]);
            for (int j = i; j < cnt; ++j) {
                auto a2 = level_seq_to_adj(rooted[h][j]);
                vector<vector<int>> adj(n);
                for (int u = 0; u < h; ++u) adj[u] = a1[u];
                for (int u = 0; u < h; ++u) {
                    for (int v : a2[u]) adj[h + u].push_back(h + v);
                }
                adj[0].push_back(h);
                adj[h].push_back(0);
                trees.push_back(move(adj));
            }
        }
    }
    return trees;
}

static pair<i128, i128> leaf_peel_zs(const vector<vector<int>>& adj, int forbid_u, int forbid_v) {
    int n = (int)adj.size();
    int deg[32];
    bool alive[32];
    i128 z0[32], s0[32], z1[32], s1[32];
    int q[32];
    int qh = 0, qt = 0;

    for (int i = 0; i < n; ++i) {
        if (i == forbid_u || i == forbid_v) {
            alive[i] = false;
            deg[i] = 0;
        } else {
            alive[i] = true;
            z0[i] = 1; s0[i] = 0;
            z1[i] = 0; s1[i] = 0;
        }
    }
    for (int i = 0; i < n; ++i) {
        if (!alive[i]) continue;
        int d = 0;
        for (int v : adj[i]) if (alive[v]) ++d;
        deg[i] = d;
        if (d == 1) q[qt++] = i;
    }

    while (qh < qt) {
        int c = q[qh++];
        if (!alive[c] || deg[c] != 1) continue;
        int p = -1;
        for (int v : adj[c]) {
            if (alive[v]) { p = v; break; }
        }
        if (p == -1) continue;
        alive[c] = false;
        i128 zc = z0[c] + z1[c];
        i128 sc = s0[c] + s1[c];

        i128 nz0 = z0[p] * zc;
        i128 ns0 = s0[p] * zc + z0[p] * sc;

        i128 nz1 = z1[p] * zc + z0[p] * z0[c];
        i128 ns1 = s1[p] * zc + z1[p] * sc + s0[p] * z0[c] + z0[p] * s0[c] + z0[p] * z0[c];

        z0[p] = nz0; s0[p] = ns0;
        z1[p] = nz1; s1[p] = ns1;

        if (--deg[p] == 1) q[qt++] = p;
    }

    i128 z_tot = 1, s_tot = 0;
    for (int i = 0; i < n; ++i) {
        if (alive[i]) {
            i128 zc = z0[i] + z1[i];
            i128 sc = s0[i] + s1[i];
            s_tot = s_tot * zc + z_tot * sc;
            z_tot = z_tot * zc;
        }
    }
    return {z_tot, s_tot};
}

static pair<i128, i128> bruteforce_zs(int n, const vector<pair<int, int>>& edges) {
    i128 z = 0, s = 0;
    int m = (int)edges.size();
    auto bt = [&](auto&& self, int idx, int used, int sz) -> void {
        if (idx == m) { z += 1; s += sz; return; }
        self(self, idx + 1, used, sz);
        auto [u, v] = edges[idx];
        if (!((used >> u) & 1) && !((used >> v) & 1)) {
            self(self, idx + 1, used | (1 << u) | (1 << v), sz + 1);
        }
    };
    bt(bt, 0, 0, 0);
    return {z, s};
}

static string classify_immune(const vector<vector<int>>& adj) {
    int n = (int)adj.size();
    int maxd = 0;
    vector<int> non_leaves;
    for (int i = 0; i < n; ++i) {
        int d = (int)adj[i].size();
        if (d > maxd) maxd = d;
        if (d > 1) non_leaves.push_back(i);
    }
    if (maxd == n - 1) return "STAR";
    if (non_leaves.size() == 2) {
        int a = (int)adj[non_leaves[0]].size() - 1;
        int b = (int)adj[non_leaves[1]].size() - 1;
        if (a < b) swap(a, b);
        return "DS(" + to_string(a) + "," + to_string(b) + ")";
    }
    if (n % 2 == 0 && (int)non_leaves.size() == n / 2) {
        bool ok = true;
        for (int u : non_leaves) {
            int lcnt = 0;
            for (int v : adj[u]) if (adj[v].size() == 1) ++lcnt;
            if (lcnt != 1) { ok = false; break; }
        }
        if (ok) return "CORONA";
    }
    return "OTHER";
}

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? stoi(argv[1]) : 18;
    const long long A000055[19] = {
        0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867
    };

    auto t_start = chrono::steady_clock::now();
    vector<vector<vector<int>>> rooted(max_n / 2 + 2);
    for (int s = 1; s <= max_n / 2 + 1; ++s) rooted[s] = wrom_rooted_trees(s);

    cout << "n | A000055 | AHU_uniq | B_dimer | I_dimer | C_chords | ties | immune_stars | immune_DS | immune_corona | immune_other | elapsed_s\n";
    for (int n = 3; n <= max_n; ++n) {
        auto tn0 = chrono::steady_clock::now();
        auto trees = gen_free_trees_wrom(n, rooted);
        if ((long long)trees.size() != A000055[n]) return 1;
        size_t uniq_cnt = 0;
        if (n <= 16) {
            unordered_set<string> seen;
            seen.reserve(trees.size() * 2);
            for (const auto& adj : trees) seen.insert(ahu_free_tree(adj));
            uniq_cnt = seen.size();
            if (uniq_cnt != trees.size()) return 2;
        }
        long long b_cnt = 0, c_cnt = 0, tie_cnt = 0;
        long long imm_star = 0, imm_ds = 0, imm_corona = 0, imm_other = 0;
        for (const auto& adj : trees) {
            auto [zt, st] = leaf_peel_zs(adj, -1, -1);
            if (n <= 9) {
                vector<pair<int, int>> edges;
                for (int u = 0; u < n; ++u)
                    for (int v : adj[u])
                        if (u < v) edges.push_back({u, v});
                auto [zbf, sbf] = bruteforce_zs(n, edges);
                if (zbf != zt || sbf != st) return 3;
            }
            bool is_adj[32][32] = {};
            for (int u = 0; u < n; ++u)
                for (int v : adj[u]) is_adj[u][v] = true;
            bool has_braess = false;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (is_adj[u][v]) continue;
                    auto [zr, sr] = leaf_peel_zs(adj, u, v);
                    i128 lhs = zt * (zr + sr);
                    i128 rhs = st * zr;
                    if (lhs < rhs) { has_braess = true; ++c_cnt; }
                    else if (lhs == rhs) { ++tie_cnt; }
                }
            }
            if (has_braess) ++b_cnt;
            else {
                string cls = classify_immune(adj);
                if (cls == "STAR") ++imm_star;
                else if (cls.rfind("DS(", 0) == 0) ++imm_ds;
                else if (cls == "CORONA") ++imm_corona;
                else ++imm_other;
            }
        }
        auto tn1 = chrono::steady_clock::now();
        double dt = chrono::duration<double>(tn1 - tn0).count();
        cout << n << " | " << trees.size() << " | " << uniq_cnt
             << " | " << b_cnt << " | " << (long long)trees.size() - b_cnt
             << " | " << c_cnt << " | " << tie_cnt
             << " | " << imm_star << " | " << imm_ds << " | " << imm_corona << " | " << imm_other
             << " | " << dt << "s\n" << flush;
    }
    auto t_end = chrono::steady_clock::now();
    cout << "TOTAL_ELAPSED_S=" << chrono::duration<double>(t_end - t_start).count() << "\n";
    return 0;
}
