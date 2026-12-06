// SPDX-License-Identifier: MIT
#include <iostream>
#include <vector>
#include <algorithm>
#include <map>
#include <set>
#include <chrono>
#include <cstdint>
#include <cassert>

using namespace std;

// Unlabeled rooted & unrooted trees + Grundy-Smith-Conway universal misere canonical game DAG
// Cross-checked against direct forest evaluation on n=1..14!

struct CanonicalDAG {
    vector<vector<int>> opts;
    map<vector<int>, int> opts_to_id;
    map<pair<int,int>, int> sum_cache;
    vector<int> norm_g;
    vector<int> mis_g;
    vector<int> tame_kind; // 0 = wild/non-tame, 1 = fickle (0^1 or 1^0), 2 = firm (g^g, g>=0)

    CanonicalDAG() {
        opts.push_back({});
        opts_to_id[{}] = 0;
        norm_g.push_back(0);
        mis_g.push_back(1);
        tame_kind.push_back(1);
    }

    bool has_opt(int cid, int target) const {
        const auto& v = opts[cid];
        return binary_search(v.begin(), v.end(), target);
    }

    bool is_subset(const vector<int>& a, const vector<int>& b) const {
        return includes(b.begin(), b.end(), a.begin(), a.end());
    }

    int get_from_opts(vector<int>& opt_vec) {
        sort(opt_vec.begin(), opt_vec.end());
        opt_vec.erase(unique(opt_vec.begin(), opt_vec.end()), opt_vec.end());
        if (opt_vec.empty()) return 0;

        uint64_t mg_mask = 0;
        set<int> mg_big;
        for (int x : opt_vec) {
            int m = mis_g[x];
            if (m < 64) mg_mask |= (1ULL << m);
            else mg_big.insert(m);
        }
        int mg = 0;
        while ((mg < 64) ? ((mg_mask >> mg) & 1ULL) : (mg_big.count(mg) > 0)) mg++;

        vector<int> cands;
        for (int a : opt_vec) {
            for (int h : opts[a]) cands.push_back(h);
        }
        sort(cands.begin(), cands.end());
        cands.erase(unique(cands.begin(), cands.end()), cands.end());

        for (int h : cands) {
            if (h == 0 && mg == 0) continue; // Conway Misere Proviso
            if (!is_subset(opts[h], opt_vec)) continue;
            bool ok = true;
            for (int b : opt_vec) {
                if (!has_opt(h, b) && !has_opt(b, h)) {
                    ok = false;
                    break;
                }
            }
            if (ok) return h;
        }

        auto it = opts_to_id.find(opt_vec);
        if (it != opts_to_id.end()) return it->second;

        int cid = (int)opts.size();
        opts.push_back(opt_vec);
        opts_to_id[opt_vec] = cid;

        uint64_t ng_mask = 0;
        for (int x : opt_vec) {
            int g = norm_g[x];
            if (g < 64) ng_mask |= (1ULL << g);
        }
        int ng = 0;
        while (ng < 64 && ((ng_mask >> ng) & 1ULL)) ng++;
        norm_g.push_back(ng);
        mis_g.push_back(mg);

        bool all_opts_tame = true;
        for (int x : opt_vec) {
            if (tame_kind[x] == 0) { all_opts_tame = false; break; }
        }
        int tk = 0;
        if (all_opts_tame) {
            if ((ng == 0 && mg == 1) || (ng == 1 && mg == 0)) tk = 1;
            else if (ng == mg) tk = 2;
        }
        tame_kind.push_back(tk);
        return cid;
    }

    int add(int a, int b) {
        if (a == 0) return b;
        if (b == 0) return a;
        if (a > b) swap(a, b);
        auto key = make_pair(a, b);
        auto it = sum_cache.find(key);
        if (it != sum_cache.end()) return it->second;
        vector<int> ov;
        ov.reserve(opts[a].size() + opts[b].size());
        for (int a1 : opts[a]) ov.push_back(add(a1, b));
        for (int b1 : opts[b]) ov.push_back(add(a, b1));
        int res = get_from_opts(ov);
        sum_cache[key] = res;
        return res;
    }
};

struct TreeEnumerator {
    vector<vector<int>> r_children;
    vector<int> r_size;
    map<vector<int>, int> r_map;
    vector<vector<int>> rooted_by_n;

    TreeEnumerator(int max_n) {
        r_children.push_back({});
        r_size.push_back(1);
        r_map[{}] = 0;
        rooted_by_n.resize(max_n + 1);
        rooted_by_n[1].push_back(0);

        for (int n = 2; n <= max_n; ++n) {
            vector<int> cur;
            gen_rec(n - 1, n - 1, 0, cur, n);
        }
    }

    void gen_rec(int rem, int max_k, int min_idx, vector<int>& cur, int n) {
        if (rem == 0) {
            vector<int> sorted_cur = cur;
            sort(sorted_cur.begin(), sorted_cur.end());
            int id = (int)r_children.size();
            r_children.push_back(sorted_cur);
            r_size.push_back(n);
            r_map[sorted_cur] = id;
            rooted_by_n[n].push_back(id);
            return;
        }
        for (int k = min(rem, max_k); k >= 1; --k) {
            int start = (k == max_k) ? min_idx : 0;
            const auto& tk = rooted_by_n[k];
            for (int idx = start; idx < (int)tk.size(); ++idx) {
                cur.push_back(tk[idx]);
                gen_rec(rem - k, k, idx, cur, n);
                cur.pop_back();
            }
        }
    }

    int encode_rooted(int u, int p, const vector<vector<int>>& adj) {
        vector<int> ch;
        for (int v : adj[u]) {
            if (v != p) ch.push_back(encode_rooted(v, u, adj));
        }
        sort(ch.begin(), ch.end());
        return r_map.at(ch);
    }

    pair<int,int> unrooted_canon(const vector<vector<int>>& adj) {
        int n = (int)adj.size();
        if (n == 0) return {-1, -1};
        if (n == 1) return {0, -1};
        vector<int> deg(n);
        vector<int> leaves;
        for (int i = 0; i < n; ++i) {
            deg[i] = (int)adj[i].size();
            if (deg[i] <= 1) leaves.push_back(i);
        }
        int rem = n;
        while (rem > 2) {
            vector<int> nl;
            for (int u : leaves) {
                rem--;
                for (int v : adj[u]) {
                    deg[v]--;
                    if (deg[v] == 1) nl.push_back(v);
                }
            }
            leaves = move(nl);
        }
        if (leaves.size() == 1) {
            return {encode_rooted(leaves[0], -1, adj), -1};
        } else {
            int a = encode_rooted(leaves[0], -1, adj);
            int b = encode_rooted(leaves[1], -1, adj);
            if (a > b) swap(a, b);
            return {a, b};
        }
    }

    void build_adj(int rid, int parent, vector<vector<int>>& adj) const {
        int u = (int)adj.size();
        adj.push_back({});
        if (parent != -1) {
            adj[u].push_back(parent);
            adj[parent].push_back(u);
        }
        for (int ch : r_children[rid]) {
            build_adj(ch, u, adj);
        }
    }
};

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? atoi(argv[1]) : 18;
    auto t0 = chrono::steady_clock::now();
    TreeEnumerator te(max_n);
    CanonicalDAG dag;
    map<pair<int,int>, int> tree_cid;
    tree_cid[{-1, -1}] = 0;

    cout << "n | trees | norm_P | mis_P | both_P | inv | htame | wild | qtame_wild | canon_n | dag_tot | sec\n";
    for (int n = 1; n <= max_n; ++n) {
        map<pair<int,int>, int> unrooted_rep;
        for (int rid : te.rooted_by_n[n]) {
            bool ok = true;
            for (int ch : te.r_children[rid]) {
                if (te.r_size[ch] > n / 2) { ok = false; break; }
            }
            if (!ok) continue;
            vector<vector<int>> adj;
            te.build_adj(rid, -1, adj);
            auto ukey = te.unrooted_canon(adj);
            if (!unrooted_rep.count(ukey)) unrooted_rep[ukey] = rid;
        }

        long long np_c = 0, mp_c = 0, bp_c = 0, inv_c = 0, tm_c = 0, wl_c = 0, qtw_c = 0;
        set<int> cids_n;

        for (const auto& kv : unrooted_rep) {
            const auto& ukey = kv.first;
            vector<vector<int>> adj;
            te.build_adj(kv.second, -1, adj);
            vector<int> ov;
            ov.reserve(n);
            vector<char> vis(n);
            vector<int> q_bfs;
            vector<int> idx_map(n, -1);

            for (int v = 0; v < n; ++v) {
                fill(vis.begin(), vis.end(), 0);
                vis[v] = 1;
                for (int nb : adj[v]) vis[nb] = 1;
                int s = 0;
                for (int i = 0; i < n; ++i) {
                    if (!vis[i]) {
                        q_bfs.clear();
                        q_bfs.push_back(i);
                        vis[i] = 1;
                        for (size_t qi = 0; qi < q_bfs.size(); ++qi) {
                            int u = q_bfs[qi];
                            for (int w : adj[u]) {
                                if (!vis[w]) {
                                    vis[w] = 1;
                                    q_bfs.push_back(w);
                                }
                            }
                        }
                        int ksz = (int)q_bfs.size();
                        for (int k = 0; k < ksz; ++k) idx_map[q_bfs[k]] = k;
                        vector<vector<int>> sub_adj(ksz);
                        for (int u : q_bfs) {
                            int ui = idx_map[u];
                            for (int w : adj[u]) {
                                if (idx_map[w] != -1) sub_adj[ui].push_back(idx_map[w]);
                            }
                        }
                        for (int u : q_bfs) idx_map[u] = -1;
                        auto ckey = te.unrooted_canon(sub_adj);
                        s = dag.add(s, tree_cid.at(ckey));
                    }
                }
                ov.push_back(s);
            }
            int cid = dag.get_from_opts(ov);
            tree_cid[ukey] = cid;
            cids_n.insert(cid);

            bool nn = dag.norm_g[cid] > 0;
            bool mn = dag.mis_g[cid] > 0;
            if (!nn) np_c++;
            if (!mn) mp_c++;
            if (!nn && !mn) bp_c++;
            if (nn != mn) inv_c++;
            if (dag.tame_kind[cid] != 0) tm_c++;
            else {
                wl_c++;
                int ng = dag.norm_g[cid], mg = dag.mis_g[cid];
                if (ng == mg || (ng == 0 && mg == 1) || (ng == 1 && mg == 0)) qtw_c++;
            }
        }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << n << " | " << unrooted_rep.size() << " | " << np_c << " | " << mp_c << " | "
             << bp_c << " | " << inv_c << " | " << tm_c << " | " << wl_c << " | "
             << qtw_c << " | " << cids_n.size() << " | " << dag.opts.size() << " | " << sec << "\n";
        cout.flush();
    }
    return 0;
}
