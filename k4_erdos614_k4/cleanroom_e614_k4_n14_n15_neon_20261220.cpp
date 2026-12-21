// SPDX-License-Identifier: MIT
// Clean-room C++17 exact solver & verifier for Erdos Problem #614 (k=4):
//   1. Exact triangle-free F_4-free sequence g_tf(0..14, 4) = [0,0,1,2,4,6,7,8,10,12,13,15,17,19,21]
//   2. Exact general F_4-free sequence g(1..14, 4) = [0,1,3,6,10,11,12,13,15,17,18,20,22,24]
//      and f(6..14, 4) = [4,9,15,21,28,37,46,56,67]
//   3. Exact closure (UNSAT) of n=15, m=26 for:
//      (a) triangle-free graphs (double counting from g_tf(14,4)=21 => g_tf(15,4)<=24 < 26)
//      (b) Delta(H) = 4 (all 532 TF(12,17) Delta<=4 graphs, 2,014,412 attachments, 0 SAT)
//      (c) Delta(H) = 5 with no deg-5 vertex in a triangle (all 612 TF(12,17) Delta<=5 graphs,
//          7,042,980 attachments, 0 SAT).
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
// Seat: veira8897@gmail.com (Neon, COI=0), Packet: FLEX-202612141453-99AD1C

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct Template {
    vector<pair<int, int>> edges;
    int active_cnt;
    vector<uint32_t> u4_masks;
};

static vector<vector<pair<int, int>>> build_atlas4() {
    vector<pair<int, int>> pairs4;
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j)
            pairs4.push_back({i, j});
    array<int, 4> perm = {0, 1, 2, 3};
    vector<array<int, 4>> perms;
    do { perms.push_back(perm); } while (next_permutation(perm.begin(), perm.end()));

    set<int> seen;
    vector<vector<pair<int, int>>> res;
    for (int mask = 0; mask < (1 << 6); ++mask) {
        int best = 1 << 20;
        for (const auto& p : perms) {
            int m = 0;
            for (int i = 0; i < 6; ++i) {
                if ((mask >> i) & 1) {
                    int a = p[pairs4[i].first], b = p[pairs4[i].second];
                    if (a > b) swap(a, b);
                    int idx = (a == 0) ? (b - 1) : (a == 1 ? (2 + b - 1) : 5);
                    m |= (1 << idx);
                }
            }
            if (m < best) best = m;
        }
        if (seen.insert(best).second) {
            int deg[4] = {0, 0, 0, 0};
            for (int i = 0; i < 6; ++i)
                if ((mask >> i) & 1) {
                    deg[pairs4[i].first]++;
                    deg[pairs4[i].second]++;
                }
            array<int, 4> ord = {0, 1, 2, 3};
            sort(ord.begin(), ord.end(), [&](int a, int b) { return deg[a] > deg[b]; });
            int inv[4];
            for (int i = 0; i < 4; ++i) inv[ord[i]] = i;
            vector<pair<int, int>> e;
            for (int i = 0; i < 6; ++i)
                if ((mask >> i) & 1) {
                    int a = inv[pairs4[i].first], b = inv[pairs4[i].second];
                    if (a > b) swap(a, b);
                    e.push_back({a, b});
                }
            sort(e.begin(), e.end());
            res.push_back(e);
        }
    }
    return res;
}

static vector<Template> get_templates(int d0, const vector<vector<pair<int, int>>>& atlas4, bool tf_only) {
    vector<Template> out;
    auto add_tpl = [&](const vector<pair<int, int>>& edges1, int act) {
        Template t;
        t.edges = edges1;
        t.active_cnt = act;
        vector<uint32_t> adj(d0 + 1, 0);
        for (auto [u, v] : edges1) {
            adj[u] |= (1u << v);
            adj[v] |= (1u << u);
        }
        if (act >= 4) {
            for (int a = 1; a <= act; ++a)
                for (int b = a + 1; b <= act; ++b)
                    for (int c = b + 1; c <= act; ++c)
                        for (int d = c + 1; d <= act; ++d) {
                            uint32_t m = (1u << a) | (1u << b) | (1u << c) | (1u << d);
                            if ((adj[a] & m) && (adj[b] & m) && (adj[c] & m) && (adj[d] & m))
                                t.u4_masks.push_back(m);
                        }
        }
        out.push_back(std::move(t));
    };

    if (tf_only) {
        add_tpl({}, 0);
        return out;
    }

    set<vector<pair<int, int>>> seen;
    for (const auto& e4 : atlas4) {
        int max_v = -1;
        for (auto [u, v] : e4) max_v = max({max_v, u, v});
        if (max_v >= d0) continue;
        vector<pair<int, int>> e1;
        for (auto [u, v] : e4) e1.push_back({u + 1, v + 1});
        if (seen.insert(e1).second)
            add_tpl(e1, e1.empty() ? 0 : (max_v + 1));
    }
    for (int t = 3; 2 * t <= d0; ++t) {
        vector<pair<int, int>> e1;
        for (int i = 0; i < t; ++i) e1.push_back({2 * i + 1, 2 * i + 2});
        if (seen.insert(e1).second)
            add_tpl(e1, 2 * t);
    }
    sort(out.begin(), out.end(), [](const Template& a, const Template& b) {
        return a.edges.size() > b.edges.size();
    });
    return out;
}

struct Solver614 {
    int n, target_m, d0, min_deg;
    bool tf_only;
    bool collect_all;
    int max_hn_e;
    int iso_start;
    uint32_t n0_mask_all;
    uint32_t low_mask;
    vector<uint32_t> u4_masks;
    vector<uint32_t> forbid_tri_masks;
    const vector<int>& g_ub;
    const vector<int>& g_tf;

    uint32_t adj[20];
    int deg[20];
    bool found = false;
    uint64_t nodes = 0;
    vector<array<int, 5>> new_s5[20];
    vector<array<uint32_t, 12>> sols12;

    Solver614(int n_, int m_, int d0_, int md_, bool tf_, const Template& tpl,
              const vector<int>& gub, const vector<int>& gtf, bool collect_all_ = false)
        : n(n_), target_m(m_), d0(d0_), min_deg(md_), tf_only(tf_), collect_all(collect_all_),
          max_hn_e((int)tpl.edges.size()), iso_start(tpl.active_cnt + 1),
          u4_masks(tpl.u4_masks), g_ub(gub), g_tf(gtf) {
        fill(adj, adj + 20, 0);
        fill(deg, deg + 20, 0);
        n0_mask_all = ((1u << d0) - 1u) << 1;
        low_mask = (1u << (d0 + 1)) - 1u;
        adj[0] = n0_mask_all;
        deg[0] = d0;
        for (int v = 1; v <= d0; ++v) { adj[v] = 1u; deg[v] = 1; }
        for (auto [u, v] : tpl.edges) {
            adj[u] |= (1u << v);
            adj[v] |= (1u << u);
            deg[u]++; deg[v]++;
        }
        uint32_t all_v = (1u << n) - 1u;
        if (tf_only) {
            forbid_tri_masks.push_back(all_v ^ 1u);
        } else {
            for (auto [a, b] : tpl.edges)
                forbid_tri_masks.push_back(all_v ^ (1u | (1u << a) | (1u << b)));
        }
        for (int v = 4; v < n; ++v)
            for (int a = 0; a < v; ++a)
                for (int b = a + 1; b < v; ++b)
                    for (int c = b + 1; c < v; ++c)
                        for (int d = c + 1; d < v; ++d)
                            new_s5[v].push_back({a, b, c, d, v});
    }

    inline void scan_s5(const vector<array<int, 5>>& s5_list,
                        vector<uint32_t>& ge2, vector<pair<uint32_t, uint32_t>>& le1) {
        for (const auto& s : s5_list) {
            uint32_t sm = (1u<<s[0])|(1u<<s[1])|(1u<<s[2])|(1u<<s[3])|(1u<<s[4]);
            uint32_t ones = 0;
            bool has_zero = false;
            for (int i = 0; i < 5; ++i) {
                int dx = __builtin_popcount(adj[s[i]] & sm);
                if (dx == 0) { has_zero = true; break; }
                if (dx == 1) ones |= (1u << s[i]);
            }
            if (has_zero) continue;
            int oc = __builtin_popcount(ones);
            if (oc <= d0) {
                if (oc >= 2) ge2.push_back(ones);
                else le1.push_back({ones, sm});
            }
        }
    }

    void dfs(int v, int cur_e, uint32_t prev_lex,
             const vector<uint32_t>& req_ge2,
             const vector<pair<uint32_t, uint32_t>>& req_le1) {
        if (!collect_all && found) return;
        nodes++;
        if (v == n) {
            if (cur_e < target_m) return;
            for (int u = 1; u < n; ++u) if (deg[u] < min_deg) return;
            if (!tf_only) {
                for (int w = 1; w < n; ++w) {
                    if (deg[w] == d0) {
                        uint32_t tmp = adj[w];
                        int eb = 0;
                        while (tmp) {
                            int a = __builtin_ctz(tmp);
                            tmp &= tmp - 1;
                            eb += __builtin_popcount(adj[a] & tmp);
                        }
                        if (eb > max_hn_e) return;
                    }
                }
            }
            found = true;
            if (collect_all && n == 12) {
                array<uint32_t, 12> a;
                for (int u = 0; u < 12; ++u) a[u] = adj[u];
                sols12.push_back(a);
            }
            return;
        }

        int rem_verts = n - v;
        int cap_n0 = 0;
        for (int u = 1; u <= d0; ++u) cap_n0 += (d0 - deg[u]);
        int rem_n0_cap = min(min(3, d0) * rem_verts, cap_n0);
        int rem_prev_m_cap = 0;
        for (int u = d0 + 1; u < v; ++u) rem_prev_m_cap += min(rem_verts, d0 - deg[u]);
        int rem_int_ub = (tf_only || max_hn_e > 0) ? g_tf[rem_verts] : g_ub[rem_verts];
        if (cur_e + min(d0 * rem_verts, rem_n0_cap + rem_prev_m_cap + rem_int_ub) < target_m)
            return;

        int need_deg_sum = 0;
        for (int u = 1; u < v; ++u) {
            int def = min_deg - deg[u];
            if (def > rem_verts) return;
            if (def > 0) need_deg_sum += def;
        }
        if (need_deg_sum > d0 * rem_verts) return;

        vector<uint32_t> req_n0_only;
        for (uint32_t ones : req_ge2) if ((ones & low_mask) == ones) req_n0_only.push_back(ones);

        int avail_n0[20], cnt_n0 = 0, twin_pred[20];
        fill(twin_pred, twin_pred + 20, -1);
        for (int u = 1; u <= d0; ++u) {
            if (deg[u] < d0) {
                avail_n0[cnt_n0++] = u;
                if (u >= iso_start) {
                    for (int prev = iso_start; prev < u; ++prev)
                        if (deg[prev] < d0 && adj[prev] == adj[u]) twin_pred[u] = prev;
                }
            }
        }
        int avail_m[20], cnt_m = 0;
        for (int u = d0 + 1; u < v; ++u) if (deg[u] < d0) avail_m[cnt_m++] = u;

        int max_r_n0 = min({3, d0, cnt_n0});
        int min_now = min_deg - (rem_verts - 1);

        auto handle_n0 = [&](uint32_t mask_n0, int r_n0) {
            if (!collect_all && found) return;
            for (uint32_t u4 : u4_masks) if (__builtin_popcount(mask_n0 & u4) > 1) return;
            uint32_t lex_k = 0;
            for (int x = 1; x <= d0; ++x) lex_k = (lex_k << 1) | ((mask_n0 >> x) & 1u);
            if (lex_k > prev_lex) return;
            for (uint32_t ones : req_n0_only) if ((mask_n0 & ones) == ones) return;

            int valid_m[20], cnt_vm = 0;
            for (int i = 0; i < cnt_m; ++i) {
                int u = avail_m[i];
                uint32_t common = adj[u] & mask_n0;
                if (common) {
                    uint32_t ub = 1u << u;
                    bool bad_t = false;
                    for (uint32_t fm : forbid_tri_masks)
                        if ((ub & fm) && (common & fm)) { bad_t = true; break; }
                    if (bad_t) continue;
                }
                valid_m[cnt_vm++] = u;
            }
            int max_r_m = min(d0 - r_n0, cnt_vm);
            int min_r_m = max({0, min_now - r_n0, target_m - cur_e - r_n0 - d0 * (rem_verts - 1)});
            if (min_r_m > max_r_m) return;

            auto handle_m = [&](uint32_t mask_m, int r_m) {
                if (!collect_all && found) return;
                uint32_t full_mask = mask_n0 | mask_m;
                uint32_t tmp_m = mask_m;
                while (tmp_m) {
                    int u = __builtin_ctz(tmp_m);
                    tmp_m &= tmp_m - 1;
                    uint32_t common_m = adj[u] & mask_m;
                    if (common_m) {
                        if (tf_only || max_hn_e > 0) return;
                        uint32_t cm = common_m;
                        while (cm) {
                            int w = __builtin_ctz(cm);
                            cm &= cm - 1;
                            if (__builtin_popcount((adj[u] | adj[w] | mask_n0) & n0_mask_all) >= 2) return;
                        }
                    }
                }
                for (uint32_t ones : req_ge2) if ((full_mask & ones) == ones) return;
                for (const auto& [ones, sm5] : req_le1)
                    if ((full_mask & ones) == ones && __builtin_popcount(full_mask & sm5) >= 2) return;

                adj[v] = full_mask; deg[v] = r_n0 + r_m;
                uint32_t fm = full_mask;
                while (fm) { int u = __builtin_ctz(fm); fm &= fm - 1; adj[u] |= (1u << v); deg[u]++; }
                if (v + 1 < n && v >= 4) {
                    vector<uint32_t> nge2 = req_ge2;
                    vector<pair<uint32_t, uint32_t>> nle1 = req_le1;
                    scan_s5(new_s5[v], nge2, nle1);
                    if (nge2.size() > req_ge2.size()) {
                        sort(nge2.begin(), nge2.end());
                        nge2.erase(unique(nge2.begin(), nge2.end()), nge2.end());
                    }
                    dfs(v + 1, cur_e + r_n0 + r_m, lex_k, nge2, nle1);
                } else {
                    dfs(v + 1, cur_e + r_n0 + r_m, lex_k, req_ge2, req_le1);
                }
                fm = full_mask;
                while (fm) { int u = __builtin_ctz(fm); fm &= fm - 1; adj[u] ^= (1u << v); deg[u]--; }
                adj[v] = 0; deg[v] = 0;
            };

            function<void(int, int, uint32_t, int)> gen_m = [&](int idx, int left, uint32_t cur, int r_m) {
                if (!collect_all && found) return;
                if (left == 0) { handle_m(cur, r_m); return; }
                for (int i = idx; i <= cnt_vm - left; ++i) {
                    gen_m(i + 1, left - 1, cur | (1u << valid_m[i]), r_m);
                    if (!collect_all && found) return;
                }
            };
            for (int r_m = max_r_m; r_m >= min_r_m; --r_m) {
                gen_m(0, r_m, 0u, r_m);
                if (!collect_all && found) return;
            }
        };

        function<void(int, int, uint32_t, int)> gen_n0 = [&](int idx, int left, uint32_t cur, int r_n0) {
            if (!collect_all && found) return;
            if (left == 0) { handle_n0(cur, r_n0); return; }
            for (int i = idx; i <= cnt_n0 - left; ++i) {
                int u = avail_n0[i];
                if (twin_pred[u] != -1 && !((cur >> twin_pred[u]) & 1u)) continue;
                gen_n0(i + 1, left - 1, cur | (1u << u), r_n0);
                if (!collect_all && found) return;
            }
        };
        for (int r_n0 = max_r_n0; r_n0 >= 0; --r_n0) {
            gen_n0(0, r_n0, 0u, r_n0);
            if (!collect_all && found) return;
        }
    }

    bool run() {
        for (int v = 1; v <= d0; ++v) if (deg[v] > d0) return false;
        int rem_cnt = n - 1 - d0;
        int cap_n0 = 0;
        for (int v = 1; v <= d0; ++v) cap_n0 += (d0 - deg[v]);
        int max_cross = min(cap_n0, min(3, d0) * rem_cnt);
        int max_int = (tf_only || max_hn_e > 0) ? g_tf[rem_cnt] : g_ub[rem_cnt];
        int base_e = d0 + max_hn_e;
        if (base_e + max_cross + max_int < target_m) return false;
        int iso_cnt = d0 - iso_start + 1;
        if (iso_cnt > 0 && min_deg > 1 && iso_cnt * (min_deg - 1) > max_cross) return false;

        if (d0 >= 5) {
            for (int a = 0; a <= d0; ++a)
                for (int b = a + 1; b <= d0; ++b)
                    for (int c = b + 1; c <= d0; ++c)
                        for (int d = c + 1; d <= d0; ++d)
                            for (int e = d + 1; e <= d0; ++e)
                                for (int f = e + 1; f <= d0; ++f) {
                                    int s[6] = {a, b, c, d, e, f};
                                    uint32_t sm = (1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e)|(1u<<f);
                                    bool all2 = true;
                                    for (int i = 0; i < 6; ++i)
                                        if (__builtin_popcount(adj[s[i]] & sm) < 2) { all2 = false; break; }
                                    if (all2) return false;
                                }
        }
        if (rem_cnt == 0) {
            if (base_e < target_m) return false;
            for (int v = 0; v < n; ++v) if (deg[v] < min_deg) return false;
            found = true;
            return true;
        }
        vector<uint32_t> init_ge2;
        vector<pair<uint32_t, uint32_t>> init_le1;
        if (d0 + 1 >= 5) {
            vector<array<int, 5>> s5_init;
            for (int a = 0; a <= d0; ++a)
                for (int b = a + 1; b <= d0; ++b)
                    for (int c = b + 1; c <= d0; ++c)
                        for (int d = c + 1; d <= d0; ++d)
                            for (int e = d + 1; e <= d0; ++e)
                                s5_init.push_back({a, b, c, d, e});
            scan_s5(s5_init, init_ge2, init_le1);
            sort(init_ge2.begin(), init_ge2.end());
            init_ge2.erase(unique(init_ge2.begin(), init_ge2.end()), init_ge2.end());
        }
        dfs(d0 + 1, base_e, (1u << d0), init_ge2, init_le1);
        return found;
    }
};

static bool is_f4_free_15(const uint32_t adj[15]) {
    for (int a = 0; a < 15; ++a)
        for (int b = a + 1; b < 15; ++b)
            for (int c = b + 1; c < 15; ++c)
                for (int d = c + 1; d < 15; ++d)
                    for (int e = d + 1; e < 15; ++e)
                        for (int f = e + 1; f < 15; ++f) {
                            uint32_t sm = (1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e)|(1u<<f);
                            if (__builtin_popcount(adj[a] & sm) >= 2 &&
                                __builtin_popcount(adj[b] & sm) >= 2 &&
                                __builtin_popcount(adj[c] & sm) >= 2 &&
                                __builtin_popcount(adj[d] & sm) >= 2 &&
                                __builtin_popcount(adj[e] & sm) >= 2 &&
                                __builtin_popcount(adj[f] & sm) >= 2)
                                return false;
                        }
    return true;
}

static uint64_t check_triangle_attachments(const vector<array<uint32_t, 12>>& all_R, int delta_cap) {
    uint64_t checked = 0;
    for (const auto& R : all_R) {
        int cap[12];
        for (int u = 0; u < 12; ++u) cap[u] = delta_cap - __builtin_popcount(R[u]);
        vector<pair<int, int>> pairs;
        for (int u = 0; u < 12; ++u) {
            if (cap[u] <= 0) continue;
            for (int v = u + 1; v < 12; ++v) {
                if (cap[v] <= 0) continue;
                if ((R[u] & R[v]) != 0) continue; // C_3 vee_1 C_4 forbidden
                pairs.push_back({u, v});
            }
        }
        int P = (int)pairs.size();
        for (int i = 0; i < P; ++i) {
            auto [u0, v0] = pairs[i];
            cap[u0]--; cap[v0]--;
            for (int j = i; j < P; ++j) {
                auto [u1, v1] = pairs[j];
                if (cap[u1] <= 0 || cap[v1] <= 0) continue;
                cap[u1]--; cap[v1]--;
                for (int k = j; k < P; ++k) {
                    auto [u2, v2] = pairs[k];
                    if (cap[u2] <= 0 || cap[v2] <= 0) continue;
                    uint32_t adj[15];
                    for (int x = 0; x < 12; ++x) adj[x] = R[x];
                    adj[12] = (1u<<13)|(1u<<14)|(1u<<u0)|(1u<<v0);
                    adj[13] = (1u<<12)|(1u<<14)|(1u<<u1)|(1u<<v1);
                    adj[14] = (1u<<12)|(1u<<13)|(1u<<u2)|(1u<<v2);
                    adj[u0] |= (1u<<12); adj[v0] |= (1u<<12);
                    adj[u1] |= (1u<<13); adj[v1] |= (1u<<13);
                    adj[u2] |= (1u<<14); adj[v2] |= (1u<<14);
                    bool quick_bad = false;
                    for (int a = 0; a < 12 && !quick_bad; ++a) {
                        if (__builtin_popcount(adj[a] & ((1u<<12)|(1u<<13)|(1u<<14))) == 0) continue;
                        for (int b = a + 1; b < 12 && !quick_bad; ++b) {
                            for (int c = b + 1; c < 12 && !quick_bad; ++c) {
                                uint32_t sm = (1u<<12)|(1u<<13)|(1u<<14)|(1u<<a)|(1u<<b)|(1u<<c);
                                if (__builtin_popcount(adj[a]&sm)>=2 &&
                                    __builtin_popcount(adj[b]&sm)>=2 &&
                                    __builtin_popcount(adj[c]&sm)>=2)
                                    quick_bad = true;
                            }
                        }
                    }
                    checked++;
                    if (!quick_bad && is_f4_free_15(adj)) {
                        throw runtime_error("Unexpected SAT witness found for n=15, m=26!");
                    }
                }
                cap[u1]++; cap[v1]++;
            }
            cap[u0]++; cap[v0]++;
        }
    }
    return checked;
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "all";
    auto atlas4 = build_atlas4();
    if (atlas4.size() != 11) throw runtime_error("Atlas4 size mismatch");

    vector<int> g_tf(20, 0);
    g_tf[0] = 0; g_tf[1] = 0; g_tf[2] = 1;
    int tf_max = (mode == "general") ? 12 : 14;
    for (int n = 3; n <= tf_max; ++n) {
        auto t0 = chrono::steady_clock::now();
        int m = g_tf[n - 1] + 1, best = g_tf[n - 1];
        uint64_t nodes = 0;
        while (true) {
            int md = max(0, m - g_tf[n - 1]);
            int md0 = max(md, (2 * m + n - 1) / n);
            bool ok = false;
            for (int d0 = n - 1; d0 >= md0; --d0) {
                auto tpls = get_templates(d0, atlas4, true);
                Solver614 s(n, m, d0, md, true, tpls[0], g_tf, g_tf);
                bool r = s.run();
                nodes += s.nodes;
                if (r) { ok = true; break; }
            }
            if (ok) { best = m; m++; } else break;
        }
        g_tf[n] = best;
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "TF n=" << n << " g_tf=" << best << " nodes=" << nodes << " t=" << dt << "s\n" << flush;
    }

    if (mode == "general" || mode == "all") {
        vector<int> g(20, 0);
        g[1] = 0; g[2] = 1; g[3] = 3; g[4] = 6; g[5] = 10;
        for (int n = 6; n <= 14; ++n) {
            auto t0 = chrono::steady_clock::now();
            int m = g[n - 1] + 1, best = g[n - 1];
            uint64_t nodes = 0;
            while (true) {
                int md = max(0, m - g[n - 1]);
                int md0 = max(md, (2 * m + n - 1) / n);
                vector<int> d0_ord;
                for (int d = md0; d < n; ++d) d0_ord.push_back(d);
                sort(d0_ord.begin(), d0_ord.end(), [](int a, int b) { return abs(a - 6) < abs(b - 6); });
                bool ok = false;
                for (int d0 : d0_ord) {
                    auto tpls = get_templates(d0, atlas4, false);
                    for (const auto& tpl : tpls) {
                        Solver614 s(n, m, d0, md, false, tpl, g, g_tf);
                        bool r = s.run();
                        nodes += s.nodes;
                        if (r) { ok = true; break; }
                    }
                    if (ok) break;
                }
                if (ok) { best = m; m++; } else break;
            }
            g[n] = best;
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "GEN n=" << n << " g=" << best << " f=" << (n * (n - 1) / 2 - best)
                 << " nodes=" << nodes << " t=" << dt << "s\n" << flush;
        }
    }

    if (mode == "n15-d4" || mode == "all") {
        if ((15 * g_tf[14]) / 13 >= 25) throw runtime_error("Expected g_tf(15,4) <= 24");
        vector<array<uint32_t, 12>> R_d4, R_d5;
        for (int d0 = 3; d0 <= 5; ++d0) {
            auto tpls = get_templates(d0, atlas4, true);
            Solver614 s(12, 17, d0, 2, true, tpls[0], g_tf, g_tf, true);
            s.run();
            for (const auto& a : s.sols12) {
                if (d0 <= 4) R_d4.push_back(a);
                R_d5.push_back(a);
            }
        }
        auto t4 = chrono::steady_clock::now();
        uint64_t chk4 = check_triangle_attachments(R_d4, 4);
        double dt4 = chrono::duration<double>(chrono::steady_clock::now() - t4).count();
        cout << "N15_M26_DELTA4 UNSAT: tf12_sols=" << R_d4.size()
             << " checked_attachments=" << chk4 << " sat=0 t=" << dt4 << "s\n" << flush;

        auto t5 = chrono::steady_clock::now();
        uint64_t chk5 = check_triangle_attachments(R_d5, 5);
        double dt5 = chrono::duration<double>(chrono::steady_clock::now() - t5).count();
        cout << "N15_M26_DELTA5_E0EQ0 UNSAT: tf12_sols=" << R_d5.size()
             << " checked_attachments=" << chk5 << " sat=0 t=" << dt5 << "s\n" << flush;
    }
    return 0;
}
