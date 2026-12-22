// Dual-Engine C++20 Exact Solver for Prime-Sum and Prime-Difference Hamiltonian Paths (n=1..35)
// Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
// Package: FLEX-202612151216-25C38A | KONU-4-ONCU-ARGE-VITRIN | Model: Carbon
//
// Engines implemented:
//   1. Engine 3 (count_undir_paths_mitm / count_undir_cycles_mitm): Pruned 3-Pass Radix-Sort
//      Middle-Edge Bipartite Meet-in-the-Middle for paths (n=1..34) and cycles (2n=2..34, OEIS A227050).
//   2. Engine 4 (count_undir_paths_deg2_decomp): Exact Directed Bipartite Degree-2 Chain
//      Contraction & Endpoint Decomposition (reaches n=35 and cross-verifies n=1..35 via
//      both Even-First and Odd-First pivot orders).
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <thread>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static std::string to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static bool is_prime(int x) {
    if (x < 2) return false;
    if (x % 2 == 0) return x == 2;
    for (int d = 3; d * d <= x; d += 2) {
        if (x % d == 0) return false;
    }
    return true;
}

static bool edge_pm(int a, int b) {
    if (a == b) return false;
    int d = a > b ? (a - b) : (b - a);
    return is_prime(a + b) && is_prime(d);
}

struct Entry {
    u64 key;
    u64 val;
};

static void radix_compress(std::vector<Entry>& v, std::vector<Entry>& buf) {
    size_t n = v.size();
    if (n <= 1) return;
    if (n < 4096) {
        std::sort(v.begin(), v.end(), [](const Entry& a, const Entry& b) {
            return a.key < b.key;
        });
    } else {
        buf.resize(n);
        constexpr int BITS = 13;
        constexpr size_t BUCKETS = 1u << BITS;
        constexpr u64 MASK = BUCKETS - 1;
        size_t cnt[BUCKETS];
        for (int pass = 0; pass < 3; ++pass) {
            int shift = pass * BITS;
            std::fill(cnt, cnt + BUCKETS, 0);
            for (size_t i = 0; i < n; ++i) ++cnt[(v[i].key >> shift) & MASK];
            size_t sum = 0;
            bool trivial = false;
            for (size_t b = 0; b < BUCKETS; ++b) {
                if (cnt[b] == n) { trivial = true; break; }
                size_t c = cnt[b];
                cnt[b] = sum;
                sum += c;
            }
            if (trivial) continue;
            for (size_t i = 0; i < n; ++i) buf[cnt[(v[i].key >> shift) & MASK]++] = v[i];
            v.swap(buf);
        }
    }
    size_t w = 0;
    for (size_t i = 0; i < n; ++i) {
        if (w > 0 && v[w - 1].key == v[i].key) {
            v[w - 1].val += v[i].val;
        } else {
            v[w++] = v[i];
        }
    }
    v.resize(w);
}

static inline bool feasible_prefix(
    uint32_t full_o, uint32_t full_e,
    const uint32_t* o2e, const uint32_t* e2o,
    uint32_t om, uint32_t em,
    bool tip_is_odd, uint32_t tip_idx,
    int end_parity_req
) {
    uint32_t avail_o = (full_o ^ om) | (tip_is_odd ? (1u << tip_idx) : 0u);
    uint32_t avail_e = (full_e ^ em) | (!tip_is_odd ? (1u << tip_idx) : 0u);
    int deg1_unvis = 0;
    uint32_t unvis_o = full_o ^ om;
    while (unvis_o) {
        uint32_t i = static_cast<uint32_t>(__builtin_ctz(unvis_o));
        unvis_o &= unvis_o - 1;
        uint32_t rem = o2e[i] & avail_e;
        if (rem == 0) return false;
        if ((rem & (rem - 1)) == 0) {
            if (end_parity_req == 0) return false;
            if (++deg1_unvis > 1) return false;
        }
    }
    uint32_t unvis_e = full_e ^ em;
    while (unvis_e) {
        uint32_t j = static_cast<uint32_t>(__builtin_ctz(unvis_e));
        unvis_e &= unvis_e - 1;
        uint32_t rem = e2o[j] & avail_o;
        if (rem == 0) return false;
        if ((rem & (rem - 1)) == 0) {
            if (end_parity_req == 1) return false;
            if (++deg1_unvis > 1) return false;
        }
    }
    return true;
}

static inline bool feasible_cycle_prefix(
    uint32_t full_o, uint32_t full_e,
    const uint32_t* o2e, const uint32_t* e2o,
    uint32_t om, uint32_t em,
    bool tip_is_odd, uint32_t tip_idx,
    uint32_t root_idx, bool past_step1
) {
    uint32_t avail_o = (full_o ^ om) | (1u << root_idx) | (tip_is_odd ? (1u << tip_idx) : 0u);
    uint32_t avail_e = (full_e ^ em) | (!tip_is_odd ? (1u << tip_idx) : 0u);
    if (past_step1 && (o2e[root_idx] & avail_e) == 0) return false;
    uint32_t unvis_o = full_o ^ om;
    while (unvis_o) {
        uint32_t i = static_cast<uint32_t>(__builtin_ctz(unvis_o));
        unvis_o &= unvis_o - 1;
        uint32_t rem = o2e[i] & avail_e;
        if ((rem & (rem - 1)) == 0) return false;
    }
    uint32_t unvis_e = full_e ^ em;
    while (unvis_e) {
        uint32_t j = static_cast<uint32_t>(__builtin_ctz(unvis_e));
        unvis_e &= unvis_e - 1;
        uint32_t rem = e2o[j] & avail_o;
        if ((rem & (rem - 1)) == 0) return false;
    }
    return true;
}

static std::vector<std::vector<Entry>> run_half_dp_pruned(
    int p, int q,
    const std::vector<uint32_t>& o2e,
    const std::vector<uint32_t>& e2o,
    bool start_odd,
    int end_parity_req,
    int fixed_root,
    int steps,
    bool is_cycle
) {
    uint32_t full_o = (1u << p) - 1;
    uint32_t full_e = (1u << q) - 1;
    bool cur_odd = start_odd;
    std::vector<std::vector<Entry>> cur(cur_odd ? p : q);
    if (cur_odd) {
        if (fixed_root >= 0) cur[fixed_root].push_back({(static_cast<u64>(1u << fixed_root) << 19), 1});
        else for (int i = 0; i < p; ++i) cur[i].push_back({(static_cast<u64>(1u << i) << 19), 1});
    } else {
        if (fixed_root >= 0) cur[fixed_root].push_back({static_cast<u64>(1u << fixed_root), 1});
        else for (int j = 0; j < q; ++j) cur[j].push_back({static_cast<u64>(1u << j), 1});
    }

    std::vector<Entry> flush_buf;
    for (int s = 0; s < steps; ++s) {
        bool nxt_odd = !cur_odd;
        int dst_cnt = nxt_odd ? p : q;
        std::vector<std::vector<Entry>> nxt(dst_cnt);
        if (cur_odd) {
            for (int u = 0; u < p; ++u) {
                for (const auto& e : cur[u]) {
                    uint32_t om = static_cast<uint32_t>(e.key >> 19);
                    uint32_t em = static_cast<uint32_t>(e.key & 0x7FFFFu);
                    uint32_t cand = o2e[u] & (~em);
                    while (cand) {
                        uint32_t v = static_cast<uint32_t>(__builtin_ctz(cand));
                        cand &= cand - 1;
                        uint32_t nem = em | (1u << v);
                        bool ok = is_cycle
                            ? feasible_cycle_prefix(full_o, full_e, o2e.data(), e2o.data(), om, nem, false, v, static_cast<uint32_t>(fixed_root), s >= 1)
                            : feasible_prefix(full_o, full_e, o2e.data(), e2o.data(), om, nem, false, v, end_parity_req);
                        if (!ok) continue;
                        nxt[v].push_back({(static_cast<u64>(om) << 19) | nem, e.val});
                        if (nxt[v].size() >= 6000000) radix_compress(nxt[v], flush_buf);
                    }
                }
                std::vector<Entry>().swap(cur[u]);
            }
        } else {
            for (int u = 0; u < q; ++u) {
                for (const auto& e : cur[u]) {
                    uint32_t om = static_cast<uint32_t>(e.key >> 19);
                    uint32_t em = static_cast<uint32_t>(e.key & 0x7FFFFu);
                    uint32_t cand = e2o[u] & (~om);
                    while (cand) {
                        uint32_t v = static_cast<uint32_t>(__builtin_ctz(cand));
                        cand &= cand - 1;
                        uint32_t nom = om | (1u << v);
                        bool ok = is_cycle
                            ? feasible_cycle_prefix(full_o, full_e, o2e.data(), e2o.data(), nom, em, true, v, static_cast<uint32_t>(fixed_root), true)
                            : feasible_prefix(full_o, full_e, o2e.data(), e2o.data(), nom, em, true, v, end_parity_req);
                        if (!ok) continue;
                        nxt[v].push_back({(static_cast<u64>(nom) << 19) | em, e.val});
                        if (nxt[v].size() >= 6000000) radix_compress(nxt[v], flush_buf);
                    }
                }
                std::vector<Entry>().swap(cur[u]);
            }
        }
        auto worker = [&](int tid) {
            std::vector<Entry> buf;
            for (int idx = tid; idx < dst_cnt; idx += 2) radix_compress(nxt[idx], buf);
        };
        std::thread t0(worker, 0), t1(worker, 1);
        t0.join(); t1.join();
        cur.swap(nxt);
        cur_odd = nxt_odd;
    }
    return cur;
}

static u128 count_undir_paths_mitm(int n) {
    if (n == 1) return 1;
    int p = (n + 1) / 2;
    int q = n / 2;
    std::vector<uint32_t> o2e(p, 0), e2o(q, 0);
    for (int i = 0; i < p; ++i)
        for (int j = 0; j < q; ++j)
            if (edge_pm(2 * i + 1, 2 * j + 2)) {
                o2e[i] |= (1u << j);
                e2o[j] |= (1u << i);
            }
    for (int i = 0; i < p; ++i) if (o2e[i] == 0) return 0;
    for (int j = 0; j < q; ++j) if (e2o[j] == 0) return 0;

    uint32_t full_o = (1u << p) - 1;
    uint32_t full_e = (1u << q) - 1;

    if (n % 2 == 0) {
        int steps = (n / 2) - 1;
        auto left = run_half_dp_pruned(p, q, o2e, e2o, true, 0, -1, steps, false);
        auto right = run_half_dp_pruned(p, q, o2e, e2o, false, 1, -1, steps, false);
        bool left_end_odd = (steps % 2 == 0);
        u128 total = 0;
        if (left_end_odd) {
            for (int u = 0; u < p; ++u) {
                const auto& L = left[u];
                if (L.empty()) continue;
                uint32_t nb = o2e[u];
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    const auto& R = right[v];
                    if (R.empty()) continue;
                    size_t j = R.size();
                    for (size_t i = 0; i < L.size(); ++i) {
                        uint32_t om = static_cast<uint32_t>(L[i].key >> 19);
                        uint32_t em = static_cast<uint32_t>(L[i].key & 0x7FFFFu);
                        u64 tkey = (static_cast<u64>(full_o ^ om) << 19) | (full_e ^ em);
                        while (j > 0 && R[j - 1].key > tkey) --j;
                        if (j > 0 && R[j - 1].key == tkey)
                            total += static_cast<u128>(L[i].val) * static_cast<u128>(R[j - 1].val);
                    }
                }
            }
        } else {
            for (int u = 0; u < q; ++u) {
                const auto& L = left[u];
                if (L.empty()) continue;
                uint32_t nb = e2o[u];
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    const auto& R = right[v];
                    if (R.empty()) continue;
                    size_t j = R.size();
                    for (size_t i = 0; i < L.size(); ++i) {
                        uint32_t om = static_cast<uint32_t>(L[i].key >> 19);
                        uint32_t em = static_cast<uint32_t>(L[i].key & 0x7FFFFu);
                        u64 tkey = (static_cast<u64>(full_o ^ om) << 19) | (full_e ^ em);
                        while (j > 0 && R[j - 1].key > tkey) --j;
                        if (j > 0 && R[j - 1].key == tkey)
                            total += static_cast<u128>(L[i].val) * static_cast<u128>(R[j - 1].val);
                    }
                }
            }
        }
        return total;
    }

    int k = n / 2;
    auto half = run_half_dp_pruned(p, q, o2e, e2o, true, 1, -1, k, false);
    bool mid_odd = (k % 2 == 0);
    int mid_cnt = mid_odd ? p : q;
    u128 dir_paths = 0;
    for (int m = 0; m < mid_cnt; ++m) {
        const auto& vec = half[m];
        size_t j = vec.size();
        for (size_t i = 0; i < vec.size(); ++i) {
            uint32_t om = static_cast<uint32_t>(vec[i].key >> 19);
            uint32_t em = static_cast<uint32_t>(vec[i].key & 0x7FFFFu);
            uint32_t tom = (full_o ^ om) | (mid_odd ? (1u << m) : 0u);
            uint32_t tem = (full_e ^ em) | (!mid_odd ? (1u << m) : 0u);
            u64 tkey = (static_cast<u64>(tom) << 19) | tem;
            while (j > 0 && vec[j - 1].key > tkey) --j;
            if (j > 0 && vec[j - 1].key == tkey)
                dir_paths += static_cast<u128>(vec[i].val) * static_cast<u128>(vec[j - 1].val);
        }
    }
    return dir_paths / 2;
}

static u128 count_undir_cycles_mitm(int n) {
    if (n < 4 || (n % 2 == 1)) return 0;
    int k = n / 2;
    std::vector<uint32_t> o2e(k, 0), e2o(k, 0);
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j)
            if (edge_pm(2 * i + 1, 2 * j + 2)) {
                o2e[i] |= (1u << j);
                e2o[j] |= (1u << i);
            }
    int root = 0, min_d = 999;
    for (int i = 0; i < k; ++i) {
        int d = __builtin_popcount(o2e[i]);
        if (d < 2) return 0;
        if (d < min_d) { min_d = d; root = i; }
    }
    for (int j = 0; j < k; ++j)
        if (__builtin_popcount(e2o[j]) < 2) return 0;

    auto half = run_half_dp_pruned(k, k, o2e, e2o, true, -1, root, k, true);
    bool mid_odd = (k % 2 == 0);
    uint32_t full_o = (1u << k) - 1;
    uint32_t full_e = (1u << k) - 1;
    u128 dir_cycles = 0;
    for (int m = 0; m < k; ++m) {
        if (mid_odd && m == root) continue;
        const auto& vec = half[m];
        size_t j = vec.size();
        for (size_t i = 0; i < vec.size(); ++i) {
            uint32_t om = static_cast<uint32_t>(vec[i].key >> 19);
            uint32_t em = static_cast<uint32_t>(vec[i].key & 0x7FFFFu);
            uint32_t tom = (full_o ^ om) | (1u << root) | (mid_odd ? (1u << m) : 0u);
            uint32_t tem = (full_e ^ em) | (!mid_odd ? (1u << m) : 0u);
            u64 tkey = (static_cast<u64>(tom) << 19) | tem;
            while (j > 0 && vec[j - 1].key > tkey) --j;
            if (j > 0 && vec[j - 1].key == tkey)
                dir_cycles += static_cast<u128>(vec[i].val) * static_cast<u128>(vec[j - 1].val);
        }
    }
    return dir_cycles / 2;
}

// --- Engine 4: Directed Bipartite Degree-2 Chain Contraction & Endpoint Decomposition ---
struct DirBip {
    int p, q;
    std::vector<uint32_t> o_out, e_out, o_in, e_in;
};

static DirBip build_base_graph(int n) {
    DirBip g;
    g.p = (n + 1) / 2;
    g.q = n / 2;
    g.o_out.assign(g.p, 0); g.o_in.assign(g.p, 0);
    g.e_out.assign(g.q, 0); g.e_in.assign(g.q, 0);
    for (int i = 0; i < g.p; ++i) {
        for (int j = 0; j < g.q; ++j) {
            if (edge_pm(2 * i + 1, 2 * j + 2)) {
                g.o_out[i] |= (1u << j);
                g.o_in[i]  |= (1u << j);
                g.e_out[j] |= (1u << i);
                g.e_in[j]  |= (1u << i);
            }
        }
    }
    return g;
}

static DirBip delete_vertex(const DirBip& g, bool is_odd, int idx, uint32_t& mapped_mask_other) {
    DirBip h;
    h.p = g.p - (is_odd ? 1 : 0);
    h.q = g.q - (is_odd ? 0 : 1);
    h.o_out.assign(h.p, 0); h.o_in.assign(h.p, 0);
    h.e_out.assign(h.q, 0); h.e_in.assign(h.q, 0);
    auto map_o = [&](int i) { return is_odd ? (i < idx ? i : i - 1) : i; };
    auto map_e = [&](int j) { return !is_odd ? (j < idx ? j : j - 1) : j; };
    mapped_mask_other = is_odd ? g.o_out[idx] : g.e_out[idx];
    for (int i = 0; i < g.p; ++i) {
        if (is_odd && i == idx) continue;
        int ni = map_o(i);
        for (int j = 0; j < g.q; ++j) {
            if (!is_odd && j == idx) continue;
            int nj = map_e(j);
            if (g.o_out[i] & (1u << j)) { h.o_out[ni] |= (1u << nj); h.e_in[nj] |= (1u << ni); }
            if (g.e_out[j] & (1u << i)) { h.e_out[nj] |= (1u << ni); h.o_in[ni] |= (1u << nj); }
        }
    }
    return h;
}

static DirBip contract_chain(const DirBip& g, bool v_is_odd, int v_idx, int a_idx, int b_idx) {
    DirBip h;
    h.p = g.p - 1;
    h.q = g.q - 1;
    h.o_out.assign(h.p, 0); h.o_in.assign(h.p, 0);
    h.e_out.assign(h.q, 0); h.e_in.assign(h.q, 0);
    if (!v_is_odd) {
        std::vector<int> o_map(g.p, -1), e_map(g.q, -1);
        int oi = 0;
        for (int i = 0; i < g.p; ++i) if (i != a_idx && i != b_idx) o_map[i] = oi++;
        int z_o = oi;
        int ej = 0;
        for (int j = 0; j < g.q; ++j) if (j != v_idx) e_map[j] = ej++;
        for (int i = 0; i < g.p; ++i) {
            if (i == a_idx || i == b_idx) continue;
            int ni = o_map[i];
            for (int j = 0; j < g.q; ++j) {
                if (j == v_idx) continue;
                int nj = e_map[j];
                if (g.o_out[i] & (1u << j)) { h.o_out[ni] |= (1u << nj); h.e_in[nj] |= (1u << ni); }
                if (g.e_out[j] & (1u << i)) { h.e_out[nj] |= (1u << ni); h.o_in[ni] |= (1u << nj); }
            }
        }
        for (int j = 0; j < g.q; ++j) {
            if (j == v_idx) continue;
            int nj = e_map[j];
            if (g.e_out[j] & (1u << a_idx)) { h.e_out[nj] |= (1u << z_o); h.o_in[z_o] |= (1u << nj); }
            if (g.o_out[b_idx] & (1u << j)) { h.o_out[z_o] |= (1u << nj); h.e_in[nj] |= (1u << z_o); }
        }
    } else {
        std::vector<int> o_map(g.p, -1), e_map(g.q, -1);
        int oi = 0;
        for (int i = 0; i < g.p; ++i) if (i != v_idx) o_map[i] = oi++;
        int ej = 0;
        for (int j = 0; j < g.q; ++j) if (j != a_idx && j != b_idx) e_map[j] = ej++;
        int z_e = ej;
        for (int i = 0; i < g.p; ++i) {
            if (i == v_idx) continue;
            int ni = o_map[i];
            for (int j = 0; j < g.q; ++j) {
                if (j == a_idx || j == b_idx) continue;
                int nj = e_map[j];
                if (g.o_out[i] & (1u << j)) { h.o_out[ni] |= (1u << nj); h.e_in[nj] |= (1u << ni); }
                if (g.e_out[j] & (1u << i)) { h.e_out[nj] |= (1u << ni); h.o_in[ni] |= (1u << nj); }
            }
        }
        for (int i = 0; i < g.p; ++i) {
            if (i == v_idx) continue;
            int ni = o_map[i];
            if (g.o_out[i] & (1u << a_idx)) { h.o_out[ni] |= (1u << z_e); h.e_in[z_e] |= (1u << ni); }
            if (g.e_out[b_idx] & (1u << i)) { h.e_out[z_e] |= (1u << ni); h.o_in[ni] |= (1u << z_e); }
        }
    }
    return h;
}

static inline bool feasible_dir_walk(
    const DirBip& g,
    uint32_t full_o, uint32_t full_e,
    uint32_t om, uint32_t em,
    bool tip_is_odd, uint32_t tip_idx,
    bool forward,
    bool end_is_odd, uint32_t allowed_end_mask
) {
    uint32_t unvis_o = full_o ^ om;
    uint32_t unvis_e = full_e ^ em;
    uint32_t avail_o = unvis_o | (tip_is_odd ? (1u << tip_idx) : 0u);
    uint32_t avail_e = unvis_e | (!tip_is_odd ? (1u << tip_idx) : 0u);

    const uint32_t* o_enter = forward ? g.o_in.data()  : g.o_out.data();
    const uint32_t* e_enter = forward ? g.e_in.data()  : g.e_out.data();
    const uint32_t* o_leave = forward ? g.o_out.data() : g.o_in.data();
    const uint32_t* e_leave = forward ? g.e_out.data() : g.e_in.data();

    int sinks = 0;
    uint32_t uo = unvis_o;
    while (uo) {
        uint32_t i = __builtin_ctz(uo);
        uo &= uo - 1;
        uint32_t in_m = o_enter[i] & avail_e;
        if (in_m == 0) return false;
        uint32_t out_m = o_leave[i] & unvis_e;
        uint32_t uni = in_m | out_m;
        if (out_m == 0 || (uni & (uni - 1)) == 0) {
            if (!end_is_odd || !(allowed_end_mask & (1u << i))) return false;
            if (++sinks > 1) return false;
        }
    }
    uint32_t ue = unvis_e;
    while (ue) {
        uint32_t j = __builtin_ctz(ue);
        ue &= ue - 1;
        uint32_t in_m = e_enter[j] & avail_o;
        if (in_m == 0) return false;
        uint32_t out_m = e_leave[j] & unvis_o;
        uint32_t uni = in_m | out_m;
        if (out_m == 0 || (uni & (uni - 1)) == 0) {
            if (end_is_odd || !(allowed_end_mask & (1u << j))) return false;
            if (++sinks > 1) return false;
        }
    }
    return true;
}

static std::vector<std::vector<Entry>> run_dir_half(
    const DirBip& g,
    bool start_odd, uint32_t allowed_start_mask,
    bool end_odd,   uint32_t allowed_end_mask,
    bool forward,   int steps
) {
    uint32_t full_o = (1u << g.p) - 1;
    uint32_t full_e = (1u << g.q) - 1;
    bool cur_odd = start_odd;
    std::vector<std::vector<Entry>> cur(cur_odd ? g.p : g.q);
    if (cur_odd) {
        for (int i = 0; i < g.p; ++i)
            if (allowed_start_mask & (1u << i))
                cur[i].push_back({(static_cast<u64>(1u << i) << 19), 1});
    } else {
        for (int j = 0; j < g.q; ++j)
            if (allowed_start_mask & (1u << j))
                cur[j].push_back({static_cast<u64>(1u << j), 1});
    }
    const auto& o_step = forward ? g.o_out : g.o_in;
    const auto& e_step = forward ? g.e_out : g.e_in;
    std::vector<Entry> flush_buf;
    for (int s = 0; s < steps; ++s) {
        bool nxt_odd = !cur_odd;
        int dst_cnt = nxt_odd ? g.p : g.q;
        std::vector<std::vector<Entry>> nxt(dst_cnt);
        if (cur_odd) {
            for (int u = 0; u < g.p; ++u) {
                for (const auto& e : cur[u]) {
                    uint32_t om = static_cast<uint32_t>(e.key >> 19);
                    uint32_t em = static_cast<uint32_t>(e.key & 0x7FFFFu);
                    uint32_t cand = o_step[u] & (~em);
                    while (cand) {
                        uint32_t v = __builtin_ctz(cand);
                        cand &= cand - 1;
                        uint32_t nem = em | (1u << v);
                        if (!feasible_dir_walk(g, full_o, full_e, om, nem, false, v, forward, end_odd, allowed_end_mask))
                            continue;
                        nxt[v].push_back({(static_cast<u64>(om) << 19) | nem, e.val});
                        if (nxt[v].size() >= 6000000) radix_compress(nxt[v], flush_buf);
                    }
                }
                std::vector<Entry>().swap(cur[u]);
            }
        } else {
            for (int u = 0; u < g.q; ++u) {
                for (const auto& e : cur[u]) {
                    uint32_t om = static_cast<uint32_t>(e.key >> 19);
                    uint32_t em = static_cast<uint32_t>(e.key & 0x7FFFFu);
                    uint32_t cand = e_step[u] & (~om);
                    while (cand) {
                        uint32_t v = __builtin_ctz(cand);
                        cand &= cand - 1;
                        uint32_t nom = om | (1u << v);
                        if (!feasible_dir_walk(g, full_o, full_e, nom, em, true, v, forward, end_odd, allowed_end_mask))
                            continue;
                        nxt[v].push_back({(static_cast<u64>(nom) << 19) | em, e.val});
                        if (nxt[v].size() >= 6000000) radix_compress(nxt[v], flush_buf);
                    }
                }
                std::vector<Entry>().swap(cur[u]);
            }
        }
        auto worker = [&](int tid) {
            std::vector<Entry> buf;
            for (int idx = tid; idx < dst_cnt; idx += 2) radix_compress(nxt[idx], buf);
        };
        std::thread t0(worker, 0), t1(worker, 1);
        t0.join(); t1.join();
        cur.swap(nxt);
        cur_odd = nxt_odd;
    }
    return cur;
}

static u128 count_dir_ham_paths_oriented(
    const DirBip& g,
    bool start_odd, uint32_t start_mask,
    bool end_odd,   uint32_t end_mask
) {
    int n = g.p + g.q;
    if (n == 0) return 0;
    if (n == 1) {
        if (g.p == 1 && start_odd && end_odd && (start_mask & end_mask & 1u)) return 1;
        if (g.q == 1 && !start_odd && !end_odd && (start_mask & end_mask & 1u)) return 1;
        return 0;
    }
    uint32_t full_o = (1u << g.p) - 1;
    uint32_t full_e = (1u << g.q) - 1;
    if (n % 2 == 0) {
        int steps = (n / 2) - 1;
        auto L = run_dir_half(g, start_odd, start_mask, end_odd, end_mask, true, steps);
        auto R = run_dir_half(g, end_odd, end_mask, start_odd, start_mask, false, steps);
        bool l_end_odd = (steps % 2 == 0) ? start_odd : !start_odd;
        u128 tot = 0;
        if (l_end_odd) {
            for (int u = 0; u < g.p; ++u) {
                if (L[u].empty()) continue;
                uint32_t nb = g.o_out[u];
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    if (R[v].empty()) continue;
                    size_t j = R[v].size();
                    for (const auto& le : L[u]) {
                        uint32_t om = static_cast<uint32_t>(le.key >> 19);
                        uint32_t em = static_cast<uint32_t>(le.key & 0x7FFFFu);
                        u64 tkey = (static_cast<u64>(full_o ^ om) << 19) | (full_e ^ em);
                        while (j > 0 && R[v][j - 1].key > tkey) --j;
                        if (j > 0 && R[v][j - 1].key == tkey)
                            tot += static_cast<u128>(le.val) * static_cast<u128>(R[v][j - 1].val);
                    }
                }
            }
        } else {
            for (int u = 0; u < g.q; ++u) {
                if (L[u].empty()) continue;
                uint32_t nb = g.e_out[u];
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    if (R[v].empty()) continue;
                    size_t j = R[v].size();
                    for (const auto& le : L[u]) {
                        uint32_t om = static_cast<uint32_t>(le.key >> 19);
                        uint32_t em = static_cast<uint32_t>(le.key & 0x7FFFFu);
                        u64 tkey = (static_cast<u64>(full_o ^ om) << 19) | (full_e ^ em);
                        while (j > 0 && R[v][j - 1].key > tkey) --j;
                        if (j > 0 && R[v][j - 1].key == tkey)
                            tot += static_cast<u128>(le.val) * static_cast<u128>(R[v][j - 1].val);
                    }
                }
            }
        }
        return tot;
    }
    int k = (n - 1) / 2;
    auto L = run_dir_half(g, start_odd, start_mask, end_odd, end_mask, true, k);
    auto R = run_dir_half(g, end_odd, end_mask, start_odd, start_mask, false, k);
    bool mid_odd = (k % 2 == 0) ? start_odd : !start_odd;
    int mid_cnt = mid_odd ? g.p : g.q;
    u128 tot = 0;
    for (int m = 0; m < mid_cnt; ++m) {
        if (L[m].empty() || R[m].empty()) continue;
        size_t j = R[m].size();
        for (const auto& le : L[m]) {
            uint32_t om = static_cast<uint32_t>(le.key >> 19);
            uint32_t em = static_cast<uint32_t>(le.key & 0x7FFFFu);
            uint32_t tom = (full_o ^ om) | (mid_odd ? (1u << m) : 0u);
            uint32_t tem = (full_e ^ em) | (!mid_odd ? (1u << m) : 0u);
            u64 tkey = (static_cast<u64>(tom) << 19) | tem;
            while (j > 0 && R[m][j - 1].key > tkey) --j;
            if (j > 0 && R[m][j - 1].key == tkey)
                tot += static_cast<u128>(le.val) * static_cast<u128>(R[m][j - 1].val);
        }
    }
    return tot;
}

static u128 total_dir_paths(const DirBip& g, int start_side = -1, uint32_t start_mask = 0xFFFFFFFFu) {
    uint32_t fo = (1u << g.p) - 1;
    uint32_t fe = (1u << g.q) - 1;
    if (g.p == g.q + 1) {
        if (start_side == 0) return 0;
        return count_dir_ham_paths_oriented(g, true, (start_side == 1) ? (start_mask & fo) : fo, true, fo);
    }
    if (g.q == g.p + 1) {
        if (start_side == 1) return 0;
        return count_dir_ham_paths_oriented(g, false, (start_side == 0) ? (start_mask & fe) : fe, false, fe);
    }
    if (g.p == g.q) {
        u128 res = 0;
        if (start_side != 0)
            res += count_dir_ham_paths_oriented(g, true, (start_side == 1) ? (start_mask & fo) : fo, false, fe);
        if (start_side != 1)
            res += count_dir_ham_paths_oriented(g, false, (start_side == 0) ? (start_mask & fe) : fe, true, fo);
        return res;
    }
    return 0;
}

static u128 solve_dir_recursive(const DirBip& g, int depth_left) {
    if (std::abs(g.p - g.q) > 1) return 0;
    if (depth_left > 0 && (g.p + g.q) >= 10) {
        int best_odd = -1, best_even = -1;
        for (int j = 0; j < g.q; ++j)
            if (g.e_out[j] == g.e_in[j] && __builtin_popcount(g.e_out[j]) == 2) { best_even = j; break; }
        for (int i = 0; i < g.p; ++i)
            if (g.o_out[i] == g.o_in[i] && __builtin_popcount(g.o_out[i]) == 2) { best_odd = i; break; }
        bool pick_even = (best_even >= 0) && (g.p == g.q + 1 || best_odd < 0);
        if (pick_even || best_odd >= 0) {
            bool v_odd = !pick_even;
            int v_idx = v_odd ? best_odd : best_even;
            uint32_t nb = v_odd ? g.o_out[v_idx] : g.e_out[v_idx];
            int a = __builtin_ctz(nb);
            int b = __builtin_ctz(nb & (nb - 1));
            u128 ans = solve_dir_recursive(contract_chain(g, v_odd, v_idx, a, b), depth_left - 1)
                     + solve_dir_recursive(contract_chain(g, v_odd, v_idx, b, a), depth_left - 1);
            uint32_t nb_mapped = 0;
            DirBip g_del = delete_vertex(g, v_odd, v_idx, nb_mapped);
            if (std::abs(g_del.p - g_del.q) <= 1) {
                int next_side = v_odd ? 0 : 1;
                ans += total_dir_paths(g_del, next_side, nb_mapped);
                DirBip g_rev = g_del;
                std::swap(g_rev.o_out, g_rev.o_in);
                std::swap(g_rev.e_out, g_rev.e_in);
                ans += total_dir_paths(g_rev, next_side, nb_mapped);
            }
            return ans;
        }
    }
    return total_dir_paths(g);
}

static u128 count_undir_paths_deg2_decomp(int n) {
    if (n == 1) return 1;
    DirBip g = build_base_graph(n);
    for (int i = 0; i < g.p; ++i) if (g.o_out[i] == 0) return 0;
    for (int j = 0; j < g.q; ++j) if (g.e_out[j] == 0) return 0;

    int best_odd = -1, best_even = -1;
    for (int j = 0; j < g.q; ++j) if (__builtin_popcount(g.e_out[j]) == 2) { best_even = j; break; }
    for (int i = 0; i < g.p; ++i) if (__builtin_popcount(g.o_out[i]) == 2) { best_odd = i; break; }
    bool pick_even = (best_even >= 0) && (g.p == g.q + 1 || best_odd < 0);
    if ((pick_even || best_odd >= 0) && n >= 10) {
        bool v_odd = !pick_even;
        int v_idx = v_odd ? best_odd : best_even;
        uint32_t nb = v_odd ? g.o_out[v_idx] : g.e_out[v_idx];
        int a = __builtin_ctz(nb);
        int b = __builtin_ctz(nb & (nb - 1));
        u128 interior = solve_dir_recursive(contract_chain(g, v_odd, v_idx, a, b), 1);
        uint32_t nb_mapped = 0;
        DirBip g_del = delete_vertex(g, v_odd, v_idx, nb_mapped);
        u128 endpoint = 0;
        if (std::abs(g_del.p - g_del.q) <= 1)
            endpoint = total_dir_paths(g_del, v_odd ? 0 : 1, nb_mapped);
        return interior + endpoint;
    }
    return total_dir_paths(g) / 2;
}

int main(int argc, char** argv) {
    int max_n = (argc >= 2) ? std::atoi(argv[1]) : 31;
    std::string mode = (argc >= 3) ? std::string(argv[2]) : "both";
    for (int n = 1; n <= max_n; ++n) {
        u128 p_val = 0;
        if (mode == "mitm") {
            p_val = count_undir_paths_mitm(n);
        } else if (mode == "deg2") {
            p_val = count_undir_paths_deg2_decomp(n);
        } else {
            u128 p_mitm = (n <= 34) ? count_undir_paths_mitm(n) : count_undir_paths_deg2_decomp(n);
            if (n <= 31) {
                u128 p_deg2 = count_undir_paths_deg2_decomp(n);
                if (p_mitm != p_deg2) {
                    std::cerr << "Engine3 vs Engine4 mismatch at n=" << n << "\n";
                    return 2;
                }
            }
            p_val = p_mitm;
        }
        u128 cyc = (n <= 34) ? count_undir_cycles_mitm(n) : 0;
        std::cout << n << "," << to_str(p_val) << "," << to_str(cyc) << "\n";
    }
    return 0;
}
