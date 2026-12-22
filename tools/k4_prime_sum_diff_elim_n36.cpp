#include <fstream>
// Clean-Room C++20 General Degree-<=3 Bipartite Chain-Contraction & MITM Solver (n=1..38)
// Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
// Package: FLEX-202612151216-25C38A | KONU-4-ONCU-ARGE-VITRIN | Model: Carbon
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <string>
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

static void radix_compress_42(std::vector<Entry>& v, std::vector<Entry>& buf) {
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
        static thread_local std::vector<size_t> cnt_vec(BUCKETS);
        size_t* cnt = cnt_vec.data();
        for (int pass = 0; pass < 3; ++pass) {
            int shift = pass * BITS;
            std::memset(cnt, 0, BUCKETS * sizeof(size_t));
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
    if (v.capacity() > w + (w >> 1) && v.capacity() > 32768) std::vector<Entry>(v.begin(), v.end()).swap(v);
}

struct DirBip {
    int p, q;
    std::vector<uint32_t> o_out, e_out, o_in, e_in;
    std::vector<uint8_t> o_orig, e_orig;
};

static DirBip build_base_graph(int n) {
    DirBip g;
    g.p = (n + 1) / 2;
    g.q = n / 2;
    g.o_out.assign(g.p, 0); g.o_in.assign(g.p, 0);
    g.e_out.assign(g.q, 0); g.e_in.assign(g.q, 0);
    g.o_orig.assign(g.p, 1); g.e_orig.assign(g.q, 1);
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

static uint32_t remap_delete_mask(uint32_t mask, int del_idx, int old_len) {
    uint32_t out = 0;
    for (int i = 0; i < old_len; ++i) {
        if (i == del_idx) continue;
        if (mask & (1u << i)) {
            int ni = (i < del_idx) ? i : (i - 1);
            out |= (1u << ni);
        }
    }
    return out;
}

static DirBip delete_vertex_only(const DirBip& g, bool is_odd, int idx) {
    DirBip h;
    h.p = g.p - (is_odd ? 1 : 0);
    h.q = g.q - (is_odd ? 0 : 1);
    h.o_out.assign(h.p, 0); h.o_in.assign(h.p, 0);
    h.e_out.assign(h.q, 0); h.e_in.assign(h.q, 0);
    h.o_orig.assign(h.p, 0); h.e_orig.assign(h.q, 0);
    auto map_o = [&](int i) { return is_odd ? (i < idx ? i : i - 1) : i; };
    auto map_e = [&](int j) { return !is_odd ? (j < idx ? j : j - 1) : j; };
    for (int i = 0; i < g.p; ++i) if (!(is_odd && i == idx)) h.o_orig[map_o(i)] = g.o_orig[i];
    for (int j = 0; j < g.q; ++j) if (!(!is_odd && j == idx)) h.e_orig[map_e(j)] = g.e_orig[j];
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

static DirBip contract_chain_with_masks(
    const DirBip& g, bool v_is_odd, int v_idx, int a_idx, int b_idx,
    bool start_odd, uint32_t start_mask,
    bool end_odd, uint32_t end_mask,
    uint32_t& new_start_mask, uint32_t& new_end_mask
) {
    DirBip h;
    h.p = g.p - 1;
    h.q = g.q - 1;
    h.o_out.assign(h.p, 0); h.o_in.assign(h.p, 0);
    h.e_out.assign(h.q, 0); h.e_in.assign(h.q, 0);
    h.o_orig.assign(h.p, 0); h.e_orig.assign(h.q, 0);
    new_start_mask = 0;
    new_end_mask = 0;

    if (!v_is_odd) {
        std::vector<int> o_map(g.p, -1), e_map(g.q, -1);
        int oi = 0;
        for (int i = 0; i < g.p; ++i) if (i != a_idx && i != b_idx) { h.o_orig[oi] = g.o_orig[i]; o_map[i] = oi++; }
        int z_o = oi; h.o_orig[z_o] = 0;
        int ej = 0;
        for (int j = 0; j < g.q; ++j) if (j != v_idx) { h.e_orig[ej] = g.e_orig[j]; e_map[j] = ej++; }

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

        if (start_odd) {
            for (int i = 0; i < g.p; ++i)
                if (i != a_idx && i != b_idx && (start_mask & (1u << i)))
                    new_start_mask |= (1u << o_map[i]);
            if (start_mask & (1u << a_idx)) new_start_mask |= (1u << z_o);
        } else {
            for (int j = 0; j < g.q; ++j)
                if (j != v_idx && (start_mask & (1u << j)))
                    new_start_mask |= (1u << e_map[j]);
        }

        if (end_odd) {
            for (int i = 0; i < g.p; ++i)
                if (i != a_idx && i != b_idx && (end_mask & (1u << i)))
                    new_end_mask |= (1u << o_map[i]);
            if (end_mask & (1u << b_idx)) new_end_mask |= (1u << z_o);
        } else {
            for (int j = 0; j < g.q; ++j)
                if (j != v_idx && (end_mask & (1u << j)))
                    new_end_mask |= (1u << e_map[j]);
        }
    } else {
        std::vector<int> o_map(g.p, -1), e_map(g.q, -1);
        int oi = 0;
        for (int i = 0; i < g.p; ++i) if (i != v_idx) { h.o_orig[oi] = g.o_orig[i]; o_map[i] = oi++; }
        int ej = 0;
        for (int j = 0; j < g.q; ++j) if (j != a_idx && j != b_idx) { h.e_orig[ej] = g.e_orig[j]; e_map[j] = ej++; }
        int z_e = ej; h.e_orig[z_e] = 0;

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

        if (start_odd) {
            for (int i = 0; i < g.p; ++i)
                if (i != v_idx && (start_mask & (1u << i)))
                    new_start_mask |= (1u << o_map[i]);
        } else {
            for (int j = 0; j < g.q; ++j)
                if (j != a_idx && j != b_idx && (start_mask & (1u << j)))
                    new_start_mask |= (1u << e_map[j]);
            if (start_mask & (1u << a_idx)) new_start_mask |= (1u << z_e);
        }

        if (end_odd) {
            for (int i = 0; i < g.p; ++i)
                if (i != v_idx && (end_mask & (1u << i)))
                    new_end_mask |= (1u << o_map[i]);
        } else {
            for (int j = 0; j < g.q; ++j)
                if (j != a_idx && j != b_idx && (end_mask & (1u << j)))
                    new_end_mask |= (1u << e_map[j]);
            if (end_mask & (1u << b_idx)) new_end_mask |= (1u << z_e);
        }
    }
    return h;
}

static inline bool feasible_and_forced_next(
    const DirBip& g,
    uint32_t full_o, uint32_t full_e,
    uint32_t om, uint32_t em,
    bool tip_is_odd, uint32_t tip_idx,
    bool forward,
    bool end_is_odd, uint32_t allowed_end_mask
) {
    uint32_t unvis_o = full_o ^ om;
    uint32_t unvis_e = full_e ^ em;
    uint32_t tip_bit = 1u << tip_idx;
    uint32_t avail_o = unvis_o | (tip_is_odd ? tip_bit : 0u);
    uint32_t avail_e = unvis_e | (!tip_is_odd ? tip_bit : 0u);

    const uint32_t* o_enter = forward ? g.o_in.data()  : g.o_out.data();
    const uint32_t* e_enter = forward ? g.e_in.data()  : g.e_out.data();
    const uint32_t* o_leave = forward ? g.o_out.data() : g.o_in.data();
    const uint32_t* e_leave = forward ? g.e_out.data() : g.e_in.data();

    int sinks = 0;
    int forced_from_tip = 0;

    uint32_t uo = unvis_o;
    while (uo) {
        uint32_t i = __builtin_ctz(uo);
        uo &= uo - 1;
        uint32_t in_m = o_enter[i] & avail_e;
        if (in_m == 0) return false;
        if (!tip_is_odd && in_m == tip_bit) {
            if (++forced_from_tip > 1) return false;
        }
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
        if (tip_is_odd && in_m == tip_bit) {
            if (++forced_from_tip > 1) return false;
        }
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
                        if (!feasible_and_forced_next(g, full_o, full_e, om, nem, false, v, forward, end_odd, allowed_end_mask))
                            continue;
                        nxt[v].push_back({(static_cast<u64>(om) << 19) | nem, e.val});
                        if (nxt[v].size() >= 6000000) radix_compress_42(nxt[v], flush_buf);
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
                        if (!feasible_and_forced_next(g, full_o, full_e, nom, em, true, v, forward, end_odd, allowed_end_mask))
                            continue;
                        nxt[v].push_back({(static_cast<u64>(nom) << 19) | em, e.val});
                        if (nxt[v].size() >= 6000000) radix_compress_42(nxt[v], flush_buf);
                    }
                }
                std::vector<Entry>().swap(cur[u]);
            }
        }
        for (int idx = 0; idx < dst_cnt; ++idx) radix_compress_42(nxt[idx], flush_buf);
        cur.swap(nxt);
        cur_odd = nxt_odd;
    }
    return cur;
}

static bool is_symmetric_dirbip(const DirBip& g) {
    return g.o_out == g.o_in && g.e_out == g.e_in;
}

static u128 count_dir_ham_paths_mitm(
    const DirBip& g,
    bool start_odd, uint32_t start_mask,
    bool end_odd,   uint32_t end_mask
) {
    int n = g.p + g.q;
    if (n == 0 || start_mask == 0 || end_mask == 0) return 0;
    if (n == 1) {
        if (g.p == 1 && start_odd && end_odd && (start_mask & end_mask & 1u)) return 1;
        if (g.q == 1 && !start_odd && !end_odd && (start_mask & end_mask & 1u)) return 1;
        return 0;
    }
    if (n == 2) {
        if (g.p != 1 || g.q != 1 || start_odd == end_odd) return 0;
        if (!(start_mask & 1u) || !(end_mask & 1u)) return 0;
        if (start_odd) return (g.o_out[0] & 1u) ? 1 : 0;
        else return (g.e_out[0] & 1u) ? 1 : 0;
    }
    uint32_t full_o = (1u << g.p) - 1;
    uint32_t full_e = (1u << g.q) - 1;
    if (n % 2 == 0) {
        if (g.p != g.q || start_odd == end_odd) return 0;
        int sL = (n / 2) - 1, sR = (n / 2) - 1;
        auto L = run_dir_half(g, start_odd, start_mask, end_odd, end_mask, true, sL);
        auto R = run_dir_half(g, end_odd, end_mask, start_odd, start_mask, false, sR);
        bool l_end_odd = (sL % 2 == 0) ? start_odd : !start_odd;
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
    if ((g.p == g.q + 1 && (!start_odd || !end_odd)) ||
        (g.q == g.p + 1 && (start_odd || end_odd)) ||
        std::abs(g.p - g.q) != 1) return 0;
    int k = (n - 1) / 2;
    bool same_table = (start_odd == end_odd) && (start_mask == end_mask) && is_symmetric_dirbip(g);
    int sL = k, sR = k;
    auto L = run_dir_half(g, start_odd, start_mask, end_odd, end_mask, true, sL);
    auto R = same_table ? std::vector<std::vector<Entry>>()
                        : run_dir_half(g, end_odd, end_mask, start_odd, start_mask, false, sR);
    const auto& R_ref = same_table ? L : R;
    bool mid_odd = (sL % 2 == 0) ? start_odd : !start_odd;
    int mid_cnt = mid_odd ? g.p : g.q;
    u128 tot = 0;
    for (int m = 0; m < mid_cnt; ++m) {
        if (L[m].empty() || R_ref[m].empty()) continue;
        size_t j = R_ref[m].size();
        for (const auto& le : L[m]) {
            uint32_t om = static_cast<uint32_t>(le.key >> 19);
            uint32_t em = static_cast<uint32_t>(le.key & 0x7FFFFu);
            uint32_t tom = (full_o ^ om) | (mid_odd ? (1u << m) : 0u);
            uint32_t tem = (full_e ^ em) | (!mid_odd ? (1u << m) : 0u);
            u64 tkey = (static_cast<u64>(tom) << 19) | tem;
            while (j > 0 && R_ref[m][j - 1].key > tkey) --j;
            if (j > 0 && R_ref[m][j - 1].key == tkey)
                tot += static_cast<u128>(le.val) * static_cast<u128>(R_ref[m][j - 1].val);
        }
    }
    return tot;
}

struct LeafTask {
    DirBip g;
    bool start_odd;
    uint32_t start_mask;
    bool end_odd;
    uint32_t end_mask;
    u64 mult;
};

static void collect_elim_tasks(
    const DirBip& g,
    bool start_odd, uint32_t start_mask,
    bool end_odd,   uint32_t end_mask,
    u64 mult,
    int base_cutoff, int max_branch_pairs, bool reverse_tie, int depth,
    std::vector<LeafTask>& out_tasks
) {
    int n = g.p + g.q;
    if (start_mask == 0 || end_mask == 0 || mult == 0) return;
    if (std::abs(g.p - g.q) > 1) return;

    for (int i = 0; i < g.p; ++i) {
        bool can_start = start_odd && (start_mask & (1u << i));
        bool can_end = end_odd && (end_mask & (1u << i));
        if (g.o_in[i] == 0 && !can_start) return;
        if (g.o_out[i] == 0 && !can_end) return;
    }
    for (int j = 0; j < g.q; ++j) {
        bool can_start = (!start_odd) && (start_mask & (1u << j));
        bool can_end = (!end_odd) && (end_mask & (1u << j));
        if (g.e_in[j] == 0 && !can_start) return;
        if (g.e_out[j] == 0 && !can_end) return;
    }

    if (n <= 2 || n <= base_cutoff) {
        out_tasks.push_back({g, start_odd, start_mask, end_odd, end_mask, mult});
        return;
    }

    int best_cost = 999999;
    bool best_odd = false;
    int best_idx = -1;

    auto eval_cand = [&](bool is_odd, int idx) {
        uint32_t inm = is_odd ? g.o_in[idx] : g.e_in[idx];
        uint32_t outm = is_odd ? g.o_out[idx] : g.e_out[idx];
        int in_d = __builtin_popcount(inm);
        int out_d = __builtin_popcount(outm);
        int both_d = __builtin_popcount(inm & outm);
        int pairs = in_d * out_d - both_d;
        int ep = 0;
        if (is_odd == start_odd && (start_mask & (1u << idx)) && outm != 0) ++ep;
        if (is_odd == end_odd && (end_mask & (1u << idx)) && inm != 0) ++ep;
        int cost = pairs + ep;
        bool orig = is_odd ? (g.o_orig[idx] != 0) : (g.e_orig[idx] != 0);
        if (orig && pairs <= max_branch_pairs) {
            int score = (reverse_tie && depth == 0 && !is_odd) ? (cost + 100) : cost;
            if (score < best_cost || (reverse_tie && score == best_cost)) {
                best_cost = score;
                best_odd = is_odd;
                best_idx = idx;
            }
        }
    };

    if (!reverse_tie) {
        for (int j = 0; j < g.q; ++j) eval_cand(false, j);
        for (int i = 0; i < g.p; ++i) eval_cand(true, i);
    } else {
        for (int i = g.p - 1; i >= 0; --i) eval_cand(true, i);
        for (int j = g.q - 1; j >= 0; --j) eval_cand(false, j);
    }

    if (best_idx < 0) {
        out_tasks.push_back({g, start_odd, start_mask, end_odd, end_mask, mult});
        return;
    }

    uint32_t inm = best_odd ? g.o_in[best_idx] : g.e_in[best_idx];
    uint32_t outm = best_odd ? g.o_out[best_idx] : g.e_out[best_idx];

    bool sym_collapse = is_symmetric_dirbip(g) && (start_odd == end_odd) && (start_mask == end_mask);

    if (best_odd == start_odd && (start_mask & (1u << best_idx)) && outm != 0) {
        DirBip gd = delete_vertex_only(g, best_odd, best_idx);
        uint32_t n_end = (end_odd == best_odd)
            ? remap_delete_mask(end_mask, best_idx, best_odd ? g.p : g.q)
            : end_mask;
        collect_elim_tasks(gd, !best_odd, outm, end_odd, n_end, sym_collapse ? (2 * mult) : mult,
                           base_cutoff, max_branch_pairs, reverse_tie, depth + 1, out_tasks);
    }
    if (!sym_collapse && best_odd == end_odd && (end_mask & (1u << best_idx)) && inm != 0) {
        DirBip gd = delete_vertex_only(g, best_odd, best_idx);
        uint32_t n_start = (start_odd == best_odd)
            ? remap_delete_mask(start_mask, best_idx, best_odd ? g.p : g.q)
            : start_mask;
        collect_elim_tasks(gd, start_odd, n_start, !best_odd, inm, mult,
                           base_cutoff, max_branch_pairs, reverse_tie, depth + 1, out_tasks);
    }

    uint32_t am = inm;
    while (am) {
        int a = __builtin_ctz(am);
        am &= am - 1;
        uint32_t bm = outm & (~(1u << a));
        while (bm) {
            int b = __builtin_ctz(bm);
            bm &= bm - 1;
            if (sym_collapse && a > b) continue;
            uint32_t n_start = 0, n_end = 0;
            DirBip gc = contract_chain_with_masks(
                g, best_odd, best_idx, a, b,
                start_odd, start_mask, end_odd, end_mask,
                n_start, n_end
            );
            collect_elim_tasks(gc, start_odd, n_start, end_odd, n_end, sym_collapse ? (2 * mult) : mult,
                               base_cutoff, max_branch_pairs, reverse_tie, depth + 1, out_tasks);
        }
    }
}

static u128 parse_u128(const std::string& str) {
    u128 v = 0;
    for (char c : str) if (c >= '0' && c <= '9') v = v * 10 + (c - '0');
    return v;
}

static std::string g_ckpt_tag = "default";

static u128 execute_tasks(const std::vector<LeafTask>& tasks) {
    u128 total = 0;
    std::vector<u128> res(tasks.size(), 0);
    std::vector<bool> have(tasks.size(), false);
    std::string ckpt_path = "ckpt_" + g_ckpt_tag + "_" + std::to_string(tasks.size()) + ".txt";
    size_t done = 0;
    {
        std::ifstream fin(ckpt_path);
        size_t idx; std::string val_s;
        while (fin >> idx >> val_s) {
            if (idx < tasks.size() && !have[idx]) {
                have[idx] = true;
                res[idx] = parse_u128(val_s);
                ++done;
            }
        }
    }
    std::cerr << "[exec " << ckpt_path << "] total_tasks=" << tasks.size() << " preloaded=" << done << "\n";
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < tasks.size(); ++i) {
        if (have[i]) continue;
        auto ts0 = std::chrono::steady_clock::now();
        u128 val = static_cast<u128>(tasks[i].mult) * count_dir_ham_paths_mitm(
            tasks[i].g, tasks[i].start_odd, tasks[i].start_mask, tasks[i].end_odd, tasks[i].end_mask
        );
        res[i] = val;
        double dts = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();
        #pragma omp critical
        {
            std::ofstream fout(ckpt_path, std::ios::app);
            fout << i << " " << to_str(val) << "\n";
            ++done;
            if (done <= 5 || done % 10 == 0 || done == tasks.size())
                std::cerr << "  task " << done << "/" << tasks.size() << " (idx=" << i << ", n=" << (tasks[i].g.p + tasks[i].g.q) << ") dt=" << dts << "s\n";
        }
    }
    for (u128 v : res) total += v;
    return total;
}

static u128 count_undir_paths_elim(int n, int base_cutoff, int max_branch_pairs, bool reverse_tie, size_t& num_tasks) {
    if (n == 1) { num_tasks = 0; return 1; }
    DirBip g = build_base_graph(n);
    uint32_t fo = (1u << g.p) - 1;
    uint32_t fe = (1u << g.q) - 1;
    std::vector<LeafTask> tasks;
    if (n % 2 == 0) {
        collect_elim_tasks(g, true, fo, false, fe, 1, base_cutoff, max_branch_pairs, reverse_tie, 0, tasks);
        num_tasks = tasks.size();
        return execute_tasks(tasks);
    } else {
        collect_elim_tasks(g, true, fo, true, fo, 1, base_cutoff, max_branch_pairs, reverse_tie, 0, tasks);
        num_tasks = tasks.size();
        return execute_tasks(tasks) / 2;
    }
}

static u128 count_undir_cycles_elim(int n, int base_cutoff, int max_branch_pairs, bool reverse_tie, size_t& num_tasks) {
    num_tasks = 0;
    if (n < 4 || (n % 2 == 1)) return 0;
    DirBip g = build_base_graph(n);
    int best_d = 999;
    bool best_odd = true;
    int best_idx = 0;
    for (int i = 0; i < g.p; ++i) {
        int d = __builtin_popcount(g.o_out[i]);
        if (d < 2) return 0;
        if (d < best_d) { best_d = d; best_odd = true; best_idx = i; }
    }
    for (int j = 0; j < g.q; ++j) {
        int d = __builtin_popcount(g.e_out[j]);
        if (d < 2) return 0;
        if (d < best_d) { best_d = d; best_odd = false; best_idx = j; }
    }
    uint32_t nb = best_odd ? g.o_out[best_idx] : g.e_out[best_idx];
    DirBip gd = delete_vertex_only(g, best_odd, best_idx);
    std::vector<int> nbrs;
    while (nb) {
        nbrs.push_back(__builtin_ctz(nb));
        nb &= nb - 1;
    }
    std::vector<LeafTask> tasks;
    for (size_t i = 0; i < nbrs.size(); ++i) {
        for (size_t j = i + 1; j < nbrs.size(); ++j) {
            collect_elim_tasks(
                gd, !best_odd, (1u << nbrs[i]), !best_odd, (1u << nbrs[j]), 1,
                base_cutoff, max_branch_pairs, reverse_tie, 0, tasks
            );
        }
    }
    num_tasks = tasks.size();
    return execute_tasks(tasks);
}

int main(int argc, char** argv) {
    int min_n = (argc >= 2) ? std::atoi(argv[1]) : 1;
    int max_n = (argc >= 3) ? std::atoi(argv[2]) : 37;
    int cutoff = (argc >= 4) ? std::atoi(argv[3]) : 33;
    int max_pairs = (argc >= 5) ? std::atoi(argv[4]) : 6;
    int mode = (argc >= 6) ? std::atoi(argv[5]) : 0;
    for (int n = min_n; n <= max_n; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        size_t nt1 = 0, nt2 = 0, ntc = 0;
        u128 p1 = 0, p2 = 0, c1 = 0;
        if (mode == 0 || mode == 1) { g_ckpt_tag = "n" + std::to_string(n) + "_c" + std::to_string(cutoff) + "_p1"; p1 = count_undir_paths_elim(n, cutoff, max_pairs, false, nt1); }
        if (mode == 0 || mode == 2) { g_ckpt_tag = "n" + std::to_string(n) + "_c" + std::to_string(cutoff) + "_p2"; p2 = count_undir_paths_elim(n, cutoff, max_pairs, true, nt2); }
        if ((mode == 0 || mode == 3) && (n % 2 == 0)) c1 = count_undir_cycles_elim(n, cutoff, max_pairs, false, ntc);
        auto t1 = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(t1 - t0).count();
        if (mode == 0 && p1 != p2) {
            std::cerr << "MISMATCH at n=" << n << ": " << to_str(p1) << " vs " << to_str(p2) << "\n";
            return 2;
        }
        std::cout << "n=" << n
                  << " p1=" << to_str(p1) << "(tasks=" << nt1 << ")"
                  << " p2=" << to_str(p2) << "(tasks=" << nt2 << ")"
                  << " cyc=" << to_str(c1) << "(tasks=" << ntc << ")"
                  << " dt=" << dt << "s\n" << std::flush;
    }
    return 0;
}
