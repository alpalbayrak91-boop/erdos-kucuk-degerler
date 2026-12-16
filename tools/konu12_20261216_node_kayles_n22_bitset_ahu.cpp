// Node-Kayles Unlabeled Tree Sprague-Grundy Dual-Engine Solver & 64-Bit AHU Canonicalization Verifier (n = 1..22)
// KONU-12-NE-YAPABILIRIZ | Paket: FLEX-202612121146-53B796 | Hesap: mahmutmaho3169
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
// Cost: 0.0000 USD (zero ASCII-36 characters)
//
// Three mutually independent game solvers + legacy heap-vector baseline profiler:
//   Engine 0 (RawBitmaskMemo): Direct subset-bitmask game-tree definition g(S) = mex_{v in S} g(S \ N[v]).
//   Engine 1 (BitsetAHU64):    Stack-resident uint32_t bitset masking + twin-leaf parent pruning + bit-parallel BFS
//                              + injective 64-bit AHU balanced-parenthesis Jordan-centroid key + FlatU64Map.
//   Engine 2 (CentroidLimbDP): Graph-free symbolic rooted-remnant algebra + O(depth) centroid shifting.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static constexpr int MAX_VERTS = 24;

static constexpr long long OEIS_A000055[23] = {
    1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741,
    19320, 48629, 123867, 317955, 823065, 2144505, 5623756
};

static constexpr long long OEIS_A000081[13] = {
    0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766
};

static constexpr int OEIS_A002187[23] = {
    0, 1, 1, 2, 0, 3, 1, 1, 0, 3, 3, 2, 2, 4, 0, 5, 2, 2, 3, 3, 0, 1, 1
};

static void require_true(bool cond, const char* msg) {
    if (!cond) {
        throw runtime_error(string("VERIFICATION_FAILED: ") + msg);
    }
}

struct FlatU64Map {
    vector<uint64_t> keys;
    vector<uint8_t> vals;
    size_t mask = 0;
    size_t count = 0;

    explicit FlatU64Map(size_t pow2_bits = 21) {
        size_t cap = 1ULL << pow2_bits;
        keys.assign(cap, 0ULL);
        vals.assign(cap, 0);
        mask = cap - 1;
        count = 0;
    }

    static inline uint64_t mix64(uint64_t x) noexcept {
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        return x;
    }

    inline bool get(uint64_t key, uint8_t& out) const noexcept {
        size_t idx = static_cast<size_t>(mix64(key)) & mask;
        while (true) {
            uint64_t k = keys[idx];
            if (k == key) {
                out = vals[idx];
                return true;
            }
            if (k == 0ULL) return false;
            idx = (idx + 1) & mask;
        }
    }

    inline void put(uint64_t key, uint8_t val) noexcept {
        size_t idx = static_cast<size_t>(mix64(key)) & mask;
        while (true) {
            uint64_t k = keys[idx];
            if (k == 0ULL) {
                keys[idx] = key;
                vals[idx] = val;
                ++count;
                return;
            }
            if (k == key) {
                vals[idx] = val;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }
};

struct BitTree {
    int n = 0;
    array<uint32_t, MAX_VERTS> adj{};
    array<uint32_t, MAX_VERTS> closed_nb{};
};

// ============================================================================
// Engine 0: Raw Subset-Bitmask Recursive Definition
// ============================================================================
static uint8_t solve_raw_rec(uint32_t mask, const uint32_t* closed_nb, unordered_map<uint32_t, uint8_t>& memo) {
    if (mask == 0U) return 0;
    if ((mask & (mask - 1U)) == 0U) return 1;
    auto it = memo.find(mask);
    if (it != memo.end()) return it->second;
    uint64_t mex_bits = 0ULL;
    uint32_t m = mask;
    while (m) {
        int v = __builtin_ctz(m);
        m &= (m - 1U);
        uint8_t sub_g = solve_raw_rec(mask & ~closed_nb[v], closed_nb, memo);
        mex_bits |= (1ULL << sub_g);
    }
    uint8_t ans = static_cast<uint8_t>(__builtin_ctzll(~mex_bits));
    memo.emplace(mask, ans);
    return ans;
}

static uint8_t compute_grundy_engine0_raw(const BitTree& bt) {
    if (bt.n == 0) return 0;
    if (bt.n <= 2) return 1;
    unordered_map<uint32_t, uint8_t> memo;
    memo.reserve(1U << min(bt.n, 15));
    return solve_raw_rec((1U << bt.n) - 1U, bt.closed_nb.data(), memo);
}

// ============================================================================
// Engine 1: Stack-Resident Bitset + 64-Bit Injective AHU Canonicalizer
// ============================================================================
static inline pair<int, uint64_t> ahu_rooted_64(const uint32_t* adj, uint32_t comp_mask, int root, int blocked) noexcept {
    int ord[MAX_VERTS];
    int par[MAX_VERTS];
    uint32_t vis = (1U << root) | (blocked >= 0 ? (1U << blocked) : 0U);
    ord[0] = root;
    par[root] = blocked;
    int head = 0, tail = 1;
    while (head < tail) {
        int u = ord[head++];
        uint32_t m = adj[u] & comp_mask & ~vis;
        vis |= m;
        while (m) {
            int v = __builtin_ctz(m);
            m &= (m - 1U);
            par[v] = u;
            ord[tail++] = v;
        }
    }

    int rlen[MAX_VERTS];
    uint64_t rcode[MAX_VERTS];
    pair<int, uint64_t> ch[MAX_VERTS];

    for (int i = tail - 1; i >= 0; --i) {
        int u = ord[i];
        uint32_t cm = adj[u] & comp_mask;
        if (par[u] >= 0) cm &= ~(1U << par[u]);
        int cnt = 0;
        while (cm) {
            int v = __builtin_ctz(cm);
            cm &= (cm - 1U);
            ch[cnt++] = {rlen[v], rcode[v]};
        }
        for (int a = 1; a < cnt; ++a) {
            auto key = ch[a];
            int b = a - 1;
            while (b >= 0 && ch[b] > key) {
                ch[b + 1] = ch[b];
                --b;
            }
            ch[b + 1] = key;
        }
        uint64_t cur = 1ULL;
        int tot = 1;
        for (int a = 0; a < cnt; ++a) {
            cur = (cur << ch[a].first) | ch[a].second;
            tot += ch[a].first;
        }
        cur <<= 1;
        tot += 1;
        rcode[u] = cur;
        rlen[u] = tot;
    }
    return {rlen[root], rcode[root]};
}

static inline uint64_t ahu_unrooted_key64(const uint32_t* adj, uint32_t comp_mask, int k) noexcept {
    if (k == 1) {
        return (1ULL << 56) | 0b10ULL;
    }
    int start = __builtin_ctz(comp_mask);
    int ord[MAX_VERTS];
    int par[MAX_VERTS];
    int sz[MAX_VERTS];
    uint32_t vis = (1U << start);
    ord[0] = start;
    par[start] = -1;
    int head = 0, tail = 1;
    while (head < tail) {
        int u = ord[head++];
        uint32_t m = adj[u] & comp_mask & ~vis;
        vis |= m;
        while (m) {
            int v = __builtin_ctz(m);
            m &= (m - 1U);
            par[v] = u;
            ord[tail++] = v;
        }
    }

    int c1 = -1, c2 = -1;
    int half = k >> 1;
    for (int i = tail - 1; i >= 0; --i) {
        int u = ord[i];
        int s = 1;
        int max_part = 0;
        uint32_t cm = adj[u] & comp_mask;
        if (par[u] >= 0) cm &= ~(1U << par[u]);
        while (cm) {
            int v = __builtin_ctz(cm);
            cm &= (cm - 1U);
            s += sz[v];
            if (sz[v] > max_part) max_part = sz[v];
        }
        sz[u] = s;
        int up = k - s;
        if (up > max_part) max_part = up;
        if (max_part <= half) {
            if (c1 == -1) c1 = u;
            else c2 = u;
        }
    }

    if (c2 == -1) {
        auto [blen, code] = ahu_rooted_64(adj, comp_mask, c1, -1);
        (void)blen;
        return (static_cast<uint64_t>(k) << 56) | code;
    } else {
        auto [lenA, cA] = ahu_rooted_64(adj, comp_mask, c1, c2);
        auto [lenB, cB] = ahu_rooted_64(adj, comp_mask, c2, c1);
        (void)lenA;
        (void)lenB;
        if (cA > cB) swap(cA, cB);
        return (static_cast<uint64_t>(k) << 56) | (1ULL << 55) | (cA << k) | cB;
    }
}

static int decode_rooted_paren64(uint64_t code, int bitlen, int parent, BitTree& out) {
    int u = out.n++;
    if (parent >= 0) {
        out.adj[parent] |= (1U << u);
        out.adj[u] |= (1U << parent);
    }
    int pos = bitlen - 2;
    while (pos >= 1) {
        int start_pos = pos;
        int bal = 0;
        while (pos >= 1) {
            int b = static_cast<int>((code >> pos) & 1ULL);
            bal += (b ? 1 : -1);
            --pos;
            if (bal == 0) break;
        }
        int child_len = start_pos - pos;
        uint64_t child_mask = (child_len == 64) ? ~0ULL : ((1ULL << child_len) - 1ULL);
        uint64_t child_code = (code >> (pos + 1)) & child_mask;
        decode_rooted_paren64(child_code, child_len, u, out);
    }
    return u;
}

static BitTree decode_ahu_key64(uint64_t key) {
    int k = static_cast<int>((key >> 56) & 0x3FULL);
    bool is_bic = ((key >> 55) & 1ULL) != 0ULL;
    BitTree bt;
    bt.n = 0;
    if (!is_bic) {
        uint64_t mask = (2 * k == 64) ? ~0ULL : ((1ULL << (2 * k)) - 1ULL);
        uint64_t code = key & mask;
        decode_rooted_paren64(code, 2 * k, -1, bt);
    } else {
        uint64_t half_mask = (1ULL << k) - 1ULL;
        uint64_t cA = (key >> k) & half_mask;
        uint64_t cB = key & half_mask;
        int r1 = decode_rooted_paren64(cA, k, -1, bt);
        int r2 = decode_rooted_paren64(cB, k, -1, bt);
        bt.adj[r1] |= (1U << r2);
        bt.adj[r2] |= (1U << r1);
    }
    for (int i = 0; i < bt.n; ++i) {
        bt.closed_nb[i] = (1U << i) | bt.adj[i];
    }
    return bt;
}

static uint8_t compute_grundy_engine1_bitset_ahu(
    const BitTree& bt,
    const FlatU64Map& memo,
    long long& hits_out,
    long long& small_out
) {
    const int n = bt.n;
    if (n == 0) return 0;
    if (n <= 2) return 1;
    if (n == 3) return 2;

    const uint32_t full_mask = (1U << n) - 1U;
    const uint32_t* adj = bt.adj.data();
    const uint32_t* closed_nb = bt.closed_nb.data();
    uint64_t mex_mask = 0ULL;
    long long local_hits = 0;
    long long local_small = 0;
    uint32_t seen_leaf_parent = 0U;

    for (int v = 0; v < n; ++v) {
        uint32_t av = adj[v];
        if ((av & (av - 1U)) == 0U) {
            if (seen_leaf_parent & av) continue;
            seen_leaf_parent |= av;
        }
        uint32_t rem = full_mask & ~closed_nb[v];
        uint8_t xor_acc = 0;

        while (rem) {
            int s = __builtin_ctz(rem);
            uint32_t s_bit = (1U << s);
            uint32_t nb_s = adj[s] & rem;
            if (nb_s == 0U) {
                rem &= ~s_bit;
                xor_acc ^= 1;
                ++local_small;
                continue;
            }
            uint32_t comp = s_bit;
            uint32_t frontier = nb_s;
            while (frontier) {
                comp |= frontier;
                uint32_t nxt = 0U;
                uint32_t f = frontier;
                while (f) {
                    int u = __builtin_ctz(f);
                    f &= (f - 1U);
                    nxt |= adj[u];
                }
                frontier = (nxt & rem) & ~comp;
            }
            rem &= ~comp;
            int k = __builtin_popcount(comp);
            if (k == 2) {
                xor_acc ^= 1;
                ++local_small;
            } else if (k == 3) {
                xor_acc ^= 2;
                ++local_small;
            } else {
                uint64_t ckey = ahu_unrooted_key64(adj, comp, k);
                uint8_t cg = 0;
                bool ok = memo.get(ckey, cg);
                require_true(ok, "Engine 1 memo lookup missing smaller component");
                ++local_hits;
                xor_acc ^= cg;
            }
        }
        mex_mask |= (1ULL << xor_acc);
    }
    hits_out += local_hits;
    small_out += local_small;
    return static_cast<uint8_t>(__builtin_ctzll(~mex_mask));
}

// ============================================================================
// Legacy Heap-Vector Baseline (from n=19 reference) for Speedup Benchmarking
// ============================================================================
static uint8_t compute_grundy_legacy_heap_vector(
    const BitTree& bt,
    const FlatU64Map& memo
) {
    int n = bt.n;
    if (n == 0) return 0;
    if (n <= 2) return 1;
    if (n == 3) return 2;
    vector<vector<int>> adj(n);
    for (int u = 0; u < n; ++u) {
        uint32_t m = bt.adj[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= (m - 1U);
            adj[u].push_back(v);
        }
    }
    uint64_t mex_mask = 0ULL;
    for (int v = 0; v < n; ++v) {
        vector<uint8_t> removed(n, 0);
        removed[v] = 1;
        for (int u : adj[v]) removed[u] = 1;
        vector<int> comp_id(n, -1);
        uint8_t xor_acc = 0;
        for (int s = 0; s < n; ++s) {
            if (removed[s] || comp_id[s] != -1) continue;
            vector<int> q = {s};
            comp_id[s] = 0;
            for (size_t i = 0; i < q.size(); ++i) {
                int x = q[i];
                for (int y : adj[x]) {
                    if (!removed[y] && comp_id[y] == -1) {
                        comp_id[y] = static_cast<int>(q.size());
                        q.push_back(y);
                    }
                }
            }
            int k = static_cast<int>(q.size());
            if (k <= 2) xor_acc ^= 1;
            else if (k == 3) xor_acc ^= 2;
            else {
                vector<uint32_t> sub_adj(k, 0U);
                for (int i = 0; i < k; ++i) {
                    int x = q[i];
                    for (int y : adj[x]) {
                        if (!removed[y]) sub_adj[i] |= (1U << comp_id[y]);
                    }
                }
                uint64_t ckey = ahu_unrooted_key64(sub_adj.data(), (1U << k) - 1U, k);
                uint8_t cg = 0;
                memo.get(ckey, cg);
                xor_acc ^= cg;
            }
        }
        mex_mask |= (1ULL << xor_acc);
    }
    return static_cast<uint8_t>(__builtin_ctzll(~mex_mask));
}

// ============================================================================
// Engine 2: Graph-Free Symbolic Centroid-Limb Re-Rooting DP
// ============================================================================
struct VectorU32Hash {
    size_t operator()(const vector<uint32_t>& v) const noexcept {
        uint64_t h = 1469598103934665603ULL;
        for (uint32_t x : v) {
            h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

struct FreeTreeKey {
    bool is_bicentroid = false;
    vector<uint32_t> rids;
    bool operator==(const FreeTreeKey& o) const noexcept {
        return is_bicentroid == o.is_bicentroid && rids == o.rids;
    }
};

struct FreeTreeKeyHash {
    size_t operator()(const FreeTreeKey& k) const noexcept {
        uint64_t h = k.is_bicentroid ? 0x517cc1b727220a95ULL : 0x9e3779b97f4a7c15ULL;
        for (uint32_t x : k.rids) {
            h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

struct RootedTransition {
    uint32_t remnant_rid;
    uint8_t internal_xor;
};

struct SymbolicCentroidUniverse {
    int max_n = 0;
    int max_r = 0;

    vector<int> r_size;
    vector<vector<uint32_t>> r_children;
    vector<vector<uint32_t>> r_by_size;
    unordered_map<vector<uint32_t>, uint32_t, VectorU32Hash> children_to_rid;

    vector<uint8_t> r_free_g;
    vector<uint8_t> r_child_xor;
    vector<uint8_t> r_grand_xor;
    vector<vector<RootedTransition>> r_deep_moves;

    unordered_map<FreeTreeKey, uint8_t, FreeTreeKeyHash> free_g_map;

    uint32_t get_or_create_rid(const vector<uint32_t>& sorted_ch, int sz) {
        auto it = children_to_rid.find(sorted_ch);
        if (it != children_to_rid.end()) return it->second;
        uint32_t id = static_cast<uint32_t>(r_size.size());
        r_size.push_back(sz);
        r_children.push_back(sorted_ch);
        r_by_size[sz].push_back(id);
        children_to_rid.emplace(sorted_ch, id);
        return id;
    }

    void gen_rooted_partitions(int rem, int max_sz, int min_idx, vector<uint32_t>& cur, int target_sz) {
        if (rem == 0) {
            vector<uint32_t> s = cur;
            sort(s.begin(), s.end());
            get_or_create_rid(s, target_sz);
            return;
        }
        int lim = min(rem, max_sz);
        for (int sz = lim; sz >= 1; --sz) {
            const auto& vec = r_by_size[sz];
            int start_i = (sz == max_sz) ? min_idx : static_cast<int>(vec.size()) - 1;
            for (int i = start_i; i >= 0; --i) {
                cur.push_back(vec[i]);
                gen_rooted_partitions(rem - sz, sz, i, cur, target_sz);
                cur.pop_back();
            }
        }
    }

    void init_rooted(int target_max_n) {
        max_n = target_max_n;
        max_r = max_n / 2;
        r_size.assign(1, 0);
        r_children.assign(1, {});
        children_to_rid.clear();
        r_by_size.assign(max_r + 1, {});
        get_or_create_rid({}, 1);
        for (int s = 2; s <= max_r; ++s) {
            vector<uint32_t> cur;
            gen_rooted_partitions(s - 1, s - 1, static_cast<int>(r_by_size[s - 1].size()) - 1, cur, s);
        }
        for (int s = 1; s <= min(max_r, 12); ++s) {
            require_true(static_cast<long long>(r_by_size[s].size()) == OEIS_A000081[s],
                         "Rooted tree count mismatch against OEIS A000081");
        }
        size_t num_r = r_size.size();
        r_free_g.assign(num_r, 0);
        r_child_xor.assign(num_r, 0);
        r_grand_xor.assign(num_r, 0);
        r_deep_moves.assign(num_r, {});
        free_g_map.reserve(max_n <= 21 ? 600000 : 1500000);
    }

    void gen_free_unicentroid(int rem, int max_sz, int min_idx, vector<uint32_t>& cur, vector<FreeTreeKey>& out) const {
        if (rem == 0) {
            vector<uint32_t> s = cur;
            sort(s.begin(), s.end());
            out.push_back(FreeTreeKey{false, move(s)});
            return;
        }
        int lim = min(rem, max_sz);
        for (int sz = lim; sz >= 1; --sz) {
            const auto& vec = r_by_size[sz];
            int start_i = (sz == max_sz) ? min_idx : static_cast<int>(vec.size()) - 1;
            for (int i = start_i; i >= 0; --i) {
                cur.push_back(vec[i]);
                gen_free_unicentroid(rem - sz, sz, i, cur, out);
                cur.pop_back();
            }
        }
    }

    vector<FreeTreeKey> generate_free_for_n(int n) const {
        vector<FreeTreeKey> res;
        if (n <= 22) res.reserve(static_cast<size_t>(OEIS_A000055[n]));
        if (n == 1) {
            res.push_back(FreeTreeKey{false, {}});
            return res;
        }
        int max_sub = (n - 1) / 2;
        vector<uint32_t> cur;
        if (max_sub >= 1) {
            gen_free_unicentroid(n - 1, max_sub, static_cast<int>(r_by_size[max_sub].size()) - 1, cur, res);
        }
        if (n % 2 == 0) {
            const auto& half = r_by_size[n / 2];
            for (size_t i = 0; i < half.size(); ++i) {
                for (size_t j = i; j < half.size(); ++j) {
                    uint32_t r1 = half[i], r2 = half[j];
                    if (r1 > r2) swap(r1, r2);
                    res.push_back(FreeTreeKey{true, {r1, r2}});
                }
            }
        }
        if (n <= 22) {
            require_true(static_cast<long long>(res.size()) == OEIS_A000055[n],
                         "Free tree count mismatch against OEIS A000055");
        }
        return res;
    }

    int build_bit_rooted(uint32_t rid, int parent, BitTree& bt) const {
        int u = bt.n++;
        if (parent >= 0) {
            bt.adj[parent] |= (1U << u);
            bt.adj[u] |= (1U << parent);
        }
        for (uint32_t cid : r_children[rid]) {
            build_bit_rooted(cid, u, bt);
        }
        return u;
    }

    BitTree build_bittree(const FreeTreeKey& key) const {
        BitTree bt;
        bt.n = 0;
        if (!key.is_bicentroid) {
            int root = bt.n++;
            for (uint32_t cid : key.rids) {
                build_bit_rooted(cid, root, bt);
            }
        } else {
            int r1 = build_bit_rooted(key.rids[0], -1, bt);
            int r2 = build_bit_rooted(key.rids[1], -1, bt);
            bt.adj[r1] |= (1U << r2);
            bt.adj[r2] |= (1U << r1);
        }
        for (int i = 0; i < bt.n; ++i) {
            bt.closed_nb[i] = (1U << i) | bt.adj[i];
        }
        return bt;
    }

    uint8_t lookup_recentered_grundy(int m, vector<uint32_t> ch) const {
        if (m == 0) return 0;
        if (m <= 2) return 1;
        if (m == 3) return 2;

        while (true) {
            int best_idx = -1;
            int best_sz = 0;
            for (int i = 0; i < static_cast<int>(ch.size()); ++i) {
                int s = r_size[ch[i]];
                if (s > best_sz) {
                    best_sz = s;
                    best_idx = i;
                }
            }
            if (best_sz <= (m - 1) / 2) {
                sort(ch.begin(), ch.end());
                FreeTreeKey key{false, move(ch)};
                auto it = free_g_map.find(key);
                require_true(it != free_g_map.end(), "Engine 2 unicentroid lookup missing");
                return it->second;
            }
            if (m % 2 == 0 && best_sz == m / 2) {
                uint32_t r_half = ch[best_idx];
                vector<uint32_t> rem_ch;
                rem_ch.reserve(ch.size() - 1);
                for (int i = 0; i < static_cast<int>(ch.size()); ++i) {
                    if (i != best_idx) rem_ch.push_back(ch[i]);
                }
                sort(rem_ch.begin(), rem_ch.end());
                auto rit = children_to_rid.find(rem_ch);
                require_true(rit != children_to_rid.end(), "Engine 2 bicentroid half rid missing");
                uint32_t r_other = rit->second;
                if (r_half > r_other) swap(r_half, r_other);
                FreeTreeKey key{true, {r_half, r_other}};
                auto it = free_g_map.find(key);
                require_true(it != free_g_map.end(), "Engine 2 bicentroid lookup missing");
                return it->second;
            }
            uint32_t heavy_rid = ch[best_idx];
            vector<uint32_t> up_ch;
            up_ch.reserve(ch.size() - 1);
            for (int i = 0; i < static_cast<int>(ch.size()); ++i) {
                if (i != best_idx) up_ch.push_back(ch[i]);
            }
            sort(up_ch.begin(), up_ch.end());
            auto uit = children_to_rid.find(up_ch);
            require_true(uit != children_to_rid.end(), "Engine 2 upward rid missing");
            uint32_t up_rid = uit->second;

            vector<uint32_t> next_ch = r_children[heavy_rid];
            next_ch.push_back(up_rid);
            ch = move(next_ch);
        }
    }

    void finalize_rooted_size(int s) {
        for (uint32_t rid : r_by_size[s]) {
            r_free_g[rid] = lookup_recentered_grundy(s, r_children[rid]);

            uint8_t cx = 0;
            uint8_t gx = 0;
            for (uint32_t cid : r_children[rid]) {
                cx ^= r_free_g[cid];
                gx ^= r_child_xor[cid];
            }
            r_child_xor[rid] = cx;
            r_grand_xor[rid] = gx;

            vector<pair<uint32_t, uint8_t>> raw_moves;
            uint32_t prev_cid = 0;
            for (size_t i = 0; i < r_children[rid].size(); ++i) {
                uint32_t cid = r_children[rid][i];
                if (cid == prev_cid) continue;
                prev_cid = cid;

                uint8_t ix1 = static_cast<uint8_t>((cx ^ r_free_g[cid]) ^ r_grand_xor[cid]);
                raw_moves.emplace_back(0U, ix1);

                for (const auto& tr : r_deep_moves[cid]) {
                    vector<uint32_t> new_ch;
                    new_ch.reserve(r_children[rid].size());
                    for (size_t j = 0; j < r_children[rid].size(); ++j) {
                        if (j == i) {
                            if (tr.remnant_rid != 0U) new_ch.push_back(tr.remnant_rid);
                        } else {
                            new_ch.push_back(r_children[rid][j]);
                        }
                    }
                    sort(new_ch.begin(), new_ch.end());
                    auto nit = children_to_rid.find(new_ch);
                    require_true(nit != children_to_rid.end(), "Engine 2 remnant rid missing");
                    raw_moves.emplace_back(nit->second, tr.internal_xor);
                }
            }
            sort(raw_moves.begin(), raw_moves.end());
            raw_moves.erase(unique(raw_moves.begin(), raw_moves.end()), raw_moves.end());
            auto& dst = r_deep_moves[rid];
            dst.reserve(raw_moves.size());
            for (auto& [rem_id, ix] : raw_moves) {
                dst.push_back(RootedTransition{rem_id, ix});
            }
        }
    }

    uint8_t compute_grundy_engine2_symbolic(const FreeTreeKey& key, int n) const {
        if (n == 0) return 0;
        if (n <= 2) return 1;
        if (n == 3) return 2;

        uint64_t mex_mask = 0ULL;

        if (!key.is_bicentroid) {
            const auto& ch = key.rids;
            uint8_t all_child_xor = 0;
            uint8_t all_free_xor = 0;
            for (uint32_t cid : ch) {
                all_child_xor ^= r_child_xor[cid];
                all_free_xor ^= r_free_g[cid];
            }
            mex_mask |= (1ULL << all_child_xor);

            uint32_t prev_cid = 0;
            for (size_t i = 0; i < ch.size(); ++i) {
                uint32_t cid = ch[i];
                if (cid == prev_cid) continue;
                prev_cid = cid;

                uint8_t mv_root = static_cast<uint8_t>((all_free_xor ^ r_free_g[cid]) ^ r_grand_xor[cid]);
                mex_mask |= (1ULL << mv_root);

                for (const auto& tr : r_deep_moves[cid]) {
                    vector<uint32_t> new_ch;
                    new_ch.reserve(ch.size());
                    int new_m = n - r_size[cid] + (tr.remnant_rid ? r_size[tr.remnant_rid] : 0);
                    for (size_t j = 0; j < ch.size(); ++j) {
                        if (j == i) {
                            if (tr.remnant_rid != 0U) new_ch.push_back(tr.remnant_rid);
                        } else {
                            new_ch.push_back(ch[j]);
                        }
                    }
                    uint8_t upper_g = lookup_recentered_grundy(new_m, move(new_ch));
                    mex_mask |= (1ULL << (upper_g ^ tr.internal_xor));
                }
            }
        } else {
            uint32_t r1 = key.rids[0];
            uint32_t r2 = key.rids[1];

            auto eval_side = [&](uint32_t ra, uint32_t rb) {
                uint8_t mv_root = static_cast<uint8_t>(r_grand_xor[ra] ^ r_child_xor[rb]);
                mex_mask |= (1ULL << mv_root);

                for (const auto& tr : r_deep_moves[ra]) {
                    uint8_t upper_g = 0;
                    if (tr.remnant_rid == 0U) {
                        upper_g = r_free_g[rb];
                    } else {
                        vector<uint32_t> rb_ch = r_children[rb];
                        rb_ch.push_back(tr.remnant_rid);
                        int new_m = r_size[rb] + r_size[tr.remnant_rid];
                        upper_g = lookup_recentered_grundy(new_m, move(rb_ch));
                    }
                    mex_mask |= (1ULL << (upper_g ^ tr.internal_xor));
                }
            };

            eval_side(r1, r2);
            if (r2 != r1) eval_side(r2, r1);
        }

        return static_cast<uint8_t>(__builtin_ctzll(~mex_mask));
    }
};

static string format_edges(const BitTree& bt) {
    ostringstream oss;
    oss << "[";
    bool first = true;
    for (int u = 0; u < bt.n; ++u) {
        uint32_t m = bt.adj[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= (m - 1U);
            if (u < v) {
                if (!first) oss << ",";
                oss << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    oss << "]";
    return oss.str();
}

int main(int argc, char** argv) {
    int max_n = 21;
    int raw_bf_max_n = 12;
    string json_out_path = "";
    if (argc >= 2) max_n = stoi(argv[1]);
    if (argc >= 3) raw_bf_max_n = stoi(argv[2]);
    if (argc >= 4) json_out_path = argv[3];

    require_true(max_n >= 1 && max_n <= 22, "max_n must be in 1..22");

    auto t_start = chrono::steady_clock::now();
#ifdef _OPENMP
    int num_threads = omp_get_max_threads();
#else
    int num_threads = 1;
#endif

    SymbolicCentroidUniverse uni;
    uni.init_rooted(max_n);

    FlatU64Map ahu_memo(max_n <= 21 ? 21 : 22);

    double time_engine1_ms = 0.0;
    double time_engine2_ms = 0.0;
    double time_ahu_roundtrip_ms = 0.0;
    double time_legacy_n16_ms = 0.0;
    double time_engine1_n16_ms = 0.0;
    double time_engine2_n16_ms = 0.0;
    double time_raw_n12_ms = 0.0;

    long long total_trees = 0;
    long long e1_hits_total = 0;
    long long e1_small_total = 0;
    long long engine12_mismatches = 0;
    long long raw_bf_checked = 0;
    long long raw_bf_mismatches = 0;
    long long ahu_roundtrip_checked = 0;
    long long ahu_collisions = 0;

    vector<long long> seq_a(max_n + 1, 0);
    vector<int> seq_M(max_n + 1, 0);
    vector<double> e1_ms_by_n(max_n + 1, 0.0);
    vector<double> e2_ms_by_n(max_n + 1, 0.0);
    vector<map<int, long long>> spectra(max_n + 1);
    map<int, tuple<int, uint64_t, string>> first_nimber_witness;
    map<int, tuple<int, uint64_t, string>> level_max_witness;

    for (int n = 1; n <= max_n; ++n) {
        auto tn0 = chrono::steady_clock::now();
        vector<FreeTreeKey> trees = uni.generate_free_for_n(n);
        const size_t cnt_n = trees.size();
        total_trees += static_cast<long long>(cnt_n);
        const uint32_t full_mask = (1U << n) - 1U;

        vector<uint64_t> ahu_keys(cnt_n, 0ULL);
        auto tahu0 = chrono::steady_clock::now();
        long long rt_err = 0;
#ifdef _OPENMP
        #pragma omp parallel for reduction(+:rt_err) schedule(dynamic, 1024)
#endif
        for (size_t idx = 0; idx < cnt_n; ++idx) {
            BitTree bt = uni.build_bittree(trees[idx]);
            uint64_t k64 = ahu_unrooted_key64(bt.adj.data(), full_mask, n);
            ahu_keys[idx] = k64;
            BitTree dec = decode_ahu_key64(k64);
            uint64_t k64_rt = ahu_unrooted_key64(dec.adj.data(), full_mask, dec.n);
            if (dec.n != n || k64_rt != k64) {
                ++rt_err;
            }
        }
        require_true(rt_err == 0, "AHU 64-bit decode round-trip error!");
        ahu_roundtrip_checked += static_cast<long long>(cnt_n);

        {
            vector<uint64_t> sorted_keys = ahu_keys;
            sort(sorted_keys.begin(), sorted_keys.end());
            auto dup = adjacent_find(sorted_keys.begin(), sorted_keys.end());
            if (dup != sorted_keys.end()) {
                ++ahu_collisions;
            }
        }
        require_true(ahu_collisions == 0, "AHU 64-bit collision detected!");
        time_ahu_roundtrip_ms += chrono::duration<double, milli>(chrono::steady_clock::now() - tahu0).count();

        vector<uint8_t> g_leg;
        if (n <= 16) {
            g_leg.assign(cnt_n, 0);
            auto tleg0 = chrono::steady_clock::now();
#ifdef _OPENMP
            #pragma omp parallel for schedule(dynamic, 512)
#endif
            for (size_t idx = 0; idx < cnt_n; ++idx) {
                BitTree bt = uni.build_bittree(trees[idx]);
                g_leg[idx] = compute_grundy_legacy_heap_vector(bt, ahu_memo);
            }
            time_legacy_n16_ms += chrono::duration<double, milli>(chrono::steady_clock::now() - tleg0).count();
        }

        vector<uint8_t> g1(cnt_n, 0);
        auto te1_0 = chrono::steady_clock::now();
        long long lv_hits = 0, lv_small = 0;
#ifdef _OPENMP
        #pragma omp parallel for reduction(+:lv_hits, lv_small) schedule(dynamic, 1024)
#endif
        for (size_t idx = 0; idx < cnt_n; ++idx) {
            BitTree bt = uni.build_bittree(trees[idx]);
            g1[idx] = compute_grundy_engine1_bitset_ahu(bt, ahu_memo, lv_hits, lv_small);
        }
        e1_hits_total += lv_hits;
        e1_small_total += lv_small;
        double e1_ms = chrono::duration<double, milli>(chrono::steady_clock::now() - te1_0).count();
        e1_ms_by_n[n] = e1_ms;
        time_engine1_ms += e1_ms;
        if (n <= 16) time_engine1_n16_ms += e1_ms;

        if (n <= max_n - 2) {
            for (size_t idx = 0; idx < cnt_n; ++idx) {
                ahu_memo.put(ahu_keys[idx], g1[idx]);
            }
        }

        vector<uint8_t> g2(cnt_n, 0);
        auto te2_0 = chrono::steady_clock::now();
#ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic, 1024)
#endif
        for (size_t idx = 0; idx < cnt_n; ++idx) {
            g2[idx] = uni.compute_grundy_engine2_symbolic(trees[idx], n);
        }
        double e2_ms = chrono::duration<double, milli>(chrono::steady_clock::now() - te2_0).count();
        e2_ms_by_n[n] = e2_ms;
        time_engine2_ms += e2_ms;
        if (n <= 16) time_engine2_n16_ms += e2_ms;

        if (n <= max_n - 2) {
            for (size_t idx = 0; idx < cnt_n; ++idx) {
                uni.free_g_map.emplace(trees[idx], g2[idx]);
            }
        }
        if (n <= uni.max_r) {
            uni.finalize_rooted_size(n);
        }

        int max_g = -1;
        size_t max_idx = 0;
        int path_g = -1;
        int star_g = -1;

        if (n <= raw_bf_max_n) {
            auto traw0 = chrono::steady_clock::now();
            long long r_mis = 0;
#ifdef _OPENMP
            #pragma omp parallel for reduction(+:r_mis) schedule(dynamic, 64)
#endif
            for (size_t idx = 0; idx < cnt_n; ++idx) {
                BitTree bt = uni.build_bittree(trees[idx]);
                uint8_t gr = compute_grundy_engine0_raw(bt);
                if (gr != g1[idx]) ++r_mis;
            }
            raw_bf_checked += static_cast<long long>(cnt_n);
            raw_bf_mismatches += r_mis;
            time_raw_n12_ms += chrono::duration<double, milli>(chrono::steady_clock::now() - traw0).count();
        }

        for (size_t idx = 0; idx < cnt_n; ++idx) {
            if (g1[idx] != g2[idx]) ++engine12_mismatches;
            if (n <= 16 && g_leg[idx] != g1[idx]) ++engine12_mismatches;
            uint8_t g = g1[idx];
            spectra[n][g]++;
            if (static_cast<int>(g) > max_g) {
                max_g = g;
                max_idx = idx;
            }
            if (first_nimber_witness.find(g) == first_nimber_witness.end()) {
                BitTree wbt = uni.build_bittree(trees[idx]);
                first_nimber_witness[g] = {n, ahu_keys[idx], format_edges(wbt)};
                if (n > raw_bf_max_n && n <= 22) {
                    uint8_t gr = compute_grundy_engine0_raw(wbt);
                    ++raw_bf_checked;
                    if (gr != g) ++raw_bf_mismatches;
                }
            }
        }

        {
            BitTree path_bt;
            path_bt.n = n;
            for (int i = 0; i + 1 < n; ++i) {
                path_bt.adj[i] |= (1U << (i + 1));
                path_bt.adj[i + 1] |= (1U << i);
            }
            for (int i = 0; i < n; ++i) path_bt.closed_nb[i] = (1U << i) | path_bt.adj[i];
            long long dh = 0, ds = 0;
            path_g = compute_grundy_engine1_bitset_ahu(path_bt, ahu_memo, dh, ds);

            BitTree star_bt;
            star_bt.n = n;
            for (int i = 1; i < n; ++i) {
                star_bt.adj[0] |= (1U << i);
                star_bt.adj[i] |= (1U << 0);
            }
            for (int i = 0; i < n; ++i) star_bt.closed_nb[i] = (1U << i) | star_bt.adj[i];
            star_g = compute_grundy_engine1_bitset_ahu(star_bt, ahu_memo, dh, ds);

            BitTree max_bt = uni.build_bittree(trees[max_idx]);
            level_max_witness[n] = {max_g, ahu_keys[max_idx], format_edges(max_bt)};
            if (n > raw_bf_max_n && n <= 22) {
                uint8_t gr = compute_grundy_engine0_raw(max_bt);
                ++raw_bf_checked;
                if (gr != static_cast<uint8_t>(max_g)) ++raw_bf_mismatches;
            }
        }

        require_true(engine12_mismatches == 0, "Engine 1 vs Engine 2 mismatch!");
        require_true(raw_bf_mismatches == 0, "Engine 0 raw bitmask mismatch!");
        require_true(path_g == OEIS_A002187[n], "Path P_n mismatch against OEIS A002187!");
        int exp_star = (n == 1) ? 1 : ((n % 2 == 0) ? 1 : 2);
        require_true(star_g == exp_star, "Star K_{1,n-1} Grundy mismatch!");

        seq_a[n] = spectra[n][0];
        seq_M[n] = max_g;

        double tot_n_ms = chrono::duration<double, milli>(chrono::steady_clock::now() - tn0).count();
        cout << "n=" << setw(2) << n
             << " | T=" << setw(7) << cnt_n
             << " | a(n)=" << setw(7) << seq_a[n]
             << " | M(n)=" << setw(2) << seq_M[n]
             << " | E1(BitAHU)=" << fixed << setprecision(2) << setw(8) << e1_ms << "ms"
             << " | E2(SymDP)=" << setw(8) << e2_ms << "ms"
             << " | tot=" << setw(8) << tot_n_ms << "ms"
             << " | spec={";
        bool first = true;
        for (const auto& [gv, c] : spectra[n]) {
            if (!first) cout << ", ";
            cout << gv << ":" << c;
            first = false;
        }
        cout << "}" << endl;
    }

    double wall_s = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    cout << "\n=== VERIFICATION & SPEEDUP SUMMARY (n=1.." << max_n << ", threads=" << num_threads << ") ===\n";
    cout << "Total unlabeled trees verified (Engine 1 == Engine 2): " << total_trees
         << " (mismatches=" << engine12_mismatches << ")\n";
    cout << "AHU 64-bit canonicalization collisions: " << ahu_collisions
         << " | AHU lossless decode round-trips: " << ahu_roundtrip_checked
         << " (" << fixed << setprecision(2) << time_ahu_roundtrip_ms << " ms)\n";
    cout << "Engine 0 (RawBitmaskMemo) exact game-tree checks: " << raw_bf_checked
         << " (mismatches=" << raw_bf_mismatches << ", n<=12 time=" << time_raw_n12_ms << " ms)\n";
    cout << "Speedup at n=1..16 (32,508 trees): LegacyHeapVec=" << time_legacy_n16_ms << " ms"
         << " -> Engine1(BitsetAHU64)=" << time_engine1_n16_ms << " ms ("
         << setprecision(2) << (time_legacy_n16_ms / max(0.01, time_engine1_n16_ms)) << "x)"
         << " -> Engine2(CentroidLimbDP)=" << time_engine2_n16_ms << " ms ("
         << (time_legacy_n16_ms / max(0.01, time_engine2_n16_ms)) << "x)\n";
    cout << "Engine 1 (BitsetAHU64) total n=1.." << max_n << " time: " << time_engine1_ms << " ms"
         << " (memo_entries=" << ahu_memo.count << ", cache_hits=" << e1_hits_total
         << ", k<=3_shortcuts=" << e1_small_total << ")\n";
    cout << "Engine 2 (CentroidLimbDP) total n=1.." << max_n << " time: " << time_engine2_ms << " ms\n";
    cout << "Total wall-clock time: " << setprecision(3) << wall_s << " s\n";

    cout << "a(1.." << max_n << ") = [";
    for (int n = 1; n <= max_n; ++n) cout << (n > 1 ? ", " : "") << seq_a[n];
    cout << "]\n";
    cout << "M(1.." << max_n << ") = [";
    for (int n = 1; n <= max_n; ++n) cout << (n > 1 ? ", " : "") << seq_M[n];
    cout << "]\n";

    if (!json_out_path.empty()) {
        ofstream jf(json_out_path);
        jf << "{\n";
        jf << "  \"max_n\": " << max_n << ",\n";
        jf << "  \"threads\": " << num_threads << ",\n";
        jf << "  \"total_trees\": " << total_trees << ",\n";
        jf << "  \"engine12_mismatches\": " << engine12_mismatches << ",\n";
        jf << "  \"ahu_collisions\": " << ahu_collisions << ",\n";
        jf << "  \"ahu_roundtrips\": " << ahu_roundtrip_checked << ",\n";
        jf << "  \"raw_bf_checked\": " << raw_bf_checked << ",\n";
        jf << "  \"raw_bf_mismatches\": " << raw_bf_mismatches << ",\n";
        jf << "  \"time_engine1_ms\": " << fixed << setprecision(3) << time_engine1_ms << ",\n";
        jf << "  \"time_engine2_ms\": " << time_engine2_ms << ",\n";
        jf << "  \"wall_s\": " << wall_s << ",\n";
        jf << "  \"seq_a\": [";
        for (int n = 1; n <= max_n; ++n) jf << (n > 1 ? ", " : "") << seq_a[n];
        jf << "],\n";
        jf << "  \"seq_M\": [";
        for (int n = 1; n <= max_n; ++n) jf << (n > 1 ? ", " : "") << seq_M[n];
        jf << "],\n";
        jf << "  \"levels\": [\n";
        for (int n = 1; n <= max_n; ++n) {
            jf << "    {\"n\": " << n
               << ", \"T_n\": " << OEIS_A000055[n]
               << ", \"a_n\": " << seq_a[n]
               << ", \"M_n\": " << seq_M[n]
               << ", \"e1_ms\": " << e1_ms_by_n[n]
               << ", \"e2_ms\": " << e2_ms_by_n[n]
               << ", \"spectrum\": {";
            bool f = true;
            for (const auto& [gv, c] : spectra[n]) {
                if (!f) jf << ", ";
                jf << "\"" << gv << "\": " << c;
                f = false;
            }
            jf << "}}" << (n < max_n ? "," : "") << "\n";
        }
        jf << "  ]\n";
        jf << "}\n";
    }

    return 0;
}
