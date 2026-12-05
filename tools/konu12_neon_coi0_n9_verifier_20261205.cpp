/*
 * KONU-12 FLEX-202612051040-27B63F: Independent Neon (COI=0, 2nd Referee) Verifier
 * for Asymmetric Depth d(G), Transposition Bound tau(G), and Witness Classification (A/B/AB)
 * on ALL unlabeled simple graphs n=2..9 (288,265 graphs via nauty-geng).
 *
 * Algorithmic independence from prior Carbon (C11 partition-refinement canonical labeller)
 * and original Python implementations:
 *   - Uses ZERO partition refinement and ZERO canonical upper-triangle bitcodes.
 *   - Automorphism check: direct backtracking search for a non-identity permutation
 *     preserving adjacency, pruned only by sound invariants (degree & neighbor-degree multiset).
 *   - Type-B check: buckets k-vertex induced subgraphs by exact (edge count, sorted degree
 *     sequence, sorted neighbor-degree multiset) and runs exact direct backtracking graph
 *     isomorphism between pairs in the same bucket.
 *
 * Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
 * Verification role: Neon COI=0 2nd Referee (alchengtang7)
 */

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>

static constexpr int MAXN = 9;

struct Graph {
    int n = 0;
    std::array<uint16_t, MAXN> adj{};
};

static bool parse_g6(const char* line, Graph& g) {
    int n = static_cast<unsigned char>(line[0]) - 63;
    if (n < 1 || n > MAXN) return false;
    g.n = n;
    g.adj.fill(0);
    int bit_idx = 0;
    const char* p = line + 1;
    int val = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit_idx == 0) {
                val = static_cast<unsigned char>(*p++) - 63;
                bit_idx = 6;
            }
            --bit_idx;
            if ((val >> bit_idx) & 1) {
                g.adj[i] |= static_cast<uint16_t>(1u << j);
                g.adj[j] |= static_cast<uint16_t>(1u << i);
            }
        }
    }
    return true;
}

/* Sound vertex signature: (degree, sorted degrees of neighbors packed into uint64_t) */
static uint64_t vertex_sig(int n, const std::array<uint16_t, MAXN>& adj, int v) {
    uint16_t nb = adj[v];
    int deg = __builtin_popcount(nb);
    uint8_t ndegs[MAXN];
    int cnt = 0;
    while (nb) {
        int u = __builtin_ctz(nb);
        nb &= static_cast<uint16_t>(nb - 1);
        ndegs[cnt++] = static_cast<uint8_t>(__builtin_popcount(adj[u]));
    }
    std::sort(ndegs, ndegs + cnt);
    uint64_t sig = static_cast<uint64_t>(deg);
    for (int i = 0; i < cnt; ++i) {
        sig = (sig << 4) | static_cast<uint64_t>(ndegs[i]);
    }
    (void)n;
    return sig;
}

/* Direct backtracking isomorphism search between g1 and g2 (both on k vertices).
 * If require_non_identity is true, rejects the identity mapping. */
static bool bt_iso(
    int k,
    const std::array<uint16_t, MAXN>& a1,
    const std::array<uint16_t, MAXN>& a2,
    const std::array<uint64_t, MAXN>& sig1,
    const std::array<uint64_t, MAXN>& sig2,
    const std::array<int, MAXN>& order,
    int depth,
    std::array<int, MAXN>& map_u_to_v,
    uint16_t used_mask,
    bool require_non_identity,
    bool already_differs
) {
    if (depth == k) {
        return !require_non_identity || already_differs;
    }
    int u = order[depth];
    uint64_t su = sig1[u];
    uint16_t au = a1[u];
    for (int v = 0; v < k; ++v) {
        if ((used_mask >> v) & 1u) continue;
        if (sig2[v] != su) continue;
        bool ok = true;
        uint16_t av = a2[v];
        for (int i = 0; i < depth; ++i) {
            int pu = order[i];
            int pv = map_u_to_v[pu];
            if (((au >> pu) & 1u) != ((av >> pv) & 1u)) {
                ok = false;
                break;
            }
        }
        if (!ok) continue;
        map_u_to_v[u] = v;
        if (bt_iso(k, a1, a2, sig1, sig2, order, depth + 1, map_u_to_v,
                   static_cast<uint16_t>(used_mask | (1u << v)),
                   require_non_identity, already_differs || (v != u))) {
            return true;
        }
    }
    return false;
}

static bool has_nontrivial_aut(int k, const std::array<uint16_t, MAXN>& adj) {
    if (k <= 1) return false;
    std::array<uint64_t, MAXN> sig{};
    for (int i = 0; i < k; ++i) sig[i] = vertex_sig(k, adj, i);

    /* Quick necessary condition: if all vertex signatures are distinct, |Aut| == 1 */
    std::array<uint64_t, MAXN> sorted_sig = sig;
    std::sort(sorted_sig.begin(), sorted_sig.begin() + k);
    bool any_dup = false;
    for (int i = 1; i < k; ++i) {
        if (sorted_sig[i] == sorted_sig[i - 1]) {
            any_dup = true;
            break;
        }
    }
    if (!any_dup) return false;

    /* Order vertices by smallest signature class first to prune early */
    std::array<int, MAXN> freq{};
    for (int i = 0; i < k; ++i) {
        int f = 0;
        for (int j = 0; j < k; ++j) if (sig[j] == sig[i]) ++f;
        freq[i] = f;
    }
    std::array<int, MAXN> order{};
    for (int i = 0; i < k; ++i) order[i] = i;
    std::sort(order.begin(), order.begin() + k, [&](int x, int y) {
        if (freq[x] != freq[y]) return freq[x] < freq[y];
        return sig[x] < sig[y];
    });

    std::array<int, MAXN> mp{};
    return bt_iso(k, adj, adj, sig, sig, order, 0, mp, 0, true, false);
}

struct SubCard {
    std::array<uint16_t, MAXN> adj{};
    std::array<uint64_t, MAXN> vsig{};
    std::array<uint64_t, MAXN> sorted_vsig{};
    int edges = 0;
};

static bool cards_same_invariant(int k, const SubCard& x, const SubCard& y) {
    if (x.edges != y.edges) return false;
    for (int i = 0; i < k; ++i) {
        if (x.sorted_vsig[i] != y.sorted_vsig[i]) return false;
    }
    return true;
}

static bool cards_isomorphic(int k, const SubCard& x, const SubCard& y) {
    if (!cards_same_invariant(k, x, y)) return false;
    std::array<int, MAXN> order{};
    for (int i = 0; i < k; ++i) order[i] = i;
    std::array<int, MAXN> mp{};
    return bt_iso(k, x.adj, y.adj, x.vsig, y.vsig, order, 0, mp, 0, false, true);
}

static int compute_tau(int n, const std::array<uint16_t, MAXN>& adj) {
    int best = n;
    for (int u = 0; u < n; ++u) {
        uint16_t au = adj[u];
        for (int v = u + 1; v < n; ++v) {
            uint16_t mask = static_cast<uint16_t>((au ^ adj[v]) & ~((1u << u) | (1u << v)));
            int c = __builtin_popcount(mask);
            if (c < best) best = c;
        }
    }
    return best;
}

static void build_card(const Graph& g, const int* verts, int k, SubCard& c) {
    c.adj.fill(0);
    int deg_sum = 0;
    for (int i = 0; i < k; ++i) {
        uint16_t ai = g.adj[verts[i]];
        uint16_t row = 0;
        for (int j = 0; j < k; ++j) {
            if ((ai >> verts[j]) & 1u) row |= static_cast<uint16_t>(1u << j);
        }
        c.adj[i] = row;
        deg_sum += __builtin_popcount(row);
    }
    c.edges = deg_sum / 2;
    for (int i = 0; i < k; ++i) {
        c.vsig[i] = vertex_sig(k, c.adj, i);
        c.sorted_vsig[i] = c.vsig[i];
    }
    std::sort(c.sorted_vsig.begin(), c.sorted_vsig.begin() + k);
}

/* witness: 0=global, 1=A, 2=B, 3=AB */
static void compute_depth(const Graph& g, int& out_d, int& out_tau, int& out_w) {
    int n = g.n;
    out_tau = compute_tau(n, g.adj);
    if (has_nontrivial_aut(n, g.adj)) {
        out_d = 0;
        out_w = 0;
        return;
    }
    std::vector<SubCard> cards;
    cards.reserve(126);
    int verts[MAXN];

    for (int r = 1; r <= out_tau; ++r) {
        int k = n - r;
        cards.clear();
        bool found_a = false;
        bool found_b = false;

        for (int i = 0; i < k; ++i) verts[i] = i;
        while (true) {
            SubCard cur;
            build_card(g, verts, k, cur);
            if (!found_a && has_nontrivial_aut(k, cur.adj)) {
                found_a = true;
            }
            if (!found_b) {
                for (const auto& prev : cards) {
                    if (cards_isomorphic(k, cur, prev)) {
                        found_b = true;
                        break;
                    }
                }
            }
            cards.push_back(cur);
            if (found_a && found_b) break;

            int pos = k - 1;
            while (pos >= 0 && verts[pos] == n - k + pos) --pos;
            if (pos < 0) break;
            ++verts[pos];
            for (int j = pos + 1; j < k; ++j) verts[j] = verts[j - 1] + 1;
        }
        if (found_a || found_b) {
            out_d = r;
            out_w = (found_a && found_b) ? 3 : (found_a ? 1 : 2);
            return;
        }
    }
    out_d = out_tau;
    out_w = 1;
}

int main(int argc, char** argv) {
    int target_n = (argc > 1) ? std::atoi(argv[1]) : 0;
    bool dump_b_only = (argc > 2 && std::strcmp(argv[2], "--dump-b-only") == 0);
    bool dump_gap2 = (argc > 2 && std::strcmp(argv[2], "--dump-gap2") == 0);
    bool dump_edges = (argc > 2 && std::strcmp(argv[2], "--edge-symmetry") == 0);

    char line[256];
    long long total = 0, asym = 0, gap = 0, b_only = 0;
    long long d_counts[MAXN + 1] = {0};
    long long bd[MAXN + 1][MAXN + 1][4];
    std::memset(bd, 0, sizeof(bd));

    /* Edge-count symmetry check (max edges for n=9 is 36) */
    long long by_m_d1[37] = {0};
    long long by_m_d2[37] = {0};
    long long by_m_gap[37] = {0};
    long long by_m_bonly[37] = {0};

    int max_d_seen = 0;
    clock_t t0 = std::clock();

    while (std::fgets(line, sizeof(line), stdin)) {
        if (line[0] == '\n' || line[0] == '\0') continue;
        Graph g;
        if (!parse_g6(line, g)) continue;
        if (target_n > 0 && g.n != target_n) continue;
        ++total;

        int edges = 0;
        for (int i = 0; i < g.n; ++i) edges += __builtin_popcount(g.adj[i]);
        edges /= 2;

        int d = 0, tau = 0, w = 0;
        compute_depth(g, d, tau, w);
        ++d_counts[d];
        if (d >= 1) {
            ++asym;
            if (d == 1) ++by_m_d1[edges];
            if (d == 2) ++by_m_d2[edges];
            if (d < tau) {
                ++gap;
                ++by_m_gap[edges];
            }
            if (w == 2) {
                ++b_only;
                ++by_m_bonly[edges];
                if (dump_b_only) {
                    line[std::strcspn(line, "\r\n")] = '\0';
                    std::fprintf(stderr, "B_ONLY #%lld: %s (m=%d,d=%d,tau=%d)\n", b_only, line, edges, d, tau);
                }
            }
            if (d > max_d_seen) max_d_seen = d;
            if (dump_gap2 && (tau - d >= 2)) {
                line[std::strcspn(line, "\r\n")] = '\0';
                std::fprintf(stderr, "GAP2: %s (m=%d,d=%d,tau=%d,w=%d)\n", line, edges, d, tau, w);
            }
            ++bd[d][tau][w];
        }
    }

    int max_edges = (target_n * (target_n - 1)) / 2;
    bool edge_sym_ok = true;
    for (int m = 0; m <= max_edges; ++m) {
        int cm = max_edges - m;
        if (by_m_d1[m] != by_m_d1[cm] ||
            by_m_d2[m] != by_m_d2[cm] ||
            by_m_gap[m] != by_m_gap[cm] ||
            by_m_bonly[m] != by_m_bonly[cm]) {
            edge_sym_ok = false;
        }
    }
    if (dump_edges) {
        for (int m = 0; m <= max_edges; ++m) {
            if (by_m_d1[m] || by_m_d2[m] || by_m_gap[m] || by_m_bonly[m]) {
                std::fprintf(stderr, "EDGE m=%2d: d1=%5lld d2=%4lld gap=%4lld bonly=%2lld\n",
                             m, by_m_d1[m], by_m_d2[m], by_m_gap[m], by_m_bonly[m]);
            }
        }
    }

    double elapsed = static_cast<double>(std::clock() - t0) / CLOCKS_PER_SEC;
    const char* wnames[4] = {"global", "A", "B", "AB"};
    std::printf("{\n");
    std::printf("  \"n\": %d,\n", target_n);
    std::printf("  \"total\": %lld,\n", total);
    std::printf("  \"asym\": %lld,\n", asym);
    std::printf("  \"d_counts\": {");
    bool first = true;
    for (int d = 0; d <= MAXN; ++d) {
        if (d_counts[d] > 0) {
            if (!first) std::printf(", ");
            std::printf("\"%d\": %lld", d, d_counts[d]);
            first = false;
        }
    }
    std::printf("},\n");
    std::printf("  \"asym_gap_d_lt_tau\": %lld,\n", gap);
    std::printf("  \"asym_b_only\": %lld,\n", b_only);
    std::printf("  \"max_d\": %d,\n", max_d_seen);
    std::printf("  \"complement_edge_symmetry_ok\": %s,\n", edge_sym_ok ? "true" : "false");
    std::printf("  \"asym_breakdown\": {");
    first = true;
    for (int d = 1; d <= MAXN; ++d) {
        for (int tau = 0; tau <= MAXN; ++tau) {
            for (int w = 1; w <= 3; ++w) {
                if (bd[d][tau][w] > 0) {
                    if (!first) std::printf(", ");
                    std::printf("\"d=%d,tau=%d,w=%s\": %lld", d, tau, wnames[w], bd[d][tau][w]);
                    first = false;
                }
            }
        }
    }
    std::printf("},\n");
    std::printf("  \"elapsed_s\": %.3f\n", elapsed);
    std::printf("}\n");
    return 0;
}
