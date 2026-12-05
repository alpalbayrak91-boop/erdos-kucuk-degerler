// Independent COI=0 C++17 verifier for Chen-Chvatal metric lines on connected graphs (n=2..10).
// Method: Floyd-Warshall all-pairs shortest paths + direct 3-equality metric betweenness
//         + spanning-tree fundamental-cycle bridge detection (independent of BFS/diam-2/Tarjan).

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {

// Independent bridge detector via DFS spanning tree + fundamental cycle edge marking.
bool has_bridge_spanning_tree(int n, const uint8_t adj[10][10]) {
    int parent[10];
    int depth[10];
    bool visited[10] = {false};
    bool covered[10] = {false}; // covered[v] = true iff tree edge (parent[v], v) lies on a cycle
    for (int i = 0; i < n; ++i) {
        parent[i] = -1;
        depth[i] = 0;
    }

    // Build DFS spanning tree iteratively
    int stack[10];
    int next_nb[10] = {0};
    int sp = 0;
    visited[0] = true;
    stack[sp++] = 0;
    while (sp > 0) {
        int u = stack[sp - 1];
        bool pushed = false;
        while (next_nb[u] < n) {
            int v = next_nb[u]++;
            if (adj[u][v] && !visited[v]) {
                visited[v] = true;
                parent[v] = u;
                depth[v] = depth[u] + 1;
                stack[sp++] = v;
                pushed = true;
                break;
            }
        }
        if (!pushed) {
            --sp;
        }
    }

    // For every non-tree edge (u, v), mark all tree edges along the unique tree path u <-> v
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!adj[u][v]) continue;
            if (parent[u] == v || parent[v] == u) continue;
            int a = u, b = v;
            while (depth[a] > depth[b]) {
                covered[a] = true;
                a = parent[a];
            }
            while (depth[b] > depth[a]) {
                covered[b] = true;
                b = parent[b];
            }
            while (a != b) {
                covered[a] = true;
                covered[b] = true;
                a = parent[a];
                b = parent[b];
            }
        }
    }

    // Any uncovered tree edge (parent[v], v) for v >= 1 is a bridge
    for (int v = 1; v < n; ++v) {
        if (!covered[v]) return true;
    }
    return false;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    const int n = std::stoi(argv[1]);
    if (n < 2 || n > 10) return 2;

    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    const uint16_t full_mask = static_cast<uint16_t>((1u << n) - 1u);
    constexpr uint8_t INF = 100;

    long long total = 0;
    long long u_cc = 0;
    long long n_cc = 0;
    long long z_ord = 0;
    long long e_cc = 0;
    long long cc_viol = 0;
    long long br_nou = 0;
    long long bridgeless_with_univ = 0;
    long long min_ell_count = 0;
    int min_ell = 1000000;
    std::vector<std::string> min_ell_wits;

    uint32_t seen_stamp[1024] = {0};
    uint32_t stamp = 0;
    uint8_t adj[10][10];
    uint8_t dist[10][10];

    std::string g6;
    while (std::getline(std::cin, g6)) {
        if (g6.empty()) continue;
        if (static_cast<int>(g6[0] - 63) != n) continue;
        ++total;

        // Decode graph6 into adjacency & initial distance matrix
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                adj[i][j] = 0;
                dist[i][j] = (i == j) ? 0 : INF;
            }
        }
        int bit_pos = 0;
        int cur_val = 0;
        int idx = 1;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bit_pos == 0) {
                    cur_val = static_cast<int>(g6[idx++] - 63);
                    bit_pos = 6;
                }
                --bit_pos;
                if ((cur_val >> bit_pos) & 1) {
                    adj[i][j] = 1;
                    adj[j][i] = 1;
                    dist[i][j] = 1;
                    dist[j][i] = 1;
                }
            }
        }

        // Floyd-Warshall all-pairs shortest paths
        for (int k = 0; k < n; ++k) {
            for (int i = 0; i < n; ++i) {
                uint8_t dik = dist[i][k];
                if (dik == INF) continue;
                for (int j = 0; j < n; ++j) {
                    uint8_t cand = static_cast<uint8_t>(dik + dist[k][j]);
                    if (cand < dist[i][j]) {
                        dist[i][j] = cand;
                    }
                }
            }
        }

        // Direct evaluation of all Chen-Chvatal metric lines L(u, v)
        ++stamp;
        if (stamp == 0) {
            std::fill(std::begin(seen_stamp), std::end(seen_stamp), 0u);
            stamp = 1;
        }
        bool has_univ = false;
        int ell = 0;
        int ord_count = 0;

        for (int u = 0; u < n && !has_univ; ++u) {
            for (int v = u + 1; v < n; ++v) {
                uint8_t duv = dist[u][v];
                uint16_t mask = 0;
                for (int x = 0; x < n; ++x) {
                    uint8_t dux = dist[u][x];
                    uint8_t dxv = dist[x][v];
                    if (dux + dxv == duv || duv + dxv == dux || dux + duv == dxv) {
                        mask |= static_cast<uint16_t>(1u << x);
                    }
                }
                if (mask == full_mask) {
                    has_univ = true;
                    break;
                }
                if (seen_stamp[mask] != stamp) {
                    seen_stamp[mask] = stamp;
                    ++ell;
                    if (__builtin_popcount(mask) == 2) {
                        ++ord_count;
                    }
                }
            }
        }

        bool br = has_bridge_spanning_tree(n, adj);
        if (br && !has_univ) ++br_nou;
        if (!br && has_univ) ++bridgeless_with_univ;

        if (has_univ) {
            ++u_cc;
        } else {
            ++n_cc;
            if (ell < n) ++cc_viol;
            if (ell == n) ++e_cc;
            if (ord_count == 0) ++z_ord;
            if (ell < min_ell) {
                min_ell = ell;
                min_ell_count = 1;
                min_ell_wits.clear();
                min_ell_wits.push_back(g6);
            } else if (ell == min_ell) {
                ++min_ell_count;
                if (min_ell_wits.size() < 20) min_ell_wits.push_back(g6);
            }
        }
    }

    std::cout << "{\"n\":" << n
              << ",\"A001349\":" << total
              << ",\"U_cc\":" << u_cc
              << ",\"N_cc\":" << n_cc
              << ",\"Z_ord\":" << z_ord
              << ",\"E_cc\":" << e_cc
              << ",\"min_ell\":" << (min_ell == 1000000 ? -1 : min_ell)
              << ",\"min_ell_count\":" << min_ell_count
              << ",\"bridgeless_with_univ\":" << bridgeless_with_univ
              << ",\"cc_viol\":" << cc_viol
              << ",\"br_nou\":" << br_nou
              << ",\"min_ell_witnesses\":[";
    for (size_t i = 0; i < min_ell_wits.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << "\"" << min_ell_wits[i] << "\"";
    }
    std::cout << "]}\n";
    return 0;
}
