#include <iostream>
#include <vector>
#include <cstdint>
#include <cstring>
#include <cstdio>
#include <chrono>

static inline int popc(uint16_t x) { return __builtin_popcount((unsigned)x); }

static bool is_f4_free_n(int n, const uint16_t adj[]) {
    for (int a = 0; a < n - 5; ++a) {
        uint16_t ma = (uint16_t)(1u << a);
        for (int b = a + 1; b < n - 4; ++b) {
            uint16_t mab = ma | (uint16_t)(1u << b);
            for (int c = b + 1; c < n - 3; ++c) {
                uint16_t mabc = mab | (uint16_t)(1u << c);
                for (int d = c + 1; d < n - 2; ++d) {
                    uint16_t mabcd = mabc | (uint16_t)(1u << d);
                    for (int e = d + 1; e < n - 1; ++e) {
                        uint16_t mabcde = mabcd | (uint16_t)(1u << e);
                        for (int f = e + 1; f < n; ++f) {
                            uint16_t sm = mabcde | (uint16_t)(1u << f);
                            if (popc(adj[a] & sm) >= 2 &&
                                popc(adj[b] & sm) >= 2 &&
                                popc(adj[c] & sm) >= 2 &&
                                popc(adj[d] & sm) >= 2 &&
                                popc(adj[e] & sm) >= 2 &&
                                popc(adj[f] & sm) >= 2) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
    }
    return true;
}

static bool ok_with_one(int v0, int max_other, const uint16_t adj[]) {
    uint16_t mv0 = (uint16_t)(1u << v0);
    for (int a = 0; a < max_other - 4; ++a) {
        for (int b = a + 1; b < max_other - 3; ++b) {
            for (int c = b + 1; c < max_other - 2; ++c) {
                for (int d = c + 1; d < max_other - 1; ++d) {
                    for (int e = d + 1; e < max_other; ++e) {
                        uint16_t sm = mv0 | (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e));
                        if (popc(adj[v0] & sm) >= 2 &&
                            popc(adj[a] & sm) >= 2 &&
                            popc(adj[b] & sm) >= 2 &&
                            popc(adj[c] & sm) >= 2 &&
                            popc(adj[d] & sm) >= 2 &&
                            popc(adj[e] & sm) >= 2) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    return true;
}

static bool ok_with_two(int v0, int v1, int max_other, const uint16_t adj[]) {
    uint16_t mv = (uint16_t)((1u << v0) | (1u << v1));
    for (int a = 0; a < max_other - 3; ++a) {
        for (int b = a + 1; b < max_other - 2; ++b) {
            for (int c = b + 1; c < max_other - 1; ++c) {
                for (int d = c + 1; d < max_other; ++d) {
                    uint16_t sm = mv | (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d));
                    if (popc(adj[v0] & sm) >= 2 &&
                        popc(adj[v1] & sm) >= 2 &&
                        popc(adj[a] & sm) >= 2 &&
                        popc(adj[b] & sm) >= 2 &&
                        popc(adj[c] & sm) >= 2 &&
                        popc(adj[d] & sm) >= 2) {
                        return false;
                    }
                }
            }
        }
    }
    return true;
}

static bool ok_with_three(int v0, int v1, int v2, int max_other, const uint16_t adj[]) {
    uint16_t mv = (uint16_t)((1u << v0) | (1u << v1) | (1u << v2));
    for (int a = 0; a < max_other - 2; ++a) {
        for (int b = a + 1; b < max_other - 1; ++b) {
            for (int c = b + 1; c < max_other; ++c) {
                uint16_t sm = mv | (uint16_t)((1u<<a)|(1u<<b)|(1u<<c));
                if (popc(adj[v0] & sm) >= 2 &&
                    popc(adj[v1] & sm) >= 2 &&
                    popc(adj[v2] & sm) >= 2 &&
                    popc(adj[a] & sm) >= 2 &&
                    popc(adj[b] & sm) >= 2 &&
                    popc(adj[c] & sm) >= 2) {
                    return false;
                }
            }
        }
    }
    return true;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    char line[256];
    uint64_t total_in = 0, tf_f4_count = 0, attachments_checked = 0, sat_count = 0;

    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] < 63) continue;
        int n = (int)line[0] - 63;
        if (n != 12) continue;
        total_in++;
        uint16_t adj[15] = {0};
        int pos = 1, bit = 0, cur = 0;
        for (int j = 1; j < 12; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bit == 0) { cur = (int)line[pos++] - 63; bit = 6; }
                --bit;
                if ((cur >> bit) & 1) {
                    adj[i] |= (uint16_t)(1u << j);
                    adj[j] |= (uint16_t)(1u << i);
                }
            }
        }
        if (!is_f4_free_n(12, adj)) continue;
        tf_f4_count++;

        int deg0[12];
        for (int i = 0; i < 12; ++i) deg0[i] = popc(adj[i]);

        std::vector<std::pair<int,int>> valid_pairs;
        for (int u = 0; u < 12; ++u) {
            if (deg0[u] >= 5) continue;
            for (int v = u + 1; v < 12; ++v) {
                if (deg0[v] >= 5) continue;
                adj[12] = (uint16_t)((1u << u) | (1u << v));
                adj[u] |= (uint16_t)(1u << 12);
                adj[v] |= (uint16_t)(1u << 12);
                bool ok = ok_with_one(12, 12, adj);
                adj[u] ^= (uint16_t)(1u << 12);
                adj[v] ^= (uint16_t)(1u << 12);
                adj[12] = 0;
                if (ok) valid_pairs.push_back({u, v});
            }
        }

        int np = (int)valid_pairs.size();
        for (int i = 0; i < np; ++i) {
            int u1 = valid_pairs[i].first, v1 = valid_pairs[i].second;
            adj[12] = (uint16_t)((1u << u1) | (1u << v1) | (1u << 13) | (1u << 14));
            adj[u1] |= (uint16_t)(1u << 12);
            adj[v1] |= (uint16_t)(1u << 12);
            deg0[u1]++; deg0[v1]++;

            for (int j = i; j < np; ++j) {
                int u2 = valid_pairs[j].first, v2 = valid_pairs[j].second;
                if (deg0[u2] >= 5 || deg0[v2] >= 5) continue;
                adj[13] = (uint16_t)((1u << u2) | (1u << v2) | (1u << 12) | (1u << 14));
                adj[u2] |= (uint16_t)(1u << 13);
                adj[v2] |= (uint16_t)(1u << 13);
                deg0[u2]++; deg0[v2]++;

                if (ok_with_two(12, 13, 12, adj)) {
                    for (int k = j; k < np; ++k) {
                        int u3 = valid_pairs[k].first, v3 = valid_pairs[k].second;
                        if (deg0[u3] >= 5 || deg0[v3] >= 5) continue;
                        adj[14] = (uint16_t)((1u << u3) | (1u << v3) | (1u << 12) | (1u << 13));
                        adj[u3] |= (uint16_t)(1u << 14);
                        adj[v3] |= (uint16_t)(1u << 14);
                        attachments_checked++;

                        if (ok_with_two(12, 14, 12, adj) &&
                            ok_with_two(13, 14, 12, adj) &&
                            ok_with_three(12, 13, 14, 12, adj)) {
                            sat_count++;
                            std::cout << "SAT_FOUND!\n";
                        }

                        adj[u3] ^= (uint16_t)(1u << 14);
                        adj[v3] ^= (uint16_t)(1u << 14);
                        adj[14] = 0;
                    }
                }

                deg0[u2]--; deg0[v2]--;
                adj[u2] ^= (uint16_t)(1u << 13);
                adj[v2] ^= (uint16_t)(1u << 13);
                adj[13] = 0;
            }

            deg0[u1]--; deg0[v1]--;
            adj[u1] ^= (uint16_t)(1u << 12);
            adj[v1] ^= (uint16_t)(1u << 12);
            adj[12] = 0;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "N15_M26_CASE3_DELTA_LE5_NO_DEG5_TRI: total_in=" << total_in
              << " tf12_f4free=" << tf_f4_count
              << " attachments_checked=" << attachments_checked
              << " sat=" << sat_count
              << " elapsed_sec=" << sec << "\n";
    return 0;
}
