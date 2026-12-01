#include <array>
#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <cassert>
#include <omp.h>
using namespace std;

int main(int argc, char** argv) {
    ifstream fin(argv[1]);
    int n;
    fin >> n;
    vector<array<int, 3>> adj(n);
    for (int i = 0; i < n; ++i) {
        fin >> adj[i][0] >> adj[i][1] >> adj[i][2];
    }
    // Check simple 3-regular + symmetric + connected
    for (int i = 0; i < n; ++i) {
        assert(adj[i][0] != adj[i][1] && adj[i][1] != adj[i][2] && adj[i][0] != adj[i][2]);
        for (int d = 0; d < 3; ++d) {
            int v = adj[i][d];
            assert(v >= 0 && v < n && v != i);
            assert(adj[v][0] == i || adj[v][1] == i || adj[v][2] == i);
        }
    }
    vector<int> q = {0}; vector<uint8_t> seen(n, 0); seen[0] = 1;
    for (size_t h = 0; h < q.size(); ++h) {
        for (int v : adj[q[h]]) if (!seen[v]) { seen[v] = 1; q.push_back(v); }
    }
    assert((int)q.size() == n);

    // Exact DFS simple cycle enumeration up to length 16 (parallel over start vertex s)
    vector<long long> tot_cnt(17, 0);
    #pragma omp parallel
    {
        vector<long long> loc_cnt(17, 0);
        vector<uint8_t> vis(n, 0);
        auto dfs = [&](auto& self, int s, int u, int depth, int second) -> void {
            for (int d = 0; d < 3; ++d) {
                int v = adj[u][d];
                if (v == s) {
                    if (depth >= 3 && second < u) loc_cnt[depth]++;
                } else if (v > s && !vis[v] && depth < 16) {
                    vis[v] = 1;
                    self(self, s, v, depth + 1, depth == 1 ? v : second);
                    vis[v] = 0;
                }
            }
        };
        #pragma omp for schedule(dynamic, 16)
        for (int s = 0; s < n; ++s) {
            vis[s] = 1;
            dfs(dfs, s, s, 1, -1);
            vis[s] = 0;
        }
        #pragma omp critical
        for (int L = 3; L <= 16; ++L) tot_cnt[L] += loc_cnt[L];
    }
    cout << "[EXPLICIT VERIFIER] n=" << n << " cubic=1 connected=1\n";
    for (int L = 3; L <= 16; ++L) {
        if (tot_cnt[L] > 0 || L == 4 || L == 8 || L == 16)
            cout << "  C_" << L << " = " << tot_cnt[L] << "\n";
    }
    assert(tot_cnt[4] == 0 && tot_cnt[8] == 0 && tot_cnt[16] == 0);
    cout << "VERDICT: PASS (C4=0, C8=0, C16=0 on explicit " << n << "-vertex cubic graph!)\n";
    return 0;
}
