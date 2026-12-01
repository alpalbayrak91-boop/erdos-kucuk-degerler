// Bagimsiz hakem: uzunlugu <= Lmax olan TUM basit donguleri listeler (her dongu bir kez).
// En kucuk kose s, yalniz > s koseler, kanonik yon (ikinci kose < son kose), BFS uzaklik budamasi.
// Kullanim: enumcyc adjfile Lmax outfile   (cikti satiri: L v0 v1 ... v_{L-1})
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
int main(int argc, char** argv) {
    if (argc < 4) return 1;
    int n; ifstream f(argv[1]); f >> n; string line; getline(f, line);
    vector<vector<int>> adj(n);
    for (int v = 0; v < n; ++v) { getline(f, line); istringstream is(line); int x; while (is >> x) adj[v].push_back(x); }
    int Lmax = atoi(argv[2]);
    vector<string> outbuf(n);
    vector<long long> cnt(Lmax + 1, 0);
    #pragma omp parallel
    {
        vector<long long> lc(Lmax + 1, 0);
        vector<int> dist(n), path; vector<char> vis(n, 0);
        #pragma omp for schedule(dynamic, 1)
        for (int s = 0; s < n; ++s) {
            // s'den, yalniz >= s koseler uzerinden BFS uzakligi (budama icin gecerli alt sinir)
            fill(dist.begin(), dist.end(), INT_MAX);
            dist[s] = 0; deque<int> q{s};
            while (!q.empty()) { int u = q.front(); q.pop_front(); for (int v : adj[u]) if (v >= s && dist[v] == INT_MAX) { dist[v] = dist[u] + 1; q.push_back(v); } }
            string ob;
            path.assign(1, s); vis[s] = 1;
            function<void(int)> dfs = [&](int u) {
                int d = (int)path.size() - 1;  // kenar sayisi
                for (int v : adj[u]) {
                    if (v < s) continue;
                    if (v == s) {
                        int L = d + 1;
                        if (L >= 3 && path[1] < path.back()) {
                            lc[L]++;
                            ob += to_string(L);
                            for (int x : path) { ob.push_back(' '); ob += to_string(x); }
                            ob.push_back('\n');
                        }
                    } else if (!vis[v] && dist[v] != INT_MAX && d + 1 + dist[v] <= Lmax) {
                        vis[v] = 1; path.push_back(v);
                        dfs(v);
                        path.pop_back(); vis[v] = 0;
                    }
                }
            };
            dfs(s);
            vis[s] = 0;
            outbuf[s] = move(ob);
        }
        #pragma omp critical
        for (int L = 0; L <= Lmax; ++L) cnt[L] += lc[L];
    }
    ofstream o(argv[3]);
    for (int s = 0; s < n; ++s) o << outbuf[s];
    for (int L = 3; L <= Lmax; ++L) if (cnt[L]) printf("L=%d sayi=%lld\n", L, cnt[L]);
    return 0;
}
