// Bagimsiz hakem dogrulayicisi: tam uzunluk-L dongu SAYACI (ortada bulusma).
// Bir L-dongusu, en kucuk kosesi s ve s'den h1=floor(L/2) uzaklikta bir e kosesiyle
// iki ic-ayrik yola bolunur (uzunluklar h1 ve h2=L-h1). Tum ic koseler > s.
// Cift L: ayni listedeki sirasiz ciftler (her dongu bir kez).
// Tek L: (h1-yolu, h2-yolu) ciftleri; her dongu iki kez sayilir -> /2.
// Kullanim: cyc_mitm adjfile L1 [L2 ...]
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

int n;
vector<vector<int>> adj;
int W;  // 64-bit kelime sayisi

struct PathRec {
    int end;
    int first;  // ilk komsu (tanilama icin)
    uint32_t off;  // maske ofseti
};

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "kullanim: %s adjfile L...\n", argv[0]); return 1; }
    {
        ifstream f(argv[1]);
        f >> n;
        string line; getline(f, line);
        adj.assign(n, {});
        for (int v = 0; v < n; ++v) {
            getline(f, line);
            istringstream is(line);
            int x; while (is >> x) adj[v].push_back(x);
        }
    }
    W = (n + 63) / 64;
    for (int ai = 2; ai < argc; ++ai) {
        int L = atoi(argv[ai]);
        int h1 = L / 2, h2 = L - h1;
        bool odd = (L % 2) == 1;
        unsigned long long total = 0;
        auto t0 = chrono::steady_clock::now();
        #pragma omp parallel reduction(+:total)
        {
            vector<uint64_t> masks1, masks2;
            vector<PathRec> l1, l2;
            vector<uint64_t> cur(W, 0);
            vector<char> vis(n, 0);
            vector<int> stackV;
            #pragma omp for schedule(dynamic, 1)
            for (int s = 0; s < n; ++s) {
                masks1.clear(); masks2.clear(); l1.clear(); l2.clear();
                // yinelemesiz DFS yerine ozyinelemeli lambda
                function<void(int,int,int)> dfs = [&](int u, int d, int first) {
                    if (d == h1) {
                        PathRec r{u, first, (uint32_t)masks1.size()};
                        for (int w = 0; w < W; ++w) masks1.push_back(cur[w]);
                        // uc noktayi ic maskeden cikar
                        masks1[r.off + (u >> 6)] &= ~(1ULL << (u & 63));
                        l1.push_back(r);
                    }
                    if (odd && d == h2) {
                        PathRec r{u, first, (uint32_t)masks2.size()};
                        for (int w = 0; w < W; ++w) masks2.push_back(cur[w]);
                        masks2[r.off + (u >> 6)] &= ~(1ULL << (u & 63));
                        l2.push_back(r);
                    }
                    if (d == h2) return;
                    for (int v : adj[u]) {
                        if (v <= s || vis[v]) continue;
                        vis[v] = 1; cur[v >> 6] |= (1ULL << (v & 63));
                        dfs(v, d + 1, d == 0 ? v : first);
                        vis[v] = 0; cur[v >> 6] &= ~(1ULL << (v & 63));
                    }
                };
                vis[s] = 1;
                dfs(s, 0, -1);
                vis[s] = 0;
                auto byEnd = [](vector<PathRec>& l) {
                    stable_sort(l.begin(), l.end(), [](const PathRec& a, const PathRec& b){ return a.end < b.end; });
                };
                byEnd(l1);
                if (!odd) {
                    size_t i = 0;
                    while (i < l1.size()) {
                        size_t j = i; while (j < l1.size() && l1[j].end == l1[i].end) ++j;
                        for (size_t a = i; a < j; ++a) {
                            const uint64_t* ma = &masks1[l1[a].off];
                            for (size_t b = a + 1; b < j; ++b) {
                                const uint64_t* mb = &masks1[l1[b].off];
                                bool ok = true;
                                for (int w = 0; w < W; ++w) if (ma[w] & mb[w]) { ok = false; break; }
                                if (ok) ++total;
                            }
                        }
                        i = j;
                    }
                } else {
                    byEnd(l2);
                    size_t i = 0, k = 0;
                    while (i < l1.size()) {
                        int e = l1[i].end;
                        size_t j = i; while (j < l1.size() && l1[j].end == e) ++j;
                        while (k < l2.size() && l2[k].end < e) ++k;
                        size_t kk = k; while (kk < l2.size() && l2[kk].end == e) ++kk;
                        for (size_t a = i; a < j; ++a) {
                            const uint64_t* ma = &masks1[l1[a].off];
                            for (size_t b = k; b < kk; ++b) {
                                const uint64_t* mb = &masks2[l2[b].off];
                                bool ok = true;
                                for (int w = 0; w < W; ++w) if (ma[w] & mb[w]) { ok = false; break; }
                                // h1==0 durumu yok (L>=3)
                                if (ok) ++total;
                            }
                        }
                        i = j;
                    }
                }
            }
        }
        if (odd) total /= 2;
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("L=%d sayi=%llu (%.2fs)\n", L, total, dt);
        fflush(stdout);
    }
    return 0;
}
