// cyc.c: list all simple cycles of length <= L in a graph of max degree 3 (each once; start = smallest vertex).
// input: n, then n lines of 3 neighbours. output: one cycle per line: len v0 v1 ...
#include <stdio.h>
#include <stdlib.h>
static int n, L, adj[20000][3], dist[20000], path[64], q[20000];
static char on[20000];
static int s;
static void dfs(int u, int d) {
    for (int k = 0; k < 3; k++) {
        int w = adj[u][k];
        if (w == s) { if (d >= 2 && path[1] < u) { printf("%d", d + 1); for (int i = 0; i <= d; i++) printf(" %d", path[i]); printf("\n"); } continue; }
        if (w < s || on[w] || dist[w] > L - d - 1) continue;
        on[w] = 1; path[d + 1] = w; dfs(w, d + 1); on[w] = 0;
    }
}
int main(int argc, char **argv) {
    L = atoi(argv[1]);
    if (scanf("%d", &n) != 1) return 1;
    for (int i = 0; i < n; i++) if (scanf("%d %d %d", &adj[i][0], &adj[i][1], &adj[i][2]) != 3) return 1;
    for (s = 0; s < n; s++) {
        for (int i = 0; i < n; i++) dist[i] = 1 << 20;
        int h = 0, t = 0; dist[s] = 0; q[t++] = s;
        while (h < t) { int u = q[h++]; if (dist[u] >= L) continue; for (int k = 0; k < 3; k++) { int w = adj[u][k]; if (w > s && dist[w] > dist[u] + 1) { dist[w] = dist[u] + 1; q[t++] = w; } } }
        on[s] = 1; path[0] = s; dfs(s, 0); on[s] = 0;
    }
    return 0;
}
