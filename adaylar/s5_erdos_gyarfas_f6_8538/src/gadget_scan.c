// gadget_scan.c -- census of "vertex gadgets" (3-poles) for the Erdos-Gyarfas replacement method.
//
// A 3-pole on n vertices (three attachment vertices of degree 2, all others of degree 3) is the same thing as
// a simple cubic graph G on n+1 vertices with one vertex v deleted. It is usable as a gadget iff G-v has no
// cycle of length 4, 8, 16 (32 and 64 cannot occur when n <= 31). Its quality is the triple of distances,
// inside G-v, between the three neighbours of v (the minimum internal path lengths between attachments).
//
// Input : graph6 lines of cubic graphs on m <= 32 vertices (e.g. from nauty-geng -c -d3 -D3 -f m).
// Output: one line per usable (G, v):  n  d1 d2 d3 (sorted)  v  graph6
//
// Method: all 8-cycles of G are enumerated and their vertex sets intersected; v must lie in the
// intersection (so that G-v has no 8-cycle). Then 4-cycles and 16-cycles of G-v are searched directly.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int n;
static int adj[32][3];
static uint32_t amask[32];

static uint32_t inter8;      // intersection of vertex sets of all 8-cycles found so far
static int found_len;        // generic early-exit flag

// enumerate cycles of exact length L with smallest vertex s, avoiding vertices in 'ban'.
// mode 0: intersect vertex sets into inter8 (stop when inter8 == 0); mode 1: stop at first cycle found.
static int L, mode;
static uint32_t ban;
static int s;
static int dist_to_s[32];

static void bfs_from(int src, uint32_t banned, int *dist) {
    int q[32], h = 0, t = 0;
    for (int i = 0; i < n; i++) dist[i] = 99;
    dist[src] = 0; q[t++] = src;
    while (h < t) {
        int u = q[h++];
        for (int k = 0; k < 3; k++) {
            int w = adj[u][k];
            if (w < 0 || ((banned >> w) & 1)) continue;
            if (dist[w] == 99) { dist[w] = dist[u] + 1; q[t++] = w; }
        }
    }
}

static int dfs(int u, int depth, uint32_t vis, int second) {
    // depth = number of edges from s to u
    for (int k = 0; k < 3; k++) {
        int w = adj[u][k];
        if (w < 0) continue;
        if (w == s) {
            if (depth + 1 == L && depth >= 2 && second < u) {
                if (mode == 0) { inter8 &= vis; if (!inter8) return 1; }
                else { found_len = 1; return 1; }
            }
            continue;
        }
        if (w < s || ((vis >> w) & 1) || ((ban >> w) & 1)) continue;
        if (depth + 1 + dist_to_s[w] > L) continue;      // cannot close in time
        if (dfs(w, depth + 1, vis | (1u << w), depth == 0 ? w : second)) return 1;
    }
    return 0;
}

static int run_cycles(int len, int md, uint32_t banned) {
    L = len; mode = md; ban = banned; found_len = 0;
    for (s = 0; s < n; s++) {
        if ((banned >> s) & 1) continue;
        // distances to s inside the subgraph on vertices >= s minus banned
        uint32_t b2 = banned | ((s > 0) ? ((1u << s) - 1) : 0);
        bfs_from(s, b2, dist_to_s);
        if (dfs(s, 0, 1u << s, -1)) return 1;
    }
    return 0;
}

static int read_g6(const char *line) {
    const unsigned char *p = (const unsigned char *)line;
    if (*p == '>' ) return 0;
    n = *p++ - 63;
    if (n > 32 || n < 4) return 0;
    int deg[32] = {0};
    for (int i = 0; i < n; i++) { adj[i][0] = adj[i][1] = adj[i][2] = -1; amask[i] = 0; }
    int bit = 0, cur = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bit == 0) { cur = *p++ - 63; bit = 6; }
            bit--;
            if ((cur >> bit) & 1) {
                if (deg[i] >= 3 || deg[j] >= 3) return 0;
                adj[i][deg[i]++] = j; adj[j][deg[j]++] = i;
                amask[i] |= 1u << j; amask[j] |= 1u << i;
            }
        }
    for (int i = 0; i < n; i++) if (deg[i] != 3) return 0;
    return 1;
}

int main(int argc, char **argv) {
    int mind = argc > 1 ? atoi(argv[1]) : 2;   // report only gadgets whose smallest attachment distance >= mind
    char line[4096];
    long ng = 0, nrep = 0;
    while (fgets(line, sizeof line, stdin)) {
        if (!read_g6(line)) continue;
        ng++;
        line[strcspn(line, "\n")] = 0;
        inter8 = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
        run_cycles(8, 0, 0);            // intersect all 8-cycles
        if (!inter8) continue;
        for (int v = 0; v < n; v++) {
            if (!((inter8 >> v) & 1)) continue;
            uint32_t b = 1u << v;
            if (run_cycles(4, 1, b)) continue;
            if (run_cycles(8, 1, b)) continue;     // (redundant safety check)
            if (n - 1 >= 16 && run_cycles(16, 1, b)) continue;
            // connected? and attachment distances
            int a0 = adj[v][0], a1 = adj[v][1], a2 = adj[v][2];
            int d0[32], d1[32];
            bfs_from(a0, b, d0); bfs_from(a1, b, d1);
            int conn = 1;
            for (int i = 0; i < n; i++) if (i != v && d0[i] == 99) conn = 0;
            if (!conn) continue;
            int d[3] = { d0[a1], d0[a2], d1[a2] };
            for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) if (d[j] < d[i]) { int t = d[i]; d[i] = d[j]; d[j] = t; }
            if (d[0] < mind) continue;
            printf("%d %d %d %d %d %s\n", n - 1, d[0], d[1], d[2], v, line);
            nrep++;
        }
    }
    fprintf(stderr, "graphs read %ld, usable (G,v) reported %ld\n", ng, nrep);
    return 0;
}
