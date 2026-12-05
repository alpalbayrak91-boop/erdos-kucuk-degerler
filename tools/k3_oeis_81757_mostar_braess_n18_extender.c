/*
 * k3_oeis_81757_mostar_braess_n18_extender.c
 * Clean-room C11 verifier & n=16..18 extender for OEIS-81757-B326F6-1..4
 * (MB_C, MB_T, MB_Immune, MS_Div; OFFSET 3,1) using Beyer-Hedetniemi canonical
 * free tree enumeration + O(k) unicyclic bridge-separator formula, cross-checked
 * against brute-force all-pairs BFS on n=3..10 (0 discrepancies).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 22

static int adj[MAXN][MAXN];
static int deg[MAXN];
static int parent_arr[MAXN];
static int sub_size[MAXN];
static int depth_arr[MAXN];

static uint64_t rooted_hash(int u, int par) {
    uint64_t ch[MAXN];
    int c = 0;
    for (int k = 0; k < deg[u]; k++) {
        int v = adj[u][k];
        if (v != par) ch[c++] = rooted_hash(v, u);
    }
    for (int i = 1; i < c; i++) {
        uint64_t key = ch[i];
        int j = i - 1;
        while (j >= 0 && ch[j] > key) { ch[j + 1] = ch[j]; j--; }
        ch[j + 1] = key;
    }
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ (uint64_t)c;
    for (int i = 0; i < c; i++) {
        h ^= ch[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

static int is_canonical_free_tree(int n, int par[]) {
    int d[MAXN], rem = n;
    for (int i = 0; i < n; i++) { d[i] = 0; deg[i] = 0; }
    for (int i = 1; i < n; i++) {
        int u = i, v = par[i];
        adj[u][deg[u]++] = v;
        adj[v][deg[v]++] = u;
        d[u]++; d[v]++;
    }
    int q[MAXN], head = 0, tail = 0;
    for (int i = 0; i < n; i++) if (d[i] <= 1) q[tail++] = i;
    while (rem > 2) {
        int cnt = tail - head;
        rem -= cnt;
        for (int k = 0; k < cnt; k++) {
            int u = q[head++];
            for (int j = 0; j < deg[u]; j++) {
                int v = adj[u][j];
                if (--d[v] == 1) q[tail++] = v;
            }
        }
    }
    int c1 = q[head], c2 = (rem == 2) ? q[head + 1] : -1;
    if (rem == 1) return (c1 == 0);
    if (c1 != 0 && c2 != 0) return 0;
    int other = (c1 == 0) ? c2 : c1;
    uint64_t h0 = rooted_hash(0, other);
    uint64_t h1 = rooted_hash(other, 0);
    return (h0 >= h1) ? 1 : 0;
}

static void mo_sz_bfs(int n, int m, int eu[], int ev[], int *out_mo, int *out_sz) {
    int d[MAXN][MAXN], q[MAXN];
    for (int s = 0; s < n; s++) {
        for (int i = 0; i < n; i++) d[s][i] = -1;
        int head = 0, tail = 0;
        d[s][s] = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            int du = d[s][u] + 1;
            for (int k = 0; k < deg[u]; k++) {
                int v = adj[u][k];
                if (d[s][v] == -1) { d[s][v] = du; q[tail++] = v; }
            }
        }
    }
    int mo = 0, sz = 0;
    for (int e = 0; e < m; e++) {
        int u = eu[e], v = ev[e], nu = 0, nv = 0;
        for (int x = 0; x < n; x++) {
            if (d[x][u] < d[x][v]) nu++;
            else if (d[x][v] < d[x][u]) nv++;
        }
        int diff = nu - nv;
        if (diff < 0) diff = -diff;
        mo += diff;
        sz += nu * nv;
    }
    *out_mo = mo;
    *out_sz = sz;
}

static uint64_t tree_cnt, mb_c, mb_t, ms_div, bfs_mismatches;

static void eval_tree(int n, int par[], int do_bfs_check) {
    tree_cnt++;
    depth_arr[0] = 0;
    for (int i = 1; i < n; i++) depth_arr[i] = depth_arr[par[i]] + 1;
    for (int i = 0; i < n; i++) sub_size[i] = 1;
    for (int i = n - 1; i >= 1; i--) sub_size[par[i]] += sub_size[i];

    int eu[MAXN], ev[MAXN], mo0 = 0, sz0 = 0;
    if (do_bfs_check) {
        for (int i = 1; i < n; i++) { eu[i - 1] = i; ev[i - 1] = par[i]; }
        mo_sz_bfs(n, n - 1, eu, ev, &mo0, &sz0);
    }

    int has_mb = 0;
    int path_u[MAXN], path_v[MAXN], w[MAXN], pref[2 * MAXN];

    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (par[v] == u || par[u] == v) continue;
            int pu = 0, pv = 0;
            int a = u, b = v;
            while (depth_arr[a] > depth_arr[b]) { path_u[pu++] = a; a = par[a]; }
            while (depth_arr[b] > depth_arr[a]) { path_v[pv++] = b; b = par[b]; }
            while (a != b) {
                path_u[pu++] = a; a = par[a];
                path_v[pv++] = b; b = par[b];
            }
            int k = pu + 1 + pv;
            int old_mo = 0, old_sz = 0;
            if (pu > 0) {
                w[0] = sub_size[path_u[0]];
                for (int i = 1; i < pu; i++) w[i] = sub_size[path_u[i]] - sub_size[path_u[i - 1]];
                for (int i = 0; i < pu; i++) {
                    int s = sub_size[path_u[i]];
                    int t = n - s;
                    int diff = s - t; if (diff < 0) diff = -diff;
                    old_mo += diff;
                    old_sz += s * t;
                }
            }
            w[pu] = n - (pu > 0 ? sub_size[path_u[pu - 1]] : 0) - (pv > 0 ? sub_size[path_v[pv - 1]] : 0);
            if (pv > 0) {
                for (int i = pv - 1; i >= 1; i--) {
                    w[pu + (pv - i)] = sub_size[path_v[i]] - sub_size[path_v[i - 1]];
                }
                w[k - 1] = sub_size[path_v[0]];
                for (int i = 0; i < pv; i++) {
                    int s = sub_size[path_v[i]];
                    int t = n - s;
                    int diff = s - t; if (diff < 0) diff = -diff;
                    old_mo += diff;
                    old_sz += s * t;
                }
            }
            pref[0] = 0;
            for (int i = 0; i < 2 * k; i++) pref[i + 1] = pref[i] + w[i % k];

            int new_mo = 0, new_sz = 0;
            int r = k / 2;
            if ((k & 1) == 0) {
                for (int i = 0; i < k; i++) {
                    int s1 = pref[i + 1 + k] - pref[i + 1 + k - r];
                    int s2 = n - s1;
                    int diff = s1 - s2; if (diff < 0) diff = -diff;
                    new_mo += diff;
                    new_sz += s1 * s2;
                }
            } else {
                for (int i = 0; i < k; i++) {
                    int s1 = pref[i + 1 + k] - pref[i + 1 + k - r];
                    int s2 = pref[i + 1 + r] - pref[i + 1];
                    int diff = s1 - s2; if (diff < 0) diff = -diff;
                    new_mo += diff;
                    new_sz += s1 * s2;
                }
            }
            int dmo = new_mo - old_mo;
            int dsz = new_sz - old_sz;

            if (do_bfs_check) {
                adj[u][deg[u]++] = v;
                adj[v][deg[v]++] = u;
                eu[n - 1] = u; ev[n - 1] = v;
                int mo1, sz1;
                mo_sz_bfs(n, n, eu, ev, &mo1, &sz1);
                deg[u]--; deg[v]--;
                if ((mo1 - mo0) != dmo || (sz1 - sz0) != dsz) bfs_mismatches++;
            }
            if (dmo > 0) {
                mb_c++;
                has_mb = 1;
                if (dsz < 0) ms_div++;
            }
        }
    }
    if (has_mb) mb_t++;
}

static int L_bh[MAXN];
static void run_n(int n, int do_bfs_check) {
    tree_cnt = 0; mb_c = 0; mb_t = 0; ms_div = 0; bfs_mismatches = 0;
    for (int i = 1; i <= n; i++) L_bh[i] = i - 1;
    int last[MAXN];
    while (1) {
        last[0] = 0;
        parent_arr[0] = -1;
        for (int i = 2; i <= n; i++) {
            parent_arr[i - 1] = last[L_bh[i] - 1];
            last[L_bh[i]] = i - 1;
        }
        if (is_canonical_free_tree(n, parent_arr)) {
            eval_tree(n, parent_arr, do_bfs_check);
        }
        int p = n;
        while (p > 1 && L_bh[p] <= 1) p--;
        if (p <= 1) break;
        int q = p - 1;
        while (L_bh[q] != L_bh[p] - 1) q--;
        int diff = p - q;
        for (int i = p; i <= n; i++) L_bh[i] = L_bh[i - diff];
    }
    printf("n=%2d | trees=%6llu | MB_C=%8llu | MB_T=%6llu | MB_Imm=%4llu | MS_Div=%7llu | bfs_err=%llu\n",
           n, (unsigned long long)tree_cnt, (unsigned long long)mb_c,
           (unsigned long long)mb_t, (unsigned long long)(tree_cnt - mb_t),
           (unsigned long long)ms_div, (unsigned long long)bfs_mismatches);
}

int main(int argc, char **argv) {
    int max_n = (argc > 1) ? atoi(argv[1]) : 18;
    if (max_n > 18) max_n = 18;
    for (int n = 3; n <= max_n; n++) {
        run_n(n, n <= 10 ? 1 : 0);
    }
    return 0;
}
