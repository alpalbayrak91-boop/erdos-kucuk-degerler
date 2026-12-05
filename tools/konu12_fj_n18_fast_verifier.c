/*
 * konu12_fj_n18_fast_verifier.c
 * Independent COI=0 C99 (80-bit long double) verifier and n=3..18 extension
 * (205,046 unlabeled trees on n=3..18) for the Friedkin-Johnsen Expected Disagreement
 * Paradox Phi_D(G) = Tr(L (I + L)^(-2)) under single-edge addition.
 *
 * Compile & run:
 *   gcc -O3 -Wall -Wextra tools/konu12_fj_n18_fast_verifier.c -lm -o /tmp/fj_n18 && /tmp/fj_n18 [max_n]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAX_RT 2048
#define MAXN 22

typedef struct {
    int sz;
    int nch;
    int ch[20];
} RTree;

static RTree rtrees[MAX_RT];
static int rt_start[12], rt_end[12], n_rt = 0;

static void gen_part_rt(int target_sz, int rem, int max_sz, int min_idx, int *cur, int depth) {
    if (rem == 0) {
        if (n_rt >= MAX_RT) {
            fprintf(stderr, "MAX_RT overflow\n");
            exit(2);
        }
        rtrees[n_rt].sz = target_sz;
        rtrees[n_rt].nch = depth;
        for (int i = 0; i < depth; i++) rtrees[n_rt].ch[i] = cur[i];
        n_rt++;
        return;
    }
    int top = (rem < max_sz) ? rem : max_sz;
    for (int s = top; s >= 1; s--) {
        int st = (s == max_sz) ? min_idx : rt_start[s];
        for (int idx = st; idx < rt_end[s]; idx++) {
            cur[depth] = idx;
            gen_part_rt(target_sz, rem - s, s, idx, cur, depth + 1);
        }
    }
}

static int edges_u[MAXN], edges_v[MAXN], nedges, nverts;
static int adj_mat[MAXN][MAXN];

static int emit_rt(int ridx) {
    int u = nverts++;
    for (int i = 0; i < rtrees[ridx].nch; i++) {
        int v = emit_rt(rtrees[ridx].ch[i]);
        edges_u[nedges] = u;
        edges_v[nedges] = v;
        nedges++;
    }
    return u;
}

static long long cnt_T, cnt_P, cnt_NoP, cnt_Pedges, max_pe, cnt_all_chords, cnt_ambig;
static long double min_abs_num;

static void eval_current_tree(int n) {
    cnt_T++;
    long double aug[MAXN][2 * MAXN];
    memset(adj_mat, 0, sizeof(adj_mat));
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < 2 * n; j++) aug[i][j] = 0.0L;
        aug[i][i] = 1.0L;
        aug[i][n + i] = 1.0L;
    }
    for (int e = 0; e < n - 1; e++) {
        int u = edges_u[e], v = edges_v[e];
        adj_mat[u][v] = adj_mat[v][u] = 1;
        aug[u][u] += 1.0L;
        aug[v][v] += 1.0L;
        aug[u][v] -= 1.0L;
        aug[v][u] -= 1.0L;
    }
    for (int col = 0; col < n; col++) {
        int piv = col;
        long double best = fabsl(aug[col][col]);
        for (int r = col + 1; r < n; r++) {
            long double v = fabsl(aug[r][col]);
            if (v > best) {
                best = v;
                piv = r;
            }
        }
        if (piv != col) {
            for (int j = col; j < 2 * n; j++) {
                long double tmp = aug[col][j];
                aug[col][j] = aug[piv][j];
                aug[piv][j] = tmp;
            }
        }
        long double invp = 1.0L / aug[col][col];
        for (int j = col; j < 2 * n; j++) aug[col][j] *= invp;
        for (int r = 0; r < n; r++) {
            if (r != col && aug[r][col] != 0.0L) {
                long double f = aug[r][col];
                for (int j = col; j < 2 * n; j++) aug[r][j] -= f * aug[col][j];
            }
        }
    }
    long double M[MAXN][MAXN], M2[MAXN][MAXN], M3[MAXN][MAXN];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) M[i][j] = aug[i][n + j];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            long double s = 0.0L;
            for (int k = 0; k < n; k++) s += M[i][k] * M[k][j];
            M2[i][j] = s;
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            long double s = 0.0L;
            for (int k = 0; k < n; k++) s += M2[i][k] * M[k][j];
            M3[i][j] = s;
        }
    }
    int pe = 0, non_edges = 0;
    for (int x = 0; x < n; x++) {
        for (int y = x + 1; y < n; y++) {
            if (adj_mat[x][y]) continue;
            non_edges++;
            long double al = M[x][x] + M[y][y] - 2.0L * M[x][y];
            long double be = M2[x][x] + M2[y][y] - 2.0L * M2[x][y];
            long double ga = M3[x][x] + M3[y][y] - 2.0L * M3[x][y];
            long double num = (1.0L + al) * (2.0L * ga - be) - be * be;
            long double anum = fabsl(num);
            if (anum < min_abs_num) min_abs_num = anum;
            if (anum < 1e-13L) cnt_ambig++;
            if (num > 0.0L) pe++;
        }
    }
    if (pe > 0) cnt_P++;
    else cnt_NoP++;
    cnt_Pedges += pe;
    if (pe > max_pe) max_pe = pe;
    if (non_edges > 0 && pe == non_edges) cnt_all_chords++;
}

static void gen_unicentroid(int n, int rem, int max_sz, int min_idx, int *cur, int depth) {
    if (rem == 0) {
        nverts = 1;
        nedges = 0;
        for (int i = 0; i < depth; i++) {
            int v = emit_rt(cur[i]);
            edges_u[nedges] = 0;
            edges_v[nedges] = v;
            nedges++;
        }
        eval_current_tree(n);
        return;
    }
    int top = (rem < max_sz) ? rem : max_sz;
    for (int s = top; s >= 1; s--) {
        int st = (s == max_sz) ? min_idx : rt_start[s];
        for (int idx = st; idx < rt_end[s]; idx++) {
            cur[depth] = idx;
            gen_unicentroid(n, rem - s, s, idx, cur, depth + 1);
        }
    }
}

int main(int argc, char **argv) {
    static const long long a000055[19] = {
        0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867
    };
    int max_n = 18;
    if (argc >= 2) {
        max_n = atoi(argv[1]);
        if (max_n < 3) max_n = 3;
        if (max_n > 18) max_n = 18;
    }
    rt_start[1] = 0;
    rtrees[0].sz = 1;
    rtrees[0].nch = 0;
    n_rt = 1;
    rt_end[1] = 1;
    int cur[25];
    for (int sz = 2; sz <= 9; sz++) {
        rt_start[sz] = n_rt;
        gen_part_rt(sz, sz - 1, sz - 1, rt_start[sz - 1], cur, 0);
        rt_end[sz] = n_rt;
    }
    clock_t t0 = clock();
    long long tot_verified = 0;
    for (int n = 3; n <= max_n; n++) {
        cnt_T = cnt_P = cnt_NoP = cnt_Pedges = max_pe = cnt_all_chords = cnt_ambig = 0;
        min_abs_num = 1e9L;
        int max_sub = (n - 1) / 2;
        gen_unicentroid(n, n - 1, max_sub, rt_start[max_sub], cur, 0);
        if (n % 2 == 0) {
            int h = n / 2;
            for (int i = rt_start[h]; i < rt_end[h]; i++) {
                for (int j = i; j < rt_end[h]; j++) {
                    nverts = 0;
                    nedges = 0;
                    int u = emit_rt(i);
                    int v = emit_rt(j);
                    edges_u[nedges] = u;
                    edges_v[nedges] = v;
                    nedges++;
                    eval_current_tree(n);
                }
            }
        }
        if (cnt_T != a000055[n] || cnt_ambig != 0) {
            fprintf(stderr, "FAIL at n=%d: T=%lld expected=%lld ambig=%lld\n", n, cnt_T, a000055[n], cnt_ambig);
            return 1;
        }
        tot_verified += cnt_T;
        double elapsed = (double)(clock() - t0) / CLOCKS_PER_SEC;
        printf("n=%2d | T=%6lld | P=%6lld | NoP=%lld | Pedges=%9lld | Pmax=%3lld | AllCh=%lld | min_abs=%.3Le | %.2fs\n",
               n, cnt_T, cnt_P, cnt_NoP, cnt_Pedges, max_pe, cnt_all_chords, min_abs_num, elapsed);
    }
    printf("FJ_VERIFIED_TREES=%lld MAX_N=%d OK\n", tot_verified, max_n);
    return 0;
}
