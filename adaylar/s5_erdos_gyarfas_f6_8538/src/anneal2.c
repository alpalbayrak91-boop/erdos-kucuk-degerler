// anneal.c -- maximise the number of H7 gadgets in a mixed {H7,H15} replacement on a cubic base, target 2^k.
// Every base cycle C of length l <= L must satisfy  sum_x contrib(x,C) >= need = 2^k + 1 - l, where
//   contrib = 5 (H15, u-edge off the cycle), 3 (H15, u-edge on the cycle), 3 (H7, off), 2 (H7, on).
// usage: anneal adjfile cyclefile target iters seed [initfile]
// adjfile: n then n lines of 3 neighbours; cyclefile: lines "len v0 v1 ..." (all cycles up to L).
// output: best feasible assignment as lines "x type u_neighbour".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static int n, adj[20000][3];
static int ncyc; static int *clen, *need, *S;
static int *inc_start, *inc_cyc; static unsigned char *inc_third;   // per-vertex incidence lists
static unsigned char type7[20000], uu[20000], best7[20000], bestu[20000];
static unsigned long long rs;
static inline unsigned rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (unsigned)(rs >> 11); }
static inline double rnd01(void) { return (rnd() & 0xffffff) / (double)0x1000000; }
static inline int contrib(int t7, int off) { return t7 ? (off ? 3 : 2) : (off ? 5 : 3); }

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 1; }
    FILE *f = fopen(argv[1], "r"); if (!f || fscanf(f, "%d", &n) != 1) return 1;
    for (int i = 0; i < n; i++) if (fscanf(f, "%d %d %d", &adj[i][0], &adj[i][1], &adj[i][2]) != 3) return 1;
    fclose(f);
    int target = atoi(argv[3]); long long iters = atoll(argv[4]); rs = 88172645463325252ULL ^ (unsigned long long)atoll(argv[5]) * 2654435761ULL;
    // read cycles (two passes)
    f = fopen(argv[2], "r"); if (!f) return 1;
    int cap = 1 << 16; int *buf = malloc(sizeof(int) * 64);
    long long totinc = 0; ncyc = 0; int l;
    while (fscanf(f, "%d", &l) == 1) { for (int i = 0; i < l; i++) if (fscanf(f, "%d", &buf[i]) != 1) return 1; ncyc++; totinc += l; }
    rewind(f);
    clen = malloc(sizeof(int) * ncyc); need = malloc(sizeof(int) * ncyc); S = calloc(ncyc, sizeof(int));
    int *deg = calloc(n + 1, sizeof(int));
    int *cv = malloc(sizeof(int) * totinc); unsigned char *ct = malloc(totinc); long long pos = 0; int c = 0;
    long long *cstart = malloc(sizeof(long long) * (ncyc + 1));
    while (fscanf(f, "%d", &l) == 1) {
        for (int i = 0; i < l; i++) if (fscanf(f, "%d", &buf[i]) != 1) return 1;
        clen[c] = l; need[c] = target + 1 - l; cstart[c] = pos;
        for (int i = 0; i < l; i++) {
            int x = buf[i], p = buf[(i + l - 1) % l], q = buf[(i + 1) % l], ip = -1, iq = -1;
            for (int k = 0; k < 3; k++) { if (adj[x][k] == p) ip = k; if (adj[x][k] == q) iq = k; }
            if (ip < 0 || iq < 0) { fprintf(stderr, "bad cycle\n"); return 1; }
            cv[pos] = x; ct[pos] = (unsigned char)(3 - ip - iq); pos++; deg[x]++;
        }
        c++;
    }
    cstart[ncyc] = pos; fclose(f); (void)cap;
    inc_start = malloc(sizeof(int) * (n + 1)); inc_cyc = malloc(sizeof(int) * totinc); inc_third = malloc(totinc);
    inc_start[0] = 0; for (int i = 0; i < n; i++) inc_start[i + 1] = inc_start[i] + deg[i];
    int *fill = calloc(n, sizeof(int));
    for (c = 0; c < ncyc; c++) for (long long j = cstart[c]; j < cstart[c + 1]; j++) { int x = cv[j]; int at = inc_start[x] + fill[x]++; inc_cyc[at] = c; inc_third[at] = ct[j]; }
    // init
    for (int i = 0; i < n; i++) { type7[i] = 0; uu[i] = rnd() % 3; }
    if (argc > 6) { f = fopen(argv[6], "r"); int x, t, un; while (f && fscanf(f, "%d %d %d", &x, &t, &un) == 3) { type7[x] = (unsigned char)t; for (int k = 0; k < 3; k++) if (adj[x][k] == un) uu[x] = (unsigned char)k; } if (f) fclose(f); }
    long long viol = 0; int h7 = 0;
    for (int x = 0; x < n; x++) { h7 += type7[x]; for (int j = inc_start[x]; j < inc_start[x + 1]; j++) S[inc_cyc[j]] += contrib(type7[x], uu[x] == inc_third[j]); }
    for (c = 0; c < ncyc; c++) if (S[c] < need[c]) viol += need[c] - S[c];
    int besth7 = -1, dirty = 0;
    double T0 = getenv("T0") ? atof(getenv("T0")) : 2.0, T1 = getenv("T1") ? atof(getenv("T1")) : 0.05, lam = 3.0;
    fprintf(stderr, "n=%d cycles=%d inc=%lld start h7=%d viol=%lld\n", n, ncyc, totinc, h7, viol);
    for (long long it = 0; it < iters; it++) {
        double T = T0 * pow(T1 / T0, (double)it / (double)iters);
        int x = rnd() % n; int nt = type7[x], nu = uu[x];
        if (rnd() & 1) nt ^= 1; else nu = (nu + 1 + (rnd() & 1)) % 3;
        long long dv = 0;
        for (int j = inc_start[x]; j < inc_start[x + 1]; j++) {
            int cc = inc_cyc[j]; int d = contrib(nt, nu == inc_third[j]) - contrib(type7[x], uu[x] == inc_third[j]);
            if (!d) continue;
            int s0 = S[cc], s1 = s0 + d, nd = need[cc];
            dv += (s1 < nd ? nd - s1 : 0) - (s0 < nd ? nd - s0 : 0);
        }
        double dE = lam * (double)dv - (double)(nt - type7[x]);
        if (dE <= 0 || rnd01() < exp(-dE / T)) {
            for (int j = inc_start[x]; j < inc_start[x + 1]; j++) { int cc = inc_cyc[j]; S[cc] += contrib(nt, nu == inc_third[j]) - contrib(type7[x], uu[x] == inc_third[j]); }
            h7 += nt - type7[x]; type7[x] = (unsigned char)nt; uu[x] = (unsigned char)nu; viol += dv;
            if (viol == 0 && h7 > besth7) { besth7 = h7; memcpy(best7, type7, n); memcpy(bestu, uu, n); dirty = 1; }
        }
        if ((it & 0xfffff) == 0) {
            fprintf(stderr, "it=%lld T=%.3f h7=%d viol=%lld best=%d\n", it, T, h7, viol, besth7);
            if (dirty && argc > 7) { FILE *o = fopen(argv[7], "w"); if (o) { fprintf(o, "# H7=%d order=%d\n", besth7, 15 * n - 8 * besth7); for (int x = 0; x < n; x++) fprintf(o, "%d %d %d\n", x, best7[x], adj[x][bestu[x]]); fclose(o); } dirty = 0; }
        }
    }
    fprintf(stderr, "best feasible H7 count = %d  order = %d\n", besth7, 15 * n - 8 * besth7);
    if (besth7 >= 0 && argc > 7) { FILE *o = fopen(argv[7], "w"); if (o) { fprintf(o, "# H7=%d order=%d\n", besth7, 15 * n - 8 * besth7); for (int x = 0; x < n; x++) fprintf(o, "%d %d %d\n", x, best7[x], adj[x][bestu[x]]); fclose(o); } }
    if (besth7 >= 0) for (int x = 0; x < n; x++) printf("%d %d %d\n", x, best7[x], adj[x][bestu[x]]);
    return 0;
}
