// zann.c -- simulated annealing for K_{3,3}-free m x n 0/1 matrices of fixed weight w (n <= 32).
// energy = number of 3x3 all-ones submatrices = sum over row triples of C(|common columns|, 3).
// usage: zann m n w iters seed [T0 T1] [initfile]   ; prints the matrix when energy 0 is reached.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static int m, n, w;
static uint32_t R[40], P[40][40];
static unsigned long long rs;
static inline unsigned rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (unsigned)(rs >> 11); }
static inline double rnd01(void){ return (rnd() & 0xffffff) / (double)0x1000000; }
static inline int pc(uint32_t x){ return __builtin_popcount(x); }
static long delta_remove(int a, int j){ // energy change when clearing bit j of row a (bit currently set)
    long d = 0; uint32_t bj = 1u << j;
    for (int b = 0; b < m; b++) { if (b == a) continue;
        for (int c = b + 1; c < m; c++) { if (c == a) continue;
            uint32_t q = P[b][c]; if (!(q & bj)) continue;
            int t = pc(R[a] & q); d -= (long)(t - 1) * (t - 2) / 2; } }
    return d; }
static long delta_add(int a, int j){ // energy change when setting bit j of row a (bit currently clear)
    long d = 0; uint32_t bj = 1u << j;
    for (int b = 0; b < m; b++) { if (b == a) continue;
        for (int c = b + 1; c < m; c++) { if (c == a) continue;
            uint32_t q = P[b][c]; if (!(q & bj)) continue;
            int t = pc(R[a] & q); d += (long)t * (t - 1) / 2; } }
    return d; }
static void setrow(int a, uint32_t v){ R[a] = v; for (int b = 0; b < m; b++) if (b != a) { uint32_t q = R[a] & R[b]; if (a < b) P[a][b] = q; else P[b][a] = q; } }
int main(int argc, char **argv){
    m = atoi(argv[1]); n = atoi(argv[2]); w = atoi(argv[3]); long long iters = atoll(argv[4]);
    rs = 88172645463325252ULL ^ ((unsigned long long)atoll(argv[5]) * 0x9E3779B97F4A7C15ULL);
    double T0 = argc > 6 ? atof(argv[6]) : 1.0, T1 = argc > 7 ? atof(argv[7]) : 0.05;
    for (int i = 0; i < m; i++) R[i] = 0;
    int cnt = 0;
    if (argc > 8) { FILE *f = fopen(argv[8], "r"); char line[128]; int i = 0; while (f && i < m && fgets(line, sizeof line, f)) { uint32_t v = 0; int k = 0; for (char *p = line; *p && k < n; p++) if (*p == '0' || *p == '1') { if (*p == '1') { v |= 1u << k; cnt++; } k++; } if (k == n) R[i++] = v; } if (f) fclose(f); }
    while (cnt < w) { int a = rnd() % m, j = rnd() % n; if (!(R[a] >> j & 1)) { R[a] |= 1u << j; cnt++; } }
    while (cnt > w) { int a = rnd() % m, j = rnd() % n; if (R[a] >> j & 1) { R[a] &= ~(1u << j); cnt--; } }
    for (int a = 0; a < m; a++) for (int b = a + 1; b < m; b++) P[a][b] = R[a] & R[b];
    long E = 0;
    for (int a = 0; a < m; a++) for (int b = a + 1; b < m; b++) for (int c = b + 1; c < m; c++) { int t = pc(P[a][b] & R[c]); E += (long)t * (t - 1) * (t - 2) / 6; }
    long best = E;
    for (long long it = 0; it < iters && E > 0; it++) {
        double T = T0 * pow(T1 / T0, (double)it / (double)iters);
        int a, j, a2, j2;
        do { a = rnd() % m; j = rnd() % n; } while (!(R[a] >> j & 1));
        do { a2 = rnd() % m; j2 = rnd() % n; } while ((R[a2] >> j2 & 1) || (a2 == a && j2 == j));
        long d1 = delta_remove(a, j);
        uint32_t olda = R[a]; setrow(a, R[a] & ~(1u << j));
        long d2 = delta_add(a2, j2);
        long d = d1 + d2;
        if (d <= 0 || rnd01() < exp(-(double)d / T)) { setrow(a2, R[a2] | (1u << j2)); E += d; if (E < best) best = E; }
        else setrow(a, olda);
        if ((it & 0x3fffff) == 0) fprintf(stderr, "it=%lld T=%.3f E=%ld best=%ld\n", it, T, E, best);
    }
    fprintf(stderr, "final E=%ld best=%ld\n", E, best);
    if (E == 0) { printf("FOUND %d x %d weight %d\n", m, n, w); for (int i = 0; i < m; i++) { for (int k = 0; k < n; k++) putchar((R[i] >> k & 1) ? '1' : '0'); putchar('\n'); } }
    return 0;
}
