#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static uint64_t lcm_u64(uint64_t a, uint64_t b) {
    return (a / gcd_u64(a, b)) * b;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <n>\n", argv[0]);
        return 1;
    }
    int n = atoi(argv[1]);
    if (n < 1 || n > 12) {
        fprintf(stderr, "n out of range\n");
        return 1;
    }
    if (n == 1) {
        printf("n=1 C=1 R_conn=1 A_strict=0 E_irreg=0 D_strict=0 U_fp1=0 M_maj=0\n");
        return 0;
    }

    uint64_t L = 1;
    for (int k = 1; k < n; ++k) L = lcm_u64(L, (uint64_t)k);
    uint64_t invL[16] = {0};
    for (int k = 1; k < n; ++k) invL[k] = L / (uint64_t)k;

    uint64_t C = 0, R_conn = 0, A_strict = 0, E_irreg = 0, D_strict = 0, U_fp1 = 0, M_maj = 0;

    char line[256];
    uint16_t adj[16];
    int deg[16];

    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] < 63) continue;
        int gn = (int)line[0] - 63;
        if (gn != n) continue;
        memset(adj, 0, sizeof(adj));
        int pos = 1;
        int bit = 0;
        int cur = 0;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bit == 0) {
                    cur = (int)line[pos++] - 63;
                    bit = 6;
                }
                --bit;
                if ((cur >> bit) & 1) {
                    adj[i] |= (uint16_t)(1u << j);
                    adj[j] |= (uint16_t)(1u << i);
                }
            }
        }

        int dmin = n, dmax = 0;
        uint64_t sum_k = 0;
        for (int u = 0; u < n; ++u) {
            int d = __builtin_popcount((unsigned)adj[u]);
            deg[u] = d;
            if (d < dmin) dmin = d;
            if (d > dmax) dmax = d;
            sum_k += (uint64_t)d;
        }

        C++;
        if (dmin == dmax) {
            R_conn++;
            continue;
        }

        uint64_t sum_k2 = 0;
        uint64_t weighted_knn = 0;
        int fp_pos = 0, fp_neg = 0;
        for (int u = 0; u < n; ++u) {
            int ku = deg[u];
            uint16_t m = adj[u];
            int su = 0;
            while (m) {
                int v = __builtin_ctz((unsigned)m);
                su += deg[v];
                m &= (uint16_t)(m - 1);
            }
            sum_k2 += (uint64_t)su;
            weighted_knn += (uint64_t)su * invL[ku];
            int ku2 = ku * ku;
            if (su > ku2) fp_pos++;
            else if (su < ku2) fp_neg++;
        }

        __int128 lhs = (__int128)sum_k2 * (__int128)n * (__int128)L;
        __int128 rhs = (__int128)sum_k * (__int128)weighted_knn;
        if (lhs > rhs) A_strict++;
        else if (lhs == rhs) E_irreg++;
        else D_strict++;

        if (fp_pos == 1) U_fp1++;
        if (2 * fp_neg > n) M_maj++;
    }

    printf("n=%d C=%llu R_conn=%llu A_strict=%llu E_irreg=%llu D_strict=%llu U_fp1=%llu M_maj=%llu\n",
           n,
           (unsigned long long)C,
           (unsigned long long)R_conn,
           (unsigned long long)A_strict,
           (unsigned long long)E_irreg,
           (unsigned long long)D_strict,
           (unsigned long long)U_fp1,
           (unsigned long long)M_maj);
    return 0;
}
