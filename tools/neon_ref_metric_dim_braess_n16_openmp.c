#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>

#define MAXN 17
#define MAXP 128
#define CANON_LEN 160

typedef unsigned __int128 u128;

typedef struct {
    int n;
    uint16_t adj[MAXN];
} Graph;

static void compute_ahu_canon(int n, const uint16_t adj[MAXN], int root, int parent, char *out, int *pos) {
    char *child_strs[MAXN];
    int ccnt = 0;
    for (int v = 0; v < n; v++) {
        if ((adj[root] & (1u << v)) && v != parent) {
            char buf[80];
            int p = 0;
            compute_ahu_canon(n, adj, v, root, buf, &p);
            buf[p] = '\0';
            child_strs[ccnt] = (char *)malloc((size_t)p + 1);
            memcpy(child_strs[ccnt], buf, (size_t)p + 1);
            ccnt++;
        }
    }
    for (int i = 1; i < ccnt; i++) {
        char *key = child_strs[i];
        int j = i - 1;
        while (j >= 0 && strcmp(child_strs[j], key) > 0) {
            child_strs[j + 1] = child_strs[j];
            j--;
        }
        child_strs[j + 1] = key;
    }
    out[(*pos)++] = '(';
    for (int i = 0; i < ccnt; i++) {
        int len = (int)strlen(child_strs[i]);
        memcpy(out + *pos, child_strs[i], (size_t)len);
        *pos += len;
        free(child_strs[i]);
    }
    out[(*pos)++] = ')';
}

static void canonical_free_tree(int n, const uint16_t adj[MAXN], char out[CANON_LEN]) {
    int deg[MAXN], alive[MAXN];
    int rem = n;
    for (int i = 0; i < n; i++) {
        deg[i] = __builtin_popcount((unsigned)adj[i]);
        alive[i] = 1;
    }
    while (rem > 2) {
        int leaves[MAXN], lcnt = 0;
        for (int i = 0; i < n; i++) {
            if (alive[i] && deg[i] <= 1) leaves[lcnt++] = i;
        }
        for (int k = 0; k < lcnt; k++) {
            int u = leaves[k];
            alive[u] = 0;
            rem--;
            for (int v = 0; v < n; v++) {
                if (alive[v] && (adj[u] & (1u << v))) deg[v]--;
            }
        }
    }
    int centers[2], ccnt = 0;
    for (int i = 0; i < n; i++) {
        if (alive[i]) centers[ccnt++] = i;
    }
    if (ccnt == 1) {
        int pos = 0;
        compute_ahu_canon(n, adj, centers[0], -1, out, &pos);
        out[pos] = '\0';
    } else {
        char s1[80], s2[80];
        int p1 = 0, p2 = 0;
        compute_ahu_canon(n, adj, centers[0], centers[1], s1, &p1);
        s1[p1] = '\0';
        compute_ahu_canon(n, adj, centers[1], centers[0], s2, &p2);
        s2[p2] = '\0';
        if (strcmp(s1, s2) <= 0) {
            memcpy(out, s1, (size_t)p1);
            out[p1] = '|';
            memcpy(out + p1 + 1, s2, (size_t)p2 + 1);
        } else {
            memcpy(out, s2, (size_t)p2);
            out[p2] = '|';
            memcpy(out + p2 + 1, s1, (size_t)p1 + 1);
        }
    }
}

#define HT_SIZE 131072
typedef struct HtNode {
    char key[CANON_LEN];
    struct HtNode *next;
} HtNode;

static uint32_t fnv1a(const char *s) {
    uint32_t h = 2166136261u;
    while (*s) {
        h ^= (unsigned char)(*s++);
        h *= 16777619u;
    }
    return h;
}

static int ht_insert(HtNode **ht, const char *key) {
    uint32_t idx = fnv1a(key) & (HT_SIZE - 1);
    for (HtNode *cur = ht[idx]; cur; cur = cur->next) {
        if (strcmp(cur->key, key) == 0) return 0;
    }
    HtNode *node = (HtNode *)malloc(sizeof(HtNode));
    strncpy(node->key, key, CANON_LEN - 1);
    node->key[CANON_LEN - 1] = '\0';
    node->next = ht[idx];
    ht[idx] = node;
    return 1;
}

static void ht_free(HtNode **ht) {
    for (int i = 0; i < HT_SIZE; i++) {
        HtNode *cur = ht[i];
        while (cur) {
            HtNode *nx = cur->next;
            free(cur);
            cur = nx;
        }
        ht[i] = NULL;
    }
}

static int generate_unlabeled_trees(int n, Graph **out_trees) {
    int L[MAXN + 2];
    for (int i = 1; i <= n; i++) L[i] = i - 1;

    HtNode **ht = (HtNode **)calloc(HT_SIZE, sizeof(HtNode *));
    int cap = 2048, cnt = 0;
    Graph *trees = (Graph *)malloc((size_t)cap * sizeof(Graph));

    while (1) {
        uint16_t adj[MAXN];
        memset(adj, 0, sizeof(adj));
        int last_at_level[MAXN + 2];
        last_at_level[0] = 0;
        for (int i = 2; i <= n; i++) {
            int par = last_at_level[L[i] - 1];
            int u = i - 1;
            adj[par] |= (uint16_t)(1u << u);
            adj[u] |= (uint16_t)(1u << par);
            last_at_level[L[i]] = u;
        }
        char canon[CANON_LEN];
        canonical_free_tree(n, adj, canon);
        if (ht_insert(ht, canon)) {
            if (cnt == cap) {
                cap *= 2;
                trees = (Graph *)realloc(trees, (size_t)cap * sizeof(Graph));
            }
            trees[cnt].n = n;
            memcpy(trees[cnt].adj, adj, sizeof(adj));
            cnt++;
        }

        int p = n;
        while (p >= 2 && L[p] == 1) p--;
        if (p < 2) break;
        int q = p - 1;
        while (q >= 1 && L[q] != L[p] - 1) q--;
        int diff = p - q;
        for (int i = p; i <= n; i++) {
            L[i] = L[i - diff];
        }
    }

    ht_free(ht);
    free(ht);
    *out_trees = trees;
    return cnt;
}

static void all_pairs_bfs(int n, const uint16_t adj[MAXN], uint8_t dist[MAXN][MAXN]) {
    uint16_t full = (uint16_t)((1u << n) - 1u);
    for (int s = 0; s < n; s++) {
        uint16_t visited = (uint16_t)(1u << s);
        uint16_t frontier = visited;
        dist[s][s] = 0;
        uint8_t d = 0;
        while (visited != full) {
            d++;
            uint16_t next_f = 0;
            uint16_t f = frontier;
            while (f) {
                int u = __builtin_ctz((unsigned)f);
                f &= (uint16_t)(f - 1);
                next_f |= adj[u];
            }
            next_f &= (uint16_t)(~visited);
            uint16_t nf = next_f;
            while (nf) {
                int v = __builtin_ctz((unsigned)nf);
                nf &= (uint16_t)(nf - 1);
                dist[s][v] = d;
            }
            visited |= next_f;
            frontier = next_f;
        }
    }
}

static int tree_metric_dim_harary_melter(int n, const uint16_t adj[MAXN]) {
    int deg[MAXN];
    int max_deg = 0;
    for (int i = 0; i < n; i++) {
        deg[i] = __builtin_popcount((unsigned)adj[i]);
        if (deg[i] > max_deg) max_deg = deg[i];
    }
    if (max_deg <= 2) return 1;

    int legs_at[MAXN];
    memset(legs_at, 0, sizeof(legs_at));
    for (int leaf = 0; leaf < n; leaf++) {
        if (deg[leaf] != 1) continue;
        int prev = -1, cur = leaf;
        while (deg[cur] <= 2) {
            int nxt = -1;
            uint16_t m = adj[cur];
            while (m) {
                int v = __builtin_ctz((unsigned)m);
                m &= (uint16_t)(m - 1);
                if (v != prev) { nxt = v; break; }
            }
            prev = cur;
            cur = nxt;
        }
        legs_at[cur]++;
    }
    int dim = 0;
    for (int i = 0; i < n; i++) {
        if (legs_at[i] >= 2) dim += legs_at[i] - 1;
    }
    return dim;
}

typedef struct {
    int m;
    int P;
    u128 cov[MAXN];
    uint16_t pair_cands[MAXP];
    int best;
} Solver;

static void dfs_cover(Solver *S, u128 rem, int depth) {
    if (rem == 0) {
        if (depth < S->best) S->best = depth;
        return;
    }
    if (depth + 1 >= S->best) return;

    for (int i = 0; i < S->m; i++) {
        if ((S->cov[i] & rem) == rem) {
            S->best = depth + 1;
            return;
        }
    }
    if (depth + 2 >= S->best) return;

    int best_p = -1;
    int min_cnt = 1000;
    uint64_t lo = (uint64_t)rem;
    uint64_t hi = (uint64_t)(rem >> 64);
    while (lo) {
        int p = __builtin_ctzll(lo);
        lo &= lo - 1;
        int c = __builtin_popcount((unsigned)S->pair_cands[p]);
        if (c < min_cnt) {
            min_cnt = c;
            best_p = p;
            if (min_cnt <= 2) break;
        }
    }
    if (min_cnt > 2) {
        while (hi) {
            int p = 64 + __builtin_ctzll(hi);
            hi &= hi - 1;
            int c = __builtin_popcount((unsigned)S->pair_cands[p]);
            if (c < min_cnt) {
                min_cnt = c;
                best_p = p;
                if (min_cnt <= 2) break;
            }
        }
    }
    if (best_p < 0 || min_cnt == 0) return;

    uint16_t cands = S->pair_cands[best_p];
    while (cands) {
        int i = __builtin_ctz((unsigned)cands);
        cands &= (uint16_t)(cands - 1);
        dfs_cover(S, rem & (~S->cov[i]), depth + 1);
        if (depth + 1 >= S->best) return;
    }
}

static int exact_metric_dim(int n, const uint8_t dist[MAXN][MAXN], int upper_hint) {
    for (int w = 0; w < n; w++) {
        uint16_t seen = 0;
        int ok = 1;
        for (int v = 0; v < n; v++) {
            uint16_t b = (uint16_t)(1u << dist[w][v]);
            if (seen & b) { ok = 0; break; }
            seen |= b;
        }
        if (ok) return 1;
    }

    int P = n * (n - 1) / 2;
    u128 raw_cov[MAXN];
    for (int w = 0; w < n; w++) raw_cov[w] = 0;

    int pidx = 0;
    for (int x = 0; x < n; x++) {
        for (int y = x + 1; y < n; y++) {
            u128 bit = ((u128)1) << pidx;
            for (int w = 0; w < n; w++) {
                if (dist[w][x] != dist[w][y]) raw_cov[w] |= bit;
            }
            pidx++;
        }
    }

    int keep[MAXN];
    for (int i = 0; i < n; i++) keep[i] = 1;
    for (int i = 0; i < n; i++) {
        if (!keep[i]) continue;
        for (int j = 0; j < n; j++) {
            if (i == j || !keep[j]) continue;
            if ((raw_cov[i] & raw_cov[j]) == raw_cov[i]) {
                if (raw_cov[i] != raw_cov[j] || i > j) {
                    keep[i] = 0;
                    break;
                }
            }
        }
    }

    Solver S;
    S.m = 0;
    S.P = P;
    for (int i = 0; i < n; i++) {
        if (keep[i]) S.cov[S.m++] = raw_cov[i];
    }

    u128 all_pairs = (((u128)1) << P) - 1;
    for (int i = 0; i < S.m; i++) {
        for (int j = i + 1; j < S.m; j++) {
            if ((S.cov[i] | S.cov[j]) == all_pairs) return 2;
        }
    }

    for (int p = 0; p < P; p++) {
        uint16_t mask = 0;
        u128 bit = ((u128)1) << p;
        for (int i = 0; i < S.m; i++) {
            if (S.cov[i] & bit) mask |= (uint16_t)(1u << i);
        }
        S.pair_cands[p] = mask;
    }

    S.best = (upper_hint > 0 && upper_hint < n) ? upper_hint : n;
    dfs_cover(&S, all_pairs, 0);
    return S.best;
}

int main(int argc, char **argv) {
    int max_n = 16;
    if (argc >= 2) {
        max_n = atoi(argv[1]);
        if (max_n < 3 || max_n > 16) max_n = 16;
    }
    const int a000055[17] = {0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320};
    double t0 = omp_get_wtime();

    long long total_trees = 0;
    long long total_chords = 0;
    int global_min_delta = 100, global_max_delta = -100;

    printf("n,trees,chords,seq1_braess_trees,seq2_immune_trees,seq3_drop_trees,seq4_braess_chords,seq5_drop_chords,seq6_drop2_chords,min_d,max_d\n");

    for (int n = 3; n <= max_n; n++) {
        Graph *trees = NULL;
        int ntrees = generate_unlabeled_trees(n, &trees);
        if (ntrees != a000055[n]) {
            fprintf(stderr, "ERROR: n=%d got %d trees, expected %d\n", n, ntrees, a000055[n]);
            return 1;
        }

        long long s1 = 0, s2 = 0, s3 = 0, s4 = 0, s5 = 0, s6 = 0;
        long long nchords = 0;
        int min_d = 100, max_d = -100;
        int hm_mismatch = 0;

        #pragma omp parallel for schedule(dynamic, 8) reduction(+:s1,s2,s3,s4,s5,s6,nchords,hm_mismatch) reduction(min:min_d) reduction(max:max_d)
        for (int t = 0; t < ntrees; t++) {
            uint16_t adj[MAXN];
            memcpy(adj, trees[t].adj, sizeof(adj));
            uint8_t dist[MAXN][MAXN];
            all_pairs_bfs(n, adj, dist);

            int dt_hm = tree_metric_dim_harary_melter(n, adj);
            if (n <= 10) {
                int dt_ex = exact_metric_dim(n, dist, n);
                if (dt_ex != dt_hm) hm_mismatch++;
            }

            int has_braess = 0;
            int has_drop = 0;

            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (adj[u] & (1u << v)) continue;
                    nchords++;
                    uint16_t adj2[MAXN];
                    memcpy(adj2, adj, sizeof(adj2));
                    adj2[u] |= (uint16_t)(1u << v);
                    adj2[v] |= (uint16_t)(1u << u);

                    uint8_t dist2[MAXN][MAXN];
                    all_pairs_bfs(n, adj2, dist2);
                    int d2 = exact_metric_dim(n, dist2, n);
                    int delta = d2 - dt_hm;

                    if (delta < min_d) min_d = delta;
                    if (delta > max_d) max_d = delta;

                    if (delta > 0) {
                        has_braess = 1;
                        s4++;
                    } else if (delta < 0) {
                        has_drop = 1;
                        s5++;
                        if (delta == -2) s6++;
                    }
                }
            }
            if (has_braess) s1++;
            else s2++;
            if (has_drop) s3++;
        }

        if (hm_mismatch != 0) {
            fprintf(stderr, "ERROR: Harary-Melter mismatch at n=%d (%d)\n", n, hm_mismatch);
            return 2;
        }

        total_trees += ntrees;
        total_chords += nchords;
        if (min_d < global_min_delta) global_min_delta = min_d;
        if (max_d > global_max_delta) global_max_delta = max_d;

        printf("%d,%d,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%d,%d\n",
               n, ntrees, nchords, s1, s2, s3, s4, s5, s6, min_d, max_d);
        fflush(stdout);
        free(trees);
    }

    double t1 = omp_get_wtime();
    fprintf(stderr, "TOTAL trees=%lld chords=%lld min_delta=%d max_delta=%d elapsed_s=%.3f\n",
            total_trees, total_chords, global_min_delta, global_max_delta, t1 - t0);
    return 0;
}
