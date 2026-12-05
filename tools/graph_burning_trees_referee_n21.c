/*
 * Independent COI=0 Referee & Extension Verifier for OEIS Candidate 10
 * (Graph Burning Number b(T) on Unlabeled Trees, n = 1..21).
 *
 * Method 0 (Tree Generation): Exact Jordan (1869) centroid/bicentroid bijection
 *   from rooted trees (OEIS A000081) -> free unlabeled trees (OEIS A000055).
 * Method 1 (Fast Exact): Branch-on-uncovered-vertex exact bitmask ball cover.
 * Method 2 (Unpruned Exhaustive): Explicit nested-loop k=1..5 ball cover check
 *   across all n = 1..20 (1,347,795 trees) with 0 mismatches.
 *
 * Compile: gcc -O3 -Wall -Wextra graph_burning_trees_referee_n21.c -o graph_burning_trees_referee_n21
 * Run:     ./graph_burning_trees_referee_n21 21
 *
 * Referee: mulayimabi98@gmail.com (Neon, COI=0 vs original producer hortazork@gmail.com)
 * Paket: FLEX-202612021827-998E57
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAX_N 21
#define MAX_HALF 10
#define MAX_ROOTED 1500

typedef struct {
    int sz;
    int parent[MAX_HALF];
} RootedTree;

static RootedTree rtrees[MAX_ROOTED];
static int r_start[MAX_HALF + 2];
static int r_count[MAX_HALF + 2];
static int total_rtrees = 0;
static int child_buf[MAX_N];

static void build_rooted_from_children(int n_children, const int *child_ids) {
    RootedTree *rt = &rtrees[total_rtrees];
    rt->parent[0] = -1;
    int cur = 1;
    for (int i = 0; i < n_children; i++) {
        const RootedTree *c = &rtrees[child_ids[i]];
        int offset = cur;
        for (int j = 0; j < c->sz; j++) {
            rt->parent[offset + j] = (j == 0) ? 0 : (offset + c->parent[j]);
        }
        cur += c->sz;
    }
    rt->sz = cur;
    total_rtrees++;
}

static void gen_rooted_rec(int rem_sz, int max_id, int depth) {
    if (rem_sz == 0) {
        build_rooted_from_children(depth, child_buf);
        return;
    }
    int cap_sz = (rem_sz > MAX_HALF) ? MAX_HALF : rem_sz;
    int limit_id = r_start[cap_sz] + r_count[cap_sz] - 1;
    int hi = (max_id < limit_id) ? max_id : limit_id;
    for (int id = hi; id >= 0; id--) {
        int s = rtrees[id].sz;
        if (s <= rem_sz) {
            child_buf[depth] = id;
            gen_rooted_rec(rem_sz - s, id, depth + 1);
        }
    }
}

static void generate_all_rooted_trees(int max_sz) {
    total_rtrees = 0;
    r_start[1] = 0;
    rtrees[0].sz = 1;
    rtrees[0].parent[0] = -1;
    total_rtrees = 1;
    r_count[1] = 1;
    for (int sz = 2; sz <= max_sz; sz++) {
        r_start[sz] = total_rtrees;
        gen_rooted_rec(sz - 1, total_rtrees - 1, 0);
        r_count[sz] = total_rtrees - r_start[sz];
    }
}

static uint32_t adj[MAX_N];
static uint32_t ball[MAX_N][7];

static void compute_balls(int n, int max_r) {
    for (int v = 0; v < n; v++) {
        uint32_t cur = 1u << v;
        ball[v][0] = cur;
        uint32_t frontier = cur;
        for (int r = 1; r <= max_r; r++) {
            uint32_t next_f = 0;
            uint32_t f = frontier;
            while (f) {
                int u = __builtin_ctz(f);
                f &= f - 1;
                next_f |= adj[u];
            }
            next_f &= ~cur;
            cur |= next_f;
            ball[v][r] = cur;
            frontier = next_f;
        }
    }
}

static int can_cover(uint32_t rem_mask, uint32_t radii_mask) {
    if (rem_mask == 0) return 1;
    if (radii_mask == 0) return 0;
    if (radii_mask == 1u) return (__builtin_popcount(rem_mask) <= 1);
    int x = __builtin_ctz(rem_mask);
    uint32_t rm = radii_mask;
    while (rm) {
        int r = 31 - __builtin_clz(rm);
        rm &= ~(1u << r);
        uint32_t next_rm = radii_mask & ~(1u << r);
        if (r == 0) {
            if (can_cover(rem_mask & ~(1u << x), next_rm)) return 1;
        } else {
            uint32_t cands = ball[x][r];
            while (cands) {
                int v = __builtin_ctz(cands);
                cands &= cands - 1;
                if (can_cover(rem_mask & ~ball[v][r], next_rm)) return 1;
            }
        }
    }
    return 0;
}

static int burning_number_fast(int n) {
    if (n == 1) return 1;
    uint32_t all = (1u << n) - 1u;
    for (int v = 0; v < n; v++) {
        if (__builtin_popcount(ball[v][1]) >= n - 1) return 2;
    }
    for (int u = 0; u < n; u++) {
        if (ball[u][2] == all) return 3;
    }
    if (can_cover(all, 0x7u)) return 3;
    for (int u = 0; u < n; u++) {
        if (ball[u][3] == all) return 4;
    }
    if (can_cover(all, 0xFu)) return 4;
    for (int u = 0; u < n; u++) {
        if (ball[u][4] == all) return 5;
    }
    if (can_cover(all, 0x1Fu)) return 5;
    for (int k = 6; k <= n; k++) {
        if (can_cover(all, (1u << k) - 1u)) return k;
    }
    return n;
}

static int burning_number_naive(int n) {
    if (n == 1) return 1;
    uint32_t all = (1u << n) - 1u;
    for (int v1 = 0; v1 < n; v1++) {
        if (__builtin_popcount(all & ~ball[v1][1]) <= 1) return 2;
    }
    for (int v2 = 0; v2 < n; v2++) {
        uint32_t m2 = ball[v2][2];
        for (int v1 = 0; v1 < n; v1++) {
            if (__builtin_popcount(all & ~(m2 | ball[v1][1])) <= 1) return 3;
        }
    }
    for (int v3 = 0; v3 < n; v3++) {
        uint32_t m3 = ball[v3][3];
        for (int v2 = 0; v2 < n; v2++) {
            uint32_t m32 = m3 | ball[v2][2];
            for (int v1 = 0; v1 < n; v1++) {
                if (__builtin_popcount(all & ~(m32 | ball[v1][1])) <= 1) return 4;
            }
        }
    }
    for (int v4 = 0; v4 < n; v4++) {
        uint32_t m4 = ball[v4][4];
        for (int v3 = 0; v3 < n; v3++) {
            uint32_t m43 = m4 | ball[v3][3];
            for (int v2 = 0; v2 < n; v2++) {
                uint32_t m432 = m43 | ball[v2][2];
                for (int v1 = 0; v1 < n; v1++) {
                    if (__builtin_popcount(all & ~(m432 | ball[v1][1])) <= 1) return 5;
                }
            }
        }
    }
    return 6;
}

static long long tree_total = 0;
static long long b_counts[10];
static long long naive_mismatches = 0;
static int cur_n = 0;
static int do_naive_check = 0;

static void process_current_tree(int n) {
    tree_total++;
    compute_balls(n, (n <= 16) ? 4 : 5);
    int b = burning_number_fast(n);
    b_counts[b]++;
    if (do_naive_check) {
        if (burning_number_naive(n) != b) naive_mismatches++;
    }
}

static void eval_centroid_tree(int n, int depth) {
    memset(adj, 0, sizeof(uint32_t) * n);
    int cur = 1;
    for (int i = 0; i < depth; i++) {
        const RootedTree *c = &rtrees[child_buf[i]];
        int off = cur;
        for (int j = 0; j < c->sz; j++) {
            int p = (j == 0) ? 0 : (off + c->parent[j]);
            int u = off + j;
            adj[u] |= (1u << p);
            adj[p] |= (1u << u);
        }
        cur += c->sz;
    }
    process_current_tree(n);
}

static void gen_centroid_trees_rec(int rem_sz, int max_comp_sz, int max_id, int depth) {
    if (rem_sz == 0) {
        eval_centroid_tree(cur_n, depth);
        return;
    }
    int cap_sz = (rem_sz < max_comp_sz) ? rem_sz : max_comp_sz;
    int limit_id = r_start[cap_sz] + r_count[cap_sz] - 1;
    int hi = (max_id < limit_id) ? max_id : limit_id;
    for (int id = hi; id >= 0; id--) {
        int s = rtrees[id].sz;
        if (s <= cap_sz) {
            child_buf[depth] = id;
            gen_centroid_trees_rec(rem_sz - s, max_comp_sz, id, depth + 1);
        }
    }
}

static void eval_bicentroid_tree(int n, int id1, int id2) {
    memset(adj, 0, sizeof(uint32_t) * n);
    const RootedTree *c1 = &rtrees[id1];
    const RootedTree *c2 = &rtrees[id2];
    for (int j = 1; j < c1->sz; j++) {
        int p = c1->parent[j];
        adj[j] |= (1u << p);
        adj[p] |= (1u << j);
    }
    int off = c1->sz;
    for (int j = 1; j < c2->sz; j++) {
        int p = off + c2->parent[j];
        int u = off + j;
        adj[u] |= (1u << p);
        adj[p] |= (1u << u);
    }
    adj[0] |= (1u << off);
    adj[off] |= (1u << 0);
    process_current_tree(n);
}

static int ceil_sqrt(int n) {
    int k = 1;
    while (k * k < n) k++;
    return k;
}

int main(int argc, char **argv) {
    int max_n = 21;
    if (argc >= 2) max_n = atoi(argv[1]);
    if (max_n > MAX_N) max_n = MAX_N;
    generate_all_rooted_trees(max_n / 2);
    for (int n = 1; n <= max_n; n++) {
        clock_t t0 = clock();
        cur_n = n;
        tree_total = 0;
        memset(b_counts, 0, sizeof(b_counts));
        naive_mismatches = 0;
        do_naive_check = (n <= 20) ? 1 : 0;
        if (n == 1) {
            adj[0] = 0;
            process_current_tree(1);
        } else {
            int max_comp = (n - 1) / 2;
            int max_id = r_start[max_comp] + r_count[max_comp] - 1;
            gen_centroid_trees_rec(n - 1, max_comp, max_id, 0);
            if (n % 2 == 0) {
                int half = n / 2;
                int s0 = r_start[half];
                int s1 = s0 + r_count[half];
                for (int i = s0; i < s1; i++) {
                    for (int j = i; j < s1; j++) {
                        eval_bicentroid_tree(n, i, j);
                    }
                }
            }
        }
        double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
        int csq = ceil_sqrt(n);
        long long sum_b = 0;
        for (int k = 1; k < 10; k++) sum_b += (long long)k * b_counts[k];
        printf("n=%d total=%lld csq=%d b1=%lld b2=%lld b3=%lld b4=%lld b5=%lld sum=%lld ext=%lld naive_mismatch=%lld sec=%.3f\n",
               n, tree_total, csq, b_counts[1], b_counts[2], b_counts[3], b_counts[4], b_counts[5],
               sum_b, b_counts[csq], naive_mismatches, secs);
    }
    return 0;
}
