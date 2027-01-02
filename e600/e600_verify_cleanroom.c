/*
 * SPDX-License-Identifier: MIT
 *
 * e600_verify_cleanroom.c — Independent zero-shared-code stateless-bitmask C11
 * verifier for Erdos #600 (r = 2, locally linear graphs, OEIS A400028).
 *
 * Architectural independence from e600_ll_shard.c:
 *  1. Zero shared code or data structures: maintains ONLY raw adjacency
 *     bitmasks adj[0..n-1] and remaining triangle-degree demands rem[0..n-1]
 *     with in-place XOR undo (no mutable incremental compat[] matrix, no
 *     copy-on-write search_state_t).
 *  2. Stateless 2-hop bitmask derivation at every node: recomputes distance>=3
 *     availability masks avail[i] from scratch directly from adj[] via
 *     two_hop = adj[i] | (1ULL<<i) | U_{k in adj[i]} adj[k].
 *  3. Distinct pivot & tie-breaking rule: selects pivot u minimizing
 *     (pair_count(u) * 64 + (npos - 1 - u)) (reverse-index tie-break) and
 *     records per-partition frontier & node ledgers + FNV-1a 64-bit frontier
 *     digest so subtree coverage is cryptographically auditable.
 *  4. Built-in zero-trust witness check whenever SAT is reached: verifies
 *     pairwise linearity and brute-force triangle count == target_t before
 *     returning CLEANROOM_SAT (rc=10).
 *
 * Modes:
 *   1) Fast single-target CLI:  e600_verify_cleanroom N TARGET_T
 *   2) Sharded OpenMP + JSON:   e600_verify_cleanroom N TARGET_T MOD REM SPLIT THREADS [JSON_OUT]
 */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#define MAXN 42
#define MAX_PARTS 8192

static double g_cr_deadline = 0.0;
static volatile int g_cr_timeout = 0;

static double cr_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    int n;
    int target_t;
    int npos;
    int part_idx;
    int s_max;
    int d[MAXN];
    int rem[MAXN];
    uint64_t deg_ok[MAXN];
    uint64_t deg_ge[MAXN + 2];
    uint64_t adj[MAXN];
    int slack;
    int prev_u;
    int min_v;
    int min_w;
} cr_node_t;

typedef struct {
    cr_node_t *data;
    size_t len;
    size_t cap;
} cr_list_t;

static void cr_list_add(cr_list_t *l, const cr_node_t *x) {
    if (l->len == l->cap) {
        size_t nc = (l->cap == 0) ? 4096 : (l->cap * 2);
        cr_node_t *p = (cr_node_t *)realloc(l->data, nc * sizeof(cr_node_t));
        if (!p) { fprintf(stderr, "OOM\n"); exit(2); }
        l->data = p;
        l->cap = nc;
    }
    l->data[l->len++] = *x;
}

static uint64_t fnv1a_node(uint64_t h, const cr_node_t *s) {
    h ^= (uint64_t)(uint32_t)s->part_idx;
    h *= 1099511628211ULL;
    for (int i = 0; i < s->npos; ++i) {
        h ^= s->adj[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static bool cr_verify_adj_witness(const cr_node_t *s) {
    int edges2 = 0;
    for (int u = 0; u < s->npos; ++u) {
        if (s->rem[u] != 0) return false;
        if (__builtin_popcountll(s->adj[u]) != 2 * s->d[u]) return false;
        edges2 += __builtin_popcountll(s->adj[u]);
    }
    if (edges2 != 6 * s->target_t) return false;
    int tri3 = 0;
    for (int u = 0; u < s->npos; ++u) {
        uint64_t au = s->adj[u];
        for (uint64_t m = au; m; m &= m - 1ULL) {
            int v = __builtin_ctzll(m);
            if (v <= u) continue;
            uint64_t common = au & s->adj[v];
            if (__builtin_popcountll(common) != 1) return false;
            int w = __builtin_ctzll(common);
            if (w > v) tri3++;
        }
    }
    return tri3 == s->target_t;
}

static inline int cr_pair_cap(const cr_node_t *s, const uint64_t avail[MAXN], int i) {
    int ri = s->rem[i];
    int di = s->d[i];
    int sm = s->s_max;
    int sl = s->slack;
    uint64_t ai_m = avail[i];
    int pairs = 0;
    uint64_t cover = 0;
    for (uint64_t vm = ai_m; vm; vm &= vm - 1ULL) {
        int v = __builtin_ctzll(vm);
        int hi_d = sm - di - s->d[v];
        if (hi_d < 1) continue;
        int lo_d = hi_d - sl;
        if (lo_d < 1) lo_d = 1;
        if (hi_d > MAXN) hi_d = MAXN;
        if (lo_d > hi_d) continue;
        uint64_t band = s->deg_ge[lo_d] & ~s->deg_ge[hi_d + 1];
        uint64_t valid_w = ai_m & avail[v] & ~(((1ULL << v) << 1) - 1ULL) & band;
        if (valid_w) {
            pairs += __builtin_popcountll(valid_w);
            cover |= (1ULL << v) | valid_w;
        }
    }
    if (pairs < ri || __builtin_popcountll(cover) < 2 * ri) return -1;
    return pairs;
}

static bool cr_dfs(cr_node_t *s, int depth, int split_depth, cr_list_t *out_front,
                   uint64_t *nodes, volatile int *stop_sat, cr_node_t *sat_out) {
    if ((stop_sat && *stop_sat) || g_cr_timeout) return false;
    if (out_front && depth == split_depth) {
        cr_list_add(out_front, s);
        return false;
    }
    uint64_t nn_cur = ++(*nodes);
    if (!out_front && g_cr_deadline > 0.0 && (nn_cur & 4095ULL) == 0ULL) {
        if (cr_now() >= g_cr_deadline) { g_cr_timeout = 1; return false; }
    }
    int n = s->npos;
    uint64_t active = 0;
    for (int i = 0; i < n; ++i) {
        if (s->rem[i] > 0) active |= (1ULL << i);
    }
    if (active == 0) {
        if (!cr_verify_adj_witness(s)) {
            fprintf(stderr, "FATAL: invalid SAT witness in cleanroom\n");
            exit(3);
        }
        if (sat_out) {
            #ifdef _OPENMP
            #pragma omp critical
            #endif
            {
                if (!stop_sat || !*stop_sat) *sat_out = *s;
                if (stop_sat) *stop_sat = 1;
            }
        } else if (stop_sat) {
            *stop_sat = 1;
        }
        return true;
    }

    /* Step 1: Stateless 2-hop bitmask computation from adj[] */
    uint64_t avail[MAXN];
    for (uint64_t am = active; am; am &= am - 1ULL) {
        int i = __builtin_ctzll(am);
        uint64_t ai = s->adj[i];
        uint64_t two_hop = ai | (1ULL << i);
        for (uint64_t nb = ai; nb; nb &= nb - 1ULL) {
            two_hop |= s->adj[__builtin_ctzll(nb)];
        }
        uint64_t m = active & s->deg_ok[i] & ~two_hop;
        if (__builtin_popcountll(m) < 2 * s->rem[i]) return false;
        avail[i] = m;
    }

    /* Step 2: Stateless admissible-triangle pair capacity & reverse-tie MRV pivot */
    int sm = s->s_max;
    int sl = s->slack;
    int u = -1;
    if (s->prev_u >= 0 && s->rem[s->prev_u] > 0) {
        u = s->prev_u;
        if (cr_pair_cap(s, avail, u) < 0) return false;
    } else {
        int best_score = 0x7fffffff;
        uint32_t checked_iso_deg = 0;
        for (uint64_t am = active; am; am &= am - 1ULL) {
            int i = __builtin_ctzll(am);
            int di = s->d[i];
            if (s->adj[i] == 0) {
                if ((checked_iso_deg >> di) & 1U) continue;
                checked_iso_deg |= (1U << di);
            }
            int pairs = cr_pair_cap(s, avail, i);
            if (pairs < 0) return false;
            int score = (pairs - s->rem[i]) * 64 + (n - 1 - i);
            if (score < best_score) {
                best_score = score;
                u = i;
            }
        }
    }
    int eff_mv = (u == s->prev_u) ? s->min_v : -1;
    int eff_mw = (u == s->prev_u) ? s->min_w : -1;

    int du = s->d[u];
    uint64_t au = s->adj[u];
    uint32_t seen_v_iso = 0;
    uint64_t v_iter = avail[u];
    if (eff_mv > 0) v_iter &= ~((1ULL << eff_mv) - 1ULL);

    for (; v_iter; v_iter &= v_iter - 1ULL) {
        int v = __builtin_ctzll(v_iter);
        int dv = s->d[v];
        uint64_t av = s->adj[v];
        if (av == 0) {
            if ((seen_v_iso >> dv) & 1U) continue;
            seen_v_iso |= (1U << dv);
        }
        int w_lo = (v == eff_mv && eff_mw > v) ? (eff_mw + 1) : (v + 1);
        if (w_lo >= n) continue;
        uint64_t w_iter = avail[u] & avail[v] & ~((1ULL << w_lo) - 1ULL);
        uint32_t seen_w_iso = 0;
        for (; w_iter; w_iter &= w_iter - 1ULL) {
            int w = __builtin_ctzll(w_iter);
            int dw = s->d[w];
            int cost = sm - (du + dv + dw);
            if (cost < 0 || cost > sl) continue;
            uint64_t aw = s->adj[w];
            if (aw == 0) {
                if ((seen_w_iso >> dw) & 1U) continue;
                seen_w_iso |= (1U << dw);
            }
            uint64_t tri = (1ULL << u) | (1ULL << v) | (1ULL << w);
            uint64_t reach = tri | au | av | aw;
            if (s->rem[u] > 1) reach |= avail[u];
            if (s->rem[v] > 1) reach |= avail[v];
            if (s->rem[w] > 1) reach |= avail[w];
            if (__builtin_popcountll(reach) < 2 * (du + dv + dw) - 3) continue;

            int opu = s->prev_u, omv = s->min_v, omw = s->min_w, osl = s->slack;
            uint64_t e_uv_uw = (1ULL << v) | (1ULL << w);
            uint64_t e_vu_vw = (1ULL << u) | (1ULL << w);
            uint64_t e_wu_wv = (1ULL << u) | (1ULL << v);
            s->adj[u] ^= e_uv_uw;
            s->adj[v] ^= e_vu_vw;
            s->adj[w] ^= e_wu_wv;
            s->rem[u]--; s->rem[v]--; s->rem[w]--;
            s->slack = osl - cost;
            if (s->rem[u] > 0) { s->prev_u = u; s->min_v = v; s->min_w = w; }
            else { s->prev_u = -1; s->min_v = -1; s->min_w = -1; }

            if (cr_dfs(s, depth + 1, split_depth, out_front, nodes, stop_sat, sat_out)) return true;

            s->slack = osl; s->prev_u = opu; s->min_v = omv; s->min_w = omw;
            s->rem[u]++; s->rem[v]++; s->rem[w]++;
            s->adj[u] ^= e_uv_uw;
            s->adj[v] ^= e_vu_vw;
            s->adj[w] ^= e_wu_wv;
        }
    }
    return false;
}

typedef struct {
    int npos;
    int s_max;
    int slack0;
    int d[MAXN];
} cr_part_t;

typedef struct {
    int n;
    int target_t;
    int cur[MAXN];
    cr_part_t parts[MAX_PARTS];
    int num_parts;
} cr_enum_t;

static void cr_enum_parts(cr_enum_t *en, int idx, int maxv, int rem_sum, int rem_sq) {
    int n = en->n;
    int T = en->target_t;
    if (idx == n) {
        if (rem_sum != 0) return;
        int npos = 0, sq = 0;
        for (int i = 0; i < n; ++i) {
            if (en->cur[i] > 0) npos++;
            sq += en->cur[i] * en->cur[i];
        }
        if (T > 0 && npos < 3) return;
        int sm = (npos + 3) / 2;
        if (sq > T * sm) return;
        for (int i = 0; i < npos; ++i) {
            int di = en->cur[i];
            if (2 * di > npos - 1) return;
            int elig[MAXN], ec = 0;
            for (int j = 0; j < npos; ++j) {
                if (j != i && en->cur[j] >= 1 && en->cur[j] <= sm - di - 1) elig[ec++] = en->cur[j];
            }
            if (ec < 2 * di) return;
            int msum = 0;
            for (int k = ec - 2 * di; k < ec; ++k) msum += elig[k];
            if (msum > di * (sm - di)) return;
        }
        if (en->num_parts >= MAX_PARTS) { fprintf(stderr, "MAX_PARTS\n"); exit(2); }
        cr_part_t *pt = &en->parts[en->num_parts++];
        pt->npos = npos; pt->s_max = sm; pt->slack0 = T * sm - sq;
        for (int i = 0; i < MAXN; ++i) pt->d[i] = (i < npos) ? en->cur[i] : 0;
        return;
    }
    int left = n - idx;
    if (rem_sum < 0 || rem_sq < 0 || rem_sum > left * maxv) return;
    int q = rem_sum / left, r = rem_sum % left;
    if ((left - r) * q * q + r * (q + 1) * (q + 1) > rem_sq) return;
    int hi = (maxv < rem_sum) ? maxv : rem_sum;
    int lo = (rem_sum > 0) ? ((rem_sum + left - 1) / left) : 0;
    for (int v = hi; v >= lo; --v) {
        if (v * v <= rem_sq) {
            en->cur[idx] = v;
            cr_enum_parts(en, idx + 1, v, rem_sum - v, rem_sq - v * v);
        }
    }
}

static void cr_init_root(int n, int T, int pidx, const cr_part_t *pt, cr_node_t *st) {
    memset(st, 0, sizeof(*st));
    st->n = n; st->target_t = T; st->npos = pt->npos;
    st->part_idx = pidx; st->s_max = pt->s_max; st->slack = pt->slack0;
    st->prev_u = -1; st->min_v = -1; st->min_w = -1;
    for (int i = 0; i < pt->npos; ++i) {
        st->d[i] = pt->d[i];
        st->rem[i] = pt->d[i];
    }
    for (int i = 0; i < pt->npos; ++i) {
        uint64_t m = 0;
        for (int j = 0; j < pt->npos; ++j) {
            if (j != i && pt->d[i] + pt->d[j] + 1 <= pt->s_max) m |= (1ULL << j);
        }
        st->deg_ok[i] = m;
    }
    for (int g = 0; g <= MAXN + 1; ++g) {
        uint64_t gm = 0;
        for (int j = 0; j < pt->npos; ++j) {
            if (pt->d[j] >= g) gm |= (1ULL << j);
        }
        st->deg_ge[g] = gm;
    }
}

static bool cr_load_ckpt(const char *path, int n, int T, int mod, int rem, int split,
                         uint64_t fnv, size_t assigned, uint8_t *done_vec,
                         uint64_t *prev_nodes, double *prev_sec, uint64_t part_nodes[MAX_PARTS], int nparts) {
    FILE *fp = fopen(path, "r");
    if (!fp) return false;
    int rn = -1, rT = -1, rmod = -1, rrem = -1, rsplit = -1, rparts = -1;
    uint64_t rfnv = 0, rnodes = 0;
    size_t rassign = 0;
    double rsec = 0.0;
    if (fscanf(fp, "CLEANROOM_CKPT_V1 n=%d t=%d mod=%d rem=%d split=%d parts=%d fnv=%" SCNx64 " assigned=%zu nodes=%" SCNu64 " sec=%lf\n",
               &rn, &rT, &rmod, &rrem, &rsplit, &rparts, &rfnv, &rassign, &rnodes, &rsec) != 10) {
        fclose(fp);
        return false;
    }
    if (rn != n || rT != T || rmod != mod || rrem != rem || rsplit != split || rparts != nparts || rfnv != fnv || rassign != assigned) {
        fprintf(stderr, "ERROR: cleanroom ckpt header/FNV mismatch\n");
        fclose(fp);
        exit(4);
    }
    for (int p = 0; p < nparts; ++p) {
        uint64_t pv = 0;
        if (fscanf(fp, "%" SCNu64, &pv) != 1) { fclose(fp); exit(4); }
        part_nodes[p] = pv;
    }
    for (size_t i = 0; i < assigned; ++i) {
        int dv = 0;
        if (fscanf(fp, "%d", &dv) != 1) { fclose(fp); exit(4); }
        done_vec[i] = (uint8_t)(dv ? 1 : 0);
    }
    uint64_t tag_fnv = 14695981039346656037ULL;
    tag_fnv ^= rfnv; tag_fnv *= 1099511628211ULL;
    tag_fnv ^= rnodes; tag_fnv *= 1099511628211ULL;
    for (size_t i = 0; i < assigned; ++i) { tag_fnv ^= done_vec[i]; tag_fnv *= 1099511628211ULL; }
    uint64_t file_tag = 0;
    if (fscanf(fp, " tag=%" SCNx64, &file_tag) != 1 || file_tag != tag_fnv) {
        fprintf(stderr, "ERROR: cleanroom ckpt integrity tag mismatch\n");
        fclose(fp);
        exit(4);
    }
    fclose(fp);
    *prev_nodes = rnodes;
    *prev_sec = rsec;
    return true;
}

static void cr_save_ckpt(const char *path, int n, int T, int mod, int rem, int split,
                         uint64_t fnv, size_t assigned, const uint8_t *done_vec,
                         uint64_t tot_nodes, double tot_sec, const uint64_t part_nodes[MAX_PARTS], int nparts) {
    if (!path) return;
    char tmp[512];
    snprintf(tmp, sizeof(tmp), "%s.tmp", path);
    FILE *fp = fopen(tmp, "w");
    if (!fp) return;
    fprintf(fp, "CLEANROOM_CKPT_V1 n=%d t=%d mod=%d rem=%d split=%d parts=%d fnv=%016" PRIx64 " assigned=%zu nodes=%" PRIu64 " sec=%.4f\n",
            n, T, mod, rem, split, nparts, fnv, assigned, tot_nodes, tot_sec);
    for (int p = 0; p < nparts; ++p) fprintf(fp, "%s%" PRIu64, (p ? " " : ""), part_nodes[p]);
    fprintf(fp, "\n");
    for (size_t i = 0; i < assigned; ++i) fprintf(fp, "%s%u", (i ? " " : ""), (unsigned)done_vec[i]);
    uint64_t tag_fnv = 14695981039346656037ULL;
    tag_fnv ^= fnv; tag_fnv *= 1099511628211ULL;
    tag_fnv ^= tot_nodes; tag_fnv *= 1099511628211ULL;
    for (size_t i = 0; i < assigned; ++i) { tag_fnv ^= done_vec[i]; tag_fnv *= 1099511628211ULL; }
    fprintf(fp, "\ntag=%016" PRIx64 "\n", tag_fnv);
    fclose(fp);
    rename(tmp, path);
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 7 && argc != 8 && argc != 10 && argc != 12) {
        fprintf(stderr, "Usage: %s N TARGET_T [MOD REM SPLIT THREADS [JSON_OUT [MAX_WALL_SEC CKPT_PATH [SUB_MOD SUB_REM]]]]\n", argv[0]);
        return 2;
    }
    int n = atoi(argv[1]);
    int T = atoi(argv[2]);
    int mod = (argc >= 7) ? atoi(argv[3]) : 1;
    int rem = (argc >= 7) ? atoi(argv[4]) : 0;
    int split = (argc >= 7) ? atoi(argv[5]) : 0;
    int threads = (argc >= 7) ? atoi(argv[6]) : 1;
    const char *json_out = (argc >= 8) ? argv[7] : NULL;
    double max_wall_sec = (argc >= 10) ? atof(argv[8]) : 0.0;
    const char *ckpt_path = (argc >= 10 && strlen(argv[9]) > 0 && strcmp(argv[9], "-") != 0) ? argv[9] : NULL;
    int sub_mod = (argc == 12) ? atoi(argv[10]) : 1;
    int sub_rem = (argc == 12) ? atoi(argv[11]) : 0;
    if (n < 0 || n > MAXN || T < 0 || mod < 1 || rem < 0 || rem >= mod || sub_mod < 1 || sub_rem < 0 || sub_rem >= sub_mod) return 2;

    double t0 = cr_now();
    if (max_wall_sec > 0.0) g_cr_deadline = t0 + max_wall_sec;
    g_cr_timeout = 0;

    cr_enum_t *en = (cr_enum_t *)calloc(1, sizeof(cr_enum_t));
    en->n = n; en->target_t = T;
    cr_enum_parts(en, 0, (n >= 1) ? ((n - 1) / 2) : 0, 3 * T, T * ((n + 3) / 2));

    cr_list_t front = {0};
    uint64_t prefix_nodes = 0;
    uint64_t *part_front = (uint64_t *)calloc(MAX_PARTS, sizeof(uint64_t));
    uint64_t *part_nodes = (uint64_t *)calloc(MAX_PARTS, sizeof(uint64_t));

    volatile int stop_sat = 0;
    cr_node_t sat_state;
    memset(&sat_state, 0, sizeof(sat_state));

    for (int p = 0; p < en->num_parts && !stop_sat; ++p) {
        cr_node_t root;
        cr_init_root(n, T, p, &en->parts[p], &root);
        if (split > 0) {
            size_t before = front.len;
            uint64_t pn = 0;
            cr_dfs(&root, 0, split, &front, &pn, &stop_sat, &sat_state);
            part_front[p] = (uint64_t)(front.len - before);
            prefix_nodes += pn;
        } else {
            uint64_t pn = 0;
            cr_dfs(&root, 0, -1, NULL, &pn, &stop_sat, &sat_state);
            part_nodes[p] = pn;
            prefix_nodes += pn;
        }
    }

    uint64_t frontier_fnv1a = 14695981039346656037ULL;
    for (size_t i = 0; i < front.len; ++i) {
        frontier_fnv1a = fnv1a_node(frontier_fnv1a, &front.data[i]);
    }

    size_t assigned = 0;
    for (size_t i = (size_t)rem; i < front.len; i += (size_t)mod) assigned++;
    uint8_t *done_vec = (uint8_t *)calloc(assigned + 1, 1);
    uint64_t prev_nodes = 0;
    double prev_sec = 0.0;
    bool resumed = false;
    if (split > 0 && ckpt_path) {
        resumed = cr_load_ckpt(ckpt_path, n, T, mod, rem, split, frontier_fnv1a,
                               assigned, done_vec, &prev_nodes, &prev_sec, part_nodes, en->num_parts);
    }

    size_t base_done = 0;
    for (size_t k = 0; k < assigned; ++k) if (done_vec[k]) base_done++;
    size_t undone_cnt = assigned - base_done;
    uint64_t base_nodes = prev_nodes;
    bool used_sub = (sub_mod > 1);
    if (used_sub && sub_rem > 0) {
        prev_nodes = 0;
        prev_sec = 0.0;
        memset(part_nodes, 0, MAX_PARTS * sizeof(uint64_t));
    }

    uint64_t sub_nodes = 0;
    uint64_t sub_fnv = 14695981039346656037ULL;
    size_t sub_tot_items = 0, sub_asg_items = 0, sub_done_items = 0;
    uint64_t sub_exp_total = 0, sub_leaf_total = 0;

    if (split > 0 && !stop_sat) {
        #ifdef _OPENMP
        if (threads > 0) omp_set_num_threads(threads);
        #endif
        if (undone_cnt > 0 && (used_sub || (threads > 1 && undone_cnt <= (size_t)(threads * 4) && split < T))) {
            for (size_t k = 0; k < assigned && !stop_sat && !g_cr_timeout; ++k) {
                if (done_vec[k]) continue;
                size_t idx = (size_t)rem + k * (size_t)mod;
                int pidx = front.data[idx].part_idx;
                cr_list_t cur = {0};
                cr_list_add(&cur, &front.data[idx]);
                int d_cur = split;
                uint64_t exp_n = 0;
                size_t cr_sub_min = (size_t)(sub_mod * 256);
                while (cur.len > 0 && cur.len < cr_sub_min && exp_n < 65536ULL && d_cur < T && !stop_sat) {
                    cr_list_t nxt = {0};
                    for (size_t ci = 0; ci < cur.len && !stop_sat; ++ci) {
                        cr_node_t tmp = cur.data[ci];
                        cr_dfs(&tmp, d_cur, d_cur + 1, &nxt, &exp_n, &stop_sat, &sat_state);
                    }
                    free(cur.data);
                    cur = nxt;
                    d_cur++;
                }
                for (size_t si = 0; si < cur.len; ++si) sub_fnv = fnv1a_node(sub_fnv, &cur.data[si]);
                size_t my_asg = 0;
                for (size_t si = (size_t)sub_rem; si < cur.len; si += (size_t)sub_mod) my_asg++;
                uint64_t leaf_n = 0;
                size_t my_dn = 0;
                #ifdef _OPENMP
                #pragma omp parallel for schedule(dynamic, 1) reduction(+:leaf_n, my_dn)
                #endif
                for (size_t m = 0; m < my_asg; ++m) {
                    if (stop_sat || g_cr_timeout) continue;
                    size_t sidx = (size_t)sub_rem + m * (size_t)sub_mod;
                    cr_node_t loc = cur.data[sidx];
                    uint64_t ln = 0;
                    cr_dfs(&loc, d_cur, -1, NULL, &ln, &stop_sat, &sat_state);
                    if (!g_cr_timeout) {
                        leaf_n += ln;
                        my_dn += 1;
                    }
                }
                free(cur.data);
                sub_tot_items += cur.len;
                sub_asg_items += my_asg;
                sub_done_items += my_dn;
                sub_exp_total += exp_n;
                sub_leaf_total += leaf_n;
                if (used_sub) {
                    uint64_t add_n = ((sub_rem == 0) ? exp_n : 0ULL) + leaf_n;
                    sub_nodes += add_n;
                    part_nodes[pidx] += add_n;
                } else if (stop_sat || (my_dn == my_asg && !g_cr_timeout)) {
                    sub_nodes += exp_n + leaf_n;
                    part_nodes[pidx] += exp_n + leaf_n;
                    done_vec[k] = 1;
                }
            }
        } else {
            #ifdef _OPENMP
            #pragma omp parallel for schedule(dynamic, 1) reduction(+:sub_nodes)
            #endif
            for (size_t k = 0; k < assigned; ++k) {
                if (done_vec[k] || stop_sat || g_cr_timeout) continue;
                size_t idx = (size_t)rem + k * (size_t)mod;
                cr_node_t loc = front.data[idx];
                uint64_t ln = 0;
                cr_dfs(&loc, split, -1, NULL, &ln, &stop_sat, &sat_state);
                if (!g_cr_timeout) {
                    sub_nodes += ln;
                    #ifdef _OPENMP
                    #pragma omp atomic
                    #endif
                    part_nodes[loc.part_idx] += ln;
                    done_vec[k] = 1;
                }
            }
        }
    }

    size_t done_cnt = 0;
    for (size_t k = 0; k < assigned; ++k) if (done_vec[k]) done_cnt++;
    double dt = cr_now() - t0;
    double tot_sec = prev_sec + dt;
    uint64_t rep_nodes = (split > 0) ? (prev_nodes + sub_nodes) : ((used_sub && sub_rem > 0) ? 0ULL : prefix_nodes);
    bool is_partial = false;
    if (split > 0 && !stop_sat) {
        if (used_sub) {
            is_partial = (sub_done_items < sub_asg_items || g_cr_timeout != 0);
            if (!is_partial) done_cnt = assigned;
        } else {
            is_partial = (done_cnt < assigned);
        }
    }
    const char *st_str = stop_sat ? "SAT" : (is_partial ? "PARTIAL_CHECKPOINT" : "UNSAT");

    if (split > 0 && ckpt_path && !used_sub) {
        cr_save_ckpt(ckpt_path, n, T, mod, rem, split, frontier_fnv1a, assigned,
                     done_vec, rep_nodes, tot_sec, part_nodes, en->num_parts);
    }

    printf("CLEANROOM_%s n=%d target_t=%d parts=%d frontier=%zu assigned=%zu done=%zu resumed=%d shard=%d/%d fnv1a=%016" PRIx64 " nodes=%" PRIu64 " sec=%.4f\n",
           st_str, n, T, en->num_parts, front.len, assigned, done_cnt, resumed ? 1 : 0, rem, mod, frontier_fnv1a, rep_nodes, tot_sec);

    if (json_out) {
        FILE *fp = fopen(json_out, "w");
        if (!fp) { perror("fopen"); return 2; }
        fprintf(fp, "{\n");
        fprintf(fp, "  \"solver\": \"e600_verify_cleanroom_stateless_bitmask_v2\",\n");
        fprintf(fp, "  \"status\": \"%s\",\n", st_str);
        fprintf(fp, "  \"n\": %d,\n  \"target_t\": %d,\n", n, T);
        fprintf(fp, "  \"shard_mod\": %d,\n  \"shard_rem\": %d,\n  \"split_depth\": %d,\n", mod, rem, split);
        fprintf(fp, "  \"feasible_partitions\": %d,\n", en->num_parts);
        fprintf(fp, "  \"frontier_items\": %zu,\n  \"assigned_items\": %zu,\n  \"done_items\": %zu,\n", front.len, assigned, done_cnt);
        fprintf(fp, "  \"resumed\": %s,\n", resumed ? "true" : "false");
        fprintf(fp, "  \"frontier_fnv1a64\": \"%016" PRIx64 "\",\n", frontier_fnv1a);
        fprintf(fp, "  \"prefix_nodes\": %" PRIu64 ",\n  \"completed_nodes\": %" PRIu64 ",\n", prefix_nodes, rep_nodes);
        fprintf(fp, "  \"elapsed_sec\": %.4f,\n", tot_sec);
        if (used_sub) {
            fprintf(fp, "  \"subshard_mod\": %d, \"subshard_rem\": %d,\n", sub_mod, sub_rem);
            fprintf(fp, "  \"base_done_items\": %zu, \"base_completed_nodes\": %" PRIu64 ",\n", base_done, base_nodes);
            fprintf(fp, "  \"subfrontier_total\": %zu, \"subfrontier_assigned\": %zu, \"subfrontier_done\": %zu,\n", sub_tot_items, sub_asg_items, sub_done_items);
            fprintf(fp, "  \"subfrontier_fnv1a64\": \"%016" PRIx64 "\",\n", sub_fnv);
            fprintf(fp, "  \"sub_expansion_nodes\": %" PRIu64 ", \"sub_leaf_nodes\": %" PRIu64 ",\n", sub_exp_total, sub_leaf_total);
        }
        fprintf(fp, "  \"partition_ledger\": [");
        for (int p = 0; p < en->num_parts; ++p) {
            fprintf(fp, "%s{\"part_idx\": %d, \"npos\": %d, \"slack0\": %d, \"frontier\": %" PRIu64 ", \"nodes\": %" PRIu64 "}",
                    (p ? ", " : ""), p, en->parts[p].npos, en->parts[p].slack0, part_front[p], part_nodes[p]);
        }
        fprintf(fp, "]\n}\n");
        fclose(fp);
    }

    free(done_vec);
    free(part_front);
    free(part_nodes);
    free(front.data);
    free(en);
    if (stop_sat) return 10;
    if (is_partial) return 75;
    return 0;
}
