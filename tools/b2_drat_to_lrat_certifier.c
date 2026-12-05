#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

/*
 * Independent DRAT verifier + backward-trimmed LRAT emitter.
 * Paket: STRAT-B8ED553457 | Konu: KONU-4-ONCU-ARGE-VITRIN | Hesap: taylanyaylan78
 * Author: Alp Albayrak (Independent researcher, ORCID 0009-0008-9737-4477)
 */

typedef struct {
    int *lits;
    int len;
    int id;
    int active;
    int is_orig;
    int core;
    int *hints;
    int nhints;
} Clause;

static Clause *clauses = NULL;
static int nclauses = 0;
static int cap_clauses = 0;
static int max_var = 0;

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static IntVec *occ = NULL;

static inline int lit2idx(int lit) {
    return (lit > 0) ? (2 * lit) : (2 * (-lit) + 1);
}

static void vec_push(IntVec *v, int x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

static int add_clause_struct(const int *lits, int len, int is_orig) {
    if (nclauses == cap_clauses) {
        cap_clauses = cap_clauses ? cap_clauses * 2 : 16384;
        clauses = (Clause *)realloc(clauses, (size_t)cap_clauses * sizeof(Clause));
    }
    int idx = nclauses++;
    Clause *c = &clauses[idx];
    c->lits = (int *)malloc((size_t)(len > 0 ? len : 1) * sizeof(int));
    if (len > 0) memcpy(c->lits, lits, (size_t)len * sizeof(int));
    c->len = len;
    c->id = idx + 1;
    c->active = 1;
    c->is_orig = is_orig;
    c->core = 0;
    c->hints = NULL;
    c->nhints = 0;
    for (int i = 0; i < len; i++) {
        vec_push(&occ[lit2idx(lits[i])], idx);
    }
    return idx;
}

typedef struct HashNode {
    uint64_t h;
    int cidx;
    struct HashNode *next;
} HashNode;

#define HT_SIZE (1 << 20)
static HashNode *ht[HT_SIZE];

static int cmp_int(const void *a, const void *b) {
    int x = *(const int *)a;
    int y = *(const int *)b;
    return (x > y) - (x < y);
}

static uint64_t hash_lits(const int *lits, int len) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < len; i++) {
        h ^= (uint64_t)(uint32_t)(lits[i] + 1000003);
        h *= 1099511628211ULL;
    }
    return h;
}

static void ht_insert(int cidx) {
    Clause *c = &clauses[cidx];
    uint64_t h = hash_lits(c->lits, c->len);
    HashNode *n = (HashNode *)malloc(sizeof(HashNode));
    n->h = h;
    n->cidx = cidx;
    n->next = ht[h & (HT_SIZE - 1)];
    ht[h & (HT_SIZE - 1)] = n;
}

static int ht_delete_one(const int *sorted_lits, int len) {
    uint64_t h = hash_lits(sorted_lits, len);
    HashNode **pp = &ht[h & (HT_SIZE - 1)];
    while (*pp) {
        HashNode *cur = *pp;
        if (cur->h == h) {
            Clause *c = &clauses[cur->cidx];
            if (c->active && c->len == len &&
                (len == 0 || memcmp(c->lits, sorted_lits, (size_t)len * sizeof(int)) == 0)) {
                c->active = 0;
                *pp = cur->next;
                free(cur);
                return 1;
            }
        }
        pp = &cur->next;
    }
    return 0;
}

static int8_t *val = NULL;
static int *trail = NULL;
static int trail_len = 0;
static int *reason = NULL;
static int *false_cnt = NULL;
static int *touched = NULL;
static int touched_len = 0;

static inline int lit_val(int lit) {
    int v = abs(lit);
    int8_t a = val[v];
    return (lit > 0) ? a : -a;
}

static void reset_prop(void) {
    for (int i = 0; i < trail_len; i++) {
        int v = abs(trail[i]);
        val[v] = 0;
        reason[v] = -1;
    }
    trail_len = 0;
    for (int i = 0; i < touched_len; i++) {
        false_cnt[touched[i]] = 0;
    }
    touched_len = 0;
}

static int enqueue(int lit, int r_cidx) {
    int lv = lit_val(lit);
    if (lv == 1) return 1;
    if (lv == -1) return 0;
    int v = abs(lit);
    val[v] = (lit > 0) ? 1 : -1;
    reason[v] = r_cidx;
    trail[trail_len++] = lit;
    return 1;
}

static int propagate(void) {
    int qhead = 0;
    while (qhead < trail_len) {
        int p = trail[qhead++];
        IntVec *list = &occ[lit2idx(-p)];
        int w = 0;
        for (int i = 0; i < list->len; i++) {
            int cidx = list->data[i];
            Clause *c = &clauses[cidx];
            if (!c->active) continue;
            list->data[w++] = cidx;

            if (false_cnt[cidx] == 0) {
                touched[touched_len++] = cidx;
            }
            false_cnt[cidx]++;

            if (false_cnt[cidx] >= c->len - 1) {
                int sat = 0;
                int unass = 0;
                int unit_lit = 0;
                for (int j = 0; j < c->len; j++) {
                    int lv = lit_val(c->lits[j]);
                    if (lv == 1) { sat = 1; break; }
                    if (lv == 0) { unass++; unit_lit = c->lits[j]; }
                }
                if (sat) continue;
                if (unass == 0) {
                    for (int k = i + 1; k < list->len; k++) {
                        if (clauses[list->data[k]].active) list->data[w++] = list->data[k];
                    }
                    list->len = w;
                    return cidx;
                }
                if (unass == 1) {
                    enqueue(unit_lit, cidx);
                }
            }
        }
        list->len = w;
    }
    return -1;
}

static int *var_mark = NULL;
static int mark_epoch = 0;

static void extract_rup_hints(int conflict_cidx, int **out_hints, int *out_nhints) {
    mark_epoch++;
    Clause *cc = &clauses[conflict_cidx];
    for (int i = 0; i < cc->len; i++) {
        var_mark[abs(cc->lits[i])] = mark_epoch;
    }
    for (int i = trail_len - 1; i >= 0; i--) {
        int v = abs(trail[i]);
        if (var_mark[v] == mark_epoch && reason[v] >= 0) {
            Clause *rc = &clauses[reason[v]];
            for (int j = 0; j < rc->len; j++) {
                var_mark[abs(rc->lits[j])] = mark_epoch;
            }
        }
    }
    int *hints = (int *)malloc((size_t)(trail_len + 2) * sizeof(int));
    int nh = 0;
    for (int i = 0; i < trail_len; i++) {
        int v = abs(trail[i]);
        if (var_mark[v] == mark_epoch && reason[v] >= 0) {
            hints[nh++] = clauses[reason[v]].id;
        }
    }
    hints[nh++] = clauses[conflict_cidx].id;
    *out_hints = hints;
    *out_nhints = nh;
}

static IntVec unit_clauses;

static int check_rup(const int *lits, int len, int **out_hints, int *out_nhints) {
    reset_prop();
    int conflict = -1;
    for (int i = 0; i < len; i++) {
        if (!enqueue(-lits[i], -1)) {
            *out_hints = NULL;
            *out_nhints = 0;
            return 1;
        }
    }
    for (int i = 0; i < unit_clauses.len; i++) {
        int cidx = unit_clauses.data[i];
        if (!clauses[cidx].active) continue;
        if (clauses[cidx].len == 0) {
            conflict = cidx;
            break;
        }
        int u = clauses[cidx].lits[0];
        int lv = lit_val(u);
        if (lv == -1) {
            conflict = cidx;
            break;
        } else if (lv == 0) {
            enqueue(u, cidx);
        }
    }
    if (conflict < 0) {
        conflict = propagate();
    }
    if (conflict >= 0) {
        extract_rup_hints(conflict, out_hints, out_nhints);
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <input.cnf> <input.drat> <output.lrat>\n", argv[0]);
        return 2;
    }
    FILE *fcnf = fopen(argv[1], "r");
    if (!fcnf) { perror("open cnf"); return 2; }

    int cnf_vars = 0, cnf_clauses = 0;
    char line[65536];
    while (fgets(line, sizeof(line), fcnf)) {
        if (line[0] == 'c') continue;
        if (line[0] == 'p') {
            sscanf(line, "p cnf %d %d", &cnf_vars, &cnf_clauses);
            break;
        }
    }
    max_var = cnf_vars + 64;
    occ = (IntVec *)calloc((size_t)(2 * max_var + 4), sizeof(IntVec));
    val = (int8_t *)calloc((size_t)(max_var + 2), sizeof(int8_t));
    trail = (int *)malloc((size_t)(max_var + 2) * sizeof(int));
    reason = (int *)malloc((size_t)(max_var + 2) * sizeof(int));
    for (int i = 0; i <= max_var; i++) reason[i] = -1;
    var_mark = (int *)calloc((size_t)(max_var + 2), sizeof(int));

    int lits[4096];
    int n = 0;
    int x;
    while (fscanf(fcnf, "%d", &x) == 1) {
        if (x == 0) {
            qsort(lits, (size_t)n, sizeof(int), cmp_int);
            int cidx = add_clause_struct(lits, n, 1);
            ht_insert(cidx);
            if (n <= 1) vec_push(&unit_clauses, cidx);
            n = 0;
        } else {
            lits[n++] = x;
        }
    }
    fclose(fcnf);
    int orig_count = nclauses;
    fprintf(stderr, "[INFO] Loaded CNF: vars=%d clauses=%d\n", cnf_vars, orig_count);

    int fc_cap = 1048576;
    false_cnt = (int *)calloc((size_t)fc_cap, sizeof(int));
    touched = (int *)malloc((size_t)fc_cap * sizeof(int));

    FILE *fdrat = fopen(argv[2], "r");
    if (!fdrat) { perror("open drat"); return 2; }

    int added = 0, deleted = 0;
    int empty_cidx = -1;

    while (fgets(line, sizeof(line), fdrat)) {
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '\0' || *p == '\n' || *p == '\r' || *p == 'c') continue;
        int is_del = 0;
        if (*p == 'd') {
            is_del = 1;
            p++;
        }
        int clen = 0;
        while (*p) {
            while (*p == ' ' || *p == '\t') p++;
            if (*p == '\0' || *p == '\n' || *p == '\r') break;
            int v = (int)strtol(p, &p, 10);
            if (v == 0) break;
            lits[clen++] = v;
        }
        qsort(lits, (size_t)clen, sizeof(int), cmp_int);
        if (is_del) {
            ht_delete_one(lits, clen);
            deleted++;
        } else {
            if (nclauses + 4 >= fc_cap) {
                int new_cap = fc_cap * 2;
                false_cnt = (int *)realloc(false_cnt, (size_t)new_cap * sizeof(int));
                memset(false_cnt + fc_cap, 0, (size_t)(new_cap - fc_cap) * sizeof(int));
                touched = (int *)realloc(touched, (size_t)new_cap * sizeof(int));
                fc_cap = new_cap;
            }
            int *hints = NULL;
            int nhints = 0;
            if (!check_rup(lits, clen, &hints, &nhints)) {
                fprintf(stderr, "[ERR] Non-RUP clause at added=%d (len=%d)\n", added, clen);
                return 3;
            }
            int cidx = add_clause_struct(lits, clen, 0);
            clauses[cidx].hints = hints;
            clauses[cidx].nhints = nhints;
            ht_insert(cidx);
            if (clen <= 1) vec_push(&unit_clauses, cidx);
            added++;
            if (clen == 0) {
                empty_cidx = cidx;
                break;
            }
        }
    }
    fclose(fdrat);

    if (empty_cidx < 0) {
        fprintf(stderr, "[ERR] Proof did not derive empty clause!\n");
        return 4;
    }
    fprintf(stderr, "[OK] Forward RUP verified! added=%d deleted=%d empty_id=%d\n",
            added, deleted, clauses[empty_cidx].id);

    clauses[empty_cidx].core = 1;
    int core_derived = 0, core_orig = 0;
    for (int i = empty_cidx; i >= 0; i--) {
        if (!clauses[i].core) continue;
        if (clauses[i].is_orig) {
            core_orig++;
        } else {
            core_derived++;
            for (int j = 0; j < clauses[i].nhints; j++) {
                int hidx = clauses[i].hints[j] - 1;
                clauses[hidx].core = 1;
            }
        }
    }
    fprintf(stderr, "[OK] Backward core: orig=%d/%d derived=%d/%d\n",
            core_orig, orig_count, core_derived, added);

    int *new_id = (int *)calloc((size_t)nclauses, sizeof(int));
    for (int i = 0; i < orig_count; i++) new_id[i] = i + 1;
    int next_id = orig_count + 1;
    for (int i = orig_count; i <= empty_cidx; i++) {
        if (clauses[i].core) new_id[i] = next_id++;
    }

    FILE *flrat = fopen(argv[3], "w");
    if (!flrat) { perror("open lrat"); return 2; }
    for (int i = orig_count; i <= empty_cidx; i++) {
        if (!clauses[i].core) continue;
        fprintf(flrat, "%d", new_id[i]);
        for (int j = 0; j < clauses[i].len; j++) {
            fprintf(flrat, " %d", clauses[i].lits[j]);
        }
        fprintf(flrat, " 0");
        for (int j = 0; j < clauses[i].nhints; j++) {
            int hidx = clauses[i].hints[j] - 1;
            fprintf(flrat, " %d", new_id[hidx]);
        }
        fprintf(flrat, " 0\n");
    }
    fclose(flrat);
    fprintf(stderr, "[OK] Wrote trimmed LRAT to %s (%d derived steps)\n", argv[3], core_derived);
    return 0;
}
