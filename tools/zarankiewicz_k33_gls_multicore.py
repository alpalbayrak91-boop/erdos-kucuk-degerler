"""Zarankiewicz z(m, n; 3, 3) Multi-Threaded C99 Column-Bitmask GLS-Tabu + Targeted CP-SAT LNS.

Package: COLAB-ZAR-K33-SINIR-20261208 (KONU-4-ONCU-ARGE-VITRIN, gugilokan7)
Zero third-party hard dependencies for verification (pure Python 3 stdlib).
Uses pthreads (-pthread -O3) with column bitmasks and Guided Local Search (GLS) conflict penalties.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

C99_GLS_TABU_SOURCE = r"""#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <stdatomic.h>

static inline uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *st = x;
}

static inline int popcnt32(uint32_t x) {
    return __builtin_popcount(x);
}

static inline int64_t choose3(int c) {
    return (c < 3) ? 0 : (int64_t)c * (c - 1) * (c - 2) / 6;
}

static inline int64_t choose2(int c) {
    return (c < 2) ? 0 : (int64_t)c * (c - 1) / 2;
}

static int64_t count_k33(const uint32_t *rows, int m) {
    int64_t total = 0;
    for (int i = 0; i < m; i++) {
        uint32_t ri = rows[i];
        for (int j = i + 1; j < m; j++) {
            uint32_t rij = ri & rows[j];
            if (popcnt32(rij) < 3) continue;
            for (int k = j + 1; k < m; k++) {
                int c = popcnt32(rij & rows[k]);
                if (c >= 3) total += choose3(c);
            }
        }
    }
    return total;
}

static inline int64_t delta_flip_fast(const uint32_t *rows, const uint32_t *cols, int r, int c) {
    uint32_t bit = 1u << c;
    uint32_t row_r_no_c = rows[r] & ~bit;
    uint32_t cmask = cols[c] & ~(1u << r);
    int col_rows[32];
    int cnt = 0;
    while (cmask) {
        int i = __builtin_ctz(cmask);
        cmask &= cmask - 1;
        col_rows[cnt++] = i;
    }
    int64_t d = 0;
    for (int a = 0; a < cnt; a++) {
        uint32_t common1 = row_r_no_c & rows[col_rows[a]];
        if (popcnt32(common1) < 2) continue;
        for (int b = a + 1; b < cnt; b++) {
            int k = popcnt32(common1 & rows[col_rows[b]]);
            if (k >= 2) d += choose2(k);
        }
    }
    return (rows[r] & bit) ? -d : d;
}

static int count_ones(const uint32_t *rows, int m) {
    int s = 0;
    for (int i = 0; i < m; i++) s += popcnt32(rows[i]);
    return s;
}

static void rebuild_cols(const uint32_t *rows, uint32_t *cols, int m, int n) {
    for (int c = 0; c < n; c++) cols[c] = 0;
    for (int r = 0; r < m; r++) {
        uint32_t mask = rows[r];
        while (mask) {
            int c = __builtin_ctz(mask);
            mask &= mask - 1;
            cols[c] |= (1u << r);
        }
    }
}

static void print_matrix(const uint32_t *rows, int m, int n) {
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            putchar((rows[i] & (1u << j)) ? '1' : '0');
        }
        putchar('\n');
    }
}

static atomic_int g_found_zero = 0;

typedef struct {
    int tid;
    int m, n, target_w, steps, restarts;
    uint64_t base_seed;
    int has_init;
    uint32_t init_rows[32];
    int64_t best_v;
    uint32_t best_rows[32];
} WorkerArgs;

static int64_t run_gls_tabu(uint32_t *rows, int m, int n, int target_w,
                            int max_steps, uint64_t seed, int tabu_tenure,
                            int use_gls, uint32_t *best_rows) {
    uint64_t rng = seed ? seed : 123456789ULL;
    uint32_t cols[32] = {0};
    rebuild_cols(rows, cols, m, n);

    int cur_w = count_ones(rows, m);
    while (cur_w < target_w) {
        int r = (int)(xorshift64(&rng) % (uint64_t)m);
        int c = (int)(xorshift64(&rng) % (uint64_t)n);
        if (!(rows[r] & (1u << c))) {
            rows[r] |= (1u << c);
            cols[c] |= (1u << r);
            cur_w++;
        }
    }
    while (cur_w > target_w) {
        int r = (int)(xorshift64(&rng) % (uint64_t)m);
        int c = (int)(xorshift64(&rng) % (uint64_t)n);
        if (rows[r] & (1u << c)) {
            rows[r] &= ~(1u << c);
            cols[c] &= ~(1u << r);
            cur_w--;
        }
    }

    int64_t cur_v = count_k33(rows, m);
    int64_t best_v = cur_v;
    memcpy(best_rows, rows, (size_t)m * sizeof(uint32_t));
    if (best_v == 0) return 0;

    int tabu[32][32];
    int pen[32][32];
    memset(tabu, 0, sizeof(tabu));
    memset(pen, 0, sizeof(pen));
    uint32_t all_cols = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);

    int last_improve = 0;
    int stag_limit = 5000;

    for (int step = 1; step <= max_steps; step++) {
        if ((step & 1023) == 0 && atomic_load_explicit(&g_found_zero, memory_order_relaxed)) {
            return best_v;
        }

        if (use_gls && cur_v <= 4 && (step & 255) == 0) {
            for (int r = 0; r < m; r++) {
                uint32_t mask = rows[r];
                while (mask) {
                    int c = __builtin_ctz(mask);
                    mask &= mask - 1;
                    if (delta_flip_fast(rows, cols, r, c) < 0) {
                        pen[r][c] += 2;
                    }
                }
            }
            if ((step & 4095) == 0) {
                for (int r = 0; r < m; r++)
                    for (int c = 0; c < n; c++)
                        pen[r][c] >>= 1;
            }
        }

        int best_r1 = -1, best_c1 = -1;
        int64_t best_score1 = (int64_t)1e18;
        int64_t best_d1 = 0;
        int tie1 = 0;

        for (int r = 0; r < m; r++) {
            uint32_t mask = rows[r];
            while (mask) {
                int c = __builtin_ctz(mask);
                mask &= mask - 1;
                int is_tabu = (tabu[r][c] > step);
                int64_t d = delta_flip_fast(rows, cols, r, c);
                if (is_tabu && !(cur_v <= 3 && cur_v + d == 0)) continue;
                int64_t score = use_gls ? (d * 32 - pen[r][c]) : d;
                if (score < best_score1) {
                    best_score1 = score;
                    best_d1 = d;
                    best_r1 = r;
                    best_c1 = c;
                    tie1 = 1;
                } else if (score == best_score1) {
                    tie1++;
                    if ((int)(xorshift64(&rng) % (uint64_t)tie1) == 0) {
                        best_d1 = d;
                        best_r1 = r;
                        best_c1 = c;
                    }
                }
            }
        }
        if (best_r1 < 0) {
            for (int r = 0; r < m; r++) {
                uint32_t mask = rows[r];
                if (mask) {
                    best_r1 = r;
                    best_c1 = __builtin_ctz(mask);
                    best_d1 = delta_flip_fast(rows, cols, best_r1, best_c1);
                    break;
                }
            }
        }

        rows[best_r1] &= ~(1u << best_c1);
        cols[best_c1] &= ~(1u << best_r1);
        cur_v += best_d1;

        int best_r0 = -1, best_c0 = -1;
        int64_t best_score0 = (int64_t)1e18;
        int64_t best_d0 = 0;
        int tie0 = 0;

        for (int r = 0; r < m; r++) {
            uint32_t zmask = (~rows[r]) & all_cols;
            while (zmask) {
                int c = __builtin_ctz(zmask);
                zmask &= zmask - 1;
                if (r == best_r1 && c == best_c1) continue;
                int64_t d = delta_flip_fast(rows, cols, r, c);
                if (cur_v + d == 0) {
                    rows[r] |= (1u << c);
                    cols[c] |= (1u << r);
                    memcpy(best_rows, rows, (size_t)m * sizeof(uint32_t));
                    atomic_store_explicit(&g_found_zero, 1, memory_order_relaxed);
                    return 0;
                }
                if (tabu[r][c] > step) {
                    if (cur_v + d < best_v) {
                        best_score0 = -((int64_t)1e15) + d;
                        best_d0 = d;
                        best_r0 = r;
                        best_c0 = c;
                        tie0 = 1;
                    }
                    continue;
                }
                int64_t score = use_gls ? (d * 32 + pen[r][c]) : d;
                if (score < best_score0) {
                    best_score0 = score;
                    best_d0 = d;
                    best_r0 = r;
                    best_c0 = c;
                    tie0 = 1;
                } else if (score == best_score0) {
                    tie0++;
                    if ((int)(xorshift64(&rng) % (uint64_t)tie0) == 0) {
                        best_d0 = d;
                        best_r0 = r;
                        best_c0 = c;
                    }
                }
            }
        }
        if (best_r0 < 0) {
            best_r0 = best_r1;
            best_c0 = best_c1;
            best_d0 = -best_d1;
        }

        rows[best_r0] |= (1u << best_c0);
        cols[best_c0] |= (1u << best_r0);
        cur_v += best_d0;

        tabu[best_r1][best_c1] = step + tabu_tenure + (int)(xorshift64(&rng) % 7);
        tabu[best_r0][best_c0] = step + tabu_tenure + (int)(xorshift64(&rng) % 7);

        if (cur_v < best_v) {
            best_v = cur_v;
            last_improve = step;
            memcpy(best_rows, rows, (size_t)m * sizeof(uint32_t));
            if (best_v == 0) {
                atomic_store_explicit(&g_found_zero, 1, memory_order_relaxed);
                return 0;
            }
        }

        if (step - last_improve >= stag_limit && best_v > 0) {
            last_improve = step;
            if ((xorshift64(&rng) & 1ULL) == 0) {
                memcpy(rows, best_rows, (size_t)m * sizeof(uint32_t));
                rebuild_cols(rows, cols, m, n);
                cur_v = best_v;
            }
            int kicks = 4 + (int)(xorshift64(&rng) % 9);
            for (int k = 0; k < kicks; k++) {
                int r1, c1, r0, c0;
                do {
                    r1 = (int)(xorshift64(&rng) % (uint64_t)m);
                    c1 = (int)(xorshift64(&rng) % (uint64_t)n);
                } while (!(rows[r1] & (1u << c1)));
                cur_v += delta_flip_fast(rows, cols, r1, c1);
                rows[r1] &= ~(1u << c1);
                cols[c1] &= ~(1u << r1);

                do {
                    r0 = (int)(xorshift64(&rng) % (uint64_t)m);
                    c0 = (int)(xorshift64(&rng) % (uint64_t)n);
                } while (rows[r0] & (1u << c0));
                cur_v += delta_flip_fast(rows, cols, r0, c0);
                rows[r0] |= (1u << c0);
                cols[c0] |= (1u << r0);
            }
        }
    }
    return best_v;
}

static void *worker_fn(void *arg) {
    WorkerArgs *w = (WorkerArgs *)arg;
    w->best_v = (int64_t)1e18;
    for (int rep = 0; rep < w->restarts; rep++) {
        if (atomic_load_explicit(&g_found_zero, memory_order_relaxed)) break;
        uint32_t rows[32] = {0};
        uint32_t best_rows[32] = {0};
        if (w->has_init && (rep % 3 == 0)) {
            memcpy(rows, w->init_rows, (size_t)w->m * sizeof(uint32_t));
        }
        uint64_t seed = w->base_seed + (uint64_t)w->tid * 999983ULL + (uint64_t)rep * 1000003ULL;
        int tenure = 6 + ((rep * 3 + w->tid * 5) % 16);
        int use_gls = ((rep + w->tid) % 2 == 0);
        int64_t v = run_gls_tabu(rows, w->m, w->n, w->target_w, w->steps, seed, tenure, use_gls, best_rows);
        if (v < w->best_v) {
            w->best_v = v;
            memcpy(w->best_rows, best_rows, (size_t)w->m * sizeof(uint32_t));
            if (v == 0) break;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s m n target_w steps [seed] [restarts_per_thread] [threads] [init_file]\n", argv[0]);
        return 1;
    }
    int m = atoi(argv[1]);
    int n = atoi(argv[2]);
    int target_w = atoi(argv[3]);
    int steps = atoi(argv[4]);
    uint64_t base_seed = (argc >= 6) ? strtoull(argv[5], NULL, 10) : 20261208ULL;
    int restarts_per_thread = (argc >= 7) ? atoi(argv[6]) : 16;
    int threads = (argc >= 8) ? atoi(argv[7]) : 2;
    const char *init_file = (argc >= 9) ? argv[8] : NULL;

    uint32_t init_rows[32] = {0};
    int has_init = 0;
    if (init_file && strcmp(init_file, "-") != 0) {
        FILE *f = fopen(init_file, "r");
        if (f) {
            char line[128];
            int r = 0;
            while (r < m && fgets(line, sizeof(line), f)) {
                uint32_t mask = 0;
                int c = 0;
                for (int i = 0; line[i] && c < n; i++) {
                    if (line[i] == '1') { mask |= (1u << c); c++; }
                    else if (line[i] == '0') { c++; }
                }
                if (c > 0) init_rows[r++] = mask;
            }
            fclose(f);
            has_init = 1;
        }
    }

    if (threads < 1) threads = 1;
    if (threads > 16) threads = 16;

    pthread_t th[16];
    WorkerArgs args[16];
    for (int t = 0; t < threads; t++) {
        args[t].tid = t;
        args[t].m = m;
        args[t].n = n;
        args[t].target_w = target_w;
        args[t].steps = steps;
        args[t].restarts = restarts_per_thread;
        args[t].base_seed = base_seed;
        args[t].has_init = has_init;
        memcpy(args[t].init_rows, init_rows, sizeof(init_rows));
        args[t].best_v = (int64_t)1e18;
        pthread_create(&th[t], NULL, worker_fn, &args[t]);
    }

    int64_t global_best = (int64_t)1e18;
    uint32_t global_best_rows[32] = {0};
    for (int t = 0; t < threads; t++) {
        pthread_join(th[t], NULL);
        if (args[t].best_v < global_best) {
            global_best = args[t].best_v;
            memcpy(global_best_rows, args[t].best_rows, (size_t)m * sizeof(uint32_t));
        }
    }

    int64_t verified_v = count_k33(global_best_rows, m);
    int verified_w = count_ones(global_best_rows, m);
    printf("RESULT m=%d n=%d target_w=%d ones=%d k33=%lld\n",
           m, n, target_w, verified_w, (long long)verified_v);
    if (verified_v == 0) {
        printf("WITNESS_START\n");
        print_matrix(global_best_rows, m, n);
        printf("WITNESS_END\n");
    } else {
        printf("NEAR_WITNESS_START\n");
        print_matrix(global_best_rows, m, n);
        printf("NEAR_WITNESS_END\n");
    }
    return 0;
}
"""


def parse_matrix_rows(rows: Sequence[str]) -> List[List[int]]:
    mat = [[int(ch) for ch in line.strip()] for line in rows if line.strip()]
    if not mat:
        raise ValueError("Empty matrix")
    n = len(mat[0])
    for row in mat:
        if len(row) != n or any(v not in (0, 1) for v in row):
            raise ValueError("Matrix must be rectangular 0/1")
    return mat


def transpose_matrix(mat: Sequence[Sequence[int]]) -> List[List[int]]:
    return [list(col) for col in zip(*mat)]


def sha256_rows(rows: Sequence[str]) -> str:
    payload = ("\n".join(line.strip() for line in rows if line.strip()) + "\n").encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def exact_count_k33(mat: Sequence[Sequence[int]]) -> Tuple[int, int]:
    m = len(mat)
    n = len(mat[0])
    masks: List[int] = []
    ones = 0
    for row in mat:
        mask = 0
        for j, v in enumerate(row):
            if v:
                mask |= 1 << j
                ones += 1
        masks.append(mask)
    k33 = 0
    for i in range(m):
        ri = masks[i]
        for j in range(i + 1, m):
            rij = ri & masks[j]
            if rij.bit_count() < 3:
                continue
            for k in range(j + 1, m):
                c = (rij & masks[k]).bit_count()
                if c >= 3:
                    k33 += c * (c - 1) * (c - 2) // 6
    return ones, k33


def verify_matrix_dual_axis(
    rows: Sequence[str],
    expected_m: int,
    expected_n: int,
    expected_ones: int,
    expected_k33: int = 0,
) -> Dict[str, object]:
    mat = parse_matrix_rows(rows)
    if len(mat) != expected_m or len(mat[0]) != expected_n:
        raise AssertionError(f"Dimension mismatch: got {len(mat)}x{len(mat[0])}, expected {expected_m}x{expected_n}")
    ones_r, k33_r = exact_count_k33(mat)
    ones_c, k33_c = exact_count_k33(transpose_matrix(mat))
    if ones_r != ones_c or ones_r != expected_ones:
        raise AssertionError(f"Weight mismatch: row={ones_r}, col={ones_c}, expected={expected_ones}")
    if k33_r != k33_c or k33_r != expected_k33:
        raise AssertionError(f"K33 mismatch: row={k33_r}, col={k33_c}, expected={expected_k33}")
    rdegs = [sum(r) for r in mat]
    cdegs = [sum(col) for col in transpose_matrix(mat)]
    return {
        "m": expected_m,
        "n": expected_n,
        "ones": ones_r,
        "k33_row_triples": k33_r,
        "k33_col_triples": k33_c,
        "row_degree_min_max": [min(rdegs), max(rdegs)],
        "col_degree_min_max": [min(cdegs), max(cdegs)],
        "sha256": sha256_rows(rows),
    }


def run_c99_gls_tabu(
    m: int,
    n: int,
    target_w: int,
    steps: int = 100000,
    seed: int = 20261208,
    restarts_per_thread: int = 4,
    threads: Optional[int] = None,
    init_rows: Optional[Sequence[str]] = None,
) -> Dict[str, object]:
    n_threads = threads if threads is not None else max(1, min(16, os.cpu_count() or 2))
    with tempfile.TemporaryDirectory(prefix=".zar_gls_", dir=os.getcwd()) as tmp:
        tmp_path = Path(tmp)
        c_file = tmp_path / "zar_gls_tabu.c"
        bin_file = tmp_path / "zar_gls_tabu"
        c_file.write_text(C99_GLS_TABU_SOURCE, encoding="utf-8")
        subprocess.check_call(["gcc", "-O3", "-pthread", str(c_file), "-o", str(bin_file)])
        cmd = [
            str(bin_file),
            str(m),
            str(n),
            str(target_w),
            str(steps),
            str(seed),
            str(restarts_per_thread),
            str(n_threads),
        ]
        if init_rows is not None:
            init_file = tmp_path / "init.txt"
            init_file.write_text("\n".join(init_rows) + "\n", encoding="utf-8")
            cmd.append(str(init_file))
        out = subprocess.check_output(cmd, text=True)
        res_line = [line for line in out.splitlines() if line.startswith("RESULT ")][0]
        parts = dict(tok.split("=") for tok in res_line.split()[1:])
        k33 = int(parts["k33"])
        ones = int(parts["ones"])
        if k33 == 0:
            s_idx = out.index("WITNESS_START\n") + len("WITNESS_START\n")
            e_idx = out.index("WITNESS_END")
        else:
            s_idx = out.index("NEAR_WITNESS_START\n") + len("NEAR_WITNESS_START\n")
            e_idx = out.index("NEAR_WITNESS_END")
        rows = [l.strip() for l in out[s_idx:e_idx].splitlines() if l.strip()]
        v = verify_matrix_dual_axis(rows, m, n, ones, expected_k33=k33)
        return {
            "m": m,
            "n": n,
            "target_w": target_w,
            "ones": ones,
            "k33": k33,
            "threads": n_threads,
            "sha256": v["sha256"],
            "rows": rows,
        }


def main() -> int:
    ap = argparse.ArgumentParser(description="Zarankiewicz z(m,n;3,3) Multi-Threaded C99 GLS-Tabu")
    ap.add_argument("--run", nargs=3, type=int, metavar=("M", "N", "W"))
    ap.add_argument("--steps", type=int, default=100000)
    ap.add_argument("--restarts-per-thread", type=int, default=4)
    ap.add_argument("--threads", type=int, default=None)
    ap.add_argument("--seed", type=int, default=20261208)
    args = ap.parse_args()
    if args.run:
        m, n, w = args.run
        res = run_c99_gls_tabu(
            m, n, w,
            steps=args.steps,
            seed=args.seed,
            restarts_per_thread=args.restarts_per_thread,
            threads=args.threads,
        )
        print(json.dumps(res, indent=2))
        return 0
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
