"""Zarankiewicz z(m, n; 3, 3) C99 Bitboard Tabu + OR-Tools CP-SAT Row/Col-Window LNS & Exact Verifier.

Package: ATIL-MATEMATI-12040150 (KONU-4-ONCU-ARGE-VITRIN, gugilokan7)
Zero third-party hard dependencies for verification (pure Python 3 stdlib).
OR-Tools CP-SAT is imported lazily only when LNS optimization is invoked.
Official Colab/API compatible (no Bot/CDP, 0.00 USD).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

C99_TABU_SOURCE = r"""#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

static uint64_t rng_state = 88172645463325252ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}

static inline int popcnt32(uint32_t x) {
    return __builtin_popcount(x);
}

static inline int64_t choose3(int c) {
    if (c < 3) return 0;
    return (int64_t)c * (c - 1) * (c - 2) / 6;
}
static inline int64_t choose2(int c) {
    if (c < 2) return 0;
    return (int64_t)c * (c - 1) / 2;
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

static int64_t delta_flip(const uint32_t *rows, int m, int r, int c) {
    uint32_t bit = 1u << c;
    uint32_t row_r_no_c = rows[r] & ~bit;
    int col_rows[32];
    int cnt = 0;
    for (int i = 0; i < m; i++) {
        if (i != r && (rows[i] & bit)) {
            col_rows[cnt++] = i;
        }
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

static void print_matrix(const uint32_t *rows, int m, int n) {
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            putchar((rows[i] & (1u << j)) ? '1' : '0');
        }
        putchar('\n');
    }
}

static int64_t search_fixed_weight(uint32_t *rows, int m, int n, int target_w,
                                   int max_steps, uint64_t seed, int tabu_tenure,
                                   uint32_t *best_rows) {
    rng_state = seed ? seed : 123456789ULL;
    int cur_w = count_ones(rows, m);
    while (cur_w < target_w) {
        int r = (int)(xorshift64() % (uint64_t)m);
        int c = (int)(xorshift64() % (uint64_t)n);
        if (!(rows[r] & (1u << c))) {
            rows[r] |= (1u << c);
            cur_w++;
        }
    }
    while (cur_w > target_w) {
        int r = (int)(xorshift64() % (uint64_t)m);
        int c = (int)(xorshift64() % (uint64_t)n);
        if (rows[r] & (1u << c)) {
            rows[r] &= ~(1u << c);
            cur_w--;
        }
    }

    int64_t cur_v = count_k33(rows, m);
    int64_t best_v = cur_v;
    memcpy(best_rows, rows, (size_t)m * sizeof(uint32_t));
    if (best_v == 0) return 0;

    int tabu[32][32];
    memset(tabu, 0, sizeof(tabu));

    for (int step = 1; step <= max_steps; step++) {
        int best_r1 = -1, best_c1 = -1;
        int64_t best_d1 = 1e18;
        int tie1 = 0;

        for (int r = 0; r < m; r++) {
            uint32_t mask = rows[r];
            while (mask) {
                int c = __builtin_ctz(mask);
                mask &= mask - 1;
                if (tabu[r][c] > step) continue;
                int64_t d = delta_flip(rows, m, r, c);
                if (d < best_d1) {
                    best_d1 = d;
                    best_r1 = r;
                    best_c1 = c;
                    tie1 = 1;
                } else if (d == best_d1) {
                    tie1++;
                    if ((int)(xorshift64() % (uint64_t)tie1) == 0) {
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
                    best_d1 = delta_flip(rows, m, best_r1, best_c1);
                    break;
                }
            }
        }

        rows[best_r1] &= ~(1u << best_c1);
        cur_v += best_d1;

        int best_r0 = -1, best_c0 = -1;
        int64_t best_d0 = 1e18;
        int tie0 = 0;
        uint32_t all_cols = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);

        for (int r = 0; r < m; r++) {
            uint32_t zmask = (~rows[r]) & all_cols;
            while (zmask) {
                int c = __builtin_ctz(zmask);
                zmask &= zmask - 1;
                if (r == best_r1 && c == best_c1) continue;
                if (tabu[r][c] > step) {
                    int64_t d = delta_flip(rows, m, r, c);
                    if (cur_v + d < best_v) {
                        best_d0 = d;
                        best_r0 = r;
                        best_c0 = c;
                        tie0 = 1;
                    }
                    continue;
                }
                int64_t d = delta_flip(rows, m, r, c);
                if (d < best_d0) {
                    best_d0 = d;
                    best_r0 = r;
                    best_c0 = c;
                    tie0 = 1;
                } else if (d == best_d0) {
                    tie0++;
                    if ((int)(xorshift64() % (uint64_t)tie0) == 0) {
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
        cur_v += best_d0;

        tabu[best_r1][best_c1] = step + tabu_tenure + (int)(xorshift64() % 5);
        tabu[best_r0][best_c0] = step + tabu_tenure + (int)(xorshift64() % 5);

        if (cur_v < best_v) {
            best_v = cur_v;
            memcpy(best_rows, rows, (size_t)m * sizeof(uint32_t));
            if (best_v == 0) return 0;
        }

        if (step % 4000 == 0 && best_v > 0) {
            memcpy(rows, best_rows, (size_t)m * sizeof(uint32_t));
            cur_v = best_v;
            int kicks = 4 + (int)(xorshift64() % 5);
            for (int k = 0; k < kicks; k++) {
                int r1, c1, r0, c0;
                do { r1 = (int)(xorshift64() % (uint64_t)m); c1 = (int)(xorshift64() % (uint64_t)n); } while (!(rows[r1] & (1u << c1)));
                cur_v += delta_flip(rows, m, r1, c1);
                rows[r1] &= ~(1u << c1);
                do { r0 = (int)(xorshift64() % (uint64_t)m); c0 = (int)(xorshift64() % (uint64_t)n); } while (rows[r0] & (1u << c0));
                cur_v += delta_flip(rows, m, r0, c0);
                rows[r0] |= (1u << c0);
            }
        }
    }
    return best_v;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s m n target_w steps [seed] [restarts] [init_file]\n", argv[0]);
        return 1;
    }
    int m = atoi(argv[1]);
    int n = atoi(argv[2]);
    int target_w = atoi(argv[3]);
    int steps = atoi(argv[4]);
    uint64_t base_seed = (argc >= 6) ? strtoull(argv[5], NULL, 10) : 20261205ULL;
    int restarts = (argc >= 7) ? atoi(argv[6]) : 1;
    const char *init_file = (argc >= 8) ? argv[7] : NULL;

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

    int64_t global_best = 1e18;
    uint32_t global_best_rows[32] = {0};

    for (int rep = 0; rep < restarts; rep++) {
        uint32_t rows[32] = {0};
        uint32_t best_rows[32] = {0};
        if (has_init) memcpy(rows, init_rows, (size_t)m * sizeof(uint32_t));
        int64_t v = search_fixed_weight(rows, m, n, target_w, steps,
                                        base_seed + (uint64_t)rep * 1000003ULL,
                                        12 + (rep % 8), best_rows);
        if (v < global_best) {
            global_best = v;
            memcpy(global_best_rows, best_rows, (size_t)m * sizeof(uint32_t));
            if (global_best == 0) break;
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
    """Exact O(m^3) bitmask count of 1s and K_{3,3} submatrices."""
    m = len(mat)
    n = len(mat[0])
    masks: List[int] = []
    ones = 0
    for row in mat:
        if len(row) != n:
            raise ValueError("Non-rectangular matrix")
        mask = 0
        for j, v in enumerate(row):
            if v not in (0, 1):
                raise ValueError("Entries must be 0 or 1")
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


def verify_witness_dual_axis(rows: Sequence[str], expected_m: int, expected_n: int, expected_ones: int) -> Dict[str, object]:
    """Independent dual-axis (row-triple and column-triple) exact K_{3,3} verification."""
    mat = parse_matrix_rows(rows)
    if len(mat) != expected_m or len(mat[0]) != expected_n:
        raise AssertionError(f"Dimension mismatch: got {len(mat)}x{len(mat[0])}, expected {expected_m}x{expected_n}")
    ones_r, k33_r = exact_count_k33(mat)
    ones_c, k33_c = exact_count_k33(transpose_matrix(mat))
    if ones_r != ones_c or ones_r != expected_ones:
        raise AssertionError(f"Weight mismatch: row={ones_r}, col={ones_c}, expected={expected_ones}")
    if k33_r != 0 or k33_c != 0:
        raise AssertionError(f"K_{{3,3}} violation detected: row_triples={k33_r}, col_triples={k33_c}")
    return {
        "m": expected_m,
        "n": expected_n,
        "ones": ones_r,
        "k33_row_triples": k33_r,
        "k33_col_triples": k33_c,
        "sha256": sha256_rows(rows),
    }


def verify_artifact_json(json_path: Path) -> Dict[str, Dict[str, object]]:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    out: Dict[str, Dict[str, object]] = {}
    for key, entry in data["verified_witnesses"].items():
        res = verify_witness_dual_axis(
            entry["rows"],
            int(entry["m"]),
            int(entry["n"]),
            int(entry["ones"]),
        )
        if res["sha256"] != entry["sha256"]:
            raise AssertionError(f"SHA256 mismatch for {key}: {res['sha256']} != {entry['sha256']}")
        out[key] = res
    return out


def cpsat_lns_rows(
    mat: Sequence[Sequence[int]],
    free_rows: Sequence[int],
    time_limit: float = 2.0,
    seed: int = 20261205,
    workers: int = 2,
) -> Tuple[List[List[int]], int, str]:
    """Exact OR-Tools CP-SAT row-window LNS keeping all other rows fixed and forbidding K_{3,3}."""
    from ortools.sat.python import cp_model

    m = len(mat)
    n = len(mat[0])
    free_list = sorted(set(free_rows))
    free_set = set(free_list)
    fixed_rows = [r for r in range(m) if r not in free_set]
    k = len(free_list)

    fixed_masks = {}
    for r in fixed_rows:
        mask = 0
        for c in range(n):
            if mat[r][c]:
                mask |= 1 << c
        fixed_masks[r] = mask

    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"x_{r}_{c}") for r in free_list for c in range(n)}
    for r in free_list:
        for c in range(n):
            model.AddHint(x[(r, c)], int(mat[r][c]))

    for idx1 in range(len(fixed_rows)):
        r1 = fixed_rows[idx1]
        m1 = fixed_masks[r1]
        for idx2 in range(idx1 + 1, len(fixed_rows)):
            r2 = fixed_rows[idx2]
            common = m1 & fixed_masks[r2]
            if common.bit_count() >= 3:
                cols = [c for c in range(n) if (common >> c) & 1]
                for rf in free_list:
                    model.Add(sum(x[(rf, c)] for c in cols) <= 2)

    if k >= 2:
        pair_vars = {}
        for a in range(k):
            fa = free_list[a]
            for b in range(a + 1, k):
                fb = free_list[b]
                for c in range(n):
                    y = model.NewBoolVar(f"y_{fa}_{fb}_{c}")
                    model.Add(y >= x[(fa, c)] + x[(fb, c)] - 1)
                    pair_vars[(fa, fb, c)] = y
                for r1 in fixed_rows:
                    m1 = fixed_masks[r1]
                    if m1.bit_count() >= 3:
                        cols = [c for c in range(n) if (m1 >> c) & 1]
                        model.Add(sum(pair_vars[(fa, fb, c)] for c in cols) <= 2)

    if k >= 3:
        for fa, fb, fc in combinations(free_list, 3):
            z_list = []
            for c in range(n):
                z = model.NewBoolVar(f"z_{fa}_{fb}_{fc}_{c}")
                model.Add(z >= x[(fa, c)] + x[(fb, c)] + x[(fc, c)] - 2)
                z_list.append(z)
            model.Add(sum(z_list) <= 2)

    cur_ones = sum(mat[r][c] for r in free_list for c in range(n))
    model.Maximize(sum(x[(r, c)] for r in free_list for c in range(n)))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        new_ones = int(round(solver.ObjectiveValue()))
        if new_ones > cur_ones:
            new_mat = [list(row) for row in mat]
            for r in free_list:
                for c in range(n):
                    new_mat[r][c] = int(solver.Value(x[(r, c)]))
            return new_mat, new_ones - cur_ones, solver.StatusName(status)
    return [list(row) for row in mat], 0, solver.StatusName(status)


def run_c99_tabu(
    m: int,
    n: int,
    target_w: int,
    steps: int = 35000,
    seed: int = 20261205,
    restarts: int = 4,
    init_rows: Optional[Sequence[str]] = None,
) -> Dict[str, object]:
    """Compile and run the embedded C99 bitboard Tabu solver in a temporary directory."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        c_file = tmp_path / "zar_fast.c"
        bin_file = tmp_path / "zar_fast"
        c_file.write_text(C99_TABU_SOURCE, encoding="utf-8")
        subprocess.check_call(["gcc", "-O3", str(c_file), "-o", str(bin_file)])
        cmd = [str(bin_file), str(m), str(n), str(target_w), str(steps), str(seed), str(restarts)]
        if init_rows is not None:
            init_file = tmp_path / "init.txt"
            init_file.write_text("\n".join(init_rows) + "\n", encoding="utf-8")
            cmd.append(str(init_file))
        out = subprocess.check_output(cmd, text=True)
        res_line = [line for line in out.splitlines() if line.startswith("RESULT ")][0]
        parts = dict(tok.split("=") for tok in res_line.split()[1:])
        k33 = int(parts["k33"])
        ones = int(parts["ones"])
        witness_rows = None
        if k33 == 0:
            s_idx = out.index("WITNESS_START\n") + len("WITNESS_START\n")
            e_idx = out.index("WITNESS_END")
            witness_rows = [l.strip() for l in out[s_idx:e_idx].splitlines() if l.strip()]
            verify_witness_dual_axis(witness_rows, m, n, ones)
        return {"m": m, "n": n, "target_w": target_w, "ones": ones, "k33": k33, "rows": witness_rows}


def main() -> int:
    ap = argparse.ArgumentParser(description="Zarankiewicz z(m,n;3,3) C99 Tabu + CP-SAT LNS & Verifier")
    ap.add_argument("--verify", type=Path, help="Verify all witnesses in an artifact JSON file")
    ap.add_argument("--run-tabu", nargs=3, type=int, metavar=("M", "N", "W"), help="Run C99 Tabu on (M, N, W)")
    ap.add_argument("--steps", type=int, default=35000)
    ap.add_argument("--restarts", type=int, default=4)
    ap.add_argument("--seed", type=int, default=20261205)
    args = ap.parse_args()

    if args.verify:
        res = verify_artifact_json(args.verify)
        print(json.dumps({"verified_count": len(res), "slices": res}, indent=2))
        return 0
    if args.run_tabu:
        m, n, w = args.run_tabu
        res = run_c99_tabu(m, n, w, steps=args.steps, seed=args.seed, restarts=args.restarts)
        print(json.dumps(res, indent=2))
        return 0
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
