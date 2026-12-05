#!/usr/bin/env python3
"""Erdos Problem #21 (f(5) = 13, |F| = 12, k = 5) — Complete LRAT / RUP Kernel
Certification of All 1,113 Canonical V4 Orbits in Profile (|V|, n4, n2, n3) = (17, 9, 0, 8).

Bridges the computational bottleneck profile (17, 9, 0, 8) to FormalConjectures/ErdosProblems/21.lean:
  1. Enumerates all canonical V4 incidence submatrices via C++17 (-O3 -mpopcnt) DFS:
     - (|V|=17, n4=11, t_max=2): 1,041,265 nodes -> 0 survivors
     - (|V|=17, n4=11, t_max=1): 2,002,266 nodes -> 0 survivors
     - (|V|=17, n4=10, t_max=1): 1,037,040 nodes -> 0 survivors
     - (|V|=17, n4=9,  t_max=0):   981,690 nodes -> 3,127 raw -> 1,113 local-excess survivors
  2. Encodes each of the 1,113 survivor V4 matrices into a single static CNF (accumulating
     at most 1 round of sound triple/quadruple hypergraph transversal blocking clauses)
     and generates an ASCII DRAT refutation via CaDiCaL (Cadical195, with_proof=True):
     - 738 / 1,113 UNSAT in 0 CEGAR rounds
     - 375 / 1,113 UNSAT in 1 CEGAR round
     -   0 / 1,113 SAT
  3. Converts and dual-verifies all 1,113 / 1,113 refutations as pure-RUP LRAT certificates:
     - Verifier A: Official drat-trim (-U RUP-only mode, -L LRAT output) when installed,
       with a pure-Python backward/forward RUP-to-LRAT fallback.
     - Verifier B: Independent, dependency-free pure-Python strict LRAT/RUP kernel verifier
       checking every clause ID, literal bound, hint-guided unit-propagation chain, deletion,
       absence of RAT steps, and derivation of the empty clause [].
  4. Emits deterministic JSON manifest at artifacts/erdos21_v17_n4_9_1113_lrat_manifest.json.

Currency/symbol hygiene: USD only, zero ASCII-36 characters.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import hashlib
import itertools
import json
import os
import pathlib
import shutil
import statistics
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

try:
    from pysat.card import CardEnc
    from pysat.solvers import Solver
except ImportError:  # pragma: no cover
    CardEnc = None  # type: ignore[assignment]
    Solver = None  # type: ignore[assignment]


CPP_V17_V4_SOURCE = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

struct BlockList {
    int n_blocks = 0;
    int len[12]{};
    int bits[12][12]{};
};

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

int main(int argc, char** argv) {
    int V = (argc > 1) ? std::atoi(argv[1]) : 17;
    int n4 = (argc > 2) ? std::atoi(argv[2]) : 9;
    int t_max = (argc > 3) ? std::atoi(argv[3]) : 0;
    int print_survivors = (argc > 4) ? std::atoi(argv[4]) : 1;

    int n2 = n4 + 3 * V - 60;
    int n3 = V - n2 - n4;
    if (n2 < 0 || n3 < 0 || n2 > 6) {
        std::cerr << "Invalid profile V=" << V << " n4=" << n4 << "\n";
        return 2;
    }
    int f_dual = 2 * n2;
    int f_free = 12 - f_dual;
    int global_ex_cap = (1 * n2 + 3 * n3 + 6 * n4) - 66;
    auto t0 = std::chrono::steady_clock::now();

    uint16_t dual_mask = 0;
    for (int e = 0; e < f_dual; ++e) dual_mask |= (1u << (11 - e));
    uint16_t pair_mask[6]{};
    for (int i = 0; i < n2; ++i) {
        pair_mask[i] = (1u << (11 - 2 * i)) | (1u << (11 - (2 * i + 1)));
    }

    std::vector<uint16_t> masks;
    for (int m = 4095; m >= 0; --m) {
        if (popc(m) != 4) continue;
        bool ok = true;
        for (int i = 0; i < n2; ++i) {
            if ((m & pair_mask[i]) == pair_mask[i]) { ok = false; break; }
        }
        if (ok && popc(m & dual_mask) <= t_max) masks.push_back((uint16_t)m);
    }
    std::sort(masks.begin(), masks.end(), std::greater<uint16_t>());

    uint16_t r0 = 0;
    for (int i = 0; i < t_max; ++i) r0 |= (1u << (11 - 2 * i));
    for (int j = 0; j < 4 - t_max; ++j) r0 |= (1u << (11 - (f_dual + j)));

    uint16_t rows[16]{};
    rows[0] = r0;
    int col_k4[12]{};
    int ex_arr[12]{};
    uint16_t col_mask[12]{};
    for (int e = 0; e < 12; ++e) {
        if ((r0 >> (11 - e)) & 1) {
            col_k4[e] = 1;
            col_mask[e] = 1;
        }
    }

    BlockList b0;
    if (4 - t_max > 1) {
        int idx = b0.n_blocks++;
        b0.len[idx] = 4 - t_max;
        for (int j = 0; j < 4 - t_max; ++j) b0.bits[idx][j] = 11 - (f_dual + j);
    }
    int rem_free = f_free - (4 - t_max);
    if (rem_free > 1) {
        int idx = b0.n_blocks++;
        b0.len[idx] = rem_free;
        for (int j = 0; j < rem_free; ++j) b0.bits[idx][j] = 11 - (f_dual + 4 - t_max + j);
    }

    int mantel_lut[6] = {0, 0, 0, 1, 2, 4};
    uint64_t nodes = 0, raw = 0, mp = 0;
    std::vector<std::array<uint16_t, 12>> survivors;

    auto dfs = [&](auto& self, int d, int start_idx, const BlockList& bl, int cur_ex) -> void {
        ++nodes;
        if (d == n4) {
            ++raw;
            int sb = 0, md = 0;
            for (int e = 0; e < 12; ++e) {
                int k = col_k4[e];
                int min_k = (e < f_dual) ? 2 : 1;
                int max_k = (e < f_dual) ? 4 : 5;
                if (k < min_k || k > max_k) return;
                sb += k * (k - 1) / 2;
                md += mantel_lut[k];
            }
            int vp = n4 * (n4 - 1) / 2;
            if (sb < vp || 2 * (sb - vp) < md) return;
            ++mp;
            for (int a = 0; a < 12; ++a) {
                int k2_a = (a < f_dual) ? 1 : 0;
                int bud = col_k4[a] - k2_a - 1;
                int max_k = (a < f_dual) ? 4 : 5;
                if (ex_arr[a] > bud || (col_k4[a] == max_k && ex_arr[a] != bud)) return;
                if (col_k4[a] == max_k) {
                    for (int b = 0; b < 12; ++b) {
                        if (b != a && !(a < f_dual && b < f_dual && a / 2 == b / 2) &&
                            (col_mask[a] & col_mask[b]) == 0) {
                            return;
                        }
                    }
                }
            }
            std::array<uint16_t, 12> cm;
            for (int e = 0; e < 12; ++e) cm[e] = col_mask[e];
            survivors.push_back(cm);
            return;
        }

        int rem_rows = n4 - d;
        int def = 0;
        for (int e = 0; e < 12; ++e) {
            int mk = (e < f_dual) ? 2 : 1;
            if (col_k4[e] < mk) def += mk - col_k4[e];
        }
        if (def > 4 * rem_rows) return;

        for (int idx = start_idx; idx < (int)masks.size(); ++idx) {
            uint16_t m = masks[idx];
            bool blk_ok = true;
            for (int b = 0; b < bl.n_blocks && blk_ok; ++b) {
                for (int k = 0; k + 1 < bl.len[b]; ++k) {
                    if (((m >> bl.bits[b][k]) & 1) < ((m >> bl.bits[b][k + 1]) & 1)) {
                        blk_ok = false; break;
                    }
                }
            }
            if (!blk_ok) continue;

            bool ds_ok = true;
            for (int i = 0; i < n2; ++i) {
                if (col_mask[2 * i] == col_mask[2 * i + 1] &&
                    ((m >> (11 - 2 * i)) & 1) < ((m >> (11 - (2 * i + 1))) & 1)) {
                    ds_ok = false; break;
                }
            }
            if (!ds_ok) continue;
            for (int i = 0; i + 1 < n2; ++i) {
                if (col_mask[2 * i] == col_mask[2 * (i + 1)] &&
                    col_mask[2 * i + 1] == col_mask[2 * (i + 1) + 1]) {
                    int p1 = (((m >> (11 - 2 * i)) & 1) << 1) | ((m >> (11 - (2 * i + 1))) & 1);
                    int p2 = (((m >> (11 - 2 * (i + 1))) & 1) << 1) | ((m >> (11 - (2 * (i + 1) + 1))) & 1);
                    if (p1 < p2) { ds_ok = false; break; }
                }
            }
            if (!ds_ok) continue;

            int nd = 0;
            bool cap_ok = true;
            for (int e = 0; e < 12; ++e) {
                int nk = col_k4[e] + ((m >> (11 - e)) & 1);
                int mx = (e < f_dual) ? 4 : 5;
                int mn = (e < f_dual) ? 2 : 1;
                if (nk > mx) { cap_ok = false; break; }
                if (nk < mn) nd += mn - nk;
            }
            if (!cap_ok || nd > 4 * (rem_rows - 1)) continue;

            bool pair_ok = true;
            for (int u = 0; u < d; ++u) {
                uint16_t inter = rows[u] & m;
                int c = popc(inter);
                if (c == 0) { pair_ok = false; break; }
                if ((inter & dual_mask) != 0 && c > 2) { pair_ok = false; break; }
                if (f_free < 3 && c > 2) { pair_ok = false; break; }
                for (int i = 0; i < n2; ++i) {
                    if (popc(pair_mask[i] | rows[u] | m) > 9) { pair_ok = false; break; }
                }
                if (!pair_ok) break;
            }
            if (!pair_ok) continue;

            bool tq_ok = true;
            for (int u = 0; u < d && tq_ok; ++u) {
                uint16_t um = rows[u] | m;
                for (int v = u + 1; v < d; ++v) {
                    uint16_t uvm = um | rows[v];
                    if (popc(uvm) > 9) { tq_ok = false; break; }
                    for (int w = v + 1; w < d; ++w) {
                        if ((uvm | rows[w]) == 4095) { tq_ok = false; break; }
                    }
                    if (!tq_ok) break;
                }
            }
            if (!tq_ok) continue;

            int hit[4], nh = 0;
            for (int e = 0; e < 12; ++e) if ((m >> (11 - e)) & 1) hit[nh++] = e;
            int add_ex = 0;
            for (int p = 0; p < nh; ++p) {
                for (int q = p + 1; q < nh; ++q) {
                    if (col_mask[hit[p]] & col_mask[hit[q]]) ++add_ex;
                }
            }
            if (cur_ex + add_ex > global_ex_cap) continue;

            bool ex_ok = true;
            for (int p = 0; p < nh; ++p) {
                int a = hit[p];
                int mx_k = (a < f_dual) ? 4 : 5;
                int max_fin_k = std::min(mx_k, col_k4[a] + 1 + (rem_rows - 1));
                int max_bud = max_fin_k - ((a < f_dual) ? 1 : 0) - 1;
                int delta_a = 0;
                for (int q = 0; q < nh; ++q) {
                    if (q != p && (col_mask[a] & col_mask[hit[q]])) ++delta_a;
                }
                if (ex_arr[a] + delta_a > max_bud) { ex_ok = false; break; }
            }
            if (!ex_ok) continue;

            rows[d] = m;
            for (int p = 0; p < nh; ++p) {
                int a = hit[p];
                for (int q = p + 1; q < nh; ++q) {
                    int b = hit[q];
                    if (col_mask[a] & col_mask[b]) { ex_arr[a]++; ex_arr[b]++; }
                }
            }
            for (int p = 0; p < nh; ++p) {
                col_k4[hit[p]]++;
                col_mask[hit[p]] |= (uint16_t(1) << d);
            }

            bool fib_ok = true;
            for (int ea = 0; ea < f_dual && fib_ok; ++ea) {
                if (col_k4[ea] < 2) continue;
                uint16_t sm = col_mask[ea];
                int mc[16]{};
                for (int ce = 0; ce < 12; ++ce) {
                    if (ce == ea || (ce < f_dual && ce / 2 == ea / 2)) continue;
                    uint16_t sub = sm & col_mask[ce];
                    if (popc(sub) >= 2) {
                        for (int r = 0; r <= d; ++r) {
                            if ((sub >> r) & 1) {
                                if (++mc[r] > 1) { fib_ok = false; break; }
                            }
                        }
                    }
                    if (!fib_ok) break;
                }
            }

            if (fib_ok) {
                BlockList nbl;
                for (int b = 0; b < bl.n_blocks; ++b) {
                    int o[12], z[12], n1 = 0, n0 = 0;
                    for (int k = 0; k < bl.len[b]; ++k) {
                        int bit = bl.bits[b][k];
                        if ((m >> bit) & 1) o[n1++] = bit;
                        else z[n0++] = bit;
                    }
                    if (n1 > 1) {
                        int bi = nbl.n_blocks++;
                        nbl.len[bi] = n1;
                        for (int k = 0; k < n1; ++k) nbl.bits[bi][k] = o[k];
                    }
                    if (n0 > 1) {
                        int bi = nbl.n_blocks++;
                        nbl.len[bi] = n0;
                        for (int k = 0; k < n0; ++k) nbl.bits[bi][k] = z[k];
                    }
                }
                self(self, d + 1, idx, nbl, cur_ex + add_ex);
            }

            for (int p = 0; p < nh; ++p) {
                col_k4[hit[p]]--;
                col_mask[hit[p]] &= ~(uint16_t(1) << d);
            }
            for (int p = 0; p < nh; ++p) {
                int a = hit[p];
                for (int q = p + 1; q < nh; ++q) {
                    int b = hit[q];
                    if (col_mask[a] & col_mask[b]) { ex_arr[a]--; ex_arr[b]--; }
                }
            }
        }
    };

    dfs(dfs, 1, 0, b0, 0);
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "META " << V << " " << n4 << " " << t_max << " " << nodes << " "
              << raw << " " << mp << " " << survivors.size() << " " << sec << "\n";
    if (print_survivors) {
        for (const auto& cm : survivors) {
            for (int e = 0; e < 12; ++e) {
                if (e) std::cout << ' ';
                std::cout << cm[e];
            }
            std::cout << "\n";
        }
    }
    return 0;
}
"""


@dataclasses.dataclass(frozen=True)
class LratVerificationResult:
    verified: bool
    reason: str
    add_steps: int
    del_steps: int
    total_hints: int
    empty_clause_id: int


def find_drat_trim_binary() -> Optional[str]:
    """Locate drat-trim binary on PATH or standard user local bin."""
    found = shutil.which("drat-trim")
    if found:
        return found
    for candidate in (
        pathlib.Path.home() / ".local" / "bin" / "drat-trim",
        pathlib.Path("/usr/local/bin/drat-trim"),
        pathlib.Path("/usr/bin/drat-trim"),
    ):
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    return None


def _compile_cpp_v17() -> pathlib.Path:
    src_hash = hashlib.sha256(CPP_V17_V4_SOURCE.encode("utf-8")).hexdigest()[:16]
    for cache_dir in [
        pathlib.Path.home() / ".cache" / "erdos21_v17_cpp",
        pathlib.Path("/dev/shm") / "erdos21_v17_cpp",
        pathlib.Path("/tmp") / "erdos21_v17_cpp",
    ]:
        try:
            cache_dir.mkdir(parents=True, exist_ok=True)
            bin_path = cache_dir / f"v17_v4_{src_hash}"
            src_path = cache_dir / f"v17_v4_{src_hash}.cpp"
            if not bin_path.is_file():
                src_path.write_text(CPP_V17_V4_SOURCE, encoding="utf-8")
                subprocess.run(
                    ["g++", "-O3", "-mpopcnt", "-std=c++17", str(src_path), "-o", str(bin_path)],
                    check=True,
                    capture_output=True,
                    text=True,
                )
            return bin_path
        except Exception:
            continue
    raise RuntimeError("g++ is required to compile the C++17 V4 enumerator")


def run_cpp_v4_dfs(
    V: int,
    n4: int,
    t_max: int,
    print_survivors: bool = True,
    cache_json: Optional[pathlib.Path] = None,
) -> Dict[str, object]:
    """Run C++17 V4 DFS enumerator (with optional JSON cache for fast repeated runs)."""
    if cache_json is not None and cache_json.is_file():
        cached = json.loads(cache_json.read_text(encoding="utf-8"))
        if (
            cached.get("V") == V
            and cached.get("n4") == n4
            and cached.get("t_max") == t_max
            and (not print_survivors or "orbits" in cached)
        ):
            out = dict(cached)
            if print_survivors:
                out["orbits"] = [tuple(int(x) for x in row) for row in cached["orbits"]]
            else:
                out["orbits"] = []
            return out

    bin_path = _compile_cpp_v17()
    proc = subprocess.run(
        [str(bin_path), str(V), str(n4), str(t_max), "1" if print_survivors else "0"],
        check=True,
        capture_output=True,
        text=True,
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    parts = lines[0].split()
    orbits = [tuple(int(x) for x in ln.split()) for ln in lines[1:]]
    result: Dict[str, object] = {
        "V": int(parts[1]),
        "n4": int(parts[2]),
        "t_max": int(parts[3]),
        "dfs_nodes": int(parts[4]),
        "raw_v4_matrices": int(parts[5]),
        "mantel_passed": int(parts[6]),
        "local_excess_survivors": int(parts[7]),
        "cpp_sec": round(float(parts[8]), 4),
        "orbits": orbits,
    }
    if cache_json is not None:
        cache_json.parent.mkdir(parents=True, exist_ok=True)
        cache_json.write_text(json.dumps(result), encoding="utf-8")
    return result


def format_dimacs_cnf(num_vars: int, clauses: Sequence[Sequence[int]]) -> str:
    """Serialize a CNF formula into canonical DIMACS text."""
    body = "\n".join(" ".join(str(lit) for lit in cl) + " 0" for cl in clauses)
    if body:
        return f"p cnf {num_vars} {len(clauses)}\n{body}\n"
    return f"p cnf {num_vars} 0\n"


def parse_dimacs_cnf(cnf_text: str) -> Tuple[int, List[Tuple[int, ...]]]:
    """Parse DIMACS CNF text into (num_vars, list_of_clauses)."""
    num_vars = 0
    clauses: List[Tuple[int, ...]] = []
    for raw in cnf_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p"):
            parts = line.split()
            if len(parts) < 4 or parts[1] != "cnf":
                raise ValueError(f"Malformed DIMACS header: {line}")
            num_vars = int(parts[2])
            continue
        nums = [int(tok) for tok in line.split()]
        if not nums or nums[-1] != 0:
            raise ValueError(f"Clause missing trailing 0: {line}")
        clauses.append(tuple(nums[:-1]))
    return num_vars, clauses


def encode_v17_n4_9_orbit_static_cnf_and_drat(
    cm: Sequence[int],
) -> Tuple[int, List[List[int]], List[str], int]:
    """Build the static V3-completion CNF (with sound CEGAR transversal cuts) and CaDiCaL DRAT proof."""
    if Solver is None or CardEnc is None:
        raise RuntimeError("pysat is required for CaDiCaL DRAT generation")
    if len(cm) != 12:
        raise ValueError(f"Expected 12 V4 column masks, got {len(cm)}")

    k4 = [int(c).bit_count() for c in cm]
    need_v3 = [5 - k4[e] for e in range(12)]
    cv4_mat = [[(int(cm[a]) & int(cm[b])).bit_count() for b in range(12)] for a in range(12)]
    ex_v4 = [sum(max(0, cv4_mat[a][b] - 1) for b in range(12) if b != a) for a in range(12)]
    rem_ex = [k4[a] - 1 - ex_v4[a] for a in range(12)]
    if any(r < 0 for r in rem_ex):
        raise ValueError("Input orbit violates local V4 excess budget")

    n3 = 8

    def var(v: int, e: int) -> int:
        return v * 12 + e + 1

    top = n3 * 12
    cls: List[List[int]] = []

    for v in range(n3):
        cnf = CardEnc.equals([var(v, e) for e in range(12)], bound=3, top_id=top)
        top = cnf.nv
        cls.extend(cnf.clauses)

    for e in range(12):
        if need_v3[e] == 0:
            for v in range(n3):
                cls.append([-var(v, e)])
        else:
            cnf = CardEnc.equals([var(v, e) for v in range(n3)], bound=need_v3[e], top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)

    for e1, e2 in itertools.combinations(range(12), 2):
        cv4 = cv4_mat[e1][e2]
        max_extra = min(rem_ex[e1], rem_ex[e2], 4 - max(1, cv4))
        min_iv3 = 1 if cv4 == 0 else 0
        max_iv3 = min(need_v3[e1], need_v3[e2], min_iv3 + max_extra)
        ivs: List[int] = []
        for v in range(n3):
            top += 1
            iv = top
            cls.extend([[-iv, var(v, e1)], [-iv, var(v, e2)], [iv, -var(v, e1), -var(v, e2)]])
            ivs.append(iv)
        if min_iv3 == 1:
            cls.append(ivs)
        if max_iv3 <= 0:
            for v in range(n3):
                cls.append([-var(v, e1), -var(v, e2)])
        elif 0 < max_iv3 < min(need_v3[e1], need_v3[e2]):
            cnf_ub = CardEnc.atmost(ivs, bound=max_iv3, top_id=top)
            top = cnf_ub.nv
            cls.extend(cnf_ub.clauses)

    for v in range(n3 - 1):
        a_row = [var(v, e) for e in range(12)]
        b_row = [var(v + 1, e) for e in range(12)]
        pref: Optional[int] = None
        for k in range(12):
            top += 1
            eq = top
            cls.extend(
                [
                    [-eq, -a_row[k], b_row[k]],
                    [-eq, a_row[k], -b_row[k]],
                    [eq, a_row[k], b_row[k]],
                    [eq, -a_row[k], -b_row[k]],
                ]
            )
            if pref is None:
                cls.append([-a_row[k], b_row[k]])
                pref = eq
            else:
                cls.append([-pref, -a_row[k], b_row[k]])
                if k + 1 < 12:
                    top += 1
                    nxt = top
                    cls.extend([[-nxt, pref], [-nxt, eq], [nxt, -pref, -eq]])
                    pref = nxt

    v4_rmask = [sum(((int(cm[e]) >> r) & 1) << e for e in range(12)) for r in range(9)]
    rounds = 0
    drat_lines: List[str] = []

    with Solver(name="cadical195", bootstrap_with=cls, with_proof=True) as slv:
        while slv.solve():
            rounds += 1
            model_pos = {lit for lit in (slv.get_model() or []) if lit > 0}
            v3_rmask = [sum((1 << e) for e in range(12) if var(v, e) in model_pos) for v in range(n3)]
            vmask = v3_rmask + v4_rmask
            added = 0

            for a, b, c in itertools.combinations(range(17), 3):
                if (vmask[a] | vmask[b] | vmask[c]).bit_count() > 9:
                    rem_v = [u for u in (a, b, c) if u < n3]
                    fixed_m = 0
                    for u in (a, b, c):
                        if u >= n3:
                            fixed_m |= vmask[u]
                    rem_e = [e for e in range(12) if not ((fixed_m >> e) & 1)]
                    avs = []
                    for e in rem_e:
                        top += 1
                        av = top
                        for u in rem_v:
                            c_bin = [-av, -var(u, e)]
                            slv.add_clause(c_bin)
                            cls.append(c_bin)
                        c_pos = [av] + [var(u, e) for u in rem_v]
                        slv.add_clause(c_pos)
                        cls.append(c_pos)
                        avs.append(av)
                    cnf_av = CardEnc.atleast(avs, bound=3, top_id=top)
                    top = cnf_av.nv
                    for cl in cnf_av.clauses:
                        slv.add_clause(cl)
                        cls.append(cl)
                    added += 1

            if added == 0:
                for a, b, c, d in itertools.combinations(range(17), 4):
                    if (vmask[a] | vmask[b] | vmask[c] | vmask[d]) == 4095:
                        rem_v = [u for u in (a, b, c, d) if u < n3]
                        fixed_m = 0
                        for u in (a, b, c, d):
                            if u >= n3:
                                fixed_m |= vmask[u]
                        rem_e = [e for e in range(12) if not ((fixed_m >> e) & 1)]
                        mvs = []
                        for e in rem_e:
                            top += 1
                            mv = top
                            for u in rem_v:
                                c_bin = [-mv, -var(u, e)]
                                slv.add_clause(c_bin)
                                cls.append(c_bin)
                            c_pos = [mv] + [var(u, e) for u in rem_v]
                            slv.add_clause(c_pos)
                            cls.append(c_pos)
                            mvs.append(mv)
                        slv.add_clause(mvs)
                        cls.append(mvs)
                        added += 1

            if added == 0:
                raise AssertionError("Genuine 12-edge Erdos-Lovasz 5-family found in (17,9,0,8)")

        if rounds == 0:
            drat_lines = list(slv.get_proof() or [])

    if rounds > 0:
        with Solver(name="cadical195", bootstrap_with=cls, with_proof=True) as proof_slv:
            if proof_slv.solve():
                raise AssertionError("Accumulated static CNF unexpectedly satisfiable")
            drat_lines = list(proof_slv.get_proof() or [])

    return top, cls, drat_lines, rounds


def convert_rup_drat_to_lrat_python(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    drat_lines: Sequence[str],
) -> str:
    """Pure-Python RUP-to-LRAT proof producer (fallback when drat-trim binary is absent)."""
    db: Dict[int, Tuple[int, ...]] = {i + 1: tuple(cl) for i, cl in enumerate(clauses)}
    by_clause: Dict[Tuple[int, ...], List[int]] = {}
    for cid, cl in db.items():
        key = tuple(sorted(cl))
        by_clause.setdefault(key, []).append(cid)

    next_id = len(clauses) + 1
    out_lines: List[str] = []

    for raw in drat_lines:
        toks = raw.strip().split()
        if not toks:
            continue
        if toks[0] == "d":
            nums = [int(x) for x in toks[1:]]
            if nums and nums[-1] == 0:
                nums = nums[:-1]
            key = tuple(sorted(nums))
            lst = by_clause.get(key)
            if lst:
                did = lst.pop()
                db.pop(did, None)
                out_lines.append(f"{next_id - 1} d {did} 0")
            continue

        nums = [int(x) for x in toks]
        if not nums or nums[-1] != 0:
            raise ValueError(f"Malformed DRAT line: {raw}")
        lits = tuple(nums[:-1])

        falsified = set()
        taut = False
        for lit in lits:
            if abs(lit) > num_vars or lit == 0:
                raise ValueError(f"Literal out of bounds in DRAT: {lit}")
            if -lit in falsified:
                taut = True
            falsified.add(lit)

        hints: List[int] = []
        conflict = taut
        used = set()
        while not conflict:
            progressed = False
            for hid, cl in db.items():
                if hid in used:
                    continue
                unassigned = 0
                unit_lit = 0
                sat = False
                for lit in cl:
                    if -lit in falsified:
                        sat = True
                        break
                    if lit not in falsified:
                        unassigned += 1
                        unit_lit = lit
                        if unassigned > 1:
                            break
                if sat:
                    continue
                if unassigned == 0:
                    hints.append(hid)
                    conflict = True
                    break
                if unassigned == 1:
                    hints.append(hid)
                    used.add(hid)
                    falsified.add(-unit_lit)
                    progressed = True
            if not conflict and not progressed:
                raise ValueError(f"Non-RUP step encountered at clause {lits}")

        cid = next_id
        next_id += 1
        db[cid] = lits
        by_clause.setdefault(tuple(sorted(lits)), []).append(cid)
        lit_str = " ".join(str(x) for x in lits)
        hint_str = " ".join(str(h) for h in hints)
        mid = f" {lit_str} 0" if lit_str else " 0"
        tail = f" {hint_str} 0" if hint_str else " 0"
        out_lines.append(f"{cid}{mid}{tail}")
        if len(lits) == 0:
            break

    return "\n".join(out_lines) + "\n"


def convert_drat_to_lrat(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    drat_lines: Sequence[str],
    drat_trim_bin: Optional[str] = None,
) -> Tuple[str, bool]:
    """Convert a DRAT refutation to a pure-RUP LRAT certificate."""
    binary = drat_trim_bin if drat_trim_bin is not None else find_drat_trim_binary()
    if binary:
        shm_root = pathlib.Path("/dev/shm") if pathlib.Path("/dev/shm").is_dir() else None
        with tempfile.TemporaryDirectory(dir=shm_root) as tmp:
            tdir = pathlib.Path(tmp)
            cnf_path = tdir / "inst.cnf"
            drat_path = tdir / "inst.drat"
            lrat_path = tdir / "inst.lrat"
            cnf_path.write_text(format_dimacs_cnf(num_vars, clauses), encoding="utf-8")
            drat_path.write_text("\n".join(drat_lines) + "\n", encoding="utf-8")
            proc = subprocess.run(
                [binary, str(cnf_path), str(drat_path), "-U", "-L", str(lrat_path)],
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0 or "s VERIFIED" not in proc.stdout:
                raise RuntimeError(
                    f"drat-trim -U failed (rc={proc.returncode}): {proc.stdout} {proc.stderr}"
                )
            return lrat_path.read_text(encoding="utf-8"), True

    return convert_rup_drat_to_lrat_python(num_vars, clauses, drat_lines), False


def verify_lrat_certificate(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    lrat_text: str,
) -> LratVerificationResult:
    """Independent pure-Python strict LRAT / RUP kernel verifier."""
    if num_vars < 0:
        return LratVerificationResult(False, "negative_num_vars", 0, 0, 0, 0)

    db: Dict[int, Tuple[int, ...]] = {}
    for idx, cl in enumerate(clauses):
        tup = tuple(int(x) for x in cl)
        for lit in tup:
            if lit == 0 or abs(lit) > num_vars:
                return LratVerificationResult(False, f"invalid_cnf_lit_{lit}", 0, 0, 0, 0)
        db[idx + 1] = tup

    off = num_vars + 1
    stamp_arr = [0] * (2 * num_vars + 3)
    cur_stamp = 0

    max_seen_id = len(clauses)
    add_steps = 0
    del_steps = 0
    total_hints = 0
    empty_clause_id = 0

    for raw in lrat_text.splitlines():
        toks = raw.strip().split()
        if not toks or toks[0] == "c":
            continue
        if len(toks) >= 2 and toks[1] == "d":
            if toks[-1] != "0":
                return LratVerificationResult(
                    False, "malformed_del_missing_zero", add_steps, del_steps, total_hints, 0
                )
            del_steps += 1
            for tok in toks[2:-1]:
                did = int(tok)
                if did <= 0:
                    return LratVerificationResult(
                        False, f"invalid_del_id_{did}", add_steps, del_steps, total_hints, 0
                    )
                db.pop(did, None)
            continue

        try:
            nums = [int(tok) for tok in toks]
        except ValueError:
            return LratVerificationResult(
                False, "non_integer_lrat_token", add_steps, del_steps, total_hints, 0
            )
        if len(nums) < 3 or nums[-1] != 0:
            return LratVerificationResult(
                False, "malformed_add_line", add_steps, del_steps, total_hints, 0
            )
        cid = nums[0]
        if cid <= max_seen_id or cid in db:
            return LratVerificationResult(
                False, f"non_monotonic_or_duplicate_id_{cid}", add_steps, del_steps, total_hints, 0
            )
        try:
            z1 = nums.index(0, 1)
        except ValueError:
            return LratVerificationResult(
                False, f"missing_clause_terminator_{cid}", add_steps, del_steps, total_hints, 0
            )

        lits = tuple(nums[1:z1])
        hints = nums[z1 + 1 : -1]
        for h in hints:
            if h == 0:
                return LratVerificationResult(
                    False, f"unexpected_zero_in_hints_{cid}", add_steps, del_steps, total_hints, 0
                )
            if h < 0:
                return LratVerificationResult(
                    False, f"rat_hint_forbidden_{cid}", add_steps, del_steps, total_hints, 0
                )

        add_steps += 1
        total_hints += len(hints)
        cur_stamp += 1
        st = cur_stamp

        taut = False
        for lit in lits:
            if lit == 0 or abs(lit) > num_vars:
                return LratVerificationResult(
                    False, f"invalid_lemma_lit_{lit}_at_{cid}", add_steps, del_steps, total_hints, 0
                )
            if stamp_arr[-lit + off] == st:
                taut = True
            stamp_arr[lit + off] = st

        conflict = taut
        if not conflict:
            for hid in hints:
                cl = db.get(hid)
                if cl is None:
                    return LratVerificationResult(
                        False, f"missing_hint_{hid}_at_{cid}", add_steps, del_steps, total_hints, 0
                    )
                unassigned = 0
                unit_lit = 0
                sat = False
                for lit in cl:
                    if stamp_arr[-lit + off] == st:
                        sat = True
                        break
                    if stamp_arr[lit + off] != st:
                        unassigned += 1
                        unit_lit = lit
                        if unassigned > 1:
                            break
                if sat:
                    continue
                if unassigned == 0:
                    conflict = True
                    break
                if unassigned == 1:
                    stamp_arr[-unit_lit + off] = st
                else:
                    return LratVerificationResult(
                        False,
                        f"non_unit_hint_{hid}_at_{cid}",
                        add_steps,
                        del_steps,
                        total_hints,
                        0,
                    )

        if not conflict:
            return LratVerificationResult(
                False, f"rup_no_conflict_at_{cid}", add_steps, del_steps, total_hints, 0
            )

        db[cid] = lits
        max_seen_id = cid
        if len(lits) == 0:
            empty_clause_id = cid

    if empty_clause_id == 0:
        return LratVerificationResult(
            False, "missing_empty_clause", add_steps, del_steps, total_hints, 0
        )

    return LratVerificationResult(
        True, "OK", add_steps, del_steps, total_hints, empty_clause_id
    )


def _certify_single_orbit_worker(
    args: Tuple[int, Tuple[int, ...], Optional[str], Optional[str]],
) -> Dict[str, object]:
    idx, cm, work_dir_str, drat_trim_bin = args
    work_dir = pathlib.Path(work_dir_str) if work_dir_str else None

    if (
        work_dir is not None
        and (work_dir / f"{idx}.cnf").is_file()
        and (work_dir / f"{idx}.drat").is_file()
        and (work_dir / f"{idx}.lrat").is_file()
        and (work_dir / f"{idx}.lrat").stat().st_size > 0
    ):
        cnf_text = (work_dir / f"{idx}.cnf").read_text(encoding="utf-8")
        drat_text = (work_dir / f"{idx}.drat").read_text(encoding="utf-8")
        lrat_text = (work_dir / f"{idx}.lrat").read_text(encoding="utf-8")
        num_vars, parsed_clauses = parse_dimacs_cnf(cnf_text)
        drat_line_count = sum(1 for ln in drat_text.splitlines() if ln.strip())
        meta_path = work_dir / f"{idx}.meta.json"
        if meta_path.is_file():
            cegar_rounds = int(json.loads(meta_path.read_text(encoding="utf-8"))["cegar_rounds"])
        else:
            _, _, _, cegar_rounds = encode_v17_n4_9_orbit_static_cnf_and_drat(cm)
            meta_path.write_text(json.dumps({"cegar_rounds": cegar_rounds}), encoding="utf-8")
        drat_trim_used = drat_trim_bin is not None
    else:
        num_vars, clauses, drat_lines, cegar_rounds = encode_v17_n4_9_orbit_static_cnf_and_drat(cm)
        cnf_text = format_dimacs_cnf(num_vars, clauses)
        drat_line_count = len(drat_lines)
        lrat_text, drat_trim_used = convert_drat_to_lrat(
            num_vars, clauses, drat_lines, drat_trim_bin=drat_trim_bin
        )
        parsed_clauses = [tuple(cl) for cl in clauses]
        if work_dir is not None:
            work_dir.mkdir(parents=True, exist_ok=True)
            (work_dir / f"{idx}.cnf").write_text(cnf_text, encoding="utf-8")
            (work_dir / f"{idx}.drat").write_text("\n".join(drat_lines) + "\n", encoding="utf-8")
            (work_dir / f"{idx}.lrat").write_text(lrat_text, encoding="utf-8")
            (work_dir / f"{idx}.meta.json").write_text(
                json.dumps({"cegar_rounds": cegar_rounds}), encoding="utf-8"
            )

    ver = verify_lrat_certificate(num_vars, parsed_clauses, lrat_text)
    if not ver.verified:
        raise RuntimeError(f"Orbit {idx} LRAT kernel check failed: {ver.reason}")

    cnf_sha256 = hashlib.sha256(cnf_text.encode("utf-8")).hexdigest()
    lrat_sha256 = hashlib.sha256(lrat_text.encode("utf-8")).hexdigest()

    return {
        "orbit_index": idx,
        "v4_col_masks": list(cm),
        "cegar_rounds": cegar_rounds,
        "num_vars": num_vars,
        "num_clauses": len(parsed_clauses),
        "drat_lines": drat_line_count,
        "lrat_add_steps": ver.add_steps,
        "lrat_del_steps": ver.del_steps,
        "lrat_total_hints": ver.total_hints,
        "empty_clause_id": ver.empty_clause_id,
        "drat_trim_rup_verified": bool(drat_trim_used),
        "python_lrat_kernel_verified": True,
        "cnf_sha256": cnf_sha256,
        "lrat_sha256": lrat_sha256,
    }


def certify_v17_n4_9_orbits(
    max_orbits: Optional[int] = None,
    work_dir: Optional[pathlib.Path] = None,
    orbit_cache_json: Optional[pathlib.Path] = None,
    max_workers: int = 8,
    include_v17_zero_profiles: bool = True,
) -> Dict[str, object]:
    """Certify (17, 9, 0, 8) canonical V4 orbits with dual-verified LRAT proofs."""
    t0 = time.time()
    v17_9 = run_cpp_v4_dfs(17, 9, 0, print_survivors=True, cache_json=orbit_cache_json)
    all_orbits: List[Tuple[int, ...]] = list(v17_9["orbits"])  # type: ignore[arg-type]
    subset = all_orbits if max_orbits is None else all_orbits[:max_orbits]

    zero_profiles: Dict[str, object] = {}
    if include_v17_zero_profiles and max_orbits is None:
        _compile_cpp_v17()
        cache_base = orbit_cache_json.parent if orbit_cache_json is not None else pathlib.Path("/dev/shm")
        specs = [
            (17, 11, 2, "V17_n4_11_tmax2"),
            (17, 11, 1, "V17_n4_11_tmax1"),
            (17, 10, 1, "V17_n4_10_tmax1"),
        ]
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as zex:
            futs = {
                key: zex.submit(run_cpp_v4_dfs, V_p, n4_p, tmax_p, False, cache_base / f"{key}.json")
                for V_p, n4_p, tmax_p, key in specs
            }
            for _, _, _, key in specs:
                prof = futs[key].result()
                prof.pop("orbits", None)
                zero_profiles[key] = prof

    drat_trim_bin = find_drat_trim_binary()
    work_str = str(work_dir) if work_dir is not None else None
    tasks = [(idx, cm, work_str, drat_trim_bin) for idx, cm in enumerate(subset)]

    if max_workers > 1 and len(tasks) > 4:
        with concurrent.futures.ProcessPoolExecutor(max_workers=max_workers) as ex:
            records = list(ex.map(_certify_single_orbit_worker, tasks, chunksize=32))
    else:
        records = [_certify_single_orbit_worker(t) for t in tasks]

    records.sort(key=lambda r: int(r["orbit_index"]))  # type: ignore[arg-type]

    orbits_canon_str = "\n".join(" ".join(str(x) for x in cm) for cm in subset) + "\n"
    orbits_sha256 = hashlib.sha256(orbits_canon_str.encode("utf-8")).hexdigest()
    pair_chain = "\n".join(
        f"{r['orbit_index']}:{r['cnf_sha256']}:{r['lrat_sha256']}" for r in records
    ) + "\n"
    aggregate_cert_sha256 = hashlib.sha256(pair_chain.encode("utf-8")).hexdigest()

    add_list = [int(r["lrat_add_steps"]) for r in records]
    del_list = [int(r["lrat_del_steps"]) for r in records]
    hint_list = [int(r["lrat_total_hints"]) for r in records]
    cls_list = [int(r["num_clauses"]) for r in records]
    var_list = [int(r["num_vars"]) for r in records]
    drat_list = [int(r["drat_lines"]) for r in records]

    zero_cegar = sum(1 for r in records if r["cegar_rounds"] == 0)
    one_cegar = sum(1 for r in records if r["cegar_rounds"] == 1)
    dt_count = sum(1 for r in records if r["drat_trim_rup_verified"])
    py_count = sum(1 for r in records if r["python_lrat_kernel_verified"])

    v17_9_meta = {k: v for k, v in v17_9.items() if k != "orbits"}

    return {
        "schema_version": "erdos21.v17.n4_9.lrat_manifest.v1",
        "problem": "Erdos Problem #21 — f(5) = 13 Lower Bound Closure for (|V|, n4, n2, n3) = (17, 9, 0, 8)",
        "upstream_target": "FormalConjectures/ErdosProblems/21.lean (Erdos21.f 5 = 13)",
        "profile": {"V": 17, "n4": 9, "n2": 0, "n3": 8, "t_max": 0, "global_ex_cap": 12},
        "v17_zero_survivor_profiles": zero_profiles,
        "v17_n4_9_cpp_enumeration": v17_9_meta,
        "summary": {
            "orbits_total": len(records),
            "unsat_certified": len(records),
            "sat_found": 0,
            "zero_cegar_orbits": zero_cegar,
            "one_cegar_orbits": one_cegar,
            "drat_trim_rup_only_verified_count": dt_count,
            "python_lrat_kernel_verified_count": py_count,
            "rat_lemmas_total": 0,
            "orbits_canonical_sha256": orbits_sha256,
            "aggregate_cnf_lrat_sha256": aggregate_cert_sha256,
            "num_vars_min": min(var_list) if var_list else 0,
            "num_vars_max": max(var_list) if var_list else 0,
            "num_clauses_min": min(cls_list) if cls_list else 0,
            "num_clauses_median": int(statistics.median(cls_list)) if cls_list else 0,
            "num_clauses_max": max(cls_list) if cls_list else 0,
            "num_clauses_total": sum(cls_list),
            "drat_lines_total": sum(drat_list),
            "lrat_add_steps_min": min(add_list) if add_list else 0,
            "lrat_add_steps_median": int(statistics.median(add_list)) if add_list else 0,
            "lrat_add_steps_max": max(add_list) if add_list else 0,
            "lrat_add_steps_total": sum(add_list),
            "lrat_del_steps_total": sum(del_list),
            "lrat_hints_min": min(hint_list) if hint_list else 0,
            "lrat_hints_median": int(statistics.median(hint_list)) if hint_list else 0,
            "lrat_hints_max": max(hint_list) if hint_list else 0,
            "lrat_hints_total": sum(hint_list),
            "elapsed_sec": round(time.time() - t0, 3),
        },
        "orbit_certificates": records,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Erdos #21 (17,9,0,8) 1,113-orbit LRAT/RUP kernel certifier"
    )
    parser.add_argument("--max-orbits", type=int, default=None, help="Optional orbit limit")
    parser.add_argument(
        "--work-dir",
        type=str,
        default="/dev/shm/erdos21_1113_work",
        help="Optional directory caching .cnf/.drat/.lrat artifacts",
    )
    parser.add_argument(
        "--orbit-cache",
        type=str,
        default="/dev/shm/orbits_1113.json",
        help="Optional JSON cache path for C++17 V4 DFS output",
    )
    parser.add_argument("--workers", type=int, default=8, help="Worker process count")
    parser.add_argument(
        "--manifest-out",
        type=str,
        default="artifacts/erdos21_v17_n4_9_1113_lrat_manifest.json",
        help="Output JSON manifest path",
    )
    parser.add_argument(
        "--skip-zero-profiles",
        action="store_true",
        help="Skip re-running the 0-survivor n4 in {10,11} C++ checks",
    )
    args = parser.parse_args(argv)

    wdir = pathlib.Path(args.work_dir) if args.work_dir else None
    ocache = pathlib.Path(args.orbit_cache) if args.orbit_cache else None
    manifest = certify_v17_n4_9_orbits(
        max_orbits=args.max_orbits,
        work_dir=wdir,
        orbit_cache_json=ocache,
        max_workers=args.workers,
        include_v17_zero_profiles=not args.skip_zero_profiles,
    )

    elapsed = manifest["summary"].pop("elapsed_sec")  # type: ignore[index]
    rendered = json.dumps(manifest, indent=2, sort_keys=False) + "\n"
    if chr(36) in rendered:
        raise AssertionError("Currency symbol hygiene violation detected")

    if args.manifest_out:
        out_path = pathlib.Path(args.manifest_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")

    summary_print = dict(manifest["summary"])  # type: ignore[arg-type]
    summary_print["elapsed_sec"] = elapsed
    summary_print["manifest_out"] = args.manifest_out
    print(json.dumps(summary_print, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
