# SPDX-License-Identifier: MIT
"""Exact dual-method finite-model verifier for teorth/equational_theories E20911 & dual E25087.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Target equations (Blueprint Order-5 Table 3):
  - E20911: x = (y * y) * (((z * x) * x) * z)
  - E25087: x = (y * (x * (x * y))) * (z * z)   [opposite magma of E20911]

Method A (`verify_raw_unreduced_e20911`): independent unreduced exact solver on n = 2..5
  without assuming our cycle-obstruction theorems (only symmetry-breaking y*y -> 0 at 0*0=0).
Method B (`solve_cycle_reduced_python` + `solve_cycle_reduced_cpp`): exact solver over all
  cycle partitions of n - 1 into parts >= 4, proving 0 nontrivial models for n = 2..12 in
  pure Python and n = 2..15 via compiled C++17 bitmask propagation.
"""
from __future__ import annotations

from dataclasses import dataclass
import pathlib
import shutil
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Tuple


@dataclass(frozen=True)
class OrderCensusRow:
    n: int
    partitions_ge4: int
    models_found: int
    nodes: int
    elapsed_sec: float


def partitions_into_parts_ge4(rem: int, max_part: Optional[int] = None) -> List[Tuple[int, ...]]:
    """Enumerate non-increasing integer partitions of `rem` with every part >= 4."""
    if max_part is None:
        max_part = rem
    if rem == 0:
        return [()]
    out: List[Tuple[int, ...]] = []
    for k in range(min(rem, max_part), 3, -1):
        for tail in partitions_into_parts_ge4(rem - k, k):
            out.append((k,) + tail)
    return out


def check_e20911_table(table: List[List[int]]) -> bool:
    """Brute-force O(n^3) truth-table check of x = (y * y) * (((z * x) * x) * z)."""
    n = len(table)
    for x in range(n):
        for y in range(n):
            yy = table[y][y]
            for z in range(n):
                zxxz = table[table[table[z][x]][x]][z]
                if table[yy][zxxz] != x:
                    return False
    return True


def check_e25087_table(table: List[List[int]]) -> bool:
    """Brute-force O(n^3) truth-table check of dual x = (y * (x * (x * y))) * (z * z)."""
    n = len(table)
    for x in range(n):
        for y in range(n):
            yxxy = table[y][table[x][table[x][y]]]
            for z in range(n):
                if table[yxxy][table[z][z]] != x:
                    return False
    return True


def verify_raw_unreduced_e20911(n: int) -> int:
    """Unreduced exact search for E20911 on {0..n-1} using only surjective L_{0*0} relabeling 0*0=0."""
    if n <= 1:
        return 1
    # Without using unipotence or cycle obstructions: only break isomorphism by setting 0*0 = 0.
    # Every L_{y*y} is a bijection and R_z is a bijection on finite models.
    grid = [[-1] * n for _ in range(n)]
    col_used = [0] * n

    def assign(r: int, c: int, v: int, trail: List[Tuple[int, int]]) -> bool:
        cur = grid[r][c]
        if cur != -1:
            return cur == v
        if (col_used[c] >> v) & 1:
            return False
        grid[r][c] = v
        col_used[c] |= 1 << v
        trail.append((r, c))
        return True

    def undo(trail: List[Tuple[int, int]]) -> None:
        for r, c in reversed(trail):
            v = grid[r][c]
            grid[r][c] = -1
            col_used[c] &= ~(1 << v)

    init_trail: List[Tuple[int, int]] = []
    assign(0, 0, 0, init_trail)
    count = 0

    def dfs() -> None:
        nonlocal count
        trail: List[Tuple[int, int]] = []
        changed = True
        while changed:
            changed = False
            # Column last-value completion
            for c in range(n):
                mask = col_used[c]
                if mask.bit_count() == n - 1:
                    rem_v = (((1 << n) - 1) ^ mask).bit_length() - 1
                    for r in range(n):
                        if grid[r][c] == -1:
                            if not assign(r, c, rem_v, trail):
                                undo(trail)
                                return
                            changed = True
                            break
            # Direct E20911 law check/propagation on assigned cells
            for x in range(n):
                for y in range(n):
                    yy = grid[y][y]
                    if yy == -1:
                        continue
                    for z in range(n):
                        zx = grid[z][x]
                        if zx == -1:
                            continue
                        zxx = grid[zx][x]
                        if zxx == -1:
                            continue
                        w = grid[zxx][z]
                        if w == -1:
                            continue
                        prev = len(trail)
                        if not assign(yy, w, x, trail):
                            undo(trail)
                            return
                        if len(trail) > prev:
                            changed = True

        best_rc: Optional[Tuple[int, int]] = None
        best_rem = n + 1
        for c in range(n):
            rem = n - col_used[c].bit_count()
            if rem == 0:
                continue
            for r in range(n):
                if grid[r][c] == -1:
                    if rem < best_rem:
                        best_rem = rem
                        best_rc = (r, c)
                    break
        if best_rc is None:
            if check_e20911_table(grid):
                count += 1
            undo(trail)
            return

        br, bc = best_rc
        avail = ((1 << n) - 1) ^ col_used[bc]
        while avail:
            lsb = avail & -avail
            val = lsb.bit_length() - 1
            avail ^= lsb
            grid[br][bc] = val
            col_used[bc] |= 1 << val
            dfs()
            col_used[bc] &= ~(1 << val)
            grid[br][bc] = -1
        undo(trail)

    dfs()
    return count


def solve_cycle_reduced_python(n: int) -> OrderCensusRow:
    """Exact cycle-partitioned E20911 solver for order `n >= 2` in pure Python."""
    t0 = time.perf_counter()
    parts = partitions_into_parts_ge4(n - 1)
    total_nodes = 0
    total_models = 0
    full_mask = (1 << n) - 1

    for part in parts:
        sigma = [0] * n
        tau = [0] * n
        pos = 1
        for cyc_len in part:
            for i in range(cyc_len - 1):
                sigma[pos + i] = pos + i + 1
            sigma[pos + cyc_len - 1] = pos
            pos += cyc_len
        for i in range(n):
            tau[sigma[i]] = i

        grid = [[-1] * n for _ in range(n)]
        col_mask = [0] * n

        def set_cell(a: int, b: int, val: int, ch: List[Tuple[int, int]]) -> bool:
            cur = grid[a][b]
            if cur != -1:
                return cur == val
            if (col_mask[b] >> val) & 1:
                return False
            grid[a][b] = val
            col_mask[b] |= 1 << val
            ch.append((a, b))
            return True

        def rollback(ch: List[Tuple[int, int]]) -> None:
            for a, b in reversed(ch):
                val = grid[a][b]
                grid[a][b] = -1
                col_mask[b] &= ~(1 << val)

        init_ch: List[Tuple[int, int]] = []
        ok = True
        for u in range(n):
            if not set_cell(u, u, 0, init_ch):
                ok = False
            if not set_cell(0, u, tau[u], init_ch):
                ok = False
            if not set_cell(u, 0, u, init_ch):
                ok = False
            if not set_cell(u, sigma[u], sigma[sigma[u]], init_ch):
                ok = False
        if not ok:
            continue

        def dfs() -> None:
            nonlocal total_nodes, total_models
            total_nodes += 1
            ch: List[Tuple[int, int]] = []
            while True:
                prog = False
                for z in range(n):
                    cz = col_mask[z]
                    for x in range(n):
                        sx = sigma[x]
                        u = grid[z][x]
                        if u != -1:
                            v = grid[u][x]
                            if v != -1:
                                pl = len(ch)
                                if not set_cell(v, z, sx, ch):
                                    rollback(ch)
                                    return
                                if len(ch) > pl:
                                    prog = True
                                    cz = col_mask[z]
                        if (cz >> sx) & 1:
                            w_match = -1
                            for w in range(n):
                                if grid[w][z] == sx:
                                    w_match = w
                                    break
                            if w_match != -1:
                                if u != -1:
                                    pl = len(ch)
                                    if not set_cell(u, x, w_match, ch):
                                        rollback(ch)
                                        return
                                    if len(ch) > pl:
                                        prog = True
                                if (col_mask[x] >> w_match) & 1:
                                    u_match = -1
                                    for r in range(n):
                                        if grid[r][x] == w_match:
                                            u_match = r
                                            break
                                    if u_match != -1:
                                        pl = len(ch)
                                        if not set_cell(z, x, u_match, ch):
                                            rollback(ch)
                                            return
                                        if len(ch) > pl:
                                            prog = True
                for b in range(n):
                    if col_mask[b].bit_count() == n - 1:
                        val = (full_mask ^ col_mask[b]).bit_length() - 1
                        for a in range(n):
                            if grid[a][b] == -1:
                                if not set_cell(a, b, val, ch):
                                    rollback(ch)
                                    return
                                prog = True
                                break
                if not prog:
                    break

            best_ab: Optional[Tuple[int, int]] = None
            best_rem = n + 1
            for b in range(n):
                rem = n - col_mask[b].bit_count()
                if rem == 0:
                    continue
                for a in range(n):
                    if grid[a][b] == -1:
                        if rem < best_rem:
                            best_rem = rem
                            best_ab = (a, b)
                        break
            if best_ab is None:
                if check_e20911_table(grid):
                    total_models += 1
                rollback(ch)
                return

            ba, bb = best_ab
            avail = full_mask ^ col_mask[bb]
            while avail:
                lsb = avail & -avail
                val = lsb.bit_length() - 1
                avail ^= lsb
                grid[ba][bb] = val
                col_mask[bb] |= 1 << val
                dfs()
                col_mask[bb] &= ~(1 << val)
                grid[ba][bb] = -1
            rollback(ch)

        dfs()

    return OrderCensusRow(
        n=n,
        partitions_ge4=len(parts),
        models_found=total_models,
        nodes=total_nodes,
        elapsed_sec=time.perf_counter() - t0,
    )


_CPP_SOLVER_SRC = r"""
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Solver {
    int n;
    vector<int> sigma, tau;
    int M[20][20];
    uint32_t col_mask[20];
    uint64_t nodes = 0;
    int models = 0;
    struct Change { int a, b, val; };
    bool set_cell(int a, int b, int val, vector<Change>& ch) {
        int cur = M[a][b];
        if (cur != -1) return cur == val;
        if (col_mask[b] & (1u << val)) return false;
        M[a][b] = val;
        col_mask[b] |= (1u << val);
        ch.push_back({a, b, val});
        return true;
    }
    void rollback(const vector<Change>& ch) {
        for (int i = (int)ch.size() - 1; i >= 0; --i) {
            M[ch[i].a][ch[i].b] = -1;
            col_mask[ch[i].b] &= ~(1u << ch[i].val);
        }
    }
    void dfs() {
        ++nodes;
        vector<Change> ch;
        ch.reserve(64);
        while (true) {
            bool prog = false;
            for (int z = 0; z < n; ++z) {
                for (int x = 0; x < n; ++x) {
                    int sx = sigma[x];
                    int u = M[z][x];
                    if (u != -1) {
                        int v = M[u][x];
                        if (v != -1) {
                            size_t pl = ch.size();
                            if (!set_cell(v, z, sx, ch)) { rollback(ch); return; }
                            if (ch.size() > pl) prog = true;
                        }
                    }
                    if (col_mask[z] & (1u << sx)) {
                        int w_match = -1;
                        for (int w = 0; w < n; ++w) if (M[w][z] == sx) { w_match = w; break; }
                        if (w_match != -1) {
                            if (u != -1) {
                                size_t pl = ch.size();
                                if (!set_cell(u, x, w_match, ch)) { rollback(ch); return; }
                                if (ch.size() > pl) prog = true;
                            }
                            if (col_mask[x] & (1u << w_match)) {
                                int u_match = -1;
                                for (int r = 0; r < n; ++r) if (M[r][x] == w_match) { u_match = r; break; }
                                if (u_match != -1) {
                                    size_t pl = ch.size();
                                    if (!set_cell(z, x, u_match, ch)) { rollback(ch); return; }
                                    if (ch.size() > pl) prog = true;
                                }
                            }
                        }
                    }
                }
            }
            for (int b = 0; b < n; ++b) {
                if (__builtin_popcount(col_mask[b]) == n - 1) {
                    int val = __builtin_ctz(((1u << n) - 1u) ^ col_mask[b]);
                    for (int a = 0; a < n; ++a) {
                        if (M[a][b] == -1) {
                            if (!set_cell(a, b, val, ch)) { rollback(ch); return; }
                            prog = true;
                            break;
                        }
                    }
                }
            }
            if (!prog) break;
        }
        int best_a = -1, best_b = -1, best_rem = n + 1;
        for (int b = 0; b < n; ++b) {
            int rem = n - __builtin_popcount(col_mask[b]);
            if (rem == 0) continue;
            for (int a = 0; a < n; ++a) {
                if (M[a][b] == -1) {
                    if (rem < best_rem) { best_rem = rem; best_a = a; best_b = b; }
                    break;
                }
            }
        }
        if (best_a == -1) {
            for (int x = 0; x < n; ++x)
                for (int y = 0; y < n; ++y)
                    for (int z = 0; z < n; ++z)
                        if (M[M[y][y]][M[M[M[z][x]][x]][z]] != x) { rollback(ch); return; }
            ++models;
            rollback(ch);
            return;
        }
        uint32_t avail = ((1u << n) - 1u) ^ col_mask[best_b];
        while (avail) {
            int val = __builtin_ctz(avail);
            avail &= avail - 1;
            M[best_a][best_b] = val;
            col_mask[best_b] |= (1u << val);
            dfs();
            col_mask[best_b] &= ~(1u << val);
            M[best_a][best_b] = -1;
        }
        rollback(ch);
    }
};
void gen_parts(int rem, int mx, vector<int>& cur, vector<vector<int>>& out) {
    if (rem == 0) { out.push_back(cur); return; }
    for (int k = min(rem, mx); k >= 4; --k) {
        cur.push_back(k);
        gen_parts(rem - k, k, cur, out);
        cur.pop_back();
    }
}
int main(int argc, char** argv) {
    int max_n = (argc > 1) ? atoi(argv[1]) : 15;
    for (int n = 2; n <= max_n; ++n) {
        auto tn = chrono::steady_clock::now();
        vector<vector<int>> parts;
        vector<int> cur;
        gen_parts(n - 1, n - 1, cur, parts);
        uint64_t total_nodes = 0;
        int total_models = 0;
        for (const auto& p : parts) {
            Solver S; S.n = n;
            S.sigma.assign(n, 0); S.tau.assign(n, 0);
            int pos = 1;
            for (int c : p) {
                for (int i = 0; i < c - 1; ++i) S.sigma[pos + i] = pos + i + 1;
                S.sigma[pos + c - 1] = pos;
                pos += c;
            }
            for (int i = 0; i < n; ++i) S.tau[S.sigma[i]] = i;
            for (int i = 0; i < n; ++i) { S.col_mask[i] = 0; for (int j = 0; j < n; ++j) S.M[i][j] = -1; }
            vector<Solver::Change> init_ch;
            bool ok = true;
            for (int u = 0; u < n; ++u) {
                if (!S.set_cell(u, u, 0, init_ch)) ok = false;
                if (!S.set_cell(0, u, S.tau[u], init_ch)) ok = false;
                if (!S.set_cell(u, 0, u, init_ch)) ok = false;
                if (!S.set_cell(u, S.sigma[u], S.sigma[S.sigma[u]], init_ch)) ok = false;
            }
            if (!ok) continue;
            S.dfs();
            total_nodes += S.nodes;
            total_models += S.models;
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - tn).count();
        cout << n << "," << parts.size() << "," << total_models << "," << total_nodes << "," << dt << "\n";
    }
    return 0;
}
"""


def solve_cycle_reduced_cpp(max_n: int = 15) -> Dict[int, OrderCensusRow]:
    """Compile and run the bitmask C++17 verifier through `max_n`."""
    gpp = shutil.which("g++")
    if gpp is None:
        raise RuntimeError("g++ compiler not available")
    with tempfile.TemporaryDirectory() as td:
        td_p = pathlib.Path(td)
        src_p = td_p / "e20911_solver.cpp"
        bin_p = td_p / "e20911_solver"
        src_p.write_text(_CPP_SOLVER_SRC, encoding="utf-8")
        subprocess.run([gpp, "-O3", "-std=c++17", str(src_p), "-o", str(bin_p)], check=True)
        proc = subprocess.run([str(bin_p), str(max_n)], capture_output=True, text=True, check=True)
    out: Dict[int, OrderCensusRow] = {}
    for line in proc.stdout.strip().splitlines():
        n_s, p_s, m_s, nd_s, dt_s = line.split(",")
        n_i = int(n_s)
        out[n_i] = OrderCensusRow(
            n=n_i,
            partitions_ge4=int(p_s),
            models_found=int(m_s),
            nodes=int(nd_s),
            elapsed_sec=float(dt_s),
        )
    return out


if __name__ == "__main__":
    for k in range(2, 13):
        r = solve_cycle_reduced_python(k)
        print(f"n={r.n}: parts>=4={r.partitions_ge4}, models={r.models_found}, nodes={r.nodes}, dt={r.elapsed_sec:.6f}s")
