#!/usr/bin/env python3
"""Reproducible n=8 connected-graph census (11,117 graphs) & G_tri(L) closed-form verifier.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: STRAT-023F0A0F33 | Topic: KONU-4-ONCU-ARGE-VITRIN
Dependencies: Python 3 standard library only for exact verification;
              optional --full-scan uses nauty-geng + g++ (-O3 -fopenmp).
"""

import argparse
from collections import deque
import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import time

CPP_SCANNER_SOURCE = r"""
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <queue>
#include <string>
#include <vector>

struct Graph {
    int n, m, min_deg, biconnected;
    std::string g6;
    std::vector<std::vector<int>> adj;
};

static Graph parse_g6(const std::string& s) {
    Graph g;
    g.g6 = s;
    g.n = (int)s[0] - 63;
    g.adj.assign(g.n, {});
    g.m = 0;
    int bit_idx = 0, cur = 0;
    size_t pos = 1;
    for (int j = 1; j < g.n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit_idx == 0) { cur = (int)s[pos++] - 63; bit_idx = 6; }
            --bit_idx;
            if ((cur >> bit_idx) & 1) {
                g.adj[i].push_back(j);
                g.adj[j].push_back(i);
                ++g.m;
            }
        }
    }
    g.min_deg = g.n;
    for (int i = 0; i < g.n; ++i) {
        std::sort(g.adj[i].begin(), g.adj[i].end());
        g.min_deg = std::min(g.min_deg, (int)g.adj[i].size());
    }
    g.biconnected = (g.n > 2) ? 1 : 0;
    if (g.biconnected) {
        for (int rem = 0; rem < g.n; ++rem) {
            int start = (rem == 0) ? 1 : 0;
            std::vector<int> vis(g.n, 0);
            std::queue<int> q;
            vis[start] = 1; q.push(start);
            int cnt = 1;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int w : g.adj[u]) if (w != rem && !vis[w]) { vis[w] = 1; ++cnt; q.push(w); }
            }
            if (cnt != g.n - 1) { g.biconnected = 0; break; }
        }
    }
    return g;
}

static bool solve_linear(int m, std::vector<double>& A, std::vector<double>& b, std::vector<double>& x) {
    for (int col = 0; col < m; ++col) {
        int piv = col;
        double maxv = std::fabs(A[col * m + col]);
        for (int r = col + 1; r < m; ++r) {
            double v = std::fabs(A[r * m + col]);
            if (v > maxv) { maxv = v; piv = r; }
        }
        if (maxv < 1e-12) return false;
        if (piv != col) {
            for (int j = col; j < m; ++j) std::swap(A[col * m + j], A[piv * m + j]);
            std::swap(b[col], b[piv]);
        }
        double inv = 1.0 / A[col * m + col];
        for (int j = col; j < m; ++j) A[col * m + j] *= inv;
        b[col] *= inv;
        for (int r = 0; r < m; ++r) {
            if (r == col) continue;
            double fac = A[r * m + col];
            if (std::fabs(fac) < 1e-15) continue;
            for (int j = col; j < m; ++j) A[r * m + j] -= fac * A[col * m + j];
            b[r] -= fac * b[col];
        }
    }
    x = b;
    return true;
}

static bool compute_h0(const Graph& g, int target, std::vector<double>& h0_out) {
    int n = g.n, m = n - 1;
    std::vector<int> idx(n, -1);
    int c = 0;
    for (int i = 0; i < n; ++i) if (i != target) idx[i] = c++;
    std::vector<double> A(m * m, 0.0), b(m, 1.0), x;
    for (int i = 0; i < n; ++i) {
        if (i == target) continue;
        int r = idx[i];
        A[r * m + r] = 1.0;
        double p = 1.0 / (double)g.adj[i].size();
        for (int nb : g.adj[i]) if (nb != target) A[r * m + idx[nb]] -= p;
    }
    if (!solve_linear(m, A, b, x)) return false;
    h0_out.assign(n, 0.0);
    for (int i = 0; i < n; ++i) if (i != target) h0_out[i] = x[idx[i]];
    return true;
}

static bool compute_hk_all_starts(const Graph& g, int k, int target, std::vector<double>& hk_out) {
    int n = g.n, B = n + 1;
    int total_codes = (k == 1) ? (n * B) : (n * B * B);
    std::vector<int> code_to_id(total_codes, -1);
    std::vector<int> st_cur, st_p1, st_p2;
    auto encode = [&](int cur, int p1, int p2) -> int {
        return (k == 1) ? (cur * B + p2) : ((cur * B + p1) * B + p2);
    };
    std::queue<int> q;
    for (int u = 0; u < n; ++u) {
        if (u == target) continue;
        int code = encode(u, n, n);
        if (code_to_id[code] == -1) {
            int id = (int)st_cur.size();
            code_to_id[code] = id;
            st_cur.push_back(u); st_p1.push_back(n); st_p2.push_back(n);
            q.push(id);
        }
    }
    while (!q.empty()) {
        int id = q.front(); q.pop();
        int x = st_cur[id], p1 = st_p1[id], p2 = st_p2[id];
        std::vector<int> allowed;
        for (int y : g.adj[x]) {
            if (k == 1 ? (y != p2) : (y != p1 && y != p2)) allowed.push_back(y);
        }
        if (allowed.empty()) allowed = g.adj[x];
        int np1 = (k == 1) ? n : p2, np2 = x;
        for (int y : allowed) {
            if (y == target) continue;
            int code = encode(y, np1, np2);
            if (code_to_id[code] == -1) {
                int nid = (int)st_cur.size();
                code_to_id[code] = nid;
                st_cur.push_back(y); st_p1.push_back(np1); st_p2.push_back(np2);
                q.push(nid);
            }
        }
    }
    int m = (int)st_cur.size();
    std::vector<double> A(m * m, 0.0), b(m, 1.0), sol;
    for (int id = 0; id < m; ++id) {
        A[id * m + id] = 1.0;
        int x = st_cur[id], p1 = st_p1[id], p2 = st_p2[id];
        std::vector<int> allowed;
        for (int y : g.adj[x]) {
            if (k == 1 ? (y != p2) : (y != p1 && y != p2)) allowed.push_back(y);
        }
        if (allowed.empty()) allowed = g.adj[x];
        double prob = 1.0 / (double)allowed.size();
        int np1 = (k == 1) ? n : p2, np2 = x;
        for (int y : allowed) {
            if (y == target) continue;
            A[id * m + code_to_id[encode(y, np1, np2)]] -= prob;
        }
    }
    if (!solve_linear(m, A, b, sol)) return false;
    hk_out.assign(n, 0.0);
    for (int u = 0; u < n; ++u) if (u != target) hk_out[u] = sol[code_to_id[encode(u, n, n)]];
    return true;
}

struct Row {
    int gid, m, min_deg, biconnected, is_g_tri_5, singular;
    std::string g6;
    double max_h1_h0, max_h2_h1, max_h2_h0;
    int u10, v10, u21, v21, u20, v20;
};

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    std::ifstream fin(argv[1]);
    std::vector<std::string> lines;
    std::string line;
    while (std::getline(fin, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (!line.empty()) lines.push_back(line);
    }
    int N = (int)lines.size();
    std::vector<Row> rows(N);
    #pragma omp parallel for schedule(dynamic, 16)
    for (int gid = 0; gid < N; ++gid) {
        Graph g = parse_g6(lines[gid]);
        Row r{gid, g.m, g.min_deg, g.biconnected, (g.g6 == "GCQ`eo") ? 1 : 0, 0, g.g6,
              -1e18, -1e18, -1e18, -1, -1, -1, -1, -1, -1};
        for (int v = 0; v < g.n; ++v) {
            std::vector<double> h0, h1, h2;
            if (!compute_h0(g, v, h0) || !compute_hk_all_starts(g, 1, v, h1) || !compute_hk_all_starts(g, 2, v, h2)) {
                r.singular = 1; break;
            }
            for (int u = 0; u < g.n; ++u) {
                if (u == v) continue;
                double d10 = h1[u] - h0[u], d21 = h2[u] - h1[u], d20 = h2[u] - h0[u];
                if (d10 > r.max_h1_h0) { r.max_h1_h0 = d10; r.u10 = u; r.v10 = v; }
                if (d21 > r.max_h2_h1) { r.max_h2_h1 = d21; r.u21 = u; r.v21 = v; }
                if (d20 > r.max_h2_h0) { r.max_h2_h0 = d20; r.u20 = u; r.v20 = v; }
            }
        }
        rows[gid] = r;
    }
    std::ofstream fout(argv[2]);
    fout << "gid,g6,m,min_deg,biconnected,is_g_tri_5,singular,max_h1_minus_h0,u10,v10,max_h2_minus_h1,u21,v21,max_h2_minus_h0,u20,v20\n";
    for (const auto& r : rows) {
        char buf[512];
        std::snprintf(buf, sizeof(buf),
            "%d,%s,%d,%d,%d,%d,%d,%.12f,%d,%d,%.12f,%d,%d,%.12f,%d,%d\n",
            r.gid, r.g6.c_str(), r.m, r.min_deg, r.biconnected, r.is_g_tri_5, r.singular,
            r.max_h1_h0, r.u10, r.v10, r.max_h2_h1, r.u21, r.v21, r.max_h2_h0, r.u20, r.v20);
        fout << buf;
    }
    return 0;
}
"""


def parse_g6(g6: str):
    n = ord(g6[0]) - 63
    edges = []
    bit_idx = 0
    cur_byte = 0
    pos = 1
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                cur_byte = ord(g6[pos]) - 63
                pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur_byte >> bit_idx) & 1:
                edges.append((i, j))
    return n, edges


def exact_linear_solve(matrix, rhs):
    n = len(rhs)
    aug = [[Fraction(matrix[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular linear system")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def build_adj(n_nodes, edges):
    adj = {i: [] for i in range(n_nodes)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for i in adj:
        adj[i].sort()
    return adj


def exact_hitting_time(n_nodes, edges, k_memory, start, target):
    if start == target:
        return Fraction(0)
    adj = build_adj(n_nodes, edges)
    if k_memory == 0:
        mask = [i for i in range(n_nodes) if i != target]
        pos = {i: idx for idx, i in enumerate(mask)}
        m = len(mask)
        mat = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
        rhs = [Fraction(1) for _ in range(m)]
        for i in mask:
            deg = len(adj[i])
            for nb in adj[i]:
                if nb != target:
                    mat[pos[i]][pos[nb]] -= Fraction(1, deg)
        return exact_linear_solve(mat, rhs)[pos[start]]
    states = [(start, ())]
    state_idx = {(start, ()): 0}
    q = deque([(start, ())])
    while q:
        x, tabu = q.popleft()
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        new_tabu = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            nst = (y, new_tabu)
            if nst not in state_idx:
                state_idx[nst] = len(states)
                states.append(nst)
                q.append(nst)
    m = len(states)
    mat = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    rhs = [Fraction(1) for _ in range(m)]
    for si, (x, tabu) in enumerate(states):
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        prob = Fraction(1, len(allowed))
        new_tabu = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            mat[si][state_idx[(y, new_tabu)]] -= prob
    return exact_linear_solve(mat, rhs)[0]


def g_tri_family(L: int):
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4)]
    for i in range(L):
        edges.append((3 + i, 3 + (i + 1) % L))
    return L + 3, edges


def g_leaf_family(L: int):
    edges = [(0, 1), (0, 2), (0, 3)]
    for i in range(L):
        edges.append((2 + i, 2 + (i + 1) % L))
    return L + 2, edges


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_closed_forms():
    for L in range(4, 17):
        nv, ev = g_tri_family(L)
        assert exact_hitting_time(nv, ev, 0, 0, 1) == Fraction(4 * L + 14, 3)
        assert exact_hitting_time(nv, ev, 1, 0, 1) == Fraction(3 * L + 12, 4)
        assert exact_hitting_time(nv, ev, 2, 0, 1) == Fraction(24 * L + 73, 28)
    for L in range(4, 13):
        nv, ev = g_leaf_family(L)
        assert exact_hitting_time(nv, ev, 1, 0, 1) == Fraction(4 * L + 11, 3)
        assert exact_hitting_time(nv, ev, 2, 0, 1) == Fraction(4 * L + 8, 3)


def run_full_scan(out_dir: Path):
    geng = shutil.which("nauty-geng") or shutil.which("geng")
    if geng is None:
        raise RuntimeError("nauty-geng/geng not found in PATH")
    out_dir.mkdir(parents=True, exist_ok=True)
    g6_path = out_dir / "n8_connected_11117.g6"
    csv_path = out_dir / "n8_connected_11117_g_tri_fifo2_census.csv"
    cpp_path = out_dir / "_n8_scanner.cpp"
    bin_path = out_dir / "_n8_scanner"

    with g6_path.open("wb") as f:
        subprocess.run([geng, "-c", "-q", "8"], stdout=f, check=True)
    cpp_path.write_text(CPP_SCANNER_SOURCE, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-fopenmp", "-std=c++17", str(cpp_path), "-o", str(bin_path)], check=True)
    t0 = time.perf_counter()
    subprocess.run([str(bin_path), str(g6_path), str(csv_path)], check=True)
    dt = time.perf_counter() - t0
    cpp_path.unlink(missing_ok=True)
    bin_path.unlink(missing_ok=True)
    return g6_path, csv_path, dt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full-scan", action="store_true", help="Run full 11,117-graph n=8 C++ OpenMP scan")
    parser.add_argument("--out-dir", type=Path, default=Path("data"))
    args = parser.parse_args()
    verify_closed_forms()
    if args.full_scan:
        g6_path, csv_path, dt = run_full_scan(args.out_dir)
        print(json.dumps({
            "status": "OK",
            "scan_sec": round(dt, 4),
            "g6_sha256": sha256_file(g6_path),
            "csv_sha256": sha256_file(csv_path),
        }, indent=2))
    else:
        print("OK: G_tri(L) L=4..16 and G_leaf(L) L=4..12 exact Fraction closed-form parity verified.")


if __name__ == "__main__":
    main()
