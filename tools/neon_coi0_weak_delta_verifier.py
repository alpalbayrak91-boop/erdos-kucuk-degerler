# SPDX-License-Identifier: MIT
"""Independent COI=0 Neon verifier for weak k-Delta-system-free family counts.

Independently verifies Tw_3(0..5) = [2, 4, 14, 112, 2576, 184076] and
Tw_4(0..5) = [2, 4, 16, 240, 32512, 97589018] (plus fw_3, fw_4) using two
algorithms decoupled from tools/konu12_erdos1032_hajos_and_weak_delta_sunflower.py:
  1. Naive 2^(2^n) brute-force enumeration over all families (n = 0..4).
  2. Abstract k-uniform hypergraph independent-set counter with REVERSE vertex
     ordering (v -> m - 1 - v) and pure hyperedge incidence tables.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import os
import shutil
import subprocess
import tempfile
from typing import Dict, List, Tuple


CPP_HYPERGRAPH_SOLVER = r"""
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

struct Solver3 {
    int m;
    uint32_t full_mask;
    std::vector<std::vector<uint32_t>> ban_pair;
    int max_sz = 0;
    int chosen[32];
    int chosen_len = 0;

    Solver3(int m_, const std::vector<std::array<int, 3>>& edges) : m(m_) {
        full_mask = (m == 32) ? 0xFFFFFFFFu : ((1u << m) - 1u);
        ban_pair.assign(m, std::vector<uint32_t>(m, 0u));
        for (const auto& e : edges) ban_pair[e[0]][e[1]] |= (1u << e[2]);
    }

    uint64_t dfs(int idx, uint32_t ban) {
        uint32_t tail = (idx == 32) ? 0u : (full_mask & ~((1u << idx) - 1u));
        uint32_t avail = (~ban) & tail;
        if (avail == 0u) {
            if (chosen_len > max_sz) max_sz = chosen_len;
            return 1ULL;
        }
        if ((avail & (avail - 1u)) == 0u) {
            if (chosen_len + 1 > max_sz) max_sz = chosen_len + 1;
            return 2ULL;
        }
        int x = __builtin_ctz(avail);
        uint64_t cnt = dfs(x + 1, ban);
        uint32_t nban = ban;
        for (int i = 0; i < chosen_len; ++i) nban |= ban_pair[chosen[i]][x];
        chosen[chosen_len++] = x;
        cnt += dfs(x + 1, nban);
        --chosen_len;
        return cnt;
    }
};

struct Solver4 {
    int m;
    uint32_t full_mask;
    std::vector<uint32_t> ban_triple;
    int max_sz = 0;
    int chosen[32];
    int chosen_len = 0;

    Solver4(int m_, const std::vector<std::array<int, 4>>& edges) : m(m_) {
        full_mask = (m == 32) ? 0xFFFFFFFFu : ((1u << m) - 1u);
        ban_triple.assign(32 * 32 * 32, 0u);
        for (const auto& e : edges) ban_triple[(e[0] * 32 + e[1]) * 32 + e[2]] |= (1u << e[3]);
    }

    uint64_t dfs(int idx, uint32_t ban) {
        uint32_t tail = (idx == 32) ? 0u : (full_mask & ~((1u << idx) - 1u));
        uint32_t avail = (~ban) & tail;
        if (avail == 0u) {
            if (chosen_len > max_sz) max_sz = chosen_len;
            return 1ULL;
        }
        if ((avail & (avail - 1u)) == 0u) {
            if (chosen_len + 1 > max_sz) max_sz = chosen_len + 1;
            return 2ULL;
        }
        int x = __builtin_ctz(avail);
        uint64_t cnt = dfs(x + 1, ban);
        uint32_t nban = ban;
        for (int i = 0; i < chosen_len; ++i) {
            int base_a = chosen[i] * 32;
            for (int j = i + 1; j < chosen_len; ++j) {
                nban |= ban_triple[(base_a + chosen[j]) * 32 + x];
            }
        }
        chosen[chosen_len++] = x;
        cnt += dfs(x + 1, nban);
        --chosen_len;
        return cnt;
    }
};

int main(int argc, char** argv) {
    if (argc < 4) return 2;
    int n = std::stoi(argv[1]);
    int k = std::stoi(argv[2]);
    int weak = std::stoi(argv[3]);
    int m = 1 << n;
    auto map_v = [&](int v) { return m - 1 - v; };
    if (k == 3) {
        std::vector<std::array<int, 3>> edges;
        for (int a = 0; a < m; ++a)
            for (int b = a + 1; b < m; ++b) {
                int cab = weak ? popc(a & b) : (a & b);
                for (int c = b + 1; c < m; ++c) {
                    if ((weak ? popc(a & c) : (a & c)) != cab) continue;
                    if ((weak ? popc(b & c) : (b & c)) != cab) continue;
                    std::array<int, 3> e = {map_v(a), map_v(b), map_v(c)};
                    std::sort(e.begin(), e.end());
                    edges.push_back(e);
                }
            }
        Solver3 s(m, edges);
        uint64_t tot = s.dfs(0, 0u);
        std::cout << edges.size() << " " << s.max_sz << " " << tot << "\n";
        return 0;
    }
    if (k == 4) {
        std::vector<std::array<int, 4>> edges;
        for (int a = 0; a < m; ++a)
            for (int b = a + 1; b < m; ++b) {
                int cab = weak ? popc(a & b) : (a & b);
                for (int c = b + 1; c < m; ++c) {
                    if ((weak ? popc(a & c) : (a & c)) != cab) continue;
                    if ((weak ? popc(b & c) : (b & c)) != cab) continue;
                    for (int d = c + 1; d < m; ++d) {
                        if ((weak ? popc(a & d) : (a & d)) != cab) continue;
                        if ((weak ? popc(b & d) : (b & d)) != cab) continue;
                        if ((weak ? popc(c & d) : (c & d)) != cab) continue;
                        std::array<int, 4> e = {map_v(a), map_v(b), map_v(c), map_v(d)};
                        std::sort(e.begin(), e.end());
                        edges.push_back(e);
                    }
                }
            }
        Solver4 s(m, edges);
        uint64_t tot = s.dfs(0, 0u);
        std::cout << edges.size() << " " << s.max_sz << " " << tot << "\n";
        return 0;
    }
    return 3;
}
"""


def build_forbidden_hyperedges(n: int, k: int, weak: bool = True) -> List[Tuple[int, ...]]:
    """Build exact k-uniform forbidden hypergraph directly from definition."""
    m = 1 << n
    edges: List[Tuple[int, ...]] = []
    for tup in itertools.combinations(range(m), k):
        c0 = (tup[0] & tup[1]).bit_count() if weak else (tup[0] & tup[1])
        ok = True
        for i in range(k):
            for j in range(i + 1, k):
                val = (tup[i] & tup[j]).bit_count() if weak else (tup[i] & tup[j])
                if val != c0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            edges.append(tup)
    return edges


def brute_force_count(n: int, k: int, weak: bool = True) -> Tuple[int, int, int]:
    """Naive 2^(2^n) brute-force verification for n <= 4."""
    assert n <= 4, "Naive 2^(2^n) brute-force is for n <= 4"
    m = 1 << n
    edges = build_forbidden_hyperedges(n, k, weak=weak)
    forb_masks = []
    for e in edges:
        mask = 0
        for v in e:
            mask |= 1 << v
        forb_masks.append(mask)
    total = 0
    max_sz = 0
    for fam in range(1 << m):
        bad = False
        for fm in forb_masks:
            if (fam & fm) == fm:
                bad = True
                break
        if not bad:
            total += 1
            sz = fam.bit_count()
            if sz > max_sz:
                max_sz = sz
    return len(edges), max_sz, total


def hypergraph_count_python_k3(n: int, weak: bool = True) -> Tuple[int, int, int]:
    """Pure Python reverse-ordered abstract 3-uniform hypergraph counter."""
    m = 1 << n
    raw_edges = build_forbidden_hyperedges(n, 3, weak=weak)
    ban_pair = [[0] * m for _ in range(m)]
    for a, b, c in raw_edges:
        ra, rb, rc = sorted((m - 1 - a, m - 1 - b, m - 1 - c))
        ban_pair[ra][rb] |= 1 << rc
    full_mask = (1 << m) - 1
    max_sz = 0
    chosen: List[int] = []

    def dfs(idx: int, ban: int) -> int:
        nonlocal max_sz
        avail = (~ban) & full_mask & ~((1 << idx) - 1)
        if avail == 0:
            if len(chosen) > max_sz:
                max_sz = len(chosen)
            return 1
        if (avail & (avail - 1)) == 0:
            if len(chosen) + 1 > max_sz:
                max_sz = len(chosen) + 1
            return 2
        lsb = avail & -avail
        x = lsb.bit_length() - 1
        cnt = dfs(x + 1, ban)
        nban = ban
        for u in chosen:
            nban |= ban_pair[u][x]
        chosen.append(x)
        cnt += dfs(x + 1, nban)
        chosen.pop()
        return cnt

    total = dfs(0, 0)
    return len(raw_edges), max_sz, total


def compile_cpp_solver(workdir: str) -> str:
    """Compile the independent C++17 reverse-ordered hypergraph solver."""
    gxx = shutil.which("g++")
    if not gxx:
        raise RuntimeError("g++ not found in PATH")
    src = os.path.join(workdir, "neon_hypergraph_solver.cpp")
    exe = os.path.join(workdir, "neon_hypergraph_solver")
    with open(src, "w", encoding="utf-8") as fh:
        fh.write(CPP_HYPERGRAPH_SOLVER)
    subprocess.run([gxx, "-O3", "-std=c++17", src, "-o", exe], check=True)
    return exe


def run_cpp_solver(exe: str, n: int, k: int, weak: bool = True) -> Tuple[int, int, int]:
    proc = subprocess.run(
        [exe, str(n), str(k), "1" if weak else "0"],
        check=True,
        capture_output=True,
        text=True,
    )
    parts = proc.stdout.strip().split()
    return int(parts[0]), int(parts[1]), int(parts[2])


def canonical_digest(terms: List[int]) -> Dict[str, object]:
    canonical = ",".join(str(int(t)) for t in terms)
    sha = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return {"canonical": canonical, "sha256": sha, "int12": int(sha[:12], 16)}


def verify_all(include_strong_k4_n5: bool = False) -> Dict[str, object]:
    with tempfile.TemporaryDirectory(prefix="neon_coi0_wd_", dir=os.getcwd()) as td:
        exe = compile_cpp_solver(td)
        res: Dict[str, object] = {"weak_k3": [], "weak_k4": []}
        for k, key in ((3, "weak_k3"), (4, "weak_k4")):
            rows = []
            for n in range(6):
                ec, mx, tot = run_cpp_solver(exe, n, k, weak=True)
                if n <= 4:
                    eb, mxb, totb = brute_force_count(n, k, weak=True)
                    assert (ec, mx, tot) == (eb, mxb, totb), f"Brute mismatch k={k} n={n}"
                if k == 3:
                    ep, mxp, totp = hypergraph_count_python_k3(n, weak=True)
                    assert (ec, mx, tot) == (ep, mxp, totp), f"Python mismatch k=3 n={n}"
                rows.append({"n": n, "hyperedges": ec, "fw": mx, "Tw": tot})
            res[key] = rows
        if include_strong_k4_n5:
            ec, mx, tot = run_cpp_solver(exe, 5, 4, weak=False)
            res["strong_k4_n5"] = {"hyperedges": ec, "f": mx, "T": tot}
    tw3 = [r["Tw"] for r in res["weak_k3"]]
    tw4 = [r["Tw"] for r in res["weak_k4"]]
    res["Tw_3_0_to_5"] = tw3
    res["Tw_4_0_to_5"] = tw4
    res["Tw_3_digest"] = canonical_digest(tw3)
    res["Tw_4_digest"] = canonical_digest(tw4)
    return res


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
