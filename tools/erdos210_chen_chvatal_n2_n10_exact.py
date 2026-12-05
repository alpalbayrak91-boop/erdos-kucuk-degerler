#!/usr/bin/env python3
"""
Exact dual-engine (fast bitmask/diam-2/Tarjan C++ + independent brute-force BFS C++)
census of Chen-Chvatal metric lines and Sylvester-Gallai ordinary metric lines (size 2)
across all 11,989,763 non-isomorphic connected graphs on n = 2..10 vertices (OEIS A001349).

Also verifies the non-multipartite extremal witness at n=10:
  L(K_5) = complement(Petersen) = srg(10, 6, 3, 4), ell = 15 = min_ell(10),
and checks the infinite triangular-graph family L(K_m) (m = 5..8):
  ell(L(K_m)) = C(m, 2) + C(m, 4), has_universal = False, ord = 0.

Cross-references:
- BLG-1661D99B (Erdos #210), BLG-4D1AFFBA (n=2..9 baseline by hortazork@gmail.com)
- V15-TUR-20261205062013-EC8DF0, V15-TUR-20261205125326-15DDFC
- Chen & Chvatal (2008), Discrete Applied Mathematics 156(11), 2101-2108
"""

import hashlib
import json
import math
import os
import shutil
import subprocess
import tempfile
import time
from itertools import combinations

CPP_FAST = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

static inline bool has_bridge_tarjan(int n, const uint16_t* adj) {
    int disc[16] = {0}, low[16] = {0}, parent[16], iter[16], st[16];
    for (int i = 0; i < n; ++i) { parent[i] = -1; iter[i] = adj[i]; }
    int timer = 0, top = 0;
    st[top++] = 0;
    disc[0] = low[0] = ++timer;
    while (top > 0) {
        int u = st[top - 1];
        uint16_t rem = (uint16_t)iter[u];
        if (rem) {
            int v = __builtin_ctz(rem);
            iter[u] = rem & (rem - 1);
            if (!disc[v]) {
                parent[v] = u;
                disc[v] = low[v] = ++timer;
                st[top++] = v;
            } else if (v != parent[u]) {
                if (disc[v] < low[u]) low[u] = disc[v];
            }
        } else {
            top--;
            int p = parent[u];
            if (p != -1) {
                if (low[u] < low[p]) low[p] = low[u];
                if (low[u] > disc[p]) return true;
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    int target_n = std::stoi(argv[1]);
    if (target_n < 2 || target_n > 10) return 2;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    const uint16_t full_mask = (uint16_t)((1u << target_n) - 1u);
    long long total = 0, U_cc = 0, N_cc = 0, Z_ord = 0, E_cc = 0;
    long long cc_viol = 0, br_nou = 0, bl_u = 0, min_ell_count = 0;
    int min_ell = 1000000;
    std::vector<std::string> wits;
    std::string line;
    uint16_t adj[16], reach[16][16];
    uint8_t dist[16][16], ecc[16];

    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        int n = (int)(line[0] - 63);
        if (n != target_n) continue;
        total++;
        for (int i = 0; i < n; ++i) adj[i] = 0;
        int bp = 0, cv = 0, idx = 1;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bp == 0) { cv = (int)(line[idx++] - 63); bp = 6; }
                bp--;
                if ((cv >> bp) & 1) {
                    adj[i] |= (uint16_t)(1u << j);
                    adj[j] |= (uint16_t)(1u << i);
                }
            }
        }

        bool diam_le_2 = true;
        for (int s = 0; s < n; ++s) {
            uint16_t vis = (uint16_t)((1u << s) | adj[s]);
            if (vis == full_mask) continue;
            uint16_t nb = adj[s], vis2 = vis;
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= (uint16_t)(nb - 1);
                vis2 |= adj[v];
            }
            if (vis2 != full_mask) { diam_le_2 = false; break; }
        }

        bool has_u = false;
        int ell = 0, ord_c = 0;
        uint64_t seen[16] = {0};

        if (diam_le_2) {
            for (int u = 0; u < n && !has_u; ++u) {
                uint16_t au = adj[u], bu = (uint16_t)(1u << u);
                for (int v = u + 1; v < n; ++v) {
                    uint16_t L = ((au >> v) & 1u)
                        ? (uint16_t)(au ^ adj[v])
                        : (uint16_t)(bu | (1u << v) | (au & adj[v]));
                    if (L == full_mask) { has_u = true; break; }
                    uint64_t bit = 1ULL << (L & 63u);
                    int word = L >> 6;
                    if (!(seen[word] & bit)) {
                        seen[word] |= bit;
                        ell++;
                        if (__builtin_popcount(L) == 2) ord_c++;
                    }
                }
            }
        } else {
            for (int s = 0; s < n; ++s) {
                uint16_t cur = (uint16_t)(1u << s), vis = cur;
                reach[s][0] = cur;
                dist[s][s] = 0;
                uint8_t d = 0;
                while (vis != full_mask) {
                    d++;
                    uint16_t nxt = 0, tmp = cur;
                    while (tmp) {
                        int u = __builtin_ctz(tmp);
                        tmp &= (uint16_t)(tmp - 1);
                        nxt |= adj[u];
                    }
                    nxt &= (uint16_t)~vis;
                    reach[s][d] = nxt;
                    vis |= nxt;
                    cur = nxt;
                    uint16_t t2 = nxt;
                    while (t2) {
                        int v = __builtin_ctz(t2);
                        t2 &= (uint16_t)(t2 - 1);
                        dist[s][v] = d;
                    }
                }
                ecc[s] = d;
            }
            for (int u = 0; u < n && !has_u; ++u) {
                uint8_t eu = ecc[u];
                for (int v = u + 1; v < n; ++v) {
                    uint8_t ev = ecc[v], d = dist[u][v];
                    uint16_t L = 0;
                    for (int k = 0; k <= d; ++k) {
                        if (k <= eu && (d - k) <= ev) L |= (uint16_t)(reach[u][k] & reach[v][d - k]);
                    }
                    for (int k = 0; k <= ev && k + d <= eu; ++k) L |= (uint16_t)(reach[u][k + d] & reach[v][k]);
                    for (int k = 0; k <= eu && k + d <= ev; ++k) L |= (uint16_t)(reach[u][k] & reach[v][k + d]);
                    if (L == full_mask) { has_u = true; break; }
                    uint64_t bit = 1ULL << (L & 63u);
                    int word = L >> 6;
                    if (!(seen[word] & bit)) {
                        seen[word] |= bit;
                        ell++;
                        if (__builtin_popcount(L) == 2) ord_c++;
                    }
                }
            }
        }

        bool br = has_bridge_tarjan(n, adj);
        if (br && !has_u) br_nou++;
        if (!br && has_u) bl_u++;
        if (has_u) U_cc++;
        else {
            N_cc++;
            if (ell < n) cc_viol++;
            if (ell < min_ell) {
                min_ell = ell;
                min_ell_count = 1;
                wits.clear();
                wits.push_back(line);
            } else if (ell == min_ell) {
                min_ell_count++;
                if (wits.size() < 10) wits.push_back(line);
            }
            if (ell == n) E_cc++;
            if (ord_c == 0) Z_ord++;
        }
    }
    std::cout << "{\"n\":" << target_n << ",\"A001349\":" << total
              << ",\"U_cc\":" << U_cc << ",\"N_cc\":" << N_cc
              << ",\"Z_ord\":" << Z_ord << ",\"E_cc\":" << E_cc
              << ",\"min_ell\":" << (min_ell == 1000000 ? -1 : min_ell)
              << ",\"min_ell_count\":" << min_ell_count
              << ",\"bridgeless_with_univ\":" << bl_u
              << ",\"cc_viol\":" << cc_viol << ",\"br_nou\":" << br_nou
              << ",\"min_ell_witnesses\":[";
    for (size_t i = 0; i < wits.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << "\"" << wits[i] << "\"";
    }
    std::cout << "]}\n";
    return 0;
}
'''

CPP_BF = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>

static inline bool has_bridge_bf(int n, const uint16_t* adj) {
    uint16_t full = (uint16_t)((1u << n) - 1u);
    for (int u = 0; u < n; ++u) {
        uint16_t au = adj[u];
        for (int v = u + 1; v < n; ++v) {
            if (!((au >> v) & 1u)) continue;
            uint16_t seen = 1u;
            int q[16], head = 0, tail = 0;
            q[tail++] = 0;
            while (head < tail) {
                int x = q[head++];
                uint16_t nb = adj[x];
                if (x == u) nb &= (uint16_t)~(1u << v);
                else if (x == v) nb &= (uint16_t)~(1u << u);
                nb &= (uint16_t)~seen;
                while (nb) {
                    int y = __builtin_ctz(nb);
                    nb &= (uint16_t)(nb - 1);
                    seen |= (uint16_t)(1u << y);
                    q[tail++] = y;
                }
            }
            if (seen != full) return true;
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    int target_n = std::stoi(argv[1]);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    uint16_t full_mask = (uint16_t)((1u << target_n) - 1u);
    long long total = 0, U_cc = 0, N_cc = 0, Z_ord = 0, E_cc = 0, cc_viol = 0, br_nou = 0, bl_u = 0, min_ell_count = 0;
    int min_ell = 1000000;
    std::string line;
    uint16_t adj[16], lines[128];
    uint8_t dist[16][16];
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        int n = (int)(line[0] - 63);
        if (n != target_n) continue;
        total++;
        for (int i = 0; i < n; ++i) adj[i] = 0;
        int bp = 0, cv = 0, idx = 1;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bp == 0) { cv = (int)(line[idx++] - 63); bp = 6; }
                bp--;
                if ((cv >> bp) & 1) { adj[i] |= (uint16_t)(1u << j); adj[j] |= (uint16_t)(1u << i); }
            }
        }
        for (int s = 0; s < n; ++s) {
            for (int i = 0; i < n; ++i) dist[s][i] = 255;
            dist[s][s] = 0;
            int q[16], head = 0, tail = 0;
            q[tail++] = s;
            uint16_t vis = (uint16_t)(1u << s);
            while (head < tail) {
                int u = q[head++];
                uint8_t du = (uint8_t)(dist[s][u] + 1);
                uint16_t nb = (uint16_t)(adj[u] & ~vis);
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= (uint16_t)(nb - 1);
                    vis |= (uint16_t)(1u << v);
                    dist[s][v] = du;
                    q[tail++] = v;
                }
            }
        }
        int lc = 0;
        bool has_u = false;
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                uint8_t duv = dist[u][v];
                uint16_t L = 0;
                for (int x = 0; x < n; ++x) {
                    uint8_t dxu = dist[u][x], dxv = dist[v][x];
                    if (dxu + dxv == duv || duv + dxv == dxu || dxu + duv == dxv) L |= (uint16_t)(1u << x);
                }
                if (L == full_mask) has_u = true;
                lines[lc++] = L;
            }
        }
        std::sort(lines, lines + lc);
        int ell = (int)(std::unique(lines, lines + lc) - lines);
        int ord_c = 0;
        for (int i = 0; i < ell; ++i) if (__builtin_popcount(lines[i]) == 2) ord_c++;
        bool br = has_bridge_bf(n, adj);
        if (br && !has_u) br_nou++;
        if (!br && has_u) bl_u++;
        if (has_u) U_cc++;
        else {
            N_cc++;
            if (ell < n) cc_viol++;
            if (ell < min_ell) { min_ell = ell; min_ell_count = 1; }
            else if (ell == min_ell) min_ell_count++;
            if (ell == n) E_cc++;
            if (ord_c == 0) Z_ord++;
        }
    }
    std::cout << "{\"n\":" << target_n << ",\"A001349\":" << total
              << ",\"U_cc\":" << U_cc << ",\"N_cc\":" << N_cc
              << ",\"Z_ord\":" << Z_ord << ",\"E_cc\":" << E_cc
              << ",\"min_ell\":" << (min_ell == 1000000 ? -1 : min_ell)
              << ",\"min_ell_count\":" << min_ell_count
              << ",\"bridgeless_with_univ\":" << bl_u
              << ",\"cc_viol\":" << cc_viol << ",\"br_nou\":" << br_nou << "}\n";
    return 0;
}
'''


def run_sharded(geng_bin, bin_path, n, shards=2):
    if shards <= 1 or n < 9:
        p1 = subprocess.Popen([geng_bin, "-c", "-q", str(n)], stdout=subprocess.PIPE)
        p2 = subprocess.Popen([bin_path, str(n)], stdin=p1.stdout, stdout=subprocess.PIPE, text=True)
        p1.stdout.close()
        out, _ = p2.communicate()
        assert p2.returncode == 0 and p1.wait() == 0
        return json.loads(out.strip())

    procs = []
    for r in range(shards):
        p1 = subprocess.Popen([geng_bin, "-c", "-q", str(n), f"{r}/{shards}"], stdout=subprocess.PIPE)
        p2 = subprocess.Popen([bin_path, str(n)], stdin=p1.stdout, stdout=subprocess.PIPE, text=True)
        p1.stdout.close()
        procs.append((p1, p2))

    parts = []
    for p1, p2 in procs:
        out, _ = p2.communicate()
        assert p2.returncode == 0 and p1.wait() == 0
        parts.append(json.loads(out.strip()))

    agg = {
        "n": n,
        "A001349": sum(p["A001349"] for p in parts),
        "U_cc": sum(p["U_cc"] for p in parts),
        "N_cc": sum(p["N_cc"] for p in parts),
        "Z_ord": sum(p["Z_ord"] for p in parts),
        "E_cc": sum(p["E_cc"] for p in parts),
        "bridgeless_with_univ": sum(p["bridgeless_with_univ"] for p in parts),
        "cc_viol": sum(p["cc_viol"] for p in parts),
        "br_nou": sum(p["br_nou"] for p in parts),
    }
    valid_mins = [p["min_ell"] for p in parts if p["min_ell"] != -1]
    if not valid_mins:
        agg["min_ell"] = -1
        agg["min_ell_count"] = 0
        if "min_ell_witnesses" in parts[0]:
            agg["min_ell_witnesses"] = []
    else:
        m_val = min(valid_mins)
        agg["min_ell"] = m_val
        agg["min_ell_count"] = sum(p["min_ell_count"] for p in parts if p["min_ell"] == m_val)
        if "min_ell_witnesses" in parts[0]:
            wits = []
            for p in parts:
                if p["min_ell"] == m_val:
                    wits.extend(p["min_ell_witnesses"])
            agg["min_ell_witnesses"] = sorted(wits)[:10]
    return agg


def verify_triangular_family():
    results = {}
    for m in range(5, 9):
        edges = list(combinations(range(m), 2))
        n = len(edges)
        adj = [0] * n
        for i, e1 in enumerate(edges):
            for j, e2 in enumerate(edges):
                if i != j and (set(e1) & set(e2)):
                    adj[i] |= 1 << j
        full = (1 << n) - 1
        lines = set()
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    L = adj[u] ^ adj[v]
                else:
                    L = (1 << u) | (1 << v) | (adj[u] & adj[v])
                lines.add(L)
        sizes = sorted(bin(L).count("1") for L in lines)
        pred = math.comb(m, 2) + math.comb(m, 4)
        assert len(lines) == pred
        assert full not in lines
        assert all(s > 2 for s in sizes)
        results[str(m)] = {"n": n, "ell": len(lines), "has_u": False, "ord": 0, "min_line_size": min(sizes), "max_line_size": max(sizes)}
    return results


def main():
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    gpp_bin = shutil.which("g++")
    assert geng_bin is not None, "nauty-geng not found"
    assert gpp_bin is not None, "g++ not found"

    t0 = time.time()
    shards = min(4, max(1, os.cpu_count() or 2))
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as td:
        fast_cpp = os.path.join(td, "cc_fast.cpp")
        fast_bin = os.path.join(td, "cc_fast")
        bf_cpp = os.path.join(td, "cc_bf.cpp")
        bf_bin = os.path.join(td, "cc_bf")
        with open(fast_cpp, "w", encoding="utf-8") as f:
            f.write(CPP_FAST)
        with open(bf_cpp, "w", encoding="utf-8") as f:
            f.write(CPP_BF)
        subprocess.run([gpp_bin, "-O3", "-std=c++17", fast_cpp, "-o", fast_bin], check=True)
        subprocess.run([gpp_bin, "-O3", "-std=c++17", bf_cpp, "-o", bf_bin], check=True)

        fast_rows = [run_sharded(geng_bin, fast_bin, n, shards=shards) for n in range(2, 11)]
        bf_rows = [run_sharded(geng_bin, bf_bin, n, shards=shards) for n in range(2, 11)]

    for r_f, r_b in zip(fast_rows, bf_rows):
        rf_cmp = {k: v for k, v in r_f.items() if k != "min_ell_witnesses"}
        assert rf_cmp == r_b, f"Dual-engine mismatch at n={r_f['n']}: {rf_cmp} != {r_b}"

    lk_results = verify_triangular_family()
    summary = {
        "A001349_2_10": [r["A001349"] for r in fast_rows],
        "U_cc_2_10": [r["U_cc"] for r in fast_rows],
        "N_cc_2_10": [r["N_cc"] for r in fast_rows],
        "Z_ord_2_10": [r["Z_ord"] for r in fast_rows],
        "E_cc_2_10": [r["E_cc"] for r in fast_rows],
        "min_ell_2_10": [r["min_ell"] for r in fast_rows],
        "min_ell_count_2_10": [r["min_ell_count"] for r in fast_rows],
        "bridgeless_with_univ_2_10": [r["bridgeless_with_univ"] for r in fast_rows],
        "min_ell_witnesses_3_10": {str(r["n"]): r["min_ell_witnesses"] for r in fast_rows[1:]},
        "cc_violations": sum(r["cc_viol"] for r in fast_rows),
        "bridge_violations": sum(r["br_nou"] for r in fast_rows),
        "dual_engine_exact_match_n2_n10": True,
        "triangular_family_L_Km_5_8": lk_results,
    }
    assert summary["A001349_2_10"] == [1, 2, 6, 21, 112, 853, 11117, 261080, 11716571]
    assert summary["U_cc_2_10"] == [1, 1, 5, 15, 87, 593, 6951, 131525, 4348902]
    assert summary["N_cc_2_10"] == [0, 1, 1, 6, 25, 260, 4166, 129555, 7367669]
    assert summary["Z_ord_2_10"] == [0, 0, 0, 2, 11, 147, 2807, 100350, 6274829]
    assert summary["E_cc_2_10"] == [0, 1, 0, 0, 0, 0, 0, 0, 0]
    assert summary["min_ell_2_10"] == [-1, 3, 6, 6, 9, 9, 12, 12, 15]
    assert summary["min_ell_count_2_10"] == [0, 1, 1, 1, 2, 1, 2, 1, 3]
    assert summary["bridgeless_with_univ_2_10"] == [0, 0, 2, 5, 35, 242, 3237, 67887, 2436699]
    assert summary["cc_violations"] == 0
    assert summary["bridge_violations"] == 0
    assert "IUZurzmmo" in summary["min_ell_witnesses_3_10"]["10"]

    payload = json.dumps(summary, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(payload)
    print("SHA256:", digest)
    print(f"ELAPSED_SEC: {time.time() - t0:.3f}")


if __name__ == "__main__":
    main()
