#!/usr/bin/env python3
"""
Exact dual-engine (Python + C++) census of Chen-Chvatal metric lines and
Sylvester-Gallai ordinary metric lines (size 2) across all 273,192 non-isomorphic
connected graphs on n = 2..9 vertices (OEIS A001349).

Cross-references:
- BLG-1661D99B: Erdos #210 (Euclidean ordinary lines f(7)=3, Kelly-Moser 1958)
- V15-TUR-20261205062013-EC8DF0: n=2..7 baseline (995 connected graphs)
- Chen & Chvatal (2008), Discrete Applied Mathematics 156(11), 2101-2108
"""

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import time

CPP_SOURCE = r'''
#include <iostream>
#include <vector>
#include <string>
#include <cstdint>
#include <algorithm>

static inline bool has_bridge(int n, const uint16_t* adj) {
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
    long long total = 0, U_cc = 0, N_cc = 0, Z_ord = 0, E_cc = 0, cc_viol = 0, br_nou = 0, bl_u = 0;
    int min_ell = 1000000;
    std::vector<std::string> wits;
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
        bool br = has_bridge(n, adj);
        if (br && !has_u) br_nou++;
        if (!br && has_u) bl_u++;
        if (has_u) U_cc++;
        else {
            N_cc++;
            if (ell < n) cc_viol++;
            if (ell < min_ell) { min_ell = ell; wits.clear(); wits.push_back(line); }
            else if (ell == min_ell && wits.size() < 5) wits.push_back(line);
            if (ell == n) E_cc++;
            if (ord_c == 0) Z_ord++;
        }
    }
    std::cout << "{\"n\":" << target_n << ",\"A001349\":" << total
              << ",\"U_cc\":" << U_cc << ",\"N_cc\":" << N_cc
              << ",\"Z_ord\":" << Z_ord << ",\"E_cc\":" << E_cc
              << ",\"min_ell\":" << (min_ell == 1000000 ? -1 : min_ell)
              << ",\"bridgeless_with_univ\":" << bl_u
              << ",\"cc_viol\":" << cc_viol << ",\"br_nou\":" << br_nou
              << ",\"min_ell_witnesses\":[";
    for (size_t i = 0; i < wits.size(); ++i) { if (i) std::cout << ","; std::cout << "\"" << wits[i] << "\""; }
    std::cout << "]}\n";
    return 0;
}
'''


def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def has_bridge_py(n, adj):
    full = (1 << n) - 1
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            if not ((au >> v) & 1):
                continue
            seen = 1
            q = [0]
            head = 0
            while head < len(q):
                x = q[head]; head += 1
                nb = adj[x]
                if x == u:
                    nb &= ~(1 << v)
                elif x == v:
                    nb &= ~(1 << u)
                while nb:
                    lsb = nb & -nb
                    y = lsb.bit_length() - 1
                    nb ^= lsb
                    if not (seen & lsb):
                        seen |= lsb
                        q.append(y)
            if seen != full:
                return True
    return False


def analyze_py(n, adj):
    dist = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = [s]
        head = 0
        while head < len(q):
            u = q[head]; head += 1
            du = d[u] + 1
            nb = adj[u]
            while nb:
                lsb = nb & -nb
                v = lsb.bit_length() - 1
                nb ^= lsb
                if d[v] == -1:
                    d[v] = du
                    q.append(v)
        dist.append(d)
    lines = set()
    has_u = False
    full = (1 << n) - 1
    for u in range(n):
        du = dist[u]
        for v in range(u + 1, n):
            dv = dist[v]
            duv = du[v]
            L = 0
            for x in range(n):
                dxu, dxv = du[x], dv[x]
                if dxu + dxv == duv or duv + dxv == dxu or dxu + duv == dxv:
                    L |= 1 << x
            if L == full:
                has_u = True
            lines.add(L)
    ord_c = sum(1 for L in lines if bin(L).count("1") == 2)
    return len(lines), has_u, ord_c


def run_python_n(geng_bin, n):
    proc = subprocess.run([geng_bin, "-c", "-q", str(n)], capture_output=True, text=True, check=True)
    g6s = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    u_cnt = nou_cnt = z_cnt = e_cnt = cc_viol = br_nou = bl_u = 0
    min_ell = 10**9
    wits = []
    for g6 in g6s:
        nn, adj = parse_g6(g6)
        ell, has_u, ord_c = analyze_py(nn, adj)
        br = has_bridge_py(nn, adj)
        if br and not has_u:
            br_nou += 1
        if (not br) and has_u:
            bl_u += 1
        if has_u:
            u_cnt += 1
        else:
            nou_cnt += 1
            if ell < n:
                cc_viol += 1
            if ell < min_ell:
                min_ell = ell
                wits = [g6]
            elif ell == min_ell and len(wits) < 5:
                wits.append(g6)
            if ell == n:
                e_cnt += 1
            if ord_c == 0:
                z_cnt += 1
    return {
        "n": n, "A001349": len(g6s), "U_cc": u_cnt, "N_cc": nou_cnt,
        "Z_ord": z_cnt, "E_cc": e_cnt, "min_ell": -1 if min_ell == 10**9 else min_ell,
        "bridgeless_with_univ": bl_u, "cc_viol": cc_viol, "br_nou": br_nou,
        "min_ell_witnesses": wits,
    }


def main():
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    gpp_bin = shutil.which("g++")
    assert geng_bin is not None, "nauty-geng not found in PATH"
    assert gpp_bin is not None, "g++ not found in PATH"

    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "cc_exact.cpp")
        bin_path = os.path.join(td, "cc_exact")
        with open(cpp_path, "w", encoding="utf-8") as f:
            f.write(CPP_SOURCE)
        subprocess.run([gpp_bin, "-O3", "-std=c++17", cpp_path, "-o", bin_path], check=True)

        cpp_rows = []
        for n in range(2, 10):
            p1 = subprocess.Popen([geng_bin, "-c", "-q", str(n)], stdout=subprocess.PIPE)
            p2 = subprocess.Popen([bin_path, str(n)], stdin=p1.stdout, stdout=subprocess.PIPE, text=True)
            p1.stdout.close()
            out, _ = p2.communicate()
            assert p2.returncode == 0 and p1.wait() == 0
            cpp_rows.append(json.loads(out.strip()))

    py_rows = [run_python_n(geng_bin, n) for n in range(2, 9)]
    for r_py, r_cpp in zip(py_rows, cpp_rows[:7]):
        assert r_py == r_cpp, f"Python/C++ mismatch at n={r_py['n']}: {r_py} != {r_cpp}"

    summary = {
        "A001349_2_9": [r["A001349"] for r in cpp_rows],
        "U_cc_2_9": [r["U_cc"] for r in cpp_rows],
        "N_cc_2_9": [r["N_cc"] for r in cpp_rows],
        "Z_ord_2_9": [r["Z_ord"] for r in cpp_rows],
        "E_cc_2_9": [r["E_cc"] for r in cpp_rows],
        "min_ell_2_9": [r["min_ell"] for r in cpp_rows],
        "bridgeless_with_univ_2_9": [r["bridgeless_with_univ"] for r in cpp_rows],
        "min_ell_witnesses_3_9": {str(r["n"]): r["min_ell_witnesses"] for r in cpp_rows[1:]},
        "cc_violations": sum(r["cc_viol"] for r in cpp_rows),
        "bridge_violations": sum(r["br_nou"] for r in cpp_rows),
        "py_cpp_exact_match_n2_n8": True,
    }
    assert summary["A001349_2_9"] == [1, 2, 6, 21, 112, 853, 11117, 261080]
    assert summary["U_cc_2_9"] == [1, 1, 5, 15, 87, 593, 6951, 131525]
    assert summary["N_cc_2_9"] == [0, 1, 1, 6, 25, 260, 4166, 129555]
    assert summary["Z_ord_2_9"] == [0, 0, 0, 2, 11, 147, 2807, 100350]
    assert summary["E_cc_2_9"] == [0, 1, 0, 0, 0, 0, 0, 0]
    assert summary["min_ell_2_9"] == [-1, 3, 6, 6, 9, 9, 12, 12]
    assert summary["bridgeless_with_univ_2_9"] == [0, 0, 2, 5, 35, 242, 3237, 67887]
    assert summary["cc_violations"] == 0
    assert summary["bridge_violations"] == 0

    payload = json.dumps(summary, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(payload)
    print("SHA256:", digest)
    print(f"ELAPSED_SEC: {time.time() - t0:.3f}")


if __name__ == "__main__":
    main()
