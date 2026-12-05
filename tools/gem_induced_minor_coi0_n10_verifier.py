"""COI=0 Independent Referee Verifier, n=9..10 Exact Extension, and Closed-Form
3-Connected Cograph / Gem-Induced-Minor-Free Enumeration.

Primary mathematical reference:
  Clement Dallard, Cindy Schnyder (2026-12-03),
  'The structure of Gem-induced-minor-free graphs', https://arxiv.org/abs/2612.05586v1

What this module verifies and computes:
  1. Independent COI=0 verification of n = 1..8 counts reported in BLG-1FBEFF52
     (OEIS-05129-D7C8CE-1..4) AND extension to n = 9 and n = 10 across all
     12,005,168 unlabeled 10-vertex graphs (11,716,571 connected) via an embedded
     ANSI C (gcc -O3) + nauty-geng / geng cut-vertex block-splitting solver:
       - All unlabeled Gem-induced-minor-free graphs g(1..10):
         [1, 2, 4, 11, 33, 125, 497, 2190, 10109, 49016]
       - Connected unlabeled Gem-induced-minor-free graphs c(1..10):
         [1, 1, 2, 6, 20, 82, 338, 1540, 7259, 35818]
       - 2-connected unlabeled Gem-induced-minor-free graphs b(3..10):
         [1, 3, 9, 29, 74, 215, 609, 1815]
       - 3-connected unlabeled Gem-induced-minor-free graphs t(4..10):
         [1, 3, 12, 33, 105, 325, 1024]
       - Minimal forbidden induced subgraphs m(5..10):
         [1, 11, 26, 51, 86, 145]
  2. Exact closed-form linear identities over connected cograph counts C(n) = A000669(n):
       - 2-connected unlabeled cographs (n >= 3): b_cograph(n) = C(n) - C(n - 1)
       - 3-connected unlabeled cographs (n >= 4): t_cograph(n) = C(n) - C(n - 1) - 2*C(n - 2)
       - 3-connected Gem-induced-minor-free graphs (n >= 4, via Dallard-Schnyder Cor. 1.2):
         t(n) = C(n) - C(n - 1) - 2*C(n - 2) + (1 if n == 6 else 0)
     Cross-checked against truncated Euler polynomials [x^n] prod_{k=1}^{n-3} (1 - x^k)^{-C(k)}
     for all n = 4..25.
  3. Explicit infinite family F_r (n = r + 5 >= 5) of 2-connected minimal forbidden induced
     subgraphs with cyclomatic number beta(F_r) = 3, constructively proving m(n) >= 1 for all n >= 5.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import combinations, permutations
import json
from math import comb
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

A000084_EXPECTED_1_TO_10 = [1, 2, 4, 10, 24, 66, 180, 522, 1532, 4624]
A000669_EXPECTED_1_TO_10 = [1, 1, 2, 5, 12, 33, 90, 261, 766, 2312]

G_ALL_1_TO_10 = [1, 2, 4, 11, 33, 125, 497, 2190, 10109, 49016]
C_CONN_1_TO_10 = [1, 1, 2, 6, 20, 82, 338, 1540, 7259, 35818]
B_2CONN_3_TO_10 = [1, 3, 9, 29, 74, 215, 609, 1815]
T_3CONN_4_TO_10 = [1, 3, 12, 33, 105, 325, 1024]
M_MIN_FORB_5_TO_10 = [1, 11, 26, 51, 86, 145]
TRICONN_NON_COGRAPH_1_TO_10 = [0, 0, 0, 0, 0, 1, 0, 0, 0, 0]

_C_SOLVER_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static inline int popc(uint32_t x) { return __builtin_popcount(x); }
static inline int ctz(uint32_t x) { return __builtin_ctz(x); }

static int parse_g6(const char *s, uint16_t *adj) {
    int n = s[0] - 63;
    for (int i = 0; i < n; i++) adj[i] = 0;
    int idx = 1, bit = -1, cur = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (bit < 0) { cur = s[idx++] - 63; bit = 5; }
            if ((cur >> bit) & 1) {
                adj[i] |= (1u << j);
                adj[j] |= (1u << i);
            }
            bit--;
        }
    }
    return n;
}

static uint32_t first_comp(const uint16_t *adj, uint32_t keep) {
    if (!keep) return 0;
    uint32_t lsb = keep & -keep;
    uint32_t vis = lsb, fr = lsb;
    while (fr) {
        uint32_t nxt = 0, f = fr;
        while (f) {
            int u = ctz(f); f &= f - 1;
            nxt |= (adj[u] & keep) & ~vis;
        }
        vis |= nxt; fr = nxt;
    }
    return vis;
}

static int is_3conn(int n, const uint16_t *adj) {
    if (n <= 3) return 0;
    uint32_t full = (1u << n) - 1u;
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            uint32_t keep = full ^ (1u << u) ^ (1u << v);
            if (first_comp(adj, keep) != keep) return 0;
        }
    }
    return 1;
}

static int has_induced_p4_mask(const uint16_t *adj, uint32_t mask) {
    uint32_t ma = mask;
    while (ma) {
        int a = ctz(ma); ma &= ma - 1;
        uint32_t nb_a = adj[a] & mask;
        uint32_t mb = nb_a;
        while (mb) {
            int b = ctz(mb); mb &= mb - 1;
            uint32_t mc = (adj[b] & mask) & ~nb_a & ~(1u << a);
            while (mc) {
                int c = ctz(mc); mc &= mc - 1;
                if ((adj[c] & mask) & ~nb_a & ~(adj[b] & mask) & ~(1u << a) & ~(1u << b)) return 1;
            }
        }
    }
    return 0;
}

static int has_induced_gem_mask(const uint16_t *adj, uint32_t mask) {
    if (popc(mask) < 5) return 0;
    uint32_t mv = mask;
    while (mv) {
        int v = ctz(mv); mv &= mv - 1;
        uint32_t nb = adj[v] & mask;
        if (popc(nb) >= 4 && has_induced_p4_mask(adj, nb)) return 1;
    }
    return 0;
}

static void extract_sub(const uint16_t *adj, uint32_t mask, uint16_t *sub, int *sn) {
    int verts[16], m = 0;
    uint32_t x = mask;
    while (x) { verts[m++] = ctz(x); x &= x - 1; }
    for (int i = 0; i < m; i++) {
        uint16_t row = 0;
        uint32_t ai = adj[verts[i]];
        for (int j = 0; j < m; j++) {
            if ((ai >> verts[j]) & 1) row |= (1u << j);
        }
        sub[i] = row;
    }
    *sn = m;
}

static int has_gem_iminor_2conn(int n, const uint16_t *adj) {
    if (n < 5) return 0;
    uint32_t full = (1u << n) - 1u;
    int edges = 0;
    for (int i = 0; i < n; i++) edges += popc(adj[i]);
    edges >>= 1;
    if (edges - n + 1 < 3) return 0;
    if (!has_induced_p4_mask(adj, full)) return 0;
    if (has_induced_gem_mask(adj, full)) return 1;
    if (n == 5) return 0;

    uint16_t conn[4096], nbr[4096];
    int nconn = 0;
    int max_bag = n - 4;
    uint32_t lim = 1u << n;
    for (uint32_t m = 1; m < lim; m++) {
        if (popc(m) > max_bag) continue;
        if (first_comp(adj, m) == m) {
            uint32_t nb = 0, x = m;
            while (x) { int u = ctz(x); x &= x - 1; nb |= adj[u]; }
            conn[nconn] = (uint16_t)m;
            nbr[nconn] = (uint16_t)(nb & ~m);
            nconn++;
        }
    }

    int cand2[4096], cand3[4096];
    for (int i1 = 0; i1 < nconn; i1++) {
        uint32_t b1 = conn[i1], nb1 = nbr[i1];
        if (popc(full ^ (b1 | nb1)) < 2) continue;
        for (int i4 = i1 + 1; i4 < nconn; i4++) {
            uint32_t b4 = conn[i4], nb4 = nbr[i4];
            if ((b1 & b4) || (nb1 & b4)) continue;
            uint32_t b14 = b1 | b4;
            if (popc(b14) > n - 3) continue;
            int n2 = 0, n3 = 0;
            for (int k = 0; k < nconn; k++) {
                uint32_t bk = conn[k];
                if (bk & b14) continue;
                int c1 = (bk & nb1) != 0;
                int c4 = (bk & nb4) != 0;
                if (c1 && !c4) cand2[n2++] = k;
                else if (c4 && !c1) cand3[n3++] = k;
            }
            if (!n2 || !n3) continue;
            for (int a = 0; a < n2; a++) {
                int i2 = cand2[a];
                uint32_t b2 = conn[i2], nb2 = nbr[i2];
                uint32_t b124 = b14 | b2;
                if (popc(b124) > n - 2) continue;
                for (int b = 0; b < n3; b++) {
                    int i3 = cand3[b];
                    uint32_t b3 = conn[i3];
                    if ((b2 & b3) || !(nb2 & b3)) continue;
                    uint32_t rem = full ^ (b124 | b3);
                    if (!rem) continue;
                    uint32_t unvis = rem;
                    while (unvis) {
                        uint32_t comp = first_comp(adj, unvis);
                        unvis ^= comp;
                        uint32_t cnb = 0, x = comp;
                        while (x) { int u = ctz(x); x &= x - 1; cnb |= adj[u]; }
                        if ((cnb & b1) && (cnb & b2) && (cnb & b3) && (cnb & b4)) return 1;
                    }
                }
            }
        }
    }
    return 0;
}

static int has_gem_iminor_mask(const uint16_t *adj, uint32_t mask) {
    int k = popc(mask);
    if (k < 5) return 0;
    uint32_t c1 = first_comp(adj, mask);
    if (c1 != mask) {
        return has_gem_iminor_mask(adj, c1) || has_gem_iminor_mask(adj, mask ^ c1);
    }
    uint32_t mv = mask;
    while (mv) {
        int v = ctz(mv); mv &= mv - 1;
        uint32_t rest = mask ^ (1u << v);
        uint32_t comp = first_comp(adj, rest);
        if (comp != rest) {
            return has_gem_iminor_mask(adj, comp | (1u << v)) ||
                   has_gem_iminor_mask(adj, (rest ^ comp) | (1u << v));
        }
    }
    uint16_t sub[16]; int sn = 0;
    extract_sub(adj, mask, sub, &sn);
    return has_gem_iminor_2conn(sn, sub);
}

int main(int argc, char **argv) {
    const char *geng_bin = argv[1];
    int n = atoi(argv[2]);
    int res = atoi(argv[3]);
    int mod = atoi(argv[4]);
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "%s -cq %d %d/%d", geng_bin, n, res, mod);
    FILE *fp = popen(cmd, "r");
    if (!fp) return 2;
    char line[128];
    long conn_total = 0, c_free = 0, b_free = 0, t_free = 0, co_conn = 0, t_non_co = 0, m_forb = 0;
    uint16_t adj[16];
    uint32_t full = (1u << n) - 1u;
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] < 63) continue;
        int vn = parse_g6(line, adj);
        if (vn != n) continue;
        conn_total++;
        if (!has_induced_p4_mask(adj, full)) co_conn++;
        int is2 = 1;
        uint32_t cut_c1 = 0; int cut_v = -1;
        if (n <= 2) is2 = 0;
        else {
            for (int v = 0; v < n; v++) {
                uint32_t rest = full ^ (1u << v);
                uint32_t comp = first_comp(adj, rest);
                if (comp != rest) { is2 = 0; cut_v = v; cut_c1 = comp; break; }
            }
        }
        if (!is2) {
            int gm = (n >= 5) ? (has_gem_iminor_mask(adj, cut_c1 | (1u << cut_v)) ||
                                 has_gem_iminor_mask(adj, ((full ^ (1u << cut_v)) ^ cut_c1) | (1u << cut_v))) : 0;
            if (!gm) c_free++;
        } else {
            if (n < 5) { c_free++; b_free++; if (is_3conn(n, adj)) t_free++; continue; }
            if (has_induced_gem_mask(adj, full)) {
                if (n == 5) m_forb++;
                continue;
            }
            int sub_has = 0;
            for (int v = 0; v < n; v++) {
                if (has_gem_iminor_mask(adj, full ^ (1u << v))) { sub_has = 1; break; }
            }
            if (sub_has) continue;
            if (!has_gem_iminor_2conn(n, adj)) {
                c_free++; b_free++;
                if (is_3conn(n, adj)) {
                    t_free++;
                    if (has_induced_p4_mask(adj, full)) t_non_co++;
                }
            } else {
                m_forb++;
            }
        }
    }
    pclose(fp);
    printf("%ld %ld %ld %ld %ld %ld %ld\n", conn_total, c_free, b_free, t_free, co_conn, t_non_co, m_forb);
    return 0;
}
"""


def euler_transform_poly(c_seq: list[int], max_deg: int) -> list[int]:
    """Return coefficients [0..max_deg] of prod_{k=1}^{len(c_seq)-1} (1 - x^k)^{-c_seq[k]}."""
    poly = [0] * (max_deg + 1)
    poly[0] = 1
    for k in range(1, len(c_seq)):
        ck = c_seq[k]
        if ck == 0 or k > max_deg:
            continue
        nxt = list(poly)
        for j in range(k, max_deg + 1):
            for r in range(1, j // k + 1):
                if poly[j - r * k]:
                    nxt[j] += poly[j - r * k] * comb(ck + r - 1, r)
        poly = nxt
    return poly


def compute_cograph_connectivity_sequences(max_n: int = 25) -> dict[str, list[int]]:
    """Compute A000084, A000669, 2-connected cographs, 3-connected cographs, and t(n)."""
    c_conn = [0] * (max_n + 1)
    a_all = [0] * (max_n + 1)
    c_conn[1] = 1
    a_all[1] = 1
    for m in range(2, max_n + 1):
        c_conn[m] = euler_transform_poly(c_conn[:m], m)[m]
        a_all[m] = 2 * c_conn[m]

    b_co_euler = [euler_transform_poly(c_conn[: n - 1], n)[n] for n in range(3, max_n + 1)]
    b_co_closed = [c_conn[n] - c_conn[n - 1] for n in range(3, max_n + 1)]
    assert b_co_euler == b_co_closed, f"2-conn cograph formula mismatch: {b_co_euler} vs {b_co_closed}"

    t_co_euler = [euler_transform_poly(c_conn[: n - 2], n)[n] for n in range(4, max_n + 1)]
    t_co_closed = [
        c_conn[n] - c_conn[n - 1] - 2 * c_conn[n - 2] for n in range(4, max_n + 1)
    ]
    assert t_co_euler == t_co_closed, f"3-conn cograph formula mismatch: {t_co_euler} vs {t_co_closed}"

    t_gem_closed = [
        t_co_closed[n - 4] + (1 if n == 6 else 0) for n in range(4, max_n + 1)
    ]
    return {
        "A000084_1_to_max": a_all[1:],
        "A000669_1_to_max": c_conn[1:],
        "b_cograph_3_to_max": b_co_closed,
        "t_cograph_4_to_max": t_co_closed,
        "t_gem_4_to_max": t_gem_closed,
    }


def build_minimal_obstruction_Fr(n: int) -> list[int]:
    """Construct the explicit n-vertex minimal forbidden induced subgraph F_{n-5} (n >= 5)
    with cyclomatic number beta(F_{n-5}) = 3 by subdividing the central P4 edge v2-v3
    of Gem with r = n - 5 apex-non-adjacent vertices."""
    if n < 5:
        raise ValueError("n must be >= 5")
    r = n - 5
    adj = [0] * n

    def add_edge(u: int, v: int) -> None:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    for v in (1, 2, 3, 4):
        add_edge(0, v)
    add_edge(1, 2)
    add_edge(3, 4)
    if r == 0:
        add_edge(2, 3)
    else:
        chain = [2] + list(range(5, 5 + r)) + [3]
        for u, v in zip(chain, chain[1:]):
            add_edge(u, v)
    return adj


def delete_vertex(n: int, adj: list[int], v: int) -> list[int]:
    low_mask = (1 << v) - 1
    out = []
    for i in range(n):
        if i == v:
            continue
        a = adj[i]
        out.append((a & low_mask) | ((a >> (v + 1)) << v))
    return out


def is_k_connected_py(n: int, adj: list[int], k: int) -> bool:
    if n <= k:
        return False
    full = (1 << n) - 1
    for rem in combinations(range(n), k - 1) if k >= 1 else [()]:
        rm = 0
        for r in rem:
            rm |= 1 << r
        keep = full ^ rm
        lsb = keep & -keep
        vis = lsb
        fr = lsb
        while fr:
            nxt = 0
            f = fr
            while f:
                b = f & -f
                nxt |= (adj[b.bit_length() - 1] & keep) & ~vis
                f ^= b
            vis |= nxt
            fr = nxt
        if vis != keep:
            return False
    return True


def has_induced_p4_py(n: int, adj: list[int]) -> bool:
    for a in range(n):
        nb_a = adj[a]
        mb = nb_a
        while mb:
            bb = mb & -mb
            b = bb.bit_length() - 1
            mb ^= bb
            mc = adj[b] & ~nb_a & ~(1 << a)
            while mc:
                bc = mc & -mc
                c = bc.bit_length() - 1
                mc ^= bc
                if adj[c] & ~nb_a & ~adj[b] & ~(1 << a) & ~(1 << b):
                    return True
    return False


def has_induced_gem_py(n: int, adj: list[int]) -> bool:
    if n < 5:
        return False
    for v0 in range(n):
        nb = adj[v0]
        if nb.bit_count() < 4:
            continue
        verts = [i for i in range(n) if (nb >> i) & 1]
        m = len(verts)
        sub = [0] * m
        for i in range(m):
            vi = verts[i]
            for j in range(i + 1, m):
                if (adj[vi] >> verts[j]) & 1:
                    sub[i] |= 1 << j
                    sub[j] |= 1 << i
        if has_induced_p4_py(m, sub):
            return True
    return False


def has_gem_iminor_py(n: int, adj: list[int]) -> bool:
    """Exact pure-Python branch-set Gem induced minor detector."""
    if n < 5:
        return False
    if has_induced_gem_py(n, adj):
        return True
    if n == 5 or not has_induced_p4_py(n, adj):
        return False
    conn = []
    nbr = {}
    max_bag = n - 4
    for mask in range(1, 1 << n):
        if mask.bit_count() > max_bag:
            continue
        lsb = mask & -mask
        vis = lsb
        fr = lsb
        while fr:
            nxt = 0
            f = fr
            while f:
                b = f & -f
                nxt |= (adj[b.bit_length() - 1] & mask) & ~vis
                f ^= b
            vis |= nxt
            fr = nxt
        if vis == mask:
            conn.append(mask)
            nb = 0
            x = mask
            while x:
                b = x & -x
                nb |= adj[b.bit_length() - 1]
                x ^= b
            nbr[mask] = nb & ~mask
    full = (1 << n) - 1
    for b1 in conn:
        nb1 = nbr[b1]
        for b4 in conn:
            if b4 <= b1 or (b1 & b4) or (nb1 & b4):
                continue
            b14 = b1 | b4
            if b14.bit_count() > n - 3:
                continue
            nb4 = nbr[b4]
            cand2 = [bk for bk in conn if not (bk & b14) and (bk & nb1) and not (bk & nb4)]
            cand3 = [bk for bk in conn if not (bk & b14) and (bk & nb4) and not (bk & nb1)]
            for b2 in cand2:
                nb2 = nbr[b2]
                b124 = b14 | b2
                if b124.bit_count() > n - 2:
                    continue
                for b3 in cand3:
                    if (b2 & b3) or not (nb2 & b3):
                        continue
                    rem = full ^ (b124 | b3)
                    if not rem:
                        continue
                    unvis = rem
                    while unvis:
                        lsb = unvis & -unvis
                        comp = lsb
                        fr = lsb
                        while fr:
                            nxt = 0
                            f = fr
                            while f:
                                b = f & -f
                                nxt |= (adj[b.bit_length() - 1] & rem) & ~comp
                                f ^= b
                            comp |= nxt
                            fr = nxt
                        unvis ^= comp
                        c_nb = 0
                        x = comp
                        while x:
                            b = x & -x
                            c_nb |= adj[b.bit_length() - 1]
                            x ^= b
                        if (c_nb & b1) and (c_nb & b2) and (c_nb & b3) and (c_nb & b4):
                            return True
    return False


def canonical_key_py(n: int, adj: list[int]) -> tuple[int, int]:
    degs = [a.bit_count() for a in adj]
    sigs = [
        (degs[i], tuple(sorted(degs[j] for j in range(n) if (adj[i] >> j) & 1)))
        for i in range(n)
    ]
    groups: dict[tuple, list[int]] = {}
    for i, s in enumerate(sigs):
        groups.setdefault(s, []).append(i)
    ordered = [groups[s] for s in sorted(groups.keys())]
    if max(len(g) for g in ordered) > 4:
        sigs2 = [
            (sigs[i], tuple(sorted(sigs[j] for j in range(n) if (adj[i] >> j) & 1)))
            for i in range(n)
        ]
        groups2: dict[tuple, list[int]] = {}
        for i, s in enumerate(sigs2):
            groups2.setdefault(s, []).append(i)
        ordered = [groups2[s] for s in sorted(groups2.keys())]
    best = None

    def gen(idx: int, perm: list[int]) -> None:
        nonlocal best
        if idx == len(ordered):
            code = 0
            bit = 0
            for i in range(n):
                ai = adj[perm[i]]
                for j in range(i + 1, n):
                    if (ai >> perm[j]) & 1:
                        code |= 1 << bit
                    bit += 1
            if best is None or code < best:
                best = code
            return
        grp = ordered[idx]
        for p in permutations(grp):
            perm.extend(p)
            gen(idx + 1, perm)
            del perm[-len(grp) :]

    gen(0, [])
    assert best is not None
    return (n, best)


def enumerate_pure_python(max_n: int = 7) -> dict[str, list[int]]:
    """Pure-Python hereditary fallback enumerator (works for arbitrary max_n >= 1)."""
    gem_free = {1: {canonical_key_py(1, [0]): [0]}}
    g_seq = [1]
    c_seq = [1]
    b_seq = []
    t_seq = []
    m_seq = []
    t_non_co = [0]
    for n in range(2, max_n + 1):
        prev = gem_free[n - 1]
        cands = {}
        for prev_adj in prev.values():
            for mask in range(1 << (n - 1)):
                na = list(prev_adj) + [mask]
                for i in range(n - 1):
                    if (mask >> i) & 1:
                        na[i] |= 1 << (n - 1)
                if has_induced_gem_py(n, na):
                    if n == 5:
                        cands[canonical_key_py(n, na)] = na
                    continue
                k = canonical_key_py(n, na)
                if k in cands:
                    continue
                if all(canonical_key_py(n - 1, delete_vertex(n, na, v)) in prev for v in range(n - 1)):
                    cands[k] = na
        cur = {}
        forb = 0
        for k, a in cands.items():
            if not is_k_connected_py(n, a, 2):
                cur[k] = a
            elif not has_gem_iminor_py(n, a):
                cur[k] = a
            else:
                forb += 1
        gem_free[n] = cur
        g_seq.append(len(cur))
        c_seq.append(sum(1 for a in cur.values() if is_k_connected_py(n, a, 1)))
        if n >= 3:
            b_seq.append(sum(1 for a in cur.values() if is_k_connected_py(n, a, 2)))
        if n >= 4:
            t_seq.append(sum(1 for a in cur.values() if is_k_connected_py(n, a, 3)))
        if n >= 5:
            m_seq.append(forb)
        t_non_co.append(
            sum(1 for a in cur.values() if is_k_connected_py(n, a, 3) and has_induced_p4_py(n, a))
        )
    assert euler_transform_poly([0] + c_seq, max_n)[1:] == g_seq
    return {
        "g_all": g_seq,
        "c_connected": c_seq,
        "b_2connected": b_seq,
        "t_3connected": t_seq,
        "m_min_forbidden": m_seq,
        "triconn_non_cograph": t_non_co,
    }


def find_geng_binary() -> str | None:
    for name in ("nauty-geng", "geng"):
        p = shutil.which(name)
        if p:
            return p
    return None


def enumerate_c_nauty(max_n: int = 9, workers: int = 8) -> dict[str, object]:
    """Compile embedded ANSI C solver and run exact enumeration with nauty-geng up to max_n."""
    gcc_bin = shutil.which("gcc")
    geng_bin = find_geng_binary()
    if not gcc_bin or not geng_bin:
        raise RuntimeError("gcc and nauty-geng/geng are required for C+nauty enumeration")
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmpd:
        c_path = Path(tmpd) / "gem_iminor_solver.c"
        bin_path = Path(tmpd) / "gem_iminor_solver"
        c_path.write_text(_C_SOLVER_SRC, encoding="utf-8")
        subprocess.run(
            [gcc_bin, "-O3", "-mpopcnt", str(c_path), "-o", str(bin_path)],
            check=True,
        )
        c_seq = []
        b_seq = []
        t_seq = []
        m_seq = []
        co_conn_seq = []
        t_non_co = []
        conn_totals = []
        for n in range(1, max_n + 1):
            mod = 96 if n >= 10 else (12 if n >= 8 else 1)
            def _run_shard(r: int) -> list[int]:
                out = subprocess.check_output(
                    [str(bin_path), geng_bin, str(n), str(r), str(mod)],
                    text=True,
                ).strip()
                return [int(x) for x in out.split()]

            if mod == 1:
                shards = [_run_shard(0)]
            else:
                with ThreadPoolExecutor(max_workers=workers) as ex:
                    shards = list(ex.map(_run_shard, range(mod)))
            sums = [sum(row[i] for row in shards) for i in range(7)]
            conn_totals.append(sums[0])
            c_seq.append(sums[1])
            if n >= 3:
                b_seq.append(sums[2])
            if n >= 4:
                t_seq.append(sums[3])
            co_conn_seq.append(sums[4])
            t_non_co.append(sums[5])
            if n >= 5:
                m_seq.append(sums[6])

        g_seq = euler_transform_poly([0] + c_seq, max_n)[1:]
        assert co_conn_seq == A000669_EXPECTED_1_TO_10[:max_n]
        return {
            "max_n": max_n,
            "conn_graph_totals_A001349": conn_totals,
            "g_all": g_seq,
            "c_connected": c_seq,
            "b_2connected": b_seq,
            "t_3connected": t_seq,
            "m_min_forbidden": m_seq,
            "cographs_connected_A000669": co_conn_seq,
            "triconn_non_cograph": t_non_co,
            "elapsed_s": round(time.time() - t0, 3),
        }


def verify_Fr_family(max_n: int = 9) -> list[dict[str, object]]:
    """Verify that F_{n-5} is a 2-connected minimal forbidden induced subgraph for n = 5..max_n."""
    records = []
    for n in range(5, max_n + 1):
        adj = build_minimal_obstruction_Fr(n)
        edges = sum(a.bit_count() for a in adj) // 2
        biconn = is_k_connected_py(n, adj, 2)
        has_self = has_gem_iminor_py(n, adj)
        any_sub = any(
            has_gem_iminor_py(n - 1, delete_vertex(n, adj, v)) for v in range(n)
        )
        assert biconn and has_self and (not any_sub) and (edges == n + 2)
        records.append(
            {
                "n": n,
                "edges": edges,
                "cyclomatic_beta": edges - n + 1,
                "is_2connected": biconn,
                "has_gem_induced_minor": has_self,
                "any_proper_induced_subgraph_has_gem": any_sub,
            }
        )
    return records


def main() -> None:
    parser = argparse.ArgumentParser(description="Gem-induced-minor-free COI=0 verifier")
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    parser.add_argument("--write-cert", type=str, default="")
    args = parser.parse_args()

    co_seqs = compute_cograph_connectivity_sequences(25)
    fr_records = verify_Fr_family(9)
    py_n6 = enumerate_pure_python(6)
    c_res = enumerate_c_nauty(args.max_n, workers=args.workers)

    assert py_n6["g_all"] == c_res["g_all"][:6]
    assert py_n6["c_connected"] == c_res["c_connected"][:6]
    assert py_n6["b_2connected"] == c_res["b_2connected"][:4]
    assert py_n6["t_3connected"] == c_res["t_3connected"][:3]
    assert py_n6["m_min_forbidden"] == c_res["m_min_forbidden"][:2]

    n_lim = args.max_n
    assert c_res["g_all"] == G_ALL_1_TO_10[:n_lim]
    assert c_res["c_connected"] == C_CONN_1_TO_10[:n_lim]
    assert c_res["b_2connected"] == B_2CONN_3_TO_10[: max(0, n_lim - 2)]
    assert c_res["t_3connected"] == T_3CONN_4_TO_10[: max(0, n_lim - 3)]
    assert c_res["m_min_forbidden"] == M_MIN_FORB_5_TO_10[: max(0, n_lim - 4)]
    assert c_res["triconn_non_cograph"] == TRICONN_NON_COGRAPH_1_TO_10[:n_lim]
    assert c_res["t_3connected"] == co_seqs["t_gem_4_to_max"][: max(0, n_lim - 3)]

    script_bytes = Path(__file__).read_bytes()
    payload = {
        "schema": "alplab.konu12.gem_induced_minor_coi0.v1",
        "task_id": "IS-BLG-1FBEFF52",
        "primary_source": "https://arxiv.org/abs/2612.05586v1",
        "verifier_sha256": hashlib.sha256(script_bytes).hexdigest(),
        "c_nauty_enumeration": c_res,
        "closed_form_cograph_sequences_up_to_20": {
            k: v[:17] for k, v in co_seqs.items()
        },
        "minimal_obstruction_family_Fr_n5_to_9": fr_records,
        "all_assertions_passed": True,
    }
    if args.write_cert:
        out_p = Path(args.write_cert)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
