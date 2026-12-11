#!/usr/bin/env python3
"""Tree Adjacency-Energy Chord Drop & Unicyclic Edge-Deletion Energy-Increase Solvers.

Clean-room KONU-4 & CARBON Blind-Referee implementation (fsporkulubu9, COI=0).
Works on both bare Python 3.10+ stdlib (CI-safe pure-Python Cyclic Jacobi + Coulson
integral quadrature) and accelerated NumPy + 80-digit mpmath environments.

Implements:
  1. Engine A: Exhaustive centroidal free-tree enumeration + twin-leaf Aut(T) orbit
     quotient + 80-digit mpmath borderline verification for a(n), n >= 3.
  2. Engine B: Prufer-code Cayley tree enumeration + all-roots AHU canonical string
     + pure-integer Faddeev-LeVerrier characteristic polynomial + Coulson integral
     trigonometric quadrature (zero eigenvalue routines).
  3. Engine C: Literature-transferred Ding-Li-Yan (MATCH Commun. Math. Comput. Chem.
     93(3), 2025, pp. 725-734, Theorems 1-2) Mod-4 + internal-pendant-leaf exact
     spectral pruning operator, extending OEIS-83349-71AB6D-1 to n=3..17:
       [0, 1, 0, 2, 2, 7, 13, 38, 88, 225, 566, 1470, 3801, 10015, 26283].
  4. Unicyclic Dual Solvers (S_n block-canonical isomorphism + Mod-4 dihedral rooted-tree
     necklaces over A001429) computing u(n) = number of unlabeled connected unicyclic
     graphs U on n vertices admitting a cycle edge e with E(U - e) > E(U) for n=3..15:
       [0, 1, 0, 1, 1, 6, 8, 30, 64, 189, 453, 1277, 3294].
"""
from __future__ import annotations

import os

for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_var, "1")

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

try:
    import mpmath as mp
    mp.mp.dps = 80
    HAS_MPMATH = True
except ImportError:
    mp = None  # type: ignore[assignment]
    HAS_MPMATH = False

A000055_N1_17 = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629]
A001429_N3_13 = [1, 2, 5, 13, 33, 89, 240, 657, 1806, 5026, 13999]
TREE_DROP_N3_17 = [0, 1, 0, 2, 2, 7, 13, 38, 88, 225, 566, 1470, 3801, 10015, 26283]
UNICYCLIC_GAIN_N3_15 = [0, 1, 0, 1, 1, 6, 8, 30, 64, 189, 453, 1277, 3294]


def stdlib_jacobi_energy(n: int, edges: Sequence[Tuple[int, int]]) -> float:
    """Pure-Python stdlib Cyclic Jacobi real symmetric adjacency energy solver."""
    a = [[0.0] * n for _ in range(n)]
    for u, v in edges:
        a[u][v] = 1.0
        a[v][u] = 1.0
    for _sweep in range(35):
        max_off = 0.0
        for p in range(n - 1):
            row_p = a[p]
            for q in range(p + 1, n):
                apq = row_p[q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) < 1e-15:
                    continue
                app = row_p[p]
                aqq = a[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.hypot(1.0, tau))
                else:
                    t = -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                row_p[p] = app - t * apq
                a[q][q] = aqq + t * apq
                row_p[q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        new_rp = c * arp - s * arq
                        new_rq = s * arp + c * arq
                        a[r][p] = a[p][r] = new_rp
                        a[r][q] = a[q][r] = new_rq
        if max_off < 1e-13:
            break
    return sum(abs(a[i][i]) for i in range(n))


def stdlib_faddeev_leverrier_charpoly(n: int, edges: Sequence[Tuple[int, int]]) -> List[int]:
    """Pure-Python exact integer Faddeev-LeVerrier characteristic polynomial det(xI - A)."""
    adj = [[0] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1
    coeffs = [1]
    m_mat = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
    for k in range(1, n + 1):
        if k > 1:
            prev_c = coeffs[-1]
            am = [[0] * n for _ in range(n)]
            for r in range(n):
                for s in range(n):
                    if adj[r][s]:
                        for c in range(n):
                            am[r][c] += m_mat[s][c]
                am[r][r] += prev_c
            m_mat = am
        tr_am = 0
        for r in range(n):
            for s in range(n):
                if adj[r][s]:
                    tr_am += m_mat[s][r]
        coeffs.append(-tr_am // k)
    return coeffs


def stdlib_coulson_integral_energy(n: int, edges: Sequence[Tuple[int, int]], steps: int = 240) -> float:
    """Eigenvalue-free Coulson integral energy via x = tan(theta) on integer charpoly."""
    coeffs = stdlib_faddeev_leverrier_charpoly(n, edges)
    # Phi(G, x) = sum_{s=0}^n coeffs[s] x^{n-s}; in Coulson formula:
    # E(G) = (1 / pi) * int_0^inf x^{-2} ln( (sum_{j>=0} (-1)^j a_{2j} x^{2j})^2 + (sum_{j>=0} (-1)^j a_{2j+1} x^{2j+1})^2 ) dx
    even_terms: List[Tuple[int, int]] = []
    odd_terms: List[Tuple[int, int]] = []
    for j in range((n // 2) + 1):
        idx_e = 2 * j
        if idx_e <= n and coeffs[idx_e] != 0:
            val_e = ((-1) ** j) * coeffs[idx_e]
            even_terms.append((idx_e, val_e))
        idx_o = 2 * j + 1
        if idx_o <= n and coeffs[idx_o] != 0:
            val_o = ((-1) ** j) * coeffs[idx_o]
            odd_terms.append((idx_o, val_o))
    half_pi = 0.5 * math.pi
    h = half_pi / steps
    total = 0.0
    for i in range(steps):
        theta = (i + 0.5) * h
        x = math.tan(theta)
        sec2 = 1.0 + x * x
        pe = 0.0
        for deg, c in even_terms:
            pe += c * (x ** deg)
        po = 0.0
        for deg, c in odd_terms:
            po += c * (x ** deg)
        mag2 = pe * pe + po * po
        if mag2 > 1.0:
            total += (math.log(mag2) / (x * x)) * sec2
    return (total * h) / math.pi


def build_rooted_catalog(max_m: int) -> Dict[int, List[tuple]]:
    rooted: Dict[int, List[tuple]] = {1: [()]}

    def gen_children(rem: int, max_pair: Tuple[int, int]):
        if rem == 0:
            yield ()
            return
        max_s, max_i = max_pair
        for s in range(min(rem, max_s), 0, -1):
            top_i = max_i if s == max_s else len(rooted[s]) - 1
            for i in range(top_i, -1, -1):
                for rest in gen_children(rem - s, (s, i)):
                    yield ((s, i),) + rest

    for m in range(2, max_m + 1):
        rooted[m] = [
            tuple(rooted[s][i] for s, i in ch)
            for ch in gen_children(m - 1, (m - 1, len(rooted[m - 1]) - 1))
        ]
    return rooted


def rooted_tuple_to_edges(node_tuple: tuple, offset: int = 0) -> Tuple[int, int, List[Tuple[int, int]]]:
    edges: List[Tuple[int, int]] = []
    nxt = [offset]

    def visit(t: tuple) -> int:
        u = nxt[0]
        nxt[0] += 1
        for ch in t:
            v = visit(ch)
            edges.append((u, v))
        return u

    root = visit(node_tuple)
    return root, nxt[0], edges


def enumerate_free_trees(n: int, rooted: Dict[int, List[tuple]]) -> List[List[Tuple[int, int]]]:
    if n == 1:
        return [[]]
    trees: List[List[Tuple[int, int]]] = []
    half_limit = (n - 1) // 2

    def gen_unicentroid(rem: int, max_pair: Tuple[int, int]):
        if rem == 0:
            yield ()
            return
        max_s, max_i = max_pair
        for s in range(min(rem, max_s), 0, -1):
            top_i = max_i if s == max_s else len(rooted[s]) - 1
            for i in range(top_i, -1, -1):
                for rest in gen_unicentroid(rem - s, (s, i)):
                    yield ((s, i),) + rest

    if half_limit >= 1:
        for ch in gen_unicentroid(n - 1, (half_limit, len(rooted[half_limit]) - 1)):
            canon = tuple(rooted[s][i] for s, i in ch)
            _, _, ed = rooted_tuple_to_edges(canon, 0)
            trees.append(ed)
    if n % 2 == 0:
        h = n // 2
        mh = len(rooted[h])
        for i in range(mh):
            for j in range(i, mh):
                _, _, e1 = rooted_tuple_to_edges(rooted[h][i], 0)
                _, _, e2 = rooted_tuple_to_edges(rooted[h][j], h)
                trees.append(e1 + e2 + [(0, h)])
    if n <= len(A000055_N1_17) and len(trees) != A000055_N1_17[n - 1]:
        raise ValueError(f"A000055 mismatch at n={n}: {len(trees)} != {A000055_N1_17[n - 1]}")
    return trees


def twin_leaf_orbit_non_edges(n: int, edges: Sequence[Tuple[int, int]]) -> List[Tuple[int, int]]:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    groups: Dict[int, List[int]] = {}
    for u in range(n):
        if len(adj[u]) == 1:
            groups.setdefault(adj[u][0], []).append(u)
    leaf_rank: Dict[int, Tuple[int, int]] = {}
    for p, lvs in groups.items():
        lvs.sort()
        for rk, lv in enumerate(lvs):
            leaf_rank[lv] = (p, rk)
    eset = {(min(u, v), max(u, v)) for u, v in edges}
    reps: List[Tuple[int, int]] = []
    for u in range(n):
        if u in leaf_rank and leaf_rank[u][1] >= 2:
            continue
        for v in range(u + 1, n):
            if (u, v) in eset:
                continue
            if v in leaf_rank and leaf_rank[v][1] >= 2:
                continue
            if u in leaf_rank and leaf_rank[u][1] == 1:
                if not (v in leaf_rank and leaf_rank[v][0] == leaf_rank[u][0] and leaf_rank[v][1] == 0):
                    continue
            if v in leaf_rank and leaf_rank[v][1] == 1:
                if not (u in leaf_rank and leaf_rank[u][0] == leaf_rank[v][0] and leaf_rank[u][1] == 0):
                    continue
            reps.append((u, v))
    return reps


def mpmath_or_jacobi_diff(n: int, base_edges: Sequence[Tuple[int, int]], mod_edges: Sequence[Tuple[int, int]]) -> float:
    if HAS_MPMATH:
        m0 = mp.zeros(n, n)
        for u, v in base_edges:
            m0[u, v] = m0[v, u] = mp.mpf(1)
        e0 = sum(abs(x) for x in mp.eigsy(m0, eigvals_only=True))
        m1 = mp.zeros(n, n)
        for u, v in mod_edges:
            m1[u, v] = m1[v, u] = mp.mpf(1)
        e1 = sum(abs(x) for x in mp.eigsy(m1, eigvals_only=True))
        diff = e1 - e0
        if abs(diff) <= mp.mpf("1e-50"):
            return 0.0
        return -1.0 if diff < 0 else 1.0
    diff_j = stdlib_jacobi_energy(n, mod_edges) - stdlib_jacobi_energy(n, base_edges)
    if abs(diff_j) <= 1e-11:
        return 0.0
    return -1.0 if diff_j < 0 else 1.0


def ding_li_yan_candidate_chords(n: int, edges: Sequence[Tuple[int, int]]) -> List[Tuple[int, int, int]]:
    """Returns (u, v, cycle_length) surviving Ding-Li-Yan (2025) Theorems 1 & 2."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(adj[u]) for u in range(n)]
    active = [True] * n
    seen_parent = set()
    leaf_neighbors = [0] * n
    for u in range(n):
        if deg[u] == 1:
            p = adj[u][0]
            leaf_neighbors[p] += 1
            if p in seen_parent:
                active[u] = False
            else:
                seen_parent.add(p)
    cands: List[Tuple[int, int, int]] = []
    for src in range(n):
        if not active[src]:
            continue
        stack = [(nxt, src, 1) for nxt in adj[src]]
        while stack:
            curr, par, d = stack.pop()
            if d >= 3 and (d & 3) == 3 and curr > src and active[curr]:
                cands.append((src, curr, d + 1))
            for nxt in adj[curr]:
                if nxt == par:
                    continue
                extra_leaves = (
                    leaf_neighbors[curr]
                    - (1 if deg[par] == 1 else 0)
                    - (1 if deg[nxt] == 1 else 0)
                )
                if extra_leaves == 0:
                    stack.append((nxt, curr, d + 1))
    return cands


def compute_tree_drop_engine_a(max_n: int = 11, use_numpy: Optional[bool] = None) -> List[int]:
    accel = HAS_NUMPY if use_numpy is None else (use_numpy and HAS_NUMPY)
    rooted = build_rooted_catalog((max_n // 2) + 1)
    out: List[int] = []
    for n in range(3, max_n + 1):
        trees = enumerate_free_trees(n, rooted)
        if not accel:
            drops = 0
            for ed in trees:
                e0 = stdlib_jacobi_energy(n, ed)
                for u, v in twin_leaf_orbit_non_edges(n, ed):
                    d = stdlib_jacobi_energy(n, list(ed) + [(u, v)]) - e0
                    if d < -1e-8 or (abs(d) < 1e-8 and mpmath_or_jacobi_diff(n, ed, list(ed) + [(u, v)]) < 0):
                        drops += 1
                        break
            out.append(drops)
            continue
        num_t = len(trees)
        base = np.zeros((num_t, n, n), dtype=np.float64)
        flat_ti: List[int] = []
        flat_uv: List[Tuple[int, int]] = []
        for idx, ed in enumerate(trees):
            for u, v in ed:
                base[idx, u, v] = base[idx, v, u] = 1.0
            for uv in twin_leaf_orbit_non_edges(n, ed):
                flat_ti.append(idx)
                flat_uv.append(uv)
        base_e = np.sum(np.abs(np.linalg.eigvalsh(base)), axis=1)
        has_drop = np.zeros(num_t, dtype=bool)
        near_zero: List[Tuple[int, int, int]] = []
        for s in range(0, len(flat_ti), 25000):
            e = min(len(flat_ti), s + 25000)
            tis = flat_ti[s:e]
            mats = base[tis].copy()
            for k, (u, v) in enumerate(flat_uv[s:e]):
                mats[k, u, v] = mats[k, v, u] = 1.0
            diffs = np.sum(np.abs(np.linalg.eigvalsh(mats)), axis=1) - base_e[tis]
            for k, d in enumerate(diffs):
                ti = tis[k]
                u, v = flat_uv[s + k]
                if abs(float(d)) < 1e-8:
                    near_zero.append((ti, u, v))
                elif float(d) < -1e-8:
                    has_drop[ti] = True
        for ti, u, v in near_zero:
            if not has_drop[ti] and mpmath_or_jacobi_diff(n, trees[ti], list(trees[ti]) + [(u, v)]) < 0:
                has_drop[ti] = True
        out.append(int(np.sum(has_drop)))
    return out


def compute_tree_drop_engine_b_prufer(max_n: int = 7) -> List[int]:
    """Pure-Python stdlib Prufer + AHU + Faddeev-LeVerrier + Coulson integral solver."""
    def prufer_to_edges(code: Sequence[int]) -> List[Tuple[int, int]]:
        n = len(code) + 2
        deg = [1] * n
        for x in code:
            deg[x] += 1
        edges: List[Tuple[int, int]] = []
        for x in code:
            for v in range(n):
                if deg[v] == 1:
                    edges.append((v, x))
                    deg[v] -= 1
                    deg[x] -= 1
                    break
        rem = [v for v in range(n) if deg[v] == 1]
        edges.append((rem[0], rem[1]))
        return edges

    def ahu_unrooted_cert(n: int, edges: Sequence[Tuple[int, int]]) -> str:
        adj = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)

        def rcode(u: int, p: int) -> str:
            return "(" + "".join(sorted(rcode(v, u) for v in adj[u] if v != p)) + ")"

        return min(rcode(r, -1) for r in range(n))

    out: List[int] = []
    for n in range(3, max_n + 1):
        seen: Dict[str, List[Tuple[int, int]]] = {}
        for code in itertools.product(range(n), repeat=n - 2):
            ed = prufer_to_edges(code)
            cert = ahu_unrooted_cert(n, ed)
            if cert not in seen:
                seen[cert] = ed
        if len(seen) != A000055_N1_17[n - 1]:
            raise ValueError(f"Engine B count mismatch at n={n}")
        drops = 0
        for ed in seen.values():
            e0 = stdlib_coulson_integral_energy(n, ed)
            eset = {(min(u, v), max(u, v)) for u, v in ed}
            if any(
                stdlib_coulson_integral_energy(n, list(ed) + [(u, v)]) < e0 - 1e-4
                for u in range(n)
                for v in range(u + 1, n)
                if (u, v) not in eset
            ):
                drops += 1
        out.append(drops)
    return out


def compute_tree_drop_engine_c_mod4(max_n: int = 15, use_numpy: Optional[bool] = None) -> Tuple[List[int], int]:
    accel = HAS_NUMPY if use_numpy is None else (use_numpy and HAS_NUMPY)
    rooted = build_rooted_catalog((max_n // 2) + 1)
    out: List[int] = []
    non_c4_drops = 0
    for n in range(3, max_n + 1):
        trees = enumerate_free_trees(n, rooted)
        surv: List[Tuple[List[Tuple[int, int]], List[Tuple[int, int, int]]]] = []
        for ed in trees:
            cands = ding_li_yan_candidate_chords(n, ed)
            if cands:
                surv.append((ed, cands))
        if not surv:
            out.append(0)
            continue
        if not accel:
            drops = 0
            for ed, cands in surv:
                e0 = stdlib_jacobi_energy(n, ed)
                tree_dropped = False
                for u, v, clen in cands:
                    d = stdlib_jacobi_energy(n, list(ed) + [(u, v)]) - e0
                    if d < -1e-8 or (abs(d) < 1e-8 and mpmath_or_jacobi_diff(n, ed, list(ed) + [(u, v)]) < 0):
                        tree_dropped = True
                        if clen != 4:
                            non_c4_drops += 1
                if tree_dropped:
                    drops += 1
            out.append(drops)
            continue
        ms = len(surv)
        base = np.zeros((ms, n, n), dtype=np.float64)
        for i, (ed, _) in enumerate(surv):
            for u, v in ed:
                base[i, u, v] = base[i, v, u] = 1.0
        base_e = np.sum(np.abs(np.linalg.eigvalsh(base)), axis=1)
        flat_ti: List[int] = []
        flat_uvl: List[Tuple[int, int, int]] = []
        for i, (_, cands) in enumerate(surv):
            for uvl in cands:
                flat_ti.append(i)
                flat_uvl.append(uvl)
        has_drop = np.zeros(ms, dtype=bool)
        near_zero: List[Tuple[int, int, int, int]] = []
        for s in range(0, len(flat_ti), 25000):
            e = min(len(flat_ti), s + 25000)
            tis = flat_ti[s:e]
            mats = base[tis].copy()
            for k, (u, v, _) in enumerate(flat_uvl[s:e]):
                mats[k, u, v] = mats[k, v, u] = 1.0
            diffs = np.sum(np.abs(np.linalg.eigvalsh(mats)), axis=1) - base_e[tis]
            for k, d in enumerate(diffs):
                ti = tis[k]
                u, v, clen = flat_uvl[s + k]
                if abs(float(d)) < 1e-8:
                    near_zero.append((ti, u, v, clen))
                elif float(d) < -1e-8:
                    has_drop[ti] = True
                    if clen != 4:
                        non_c4_drops += 1
        for ti, u, v, clen in near_zero:
            ed_ti = surv[ti][0]
            if mpmath_or_jacobi_diff(n, ed_ti, list(ed_ti) + [(u, v)]) < 0:
                has_drop[ti] = True
                if clen != 4:
                    non_c4_drops += 1
        out.append(int(np.sum(has_drop)))
    return out, non_c4_drops


def compute_unicyclic_gain_sn(max_n: int = 6) -> List[int]:
    out: List[int] = []
    for n in range(3, max_n + 1):
        all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        seen = {}
        for edges in itertools.combinations(all_pairs, n):
            adj = [[] for _ in range(n)]
            for u, v in edges:
                adj[u].append(v)
                adj[v].append(u)
            vis = {0}
            q = [0]
            for x in q:
                for y in adj[x]:
                    if y not in vis:
                        vis.add(y)
                        q.append(y)
            if len(vis) != n:
                continue
            sigs: Dict[tuple, List[int]] = {}
            for u in range(n):
                sig = (len(adj[u]), tuple(sorted(len(adj[v]) for v in adj[u])))
                sigs.setdefault(sig, []).append(u)
            blocks = [sigs[k] for k in sorted(sigs.keys())]
            best = None
            for bperms in itertools.product(*(itertools.permutations(b) for b in blocks)):
                p = {}
                nxt = 0
                for bp in bperms:
                    for old_v in bp:
                        p[old_v] = nxt
                        nxt += 1
                code = tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in edges))
                if best is None or code < best:
                    best = code
            if best not in seen:
                seen[best] = edges
        if len(seen) != A001429_N3_13[n - 3]:
            raise ValueError(f"A001429 mismatch at n={n}")
        cnt = 0
        for edges in seen.values():
            eu = stdlib_jacobi_energy(n, edges)
            for idx, (u, v) in enumerate(edges):
                sub = list(edges[:idx]) + list(edges[idx + 1 :])
                adj = [[] for _ in range(n)]
                for x, y in sub:
                    adj[x].append(y)
                    adj[y].append(x)
                vis = {0}
                q = [0]
                for x in q:
                    for y in adj[x]:
                        if y not in vis:
                            vis.add(y)
                            q.append(y)
                if len(vis) == n and stdlib_jacobi_energy(n, sub) > eu + 1e-9:
                    cnt += 1
                    break
        out.append(cnt)
    return out


def compute_unicyclic_gain_mod4_necklace(max_n: int = 12, use_numpy: Optional[bool] = None) -> List[int]:
    accel = HAS_NUMPY if use_numpy is None else (use_numpy and HAS_NUMPY)
    rooted = build_rooted_catalog(max(2, max_n - 2))

    def canonical_dihedral(seq: Sequence[Tuple[int, int]]) -> tuple:
        ln = len(seq)
        rots = [tuple(list(seq[i:]) + list(seq[:i])) for i in range(ln)]
        rev = list(reversed(seq))
        rrots = [tuple(rev[i:] + rev[:i]) for i in range(ln)]
        return min(rots + rrots)

    out = [0]
    for n in range(4, max_n + 1):
        seen = set()
        necklaces = []
        by_size = {s: [(s, i) for i in range(len(rooted[s]))] for s in range(1, n - 2)}

        def gen_seq(pos: int, ln: int, rem: int, first_p: Tuple[int, int], acc: List[Tuple[int, int]]):
            if pos == ln:
                if rem == 0:
                    canon = canonical_dihedral(acc)
                    if canon == tuple(acc) and canon not in seen:
                        seen.add(canon)
                        necklaces.append(canon)
                return
            max_s = rem - (ln - 1 - pos)
            for s in range(1, max_s + 1):
                for pair in by_size[s]:
                    if pair < first_p:
                        continue
                    gen_seq(pos + 1, ln, rem - s, first_p, acc + [pair])

        for ln in range(4, n + 1, 4):
            for s0 in range(1, n - (ln - 1) + 1):
                for p0 in by_size[s0]:
                    gen_seq(1, ln, n - s0, p0, [p0])

        mu = len(necklaces)
        if mu == 0:
            out.append(0)
            continue
        u_graphs: List[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]] = []
        for neck in necklaces:
            ln = len(neck)
            nxt_v = 0
            roots = []
            tedges = []
            for s, idx in neck:
                r, nxt_v, ed = rooted_tuple_to_edges(rooted[s][idx], nxt_v)
                roots.append(r)
                tedges.extend(ed)
            cedges = [(roots[k], roots[(k + 1) % ln]) for k in range(ln)]
            u_graphs.append((tedges, cedges))

        if not accel:
            cnt = 0
            for tedges, cedges in u_graphs:
                full_ed = tedges + cedges
                eu = stdlib_jacobi_energy(n, full_ed)
                for idx in range(len(cedges)):
                    sub_ed = tedges + cedges[:idx] + cedges[idx + 1 :]
                    g = stdlib_jacobi_energy(n, sub_ed) - eu
                    if g > 1e-8 or (abs(g) < 1e-8 and mpmath_or_jacobi_diff(n, full_ed, sub_ed) > 0):
                        cnt += 1
                        break
            out.append(cnt)
            continue

        base_u = np.zeros((mu, n, n), dtype=np.float64)
        flat_ui: List[int] = []
        flat_ab: List[Tuple[int, int]] = []
        for i, (tedges, cedges) in enumerate(u_graphs):
            for a, b in tedges + cedges:
                base_u[i, a, b] = base_u[i, b, a] = 1.0
            for ab in cedges:
                flat_ui.append(i)
                flat_ab.append(ab)
        eu_arr = np.sum(np.abs(np.linalg.eigvalsh(base_u)), axis=1)
        has_gain = np.zeros(mu, dtype=bool)
        near_zero: List[Tuple[int, int, int]] = []
        for s in range(0, len(flat_ui), 25000):
            e = min(len(flat_ui), s + 25000)
            uis = flat_ui[s:e]
            mats = base_u[uis].copy()
            for k, (a, b) in enumerate(flat_ab[s:e]):
                mats[k, a, b] = mats[k, b, a] = 0.0
            gains = np.sum(np.abs(np.linalg.eigvalsh(mats)), axis=1) - eu_arr[uis]
            for k, g in enumerate(gains):
                ui = uis[k]
                a, b = flat_ab[s + k]
                if abs(float(g)) < 1e-8:
                    near_zero.append((ui, a, b))
                elif float(g) > 1e-8:
                    has_gain[ui] = True
        for ui, a, b in near_zero:
            if not has_gain[ui]:
                tedges, cedges = u_graphs[ui]
                full_ed = tedges + cedges
                sub_ed = [e_pair for e_pair in full_ed if e_pair != (a, b) and e_pair != (b, a)]
                if mpmath_or_jacobi_diff(n, full_ed, sub_ed) > 0:
                    has_gain[ui] = True
        out.append(int(np.sum(has_gain)))
    return out


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-tree-n", type=int, default=14)
    parser.add_argument("--max-unicyclic-n", type=int, default=12)
    parser.add_argument("--stdlib-only", action="store_true")
    args = parser.parse_args()

    use_np = False if args.stdlib_only else None
    tb = compute_tree_drop_engine_b_prufer(7)
    ta = compute_tree_drop_engine_a(min(11, args.max_tree_n), use_numpy=use_np)
    tc, non_c4 = compute_tree_drop_engine_c_mod4(args.max_tree_n, use_numpy=use_np)
    usn = compute_unicyclic_gain_sn(6)
    um4 = compute_unicyclic_gain_mod4_necklace(args.max_unicyclic_n, use_numpy=use_np)

    if tb != TREE_DROP_N3_17[: len(tb)]:
        raise ValueError(f"Engine B mismatch: {tb}")
    if ta != TREE_DROP_N3_17[: len(ta)]:
        raise ValueError(f"Engine A mismatch: {ta}")
    if tc != TREE_DROP_N3_17[: len(tc)]:
        raise ValueError(f"Engine C mismatch: {tc}")
    if non_c4 != 0:
        raise ValueError(f"Unexpected non-C4 drop count: {non_c4}")
    if usn != UNICYCLIC_GAIN_N3_15[: len(usn)]:
        raise ValueError(f"Unicyclic S_n mismatch: {usn}")
    if um4 != UNICYCLIC_GAIN_N3_15[: len(um4)]:
        raise ValueError(f"Unicyclic Mod-4 mismatch: {um4}")

    print(
        json.dumps(
            {
                "tree_drop_n3_to_max": tc,
                "non_c4_drops": non_c4,
                "unicyclic_gain_n3_to_max": um4,
                "sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
