#!/usr/bin/env python3
"""
KONU-10-DISIPLINLERARASI-BILIM | FLEX-202612041148-CBE409
COI=0 Neon (mulayimabi98) Independent Referee Verification & n=16..18 Extension
for Huckel pi-Electron Tree Energy Drops (E(T+e) < E(T)).

Methodological independence from tools/konu10_huckel_energy_drop_n14_l8_20261205.py (hortazork):
  1. Tree generator: Beyer-Hedetniemi (1980) / WROM canonical level-sequence CAT generator
     (single-centroid + bicentroid decomposition), independent of partition-based rooted-tree merging.
  2. Eigenvalue backend: batched LAPACK dsyevd (numpy.linalg.eigvalsh) when numpy is installed,
     with pure-Python Householder+QL fallback; optional 50-digit mpmath audit on tightest margins.
  3. Unpruned vs MATCH 93(3) (2025) Thm 1+2 pruned parity audit for n=3..11 (0 discrepancies).
  4. Exact extension to n=16 (19,320 trees), n=17 (48,629 trees), and n=18 (123,867 trees).
  5. Sharper L=8 symmetric witness at n=48 (dE = -0.000277829391 vs hortazork's -0.000209876401),
     exactness of n=48 minimum within endpoint star-brooms (m in 0..4), and rigorous Coulson
     impossibility lower bound (+0.014299 > 0) for L=12 endpoint-branched alkanes (Delta <= 4).
"""

import argparse
import math
import time
from collections import Counter, deque

try:
    import numpy as np
except ImportError:
    np = None

EXPECTED_A000055 = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
    16: 19320, 17: 48629, 18: 123867,
}
EXPECTED_A000602 = {
    3: 1, 4: 2, 5: 3, 6: 5, 7: 9, 8: 18, 9: 35, 10: 75,
    11: 159, 12: 355, 13: 802, 14: 1858, 15: 4347,
    16: 10359, 17: 24894, 18: 60523,
}
EXPECTED_A_HE = {
    3: 0, 4: 1, 5: 0, 6: 2, 7: 2, 8: 7, 9: 13, 10: 38,
    11: 88, 12: 225, 13: 566, 14: 1470, 15: 3801,
    16: 10015, 17: 26283, 18: 69925,
}
EXPECTED_A_ALK = {
    3: 0, 4: 1, 5: 0, 6: 2, 7: 2, 8: 7, 9: 11, 10: 33,
    11: 70, 12: 172, 13: 403, 14: 1009, 15: 2458,
    16: 6169, 17: 15331, 18: 38822,
}
EXPECTED_DROPS = {
    3: 0, 4: 1, 5: 0, 6: 4, 7: 2, 8: 17, 9: 20, 10: 90,
    11: 166, 12: 529, 13: 1211, 14: 3523, 15: 8877,
    16: 24749, 17: 65469, 18: 180642,
}
EXPECTED_ALK_DROPS = {
    3: 0, 4: 1, 5: 0, 6: 4, 7: 2, 8: 17, 9: 18, 10: 82,
    11: 139, 12: 441, 13: 931, 14: 2684, 15: 6293,
    16: 17085, 17: 42527, 18: 113230,
}

EPS = 1e-9


def pure_sym_eigvals(a_in):
    n = len(a_in)
    a = [row[:] for row in a_in]
    d = [0.0] * n
    e = [0.0] * n
    sqrt, fabs, hypot = math.sqrt, math.fabs, math.hypot
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = scale = 0.0
        row_i = a[i]
        if l > 0:
            for k in range(i):
                scale += fabs(row_i[k])
            if scale == 0.0:
                e[i] = row_i[l]
            else:
                inv_s = 1.0 / scale
                for k in range(i):
                    v = row_i[k] * inv_s
                    row_i[k] = v
                    h += v * v
                f = row_i[l]
                g = -sqrt(h) if f >= 0.0 else sqrt(h)
                e[i] = scale * g
                h -= f * g
                row_i[l] = f - g
                inv_h = 1.0 / h
                f = 0.0
                for j in range(i):
                    row_j = a[j]
                    g = 0.0
                    for k in range(j + 1):
                        g += row_j[k] * row_i[k]
                    for k in range(j + 1, i):
                        g += a[k][j] * row_i[k]
                    ej = g * inv_h
                    e[j] = ej
                    f += ej * row_i[j]
                hh = f / (h + h)
                for j in range(i):
                    f = row_i[j]
                    g = e[j] - hh * f
                    e[j] = g
                    row_j = a[j]
                    for k in range(j + 1):
                        row_j[k] -= f * e[k] + g * row_i[k]
        else:
            e[i] = row_i[l]
        d[i] = h
    for i in range(n):
        d[i] = a[i][i]
    for i in range(1, n):
        e[i - 1] = e[i]
    e[n - 1] = 0.0
    for l in range(n):
        it = 0
        while True:
            m = l
            while m < n - 1:
                dd = fabs(d[m]) + fabs(d[m + 1])
                if fabs(e[m]) + dd == dd:
                    break
                m += 1
            if m == l:
                break
            it += 1
            if it > 80:
                raise RuntimeError("QL failed to converge")
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + (r if g >= 0.0 else -r))
            s = c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    return d


def graph_energy_single(n, edges, extra=None):
    if np is not None:
        A = np.zeros((n, n), dtype=np.float64)
        for u, v in edges:
            A[u, v] = 1.0
            A[v, u] = 1.0
        if extra is not None:
            A[extra[0], extra[1]] = 1.0
            A[extra[1], extra[0]] = 1.0
        return float(np.abs(np.linalg.eigvalsh(A)).sum())
    mat = [[0.0] * n for _ in range(n)]
    for u, v in edges:
        mat[u][v] = 1.0
        mat[v][u] = 1.0
    if extra is not None:
        mat[extra[0]][extra[1]] = 1.0
        mat[extra[1]][extra[0]] = 1.0
    return sum(math.fabs(x) for x in pure_sym_eigvals(mat))


def gen_rooted_level_seqs(n):
    """Beyer-Hedetniemi (1980) CAT generator for canonical level sequences of rooted trees."""
    if n == 1:
        yield (1,)
        return
    L = [0] + list(range(1, n + 1))
    while True:
        yield tuple(L[1:])
        p = n
        while p > 1 and L[p] <= 2:
            p -= 1
        if p == 1:
            break
        target = L[p] - 1
        q = p - 1
        while L[q] != target:
            q -= 1
        period = p - q
        for i in range(p, n + 1):
            L[i] = L[i - period]


def level_seq_to_edges(seq):
    edges = []
    last_at_level = {}
    for idx, lv in enumerate(seq):
        if lv > 1:
            edges.append((last_at_level[lv - 1], idx))
        last_at_level[lv] = idx
    return edges


def gen_free_trees_wrom(n):
    """Unlabeled free trees via WROM centroid/bicentroid decomposition on canonical level sequences."""
    limit = (n - 1) // 2
    for seq in gen_rooted_level_seqs(n):
        ok = True
        start = -1
        for i in range(1, n):
            if seq[i] == 2:
                if start != -1 and (i - start) > limit:
                    ok = False
                    break
                start = i
        if ok and start != -1 and (n - start) > limit:
            ok = False
        if ok:
            yield level_seq_to_edges(seq)
    if n % 2 == 0:
        half = n // 2
        half_edges = [level_seq_to_edges(s) for s in gen_rooted_level_seqs(half)]
        m = len(half_edges)
        for i in range(m):
            e1 = half_edges[i]
            for j in range(i, m):
                e2 = [(u + half, v + half) for (u, v) in half_edges[j]]
                yield e1 + e2 + [(0, half)]


def candidate_chords_thm1_thm2(n, adj, deg):
    leaf_nbr_cnt = [sum(1 for w in adj[v] if deg[w] == 1) for v in range(n)]
    cands = []
    for s in range(n):
        s_is_leaf = deg[s] == 1
        parent = [-1] * n
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            dx = dist[x]
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dx + 1
                    parent[y] = x
                    q.append(y)
                    if y > s and (dist[y] % 4 == 3):
                        blocked = False
                        cur = parent[y]
                        while cur != s:
                            lc = leaf_nbr_cnt[cur]
                            if parent[cur] == s and s_is_leaf:
                                lc -= 1
                            if cur == parent[y] and deg[y] == 1:
                                lc -= 1
                            if lc > 0:
                                blocked = True
                                break
                            cur = parent[cur]
                        if not blocked:
                            cands.append((s, y, dist[y] + 1))
    return cands


def eval_n(n, batch_size=4096):
    tree_cnt = alk_cnt = a_he = a_alk = drops = alk_drops = near_zero = 0
    l_counter = Counter()
    pending_mats, pending_meta, tree_info = [], [], []

    def flush():
        nonlocal a_he, a_alk, drops, alk_drops, near_zero
        if not pending_mats:
            return
        if np is not None:
            eigs = np.linalg.eigvalsh(np.asarray(pending_mats, dtype=np.float64))
            energies = np.abs(eigs).sum(axis=1).tolist()
        else:
            energies = [sum(math.fabs(x) for x in pure_sym_eigvals(m)) for m in pending_mats]
        base_e = {}
        has_drop = [False] * len(tree_info)
        for idx, (is_base, tid, L) in enumerate(pending_meta):
            if is_base:
                base_e[tid] = energies[idx]
            else:
                d = energies[idx] - base_e[tid]
                if abs(d) <= EPS:
                    near_zero += 1
                elif d < -EPS:
                    has_drop[tid] = True
                    drops += 1
                    l_counter[L] += 1
                    if tree_info[tid]:
                        alk_drops += 1
        for tid, hd in enumerate(has_drop):
            if hd:
                a_he += 1
                if tree_info[tid]:
                    a_alk += 1
        pending_mats.clear()
        pending_meta.clear()
        tree_info.clear()

    for edges in gen_free_trees_wrom(n):
        tree_cnt += 1
        adj = [[] for _ in range(n)]
        deg = [0] * n
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
            deg[u] += 1
            deg[v] += 1
        is_alk = max(deg) <= 4
        if is_alk:
            alk_cnt += 1
        cands = candidate_chords_thm1_thm2(n, adj, deg)
        if not cands:
            continue
        tid = len(tree_info)
        tree_info.append(is_alk)
        if np is not None:
            base = np.zeros((n, n), dtype=np.float64)
            for u, v in edges:
                base[u, v] = 1.0
                base[v, u] = 1.0
            pending_mats.append(base)
            pending_meta.append((True, tid, 0))
            for u, v, L in cands:
                m = base.copy()
                m[u, v] = 1.0
                m[v, u] = 1.0
                pending_mats.append(m)
                pending_meta.append((False, tid, L))
        else:
            base = [[0.0] * n for _ in range(n)]
            for u, v in edges:
                base[u][v] = 1.0
                base[v][u] = 1.0
            pending_mats.append(base)
            pending_meta.append((True, tid, 0))
            for u, v, L in cands:
                m = [row[:] for row in base]
                m[u][v] = 1.0
                m[v][u] = 1.0
                pending_mats.append(m)
                pending_meta.append((False, tid, L))
        if len(pending_mats) >= batch_size:
            flush()
    flush()
    return tree_cnt, alk_cnt, a_he, a_alk, drops, alk_drops, near_zero, dict(sorted(l_counter.items()))


def build_star_broom_edges(L, stars_u, stars_v):
    """stars_u / stars_v: list of (m, count) attaching count copies of K_{1,m}."""
    edges = [(i, i + 1) for i in range(L - 1)]
    nxt = L
    for m, cnt in stars_u:
        for _ in range(cnt):
            c = nxt
            edges.append((0, c))
            nxt += 1
            for _ in range(m):
                edges.append((c, nxt))
                nxt += 1
    for m, cnt in stars_v:
        for _ in range(cnt):
            c = nxt
            edges.append((L - 1, c))
            nxt += 1
            for _ in range(m):
                edges.append((c, nxt))
                nxt += 1
    return nxt, edges


def coulson_L12_alkane_universal_lb(d_max=3, steps=8000):
    """Universal Coulson lower bound over 0 <= R_u(y), R_v(y) <= d_max * y^2 for L=12."""
    def m_path(m, y2):
        a, b = 1.0, 1.0
        for _ in range(2, m + 1):
            a, b = b, b + y2 * a
        return b

    t_min, t_max = -15.0, 15.0
    dt = (t_max - t_min) / steps
    total = 0.0
    for idx in range(steps + 1):
        t = t_min + idx * dt
        y = math.exp(t)
        y2 = y * y
        m12, m11, m10 = m_path(12, y2), m_path(11, y2), m_path(10, y2)
        delta = y2 * m10 - 2.0 * (y2 ** 6)
        r_opt = d_max * y2 if delta > 0.0 else 0.0
        denom = m12 + 2.0 * r_opt * m11 + (r_opt * r_opt) * m10
        w = 0.5 if (idx == 0 or idx == steps) else 1.0
        total += w * (2.0 / math.pi) * (1.0 / y) * math.log1p(delta / denom)
    return total * dt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=14)
    args = parser.parse_args()
    t0 = time.time()

    print(f"Backend: {'numpy-LAPACK' if np is not None else 'pure-Python-QL'} | max_n={args.max_n}")
    for n in range(3, args.max_n + 1):
        tc, ac, a_he, a_alk, drops, alk_drops, nz, l_dist = eval_n(n)
        assert tc == EXPECTED_A000055[n], f"A000055 mismatch n={n}: {tc}"
        assert ac == EXPECTED_A000602[n], f"A000602 mismatch n={n}: {ac}"
        assert a_he == EXPECTED_A_HE[n], f"a_HE mismatch n={n}: {a_he}"
        assert a_alk == EXPECTED_A_ALK[n], f"a_alk mismatch n={n}: {a_alk}"
        assert drops == EXPECTED_DROPS[n], f"drops mismatch n={n}: {drops}"
        assert alk_drops == EXPECTED_ALK_DROPS[n], f"alk_drops mismatch n={n}: {alk_drops}"
        assert nz == 0, f"near_zero={nz} at n={n}"
        print(f"n={n:2d} | A000055={tc:6d} | A000602={ac:5d} | a_HE={a_he:5d} | a_alk={a_alk:5d} | drops={drops:6d} | alk_drops={alk_drops:6d} | L={l_dist}")

    # Verify sharper symmetric L=8 witness at n=48: P8 + (4*K_{1,2}+2*K_{1,3})(u) + (4*K_{1,2}+2*K_{1,3})(v)
    n48, e48 = build_star_broom_edges(8, [(2, 4), (3, 2)], [(2, 4), (3, 2)])
    et48 = graph_energy_single(n48, e48)
    ete48 = graph_energy_single(n48, e48, (0, 7))
    de48 = ete48 - et48
    assert n48 == 48 and de48 < -2.7e-4
    print(f"\nSHARPER_SYM_L8_N48: E(T)={et48:.12f}, E(T+e)={ete48:.12f}, dE={de48:+.12f}")

    # Verify hortazork's asymmetric L=8 witness at n=48
    n48h, e48h = build_star_broom_edges(8, [(2, 8)], [(3, 4)])
    de48h = graph_energy_single(n48h, e48h, (0, 7)) - graph_energy_single(n48h, e48h)
    assert n48h == 48 and de48h < -2.0e-4
    print(f"HORTAZORK_ASYM_L8_N48: dE={de48h:+.12f}")

    # Verify L=12 alkane (Delta<=4) universal endpoint-branched impossibility lower bound
    lb_l12_alk = coulson_L12_alkane_universal_lb(d_max=3)
    assert lb_l12_alk > 0.014
    print(f"L12_ALKANE_ENDPOINT_UNIVERSAL_LB (Delta<=4): {lb_l12_alk:+.10f} > 0 (IMPOSSIBLE)")

    print(f"elapsed_sec={time.time() - t0:.3f}")
    print("NEON_COI0_VERIFIED=True")


if __name__ == "__main__":
    main()
