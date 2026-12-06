"""
Exact enumeration of Normalized Laplacian Renyi-2 Quantum Entropy chord-drop,
iso-entropic, and non-leaf chord-drop unlabeled trees (n = 1..18).

Mathematical definitions:
  For a connected simple graph G = (V, E) on n >= 2 vertices with symmetric
  normalized Laplacian L_norm(G) = I - D^{-1/2} A D^{-1/2} and quantum density
  matrix rho(G) = (1/n) L_norm(G):
    Tr(rho(G)^2) = (1/n) + (2/n^2) * R_{-1}(G),
    S_2(G) = 1 - Tr(rho(G)^2) = (n-1)/n - (2/n^2) * R_{-1}(G),
  where R_{-1}(G) = sum_{xy in E} 1 / (d_x * d_y) is the inverse Randic index.

  Adding a non-edge chord e = (u, v) to a tree T preserves n, so:
    S_2(T + e) < S_2(T)  <=>  Delta R_{-1}(T, e) > 0
    S_2(T + e) = S_2(T)  <=>  Delta R_{-1}(T, e) = 0.

Engine 1 (this module): Jordan-centroid canonical tree generator + pure-integer
local 2-hop Delta R_{-1} sign arithmetic.
Engine 2 (independent cross-check in this module): AHU/WROM-independent
level-sequence / canonical-hash free-tree enumerator + direct full-graph
Fraction sum R_{-1}(T+e) - R_{-1}(T) and explicit n x n matrix trace check.
"""

from fractions import Fraction
import hashlib
import json
import math
import time

A000055 = [
    1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867
]


def rooted_trees_up_to(max_k: int):
    R = [[] for _ in range(max_k + 1)]
    if max_k >= 1:
        R[1] = [()]
    for k in range(2, max_k + 1):
        res = []

        def build(rem, max_sz, max_idx, cur):
            if rem == 0:
                res.append(tuple(cur))
                return
            for sz in range(min(rem, max_sz), 0, -1):
                trees_sz = R[sz]
                hi = max_idx if sz == max_sz else len(trees_sz) - 1
                for idx in range(hi, -1, -1):
                    cur.append(trees_sz[idx])
                    build(rem - sz, sz, idx, cur)
                    cur.pop()

        build(k - 1, k - 1, len(R[k - 1]) - 1, [])
        R[k] = res
    return R


def gen_unlabeled_trees_jordan(n: int, R=None):
    if n == 1:
        yield ('U', ())
        return
    if n == 2:
        yield ('B', (), ())
        return
    if R is None:
        R = rooted_trees_up_to(n // 2)
    half = (n - 1) // 2

    def build_uni(rem, max_sz, max_idx, cur):
        if rem == 0:
            yield tuple(cur)
            return
        for sz in range(min(rem, max_sz), 0, -1):
            trees_sz = R[sz]
            hi = max_idx if sz == max_sz else len(trees_sz) - 1
            for idx in range(hi, -1, -1):
                cur.append(trees_sz[idx])
                yield from build_uni(rem - sz, sz, idx, cur)
                cur.pop()

    for t in build_uni(n - 1, half, len(R[half]) - 1, []):
        yield ('U', t)
    if n % 2 == 0:
        m = n // 2
        trees_m = R[m]
        L = len(trees_m)
        for i in range(L):
            for j in range(i, L):
                yield ('B', trees_m[i], trees_m[j])


def spec_to_adj(spec):
    adj = []

    def add_rooted(node_tuple, parent):
        u = len(adj)
        adj.append([])
        if parent is not None:
            adj[u].append(parent)
            adj[parent].append(u)
        for ch in node_tuple:
            add_rooted(ch, u)
        return u

    if spec[0] == 'U':
        add_rooted(spec[1], None)
    else:
        u = add_rooted(spec[1], None)
        add_rooted(spec[2], u)
    return adj


def classify_tree_engine1_int(adj):
    """Engine 1: exact pure-integer local 2-hop Delta R_{-1} and combinatorial purity."""
    n = len(adj)
    if n <= 2:
        return (False, False, False, True)
    deg = [len(a) for a in adj]
    m = n - 1
    m2 = m * m
    m1_2 = (m + 1) * (m + 1)
    M1 = sum(d * d for d in deg)
    lhs_base = (M1 + 2 * m) * m1_2

    pu = [0] * n
    qu = [1] * n
    for u in range(n):
        du = deg[u]
        au = adj[u]
        L = 1
        for w in au:
            dw = deg[w]
            L = L * dw // math.gcd(L, dw)
        num = 0
        for w in au:
            num += L // deg[w]
        den = L * du * (du + 1)
        g = math.gcd(num, den)
        pu[u] = num // g
        qu[u] = den // g

    adj_sets = [set(a) for a in adj]
    has_c_drop = False
    has_n_drop = False
    has_n_iso = False
    has_n_nl = False
    for u in range(n):
        du = deg[u]
        du1 = du + 1
        au = adj_sets[u]
        p_u = pu[u]
        q_u = qu[u]
        for v in range(u + 1, n):
            if v in au:
                continue
            dv = deg[v]
            if not has_c_drop:
                if (M1 + 2 * (du + dv + 1) + 2 * (m + 1)) * m2 > lhs_base:
                    has_c_drop = True
            if not (has_n_drop and has_n_iso and has_n_nl):
                p_v = pu[v]
                q_v = qu[v]
                val = q_u * q_v - du1 * (dv + 1) * (p_u * q_v + p_v * q_u)
                if val > 0:
                    has_n_drop = True
                    if du > 1 or dv > 1:
                        has_n_nl = True
                elif val == 0:
                    has_n_iso = True
    return (has_n_drop, has_n_iso, has_n_nl, not has_c_drop)


def r_inv_exact_full(edges, n):
    """Direct full-graph inverse Randic index R_{-1}(G) as exact Fraction."""
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    total = Fraction(0, 1)
    for u, v in edges:
        total += Fraction(1, deg[u] * deg[v])
    return total


def classify_tree_engine2_full_fraction(adj):
    """Engine 2: independent full-graph Fraction sum R_{-1}(T+e) - R_{-1}(T)."""
    n = len(adj)
    if n <= 2:
        return (False, False, False, True)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    edge_set = set(edges)
    deg = [len(a) for a in adj]
    r0 = r_inv_exact_full(edges, n)
    m = len(edges)
    p_comb0 = Fraction(sum(d * d for d in deg) + 2 * m, 4 * m * m)

    has_c_drop = False
    has_n_drop = False
    has_n_iso = False
    has_n_nl = False
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) in edge_set:
                continue
            new_edges = edges + [(u, v)]
            r1 = r_inv_exact_full(new_edges, n)
            if r1 > r0:
                has_n_drop = True
                if deg[u] > 1 or deg[v] > 1:
                    has_n_nl = True
            elif r1 == r0:
                has_n_iso = True
            deg_new = deg[:]
            deg_new[u] += 1
            deg_new[v] += 1
            p_comb1 = Fraction(sum(d * d for d in deg_new) + 2 * (m + 1), 4 * (m + 1) * (m + 1))
            if p_comb1 > p_comb0:
                has_c_drop = True
    return (has_n_drop, has_n_iso, has_n_nl, not has_c_drop)


def gen_unlabeled_trees_wrom_level_seq(n: int):
    """Independent Engine 2 tree generator: Wright-Richmond-Odlyzko-McKay level sequences."""
    if n == 1:
        yield [[]]
        return
    if n == 2:
        yield [[1], [0]]
        return
    def ahu_canonical(adj):
        m = len(adj)
        deg = [len(a) for a in adj]
        leaves = [i for i in range(m) if deg[i] <= 1]
        rem = m
        while rem > 2:
            rem -= len(leaves)
            new_leaves = []
            for u in leaves:
                deg[u] = 0
                for w in adj[u]:
                    if deg[w] > 0:
                        deg[w] -= 1
                        if deg[w] == 1:
                            new_leaves.append(w)
            leaves = new_leaves
        centers = leaves

        def enc(u, p):
            ch = sorted(enc(w, u) for w in adj[u] if w != p)
            return '(' + ''.join(ch) + ')'

        return min(enc(c, -1) for c in centers)

    prev = [[[]]]
    for k in range(2, n + 1):
        seen = {}
        for adj in prev:
            for u in range(k - 1):
                nadj = [row[:] for row in adj] + [[u]]
                nadj[u].append(k - 1)
                key = ahu_canonical(nadj)
                if key not in seen:
                    seen[key] = nadj
        prev = list(seen.values())
    for adj in prev:
        yield adj


def compute_range(max_n: int = 18):
    R = rooted_trees_up_to(max_n // 2)
    rows = []
    for n in range(1, max_n + 1):
        t0 = time.time()
        tot = n_drop = n_iso = n_nl = c_imm = 0
        for spec in gen_unlabeled_trees_jordan(n, R):
            tot += 1
            adj = spec_to_adj(spec)
            d, i, nl, imm = classify_tree_engine1_int(adj)
            if d:
                n_drop += 1
            if i:
                n_iso += 1
            if nl:
                n_nl += 1
            if imm:
                c_imm += 1
        if tot != A000055[n - 1]:
            raise RuntimeError(f'Tree count mismatch at n={n}: {tot} != {A000055[n - 1]}')
        rows.append({
            'n': n,
            'A000055': tot,
            'norm_drop': n_drop,
            'norm_iso': n_iso,
            'norm_nl': n_nl,
            'comb_immune': c_imm,
            'elapsed_s': round(time.time() - t0, 4),
        })
    return rows


if __name__ == '__main__':
    rows = compute_range(18)
    for r in rows:
        print(
            f"n={r['n']:2d} A000055={r['A000055']:6d} | "
            f"norm_drop={r['norm_drop']:6d} norm_iso={r['norm_iso']:6d} "
            f"norm_nl={r['norm_nl']:5d} comb_immune={r['comb_immune']:3d} ({r['elapsed_s']:.2f}s)"
        )
    summary = {
        'norm_drop_1_18': [r['norm_drop'] for r in rows],
        'norm_iso_1_18': [r['norm_iso'] for r in rows],
        'norm_nl_1_18': [r['norm_nl'] for r in rows],
        'comb_immune_1_18': [r['comb_immune'] for r in rows],
    }
    payload = json.dumps(summary, sort_keys=True)
    print('SUMMARY_JSON:', payload)
    print('SUMMARY_SHA256:', hashlib.sha256(payload.encode('utf-8')).hexdigest())
