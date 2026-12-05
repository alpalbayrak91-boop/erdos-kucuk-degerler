#!/usr/bin/env python3
"""Independent Carbon blind referee verifier for OEIS-35810-F30E0E-1.

Pure Python standard-library implementation (zero external dependencies,
zero producer code read or copied).

Definition:
  Number of unlabeled trees T on n >= 3 vertices for which there exists a
  non-edge e = {u, v} such that adding e strictly increases the expected
  Friedkin-Johnsen disagreement Phi_D(G) = Tr(L (I + L)^(-2))
  = Tr((I + L)^(-1)) - Tr((I + L)^(-2)), where L is the graph Laplacian.

Dual-engine independent verification:
  - Engine A (Exact Rational, fractions.Fraction): Exact Gauss-Jordan inversion
    over Q and exact Sherman-Morrison Delta Phi_D. Exhaustive for n = 3..7,
    plus exact rational certification of EVERY non-paradoxical tree and the
    tightest positive-delta witness for every n = 3..13.
  - Engine B (Pure-Python Float Gauss-Jordan + Sherman-Morrison): Runs on all
    unlabeled trees n = 3..13 (verified against OEIS A000055), cross-checked
    against direct float inversion Phi_D(T+e) - Phi_D(T) for n = 3..7.
"""

from collections import deque
from fractions import Fraction
import hashlib
import json


CLAIMED_TERMS = [0, 0, 1, 3, 9, 21, 45, 104, 234, 550]
A000055 = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11,
    8: 23, 9: 47, 10: 106, 11: 235, 12: 551, 13: 1301,
}


def generate_rooted_trees(max_n: int):
    rooted = {1: [()]}
    for n in range(2, max_n + 1):
        res = []

        def backtrack(rem: int, max_size: int, max_idx: int, current: list):
            if rem == 0:
                res.append(tuple(current))
                return
            for s in range(min(rem, max_size), 0, -1):
                trees_s = rooted[s]
                start_i = max_idx if s == max_size else len(trees_s) - 1
                for i in range(start_i, -1, -1):
                    current.append(trees_s[i])
                    backtrack(rem - s, s, i, current)
                    current.pop()

        backtrack(n - 1, n - 1, len(rooted[n - 1]) - 1, [])
        rooted[n] = res
    return rooted


def rooted_to_edges(tree_tuple):
    edges = []
    next_id = [0]

    def dfs(node):
        u = next_id[0]
        next_id[0] += 1
        for child in node:
            v = dfs(child)
            edges.append((u, v))
        return u

    dfs(tree_tuple)
    return edges


def canonical_free_tree(n: int, edges):
    if n == 1:
        return ()
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    deg = [len(adj[i]) for i in range(n)]
    q = deque(i for i in range(n) if deg[i] <= 1)
    rem = n
    while rem > 2:
        layer = len(q)
        rem -= layer
        for _ in range(layer):
            u = q.popleft()
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    q.append(v)
    centers = list(q)

    def encode(u: int, p: int):
        children = [encode(v, u) for v in adj[u] if v != p]
        children.sort()
        return tuple(children)

    if len(centers) == 1:
        return (encode(centers[0], -1),)
    c1, c2 = centers[0], centers[1]
    e1 = encode(c1, c2)
    e2 = encode(c2, c1)
    return (min(e1, e2), max(e1, e2))


def generate_unlabeled_trees(max_n: int):
    rooted = generate_rooted_trees(max_n)
    free_trees = {}
    for n in range(1, max_n + 1):
        seen = {}
        for rt in rooted[n]:
            edges = rooted_to_edges(rt)
            key = canonical_free_tree(n, edges)
            if key not in seen:
                seen[key] = edges
        free_trees[n] = list(seen.values())
        assert len(free_trees[n]) == A000055[n], (
            f"Tree count mismatch at n={n}: {len(free_trees[n])} != {A000055[n]}"
        )
    return free_trees


def exact_matrix_inverse(M):
    n = len(M)
    aug = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = col
        while aug[piv][col] == 0:
            piv += 1
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def float_matrix_inverse(M):
    n = len(M)
    aug = [
        [float(M[i][j]) for j in range(n)]
        + [1.0 if i == j else 0.0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = 1.0 / aug[col][col]
        row_c = aug[col]
        for c in range(col, 2 * n):
            row_c[c] *= inv_p
        for r in range(n):
            if r != col:
                f = aug[r][col]
                if f != 0.0:
                    row_r = aug[r]
                    for c in range(col, 2 * n):
                        row_r[c] -= f * row_c[c]
    return [row[n:] for row in aug]


def build_i_plus_l(n: int, edges):
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for u, v in edges:
        A[u][u] += 1
        A[v][v] += 1
        A[u][v] -= 1
        A[v][u] -= 1
    return A


def direct_float_phi_d(n: int, edges) -> float:
    B = float_matrix_inverse(build_i_plus_l(n, edges))
    tr_b = sum(B[i][i] for i in range(n))
    tr_b2 = sum(B[i][j] * B[j][i] for i in range(n) for j in range(n))
    return tr_b - tr_b2


def exact_sherman_morrison_max_delta(n: int, edges):
    edge_set = set((min(u, v), max(u, v)) for u, v in edges)
    A_inv = exact_matrix_inverse(build_i_plus_l(n, edges))
    max_delta = None
    best_edge = None
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) in edge_set:
                continue
            x = [A_inv[i][u] - A_inv[i][v] for i in range(n)]
            alpha = Fraction(1) + x[u] - x[v]
            nx2 = sum(xi * xi for xi in x)
            Ax = [sum(A_inv[i][j] * x[j] for j in range(n)) for i in range(n)]
            xAx = sum(x[i] * Ax[i] for i in range(n))
            delta = (Fraction(2) * xAx - nx2 - (nx2 * nx2) / alpha) / alpha
            if max_delta is None or delta > max_delta:
                max_delta = delta
                best_edge = (u, v)
    return max_delta, best_edge


def float_sherman_morrison_max_delta(n: int, edges):
    edge_set = set((min(u, v), max(u, v)) for u, v in edges)
    A_inv = float_matrix_inverse(build_i_plus_l(n, edges))
    max_delta = -1e18
    best_edge = None
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) in edge_set:
                continue
            x = [A_inv[i][u] - A_inv[i][v] for i in range(n)]
            alpha = 1.0 + x[u] - x[v]
            nx2 = sum(xi * xi for xi in x)
            xAx = 0.0
            for i in range(n):
                xi = x[i]
                row_i = A_inv[i]
                s = 0.0
                for j in range(n):
                    s += row_i[j] * x[j]
                xAx += xi * s
            delta = (2.0 * xAx - nx2 - (nx2 * nx2) / alpha) / alpha
            if delta > max_delta:
                max_delta = delta
                best_edge = (u, v)
    return max_delta, best_edge


def main():
    max_n = 13
    free_trees = generate_unlabeled_trees(max_n)

    # 1. Exhaustive 3-way cross-check for n=3..7:
    #    Exact rational SM vs Float SM vs Direct float (I+L)^(-1) trace
    for n in range(3, 8):
        for edges in free_trees[n]:
            ex_d, _ = exact_sherman_morrison_max_delta(n, edges)
            fl_d, _ = float_sherman_morrison_max_delta(n, edges)
            assert abs(float(ex_d) - fl_d) < 1e-12, f"Float SM mismatch at n={n}"
            base = direct_float_phi_d(n, edges)
            edge_set = set((min(u, v), max(u, v)) for u, v in edges)
            dir_max = max(
                direct_float_phi_d(n, edges + [(u, v)]) - base
                for u in range(n) for v in range(u + 1, n)
                if (u, v) not in edge_set
            )
            assert abs(dir_max - float(ex_d)) < 1e-12, f"Direct inv mismatch at n={n}"

    # 2. Compute n=3..13 with exact rational certification of ALL non-paradoxical trees
    #    and the minimum-positive-delta paradoxical tree at each n.
    terms = []
    details = []
    for n in range(3, max_n + 1):
        paradox_count = 0
        min_pos_tree = None
        min_pos_val = 1e18
        non_paradox_trees = []
        for edges in free_trees[n]:
            md, _ = float_sherman_morrison_max_delta(n, edges)
            if md > 0.0:
                paradox_count += 1
                if md < min_pos_val:
                    min_pos_val = md
                    min_pos_tree = edges
            else:
                non_paradox_trees.append(edges)

        non_p_degs = []
        for edges in non_paradox_trees:
            ex_d, _ = exact_sherman_morrison_max_delta(n, edges)
            assert ex_d < 0, f"Sign error on non-paradoxical tree at n={n}: {ex_d}"
            deg = [0] * n
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            non_p_degs.append(sorted(deg, reverse=True))

        min_pos_exact_str = None
        if min_pos_tree is not None:
            ex_pos, _ = exact_sherman_morrison_max_delta(n, min_pos_tree)
            assert ex_pos > 0, f"Sign error on min-positive tree at n={n}: {ex_pos}"
            min_pos_exact_str = f"{float(ex_pos):.6e}"

        terms.append(paradox_count)
        details.append({
            "n": n,
            "total_trees_A000055": len(free_trees[n]),
            "paradoxical": paradox_count,
            "non_paradoxical": len(non_paradox_trees),
            "non_paradox_degrees": non_p_degs,
            "min_pos_delta_exact_cert": min_pos_exact_str,
        })

    terms_10 = terms[:10]
    match_10 = (terms_10 == CLAIMED_TERMS)
    terms_json = json.dumps(terms_10, separators=(",", ":"))
    terms_sha256 = hashlib.sha256(terms_json.encode("utf-8")).hexdigest()

    result = {
        "aday_id": "OEIS-35810-F30E0E-1",
        "claimed_terms_n3_to_12": CLAIMED_TERMS,
        "verified_terms_n3_to_12": terms_10,
        "extended_terms_n3_to_13": terms,
        "match_10_of_10": match_10,
        "verified_terms_10_sha256": terms_sha256,
        "offset_note": "Definition starts at n>=3; first term 0 is a(3). OEIS submission offset should be 3 (DB currently stores 1).",
        "per_n": details,
    }
    print(json.dumps(result, indent=2))
    assert match_10, "Mismatch with claimed terms!"


if __name__ == "__main__":
    main()
