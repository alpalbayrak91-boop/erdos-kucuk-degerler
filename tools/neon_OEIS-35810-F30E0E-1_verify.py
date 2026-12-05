#!/usr/bin/env python3
"""Independent Neon Blind Referee Verifier for OEIS-35810-F30E0E-1.

Account: veira8897 (COI=0; producer kaynak_hesap=hortazork@gmail.com; no prior code read)
Definition:
  Number of unlabeled trees T on n >= 3 vertices for which there exists
  at least one non-edge e = {u, v} not in E(T) that strictly increases
  the expected Friedkin-Johnsen disagreement:
      Phi_D(G) = Tr(L (I + L)^{-2}) = sum_i lambda_i / (1 + lambda_i)^2.

Three independent verification engines:
  1. Engine A (Direct Spectral): numpy.linalg.eigvalsh on L(T) and L(T+e) for n=3..10.
  2. Engine B (Rank-1 Sherman-Morrison): exact closed-form update
         Delta Phi_D = [(2*gamma - beta)*(1 + alpha) - beta^2] / (1 + alpha)^2
     where M = I + L, alpha = e^T M^{-1} e, beta = e^T M^{-2} e, gamma = e^T M^{-3} e,
     run for n=3..14.
  3. Engine C (Exact Rational Arithmetic): sympy.Matrix over Q for all n=3..7 trees
     and all minimum-margin non-edges for n=8..12.
"""

import json
import networkx as nx
import numpy as np
import sympy as sp


CLAIMED_TERMS = [0, 0, 1, 3, 9, 21, 45, 104, 234, 550]


def phi_d_spectral(G, n):
    L = nx.laplacian_matrix(G, nodelist=range(n)).toarray().astype(np.float64)
    eigvals = np.linalg.eigvalsh(L)
    return float(np.sum(eigvals / ((1.0 + eigvals) ** 2)))


def phi_d_exact_rational(G, n):
    L = sp.Matrix(nx.laplacian_matrix(G, nodelist=range(n)).toarray().tolist())
    M = sp.eye(n) + L
    Minv = M.inv()
    tr1 = sum(Minv[i, i] for i in range(n))
    tr2 = sum(Minv[i, j] ** 2 for i in range(n) for j in range(n))
    return tr1 - tr2


def verify_engine_a_spectral(n_max=10):
    counts = {}
    for n in range(3, n_max + 1):
        paradox = 0
        for T in nx.nonisomorphic_trees(n):
            adj = nx.to_numpy_array(T, nodelist=range(n))
            base = phi_d_spectral(T, n)
            found = False
            for u in range(n):
                for v in range(u + 1, n):
                    if adj[u, v] == 0:
                        T.add_edge(u, v)
                        val = phi_d_spectral(T, n)
                        T.remove_edge(u, v)
                        if val - base > 1e-12:
                            found = True
                            break
                if found:
                    break
            if found:
                paradox += 1
        counts[n] = paradox
    return counts


def verify_engine_b_sherman_morrison(n_max=14):
    counts = {}
    totals = {}
    non_paradox_summary = {}
    min_margins = {}
    boundary_cases = {}

    for n in range(3, n_max + 1):
        trees = list(nx.nonisomorphic_trees(n))
        totals[n] = len(trees)
        paradox = 0
        non_paradox_degs = []
        min_abs_delta = float("inf")
        min_case = None

        for idx, T in enumerate(trees):
            L = nx.laplacian_matrix(T, nodelist=range(n)).toarray().astype(np.float64)
            M = np.eye(n) + L
            Minv = np.linalg.inv(M)
            Minv2 = Minv @ Minv
            Minv3 = Minv2 @ Minv
            adj = nx.to_numpy_array(T, nodelist=range(n))

            has_paradox = False
            for u in range(n):
                for v in range(u + 1, n):
                    if adj[u, v] > 0:
                        continue
                    alpha = Minv[u, u] + Minv[v, v] - 2.0 * Minv[u, v]
                    beta = Minv2[u, u] + Minv2[v, v] - 2.0 * Minv2[u, v]
                    gamma = Minv3[u, u] + Minv3[v, v] - 2.0 * Minv3[u, v]
                    delta = ((2.0 * gamma - beta) * (1.0 + alpha) - beta * beta) / ((1.0 + alpha) ** 2)
                    if abs(delta) < min_abs_delta:
                        min_abs_delta = abs(delta)
                        min_case = (idx, u, v, delta, list(T.edges()))
                    if delta > 0.0:
                        has_paradox = True
            if has_paradox:
                paradox += 1
            else:
                non_paradox_degs.append(sorted(dict(T.degree()).values()))

        counts[n] = paradox
        non_paradox_summary[n] = non_paradox_degs
        min_margins[n] = min_abs_delta
        boundary_cases[n] = min_case
    return counts, totals, non_paradox_summary, min_margins, boundary_cases


def verify_engine_c_exact(boundary_cases):
    exact_counts = {}
    for n in range(3, 8):
        paradox = 0
        for T in nx.nonisomorphic_trees(n):
            adj = nx.to_numpy_array(T, nodelist=range(n))
            base = phi_d_exact_rational(T, n)
            found = False
            for u in range(n):
                for v in range(u + 1, n):
                    if adj[u, v] == 0:
                        T2 = T.copy()
                        T2.add_edge(u, v)
                        if phi_d_exact_rational(T2, n) > base:
                            found = True
                            break
                if found:
                    break
            if found:
                paradox += 1
        exact_counts[n] = paradox

    boundary_verified = {}
    for n in range(8, 13):
        idx, u, v, sm_delta, edges = boundary_cases[n]
        T = nx.Graph()
        T.add_nodes_from(range(n))
        T.add_edges_from(edges)
        T2 = T.copy()
        T2.add_edge(u, v)
        ex_diff = phi_d_exact_rational(T2, n) - phi_d_exact_rational(T, n)
        sign_match = (ex_diff > 0 and sm_delta > 0) or (ex_diff < 0 and sm_delta < 0)
        boundary_verified[n] = {
            "edge": [u, v],
            "sm_delta": sm_delta,
            "exact_float": float(ex_diff),
            "sign_match": bool(sign_match),
        }
        assert sign_match, f"Exact sign mismatch at n={n}"
    return exact_counts, boundary_verified


def main():
    counts_a = verify_engine_a_spectral(n_max=10)
    counts_b, totals_b, non_paradox, min_margins, boundary_cases = verify_engine_b_sherman_morrison(n_max=14)
    counts_c, boundary_verified = verify_engine_c_exact(boundary_cases)

    for n in range(3, 11):
        assert counts_a[n] == counts_b[n], f"Engine A vs B mismatch at n={n}"
    for n in range(3, 8):
        assert counts_c[n] == counts_b[n], f"Engine C vs B mismatch at n={n}"

    verified_3_12 = [counts_b[n] for n in range(3, 13)]
    extended_3_14 = [counts_b[n] for n in range(3, 15)]
    assert verified_3_12 == CLAIMED_TERMS, f"Mismatch: {verified_3_12} != {CLAIMED_TERMS}"

    result = {
        "aday_id": "OEIS-35810-F30E0E-1",
        "verified_terms_n3_12": verified_3_12,
        "extended_terms_n3_14": extended_3_14,
        "exact_match_10_of_10": True,
        "non_paradox_counts_n3_14": [totals_b[n] - counts_b[n] for n in range(3, 15)],
        "boundary_exact_checks_n8_12": {str(k): v for k, v in boundary_verified.items()},
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
