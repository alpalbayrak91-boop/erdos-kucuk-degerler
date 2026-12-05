#!/usr/bin/env python3
"""
COI=0 Clean-Room Neon Second-Referee Verifier
Target: Double-hub Abelian sandpile reversal sequence
  a(n) = 2*tau(BF_n) - tau(BW_n) = n * (S_{n-1} + 1)
where BW_n = C_n + K2_bar (cycle join 2 independent hubs),
      BF_n = P_n + K2_bar (path join 2 independent hubs),
      S_k  = A001353(k) (S_0=0, S_1=1, S_k = 4*S_{k-1} - S_{k-2}).

Independent verification methods (producer code never read):
  1. Brute-force Dhar's burning algorithm over all stable sandpile configs (n=3..6)
  2. Exact fraction-free Bareiss determinant of reduced Laplacians (n=3..30)
  3. Algebraic Chebyshev identity, order-6 recurrence, and rational GF (n=1..30)
  4. Hub-edge perturbation scaling check (C_n + K2 vs P_n + K2, factor (n+2)/n)
"""

import itertools
import json


def build_double_hub_adj(n: int, is_cycle: bool, hub_edge: bool = False):
    """Vertices 0..n-1 form rim (C_n or P_n); n = active relay hub, n+1 = sink hub."""
    num_v = n + 2
    adj = [[] for _ in range(num_v)]
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    if is_cycle and n >= 3:
        adj[n - 1].append(0)
        adj[0].append(n - 1)
    for i in range(n):
        adj[i].append(n)
        adj[n].append(i)
        adj[i].append(n + 1)
        adj[n + 1].append(i)
    if hub_edge:
        adj[n].append(n + 1)
        adj[n + 1].append(n)
    return adj


def dhar_recurrent_count(adj, sink: int) -> int:
    """Exact brute-force count of recurrent Abelian sandpile configs via Dhar's burning test."""
    num_v = len(adj)
    non_sink = [v for v in range(num_v) if v != sink]
    degs = [len(adj[v]) for v in non_sink]
    idx_map = {v: i for i, v in enumerate(non_sink)}
    m = len(non_sink)
    ns_neighbors = [[idx_map[u] for u in adj[v] if u != sink] for v in non_sink]

    count = 0
    for cfg in itertools.product(*(range(d) for d in degs)):
        unburned_deg = [len(ns_neighbors[i]) for i in range(m)]
        burned = [False] * m
        queue = []
        for i in range(m):
            if cfg[i] >= unburned_deg[i]:
                burned[i] = True
                queue.append(i)
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for w in ns_neighbors[u]:
                if not burned[w]:
                    unburned_deg[w] -= 1
                    if cfg[w] >= unburned_deg[w]:
                        burned[w] = True
                        queue.append(w)
        if len(queue) == m:
            count += 1
    return count


def bareiss_det(matrix):
    """Exact integer determinant using Bareiss fraction-free elimination."""
    m = len(matrix)
    if m == 0:
        return 1
    M = [list(row) for row in matrix]
    prev_pivot = 1
    sign = 1
    for k in range(m - 1):
        if M[k][k] == 0:
            swap_row = None
            for i in range(k + 1, m):
                if M[i][k] != 0:
                    swap_row = i
                    break
            if swap_row is None:
                return 0
            M[k], M[swap_row] = M[swap_row], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                M[i][j] = (M[i][j] * pivot - M[i][k] * M[k][j]) // prev_pivot
        prev_pivot = pivot
    return sign * M[m - 1][m - 1]


def reduced_laplacian_det(adj, sink: int) -> int:
    """Spanning tree count via Kirchhoff's Matrix-Tree Theorem (exact Bareiss det)."""
    non_sink = [v for v in range(len(adj)) if v != sink]
    idx = {v: i for i, v in enumerate(non_sink)}
    m = len(non_sink)
    L = [[0] * m for _ in range(m)]
    for v in non_sink:
        i = idx[v]
        L[i][i] = len(adj[v])
        for u in adj[v]:
            if u != sink:
                L[i][idx[u]] -= 1
    return bareiss_det(L)


def chebyshev_S_T(n_max: int):
    """S_k = A001353(k), T_k = A001075(k) for k = 0..n_max."""
    S = [0, 1]
    T = [1, 2]
    for _ in range(2, n_max + 1):
        S.append(4 * S[-1] - S[-2])
        T.append(4 * T[-1] - T[-2])
    return S, T


def main():
    n_max = 30
    S, T = chebyshev_S_T(n_max)
    claimed_n3_11 = [15, 64, 285, 1260, 5467, 23296, 97785, 405460, 1664487]

    dhar_results = {}
    for n in range(3, 7):
        adj_bf = build_double_hub_adj(n, is_cycle=False, hub_edge=False)
        adj_bw = build_double_hub_adj(n, is_cycle=True, hub_edge=False)
        rec_bf = dhar_recurrent_count(adj_bf, sink=n + 1)
        rec_bw = dhar_recurrent_count(adj_bw, sink=n + 1)
        diff = 2 * rec_bf - rec_bw
        expected = n * (S[n - 1] + 1)
        assert diff == expected, f"Dhar mismatch at n={n}: {diff} != {expected}"
        dhar_results[n] = {"rec_BF": rec_bf, "rec_BW": rec_bw, "diff": diff}

    bareiss_seq = []
    for n in range(3, n_max + 1):
        adj_bf = build_double_hub_adj(n, is_cycle=False, hub_edge=False)
        adj_bw = build_double_hub_adj(n, is_cycle=True, hub_edge=False)
        tau_bf = reduced_laplacian_det(adj_bf, sink=n + 1)
        tau_bw = reduced_laplacian_det(adj_bw, sink=n + 1)
        assert tau_bf == n * S[n], f"tau_BF mismatch at n={n}"
        assert tau_bw == n * (T[n] - 1), f"tau_BW mismatch at n={n}"
        diff = 2 * tau_bf - tau_bw
        expected = n * (S[n - 1] + 1)
        assert diff == expected, f"Bareiss diff mismatch at n={n}"
        bareiss_seq.append(diff)

    assert bareiss_seq[:9] == claimed_n3_11, "Mismatch with claimed n=3..11"

    full_seq = [n * (S[n - 1] + 1) for n in range(1, n_max + 1)]
    for i in range(6, len(full_seq)):
        rec_val = (
            10 * full_seq[i - 1]
            - 35 * full_seq[i - 2]
            + 52 * full_seq[i - 3]
            - 35 * full_seq[i - 4]
            + 10 * full_seq[i - 5]
            - full_seq[i - 6]
        )
        assert rec_val == full_seq[i], f"Recurrence mismatch at n={i+1}"

    num = [0, 1, -6, 10, 2, -3]
    den = [1, -10, 35, -52, 35, -10, 1]
    gf_coeffs = [0] * (n_max + 1)
    for k in range(1, n_max + 1):
        val = num[k] if k < len(num) else 0
        for j in range(1, min(k, len(den) - 1) + 1):
            val -= den[j] * gf_coeffs[k - j]
        gf_coeffs[k] = val
    assert gf_coeffs[1:] == full_seq, "Rational GF mismatch"

    hub_edge_diffs = []
    for n in range(3, 13):
        adj_bf_e = build_double_hub_adj(n, is_cycle=False, hub_edge=True)
        adj_bw_e = build_double_hub_adj(n, is_cycle=True, hub_edge=True)
        t_bf_e = reduced_laplacian_det(adj_bf_e, sink=n + 1)
        t_bw_e = reduced_laplacian_det(adj_bw_e, sink=n + 1)
        d_e = 2 * t_bf_e - t_bw_e
        assert d_e == (n + 2) * (S[n - 1] + 1), f"Hub-edge scaling mismatch at n={n}"
        hub_edge_diffs.append(d_e)

    summary = {
        "status": "PASS",
        "dhar_brute_force_n3_6": dhar_results,
        "claimed_n3_11_exact_match": True,
        "terms_n3_15": bareiss_seq[:13],
        "terms_n1_15": full_seq[:15],
        "n30_term": full_seq[-1],
        "recurrence_order6_n1_30": True,
        "gf_numerator": "x*(1 - 6*x + 10*x^2 + 2*x^3 - 3*x^4)",
        "gf_denominator": "((1 - x)*(1 - 4*x + x^2))^2",
        "hub_edge_reversal_n3_12": hub_edge_diffs,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
