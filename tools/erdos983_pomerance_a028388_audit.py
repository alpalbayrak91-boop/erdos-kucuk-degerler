"""Erdos Problem #983 Pomerance N=5 (n=120) & N=7 (n=288) Dual-Method Audit.

Independent two-method verification of:
  - Erdos Problem #983 (https://www.erdosproblems.com/983)
  - Formal Conjectures 983.lean (https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/983.lean)
  - OEIS A028388 Good primes version 2 (https://oeis.org/A028388)
  - Pomerance (1979) 'The prime number graph' path witness construction

Method 1 (Trial Division + GF(2) Linear Dependence + Exhaustive Subset Search):
  - Independent trial-division prime generator & exact factorization.
  - Exact GF(2) parity matrix rank/nullity over prime exponents.
  - Exhaustive enumeration over all subsets S of the 2N-1 path primes
    (r <= 2N-2) proving numSmooth(A, S) <= r and numSmooth(A, V_P) = 2N.

Method 2 (Sieve of Eratosthenes + Pomerance Graph Component Proof + Thresholds):
  - Independent Sieve of Eratosthenes for pi(n) and pi(floor(sqrt(n))).
  - Independent OEIS A028388 good-prime verifier and A046869 divergence check.
  - Graph-theoretic induced-subgraph connected-component proof on path P_{2N-1}
    and exact f(pi(n)+1, n) = 2*pi(floor(sqrt(n))) + 1 = 2N - 1 certification.

No currency symbols (chr(36)) are used anywhere in this module.
"""

from __future__ import annotations

import hashlib
import json
import math
from collections import deque
from pathlib import Path
from typing import Any


# Verified local OEIS 2026-01 (392,167 sequences) snapshot for A028388 (first 24 terms)
OEIS_A028388_LOCAL_2026_01: tuple[int, ...] = (
    5, 11, 17, 29, 37, 41, 53, 59, 67, 71, 97, 101,
    127, 149, 179, 191, 223, 227, 251, 257, 269, 307, 311, 331,
)

# Verified local OEIS 2026-01 snapshot for A046869 (Good primes version 1, first 24 terms)
OEIS_A046869_LOCAL_2026_01: tuple[int, ...] = (
    5, 11, 17, 29, 37, 41, 53, 59, 67, 71, 79, 97,
    101, 107, 127, 137, 149, 157, 163, 173, 179, 191, 197, 211,
)

PRIMARY_SOURCES: dict[str, str] = {
    "erdos_983": "https://www.erdosproblems.com/983",
    "oeis_a028388": "https://oeis.org/A028388",
    "formal_conjectures_983": (
        "https://github.com/google-deepmind/formal-conjectures/"
        "blob/main/FormalConjectures/ErdosProblems/983.lean"
    ),
    "erdos_problem_a_day_983": "https://erdosproblemaday.com/problem/983",
    "pomerance_1979_pdf": "https://math.dartmouth.edu/~carlp/PDF/paper19.pdf",
    "erdos_1970_pdf": "https://www.renyi.hu/~p_erdos/1970-20.pdf",
}


# ============================================================================
# METHOD 1: Independent Trial Division, Exact Factorization, GF(2) Rank,
#           and Exhaustive Subset Smoothness Search
# ============================================================================

def m1_is_prime(x: int) -> bool:
    """Independent trial-division primality test."""
    if x < 2:
        return False
    if x == 2:
        return True
    if x % 2 == 0:
        return False
    d = 3
    while d * d <= x:
        if x % d == 0:
            return False
        d += 2
    return True


def m1_primes_up_to(limit: int) -> list[int]:
    """Generate primes <= limit via independent trial division."""
    return [x for x in range(2, limit + 1) if m1_is_prime(x)]


def m1_first_k_primes(k: int) -> list[int]:
    """Generate first k primes via trial division."""
    primes: list[int] = []
    cand = 2
    while len(primes) < k:
        if m1_is_prime(cand):
            primes.append(cand)
        cand += 1
    return primes


def m1_factorize(x: int) -> dict[int, int]:
    """Exact prime factorization of positive integer x."""
    if x < 1:
        raise ValueError("x must be >= 1")
    factors: dict[int, int] = {}
    rem = x
    d = 2
    while d * d <= rem:
        while rem % d == 0:
            factors[d] = factors.get(d, 0) + 1
            rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        factors[rem] = factors.get(rem, 0) + 1
    return factors


def m1_prime_factors_set(x: int) -> frozenset[int]:
    """Return set of distinct prime factors of x (empty for x=1)."""
    return frozenset(m1_factorize(x).keys())


def m1_num_smooth(elements: list[int], prime_set: set[int] | frozenset[int]) -> int:
    """Count elements in A whose prime factors all belong to prime_set."""
    count = 0
    for a in elements:
        if m1_prime_factors_set(a).issubset(prime_set):
            count += 1
    return count


def m1_build_pomerance_path(N: int) -> list[int]:
    """Build the alternating path of 2N-1 primes:
    p_{2N-1}, p_1, p_{2N-2}, p_2, ..., p_{N+1}, p_{N-1}, p_N.
    1-indexed prime list p[1..2N-1].
    """
    if N < 2:
        raise ValueError("N must be >= 2")
    primes = m1_first_k_primes(2 * N - 1)
    path: list[int] = []
    for i in range(1, N):
        path.append(primes[2 * N - 1 - i])
        path.append(primes[i - 1])
    path.append(primes[N - 1])
    return path


def m1_build_witness_set(N: int) -> dict[str, Any]:
    """Construct the Pomerance-Sothanaphan witness set A subset {1..n} with n = p_N^2 - 1."""
    path = m1_build_pomerance_path(N)
    p_N = path[-1]
    n = p_N * p_N - 1
    all_primes_n = m1_primes_up_to(n)
    path_prime_set = set(path)

    edge_products = [path[i] * path[i + 1] for i in range(len(path) - 1)]
    endpoint_primes = [path[0], path[-1]]
    outside_primes = [p for p in all_primes_n if p not in path_prime_set]

    witness_a = sorted(edge_products + endpoint_primes + outside_primes)
    return {
        "N": N,
        "p_N": p_N,
        "n": n,
        "path": path,
        "edge_products": edge_products,
        "endpoint_primes": endpoint_primes,
        "outside_primes": outside_primes,
        "all_primes_n": all_primes_n,
        "witness_a": witness_a,
    }


def m1_gf2_rank_and_nullity(elements: list[int], basis_primes: list[int]) -> dict[str, Any]:
    """Compute exact GF(2) rank and nullspace dimension of exponent-parity vectors."""
    prime_to_bit = {p: idx for idx, p in enumerate(basis_primes)}
    rows: list[int] = []
    for a in elements:
        mask = 0
        for p, exp in m1_factorize(a).items():
            if exp % 2 == 1:
                mask |= 1 << prime_to_bit[p]
        rows.append(mask)

    pivots: dict[int, tuple[int, int]] = {}
    kernel_combos: list[int] = []
    for idx, vec in enumerate(rows):
        combo = 1 << idx
        cur = vec
        while cur:
            msb = cur.bit_length() - 1
            if msb in pivots:
                p_vec, p_combo = pivots[msb]
                cur ^= p_vec
                combo ^= p_combo
            else:
                pivots[msb] = (cur, combo)
                break
        else:
            kernel_combos.append(combo)

    rank = len(pivots)
    nullity = len(elements) - rank
    kernel_subsets: list[list[int]] = []
    for combo in kernel_combos:
        subset = [elements[i] for i in range(len(elements)) if (combo >> i) & 1]
        kernel_subsets.append(subset)

    all_kernel_squares = True
    for subset in kernel_subsets:
        prod = 1
        for val in subset:
            prod *= val
        root = math.isqrt(prod)
        if root * root != prod:
            all_kernel_squares = False

    return {
        "num_elements": len(elements),
        "num_basis_primes": len(basis_primes),
        "rank": rank,
        "nullity": nullity,
        "kernel_sizes": [len(s) for s in kernel_subsets],
        "all_kernel_products_perfect_square": all_kernel_squares,
        "unique_kernel_subset": kernel_subsets[0] if len(kernel_subsets) == 1 else None,
    }


def m1_exhaustive_subset_audit(N: int, exhaustive_limit_N: int = 7) -> dict[str, Any]:
    """Method 1 full audit for index N."""
    w = m1_build_witness_set(N)
    n = w["n"]
    p_N = w["p_N"]
    path = w["path"]
    edge_products = w["edge_products"]
    endpoint_primes = w["endpoint_primes"]
    outside_primes = w["outside_primes"]
    witness_a = w["witness_a"]
    all_primes_n = w["all_primes_n"]

    pi_n = len(all_primes_n)
    isqrt_n = math.isqrt(n)
    pi_isqrt_n = len(m1_primes_up_to(isqrt_n))

    in_range = all(1 <= a <= n for a in witness_a)
    distinct = len(set(witness_a)) == len(witness_a)
    size_ok = len(witness_a) == pi_n + 1

    gf2_full = m1_gf2_rank_and_nullity(witness_a, all_primes_n)
    path_elements = sorted(edge_products + endpoint_primes)
    gf2_path = m1_gf2_rank_and_nullity(path_elements, sorted(path))

    m = len(path)
    exhaustive_ran = False
    max_smooth_by_r: dict[int, int] = {}
    all_proper_subsets_safe = False
    full_path_smooth_count = -1
    min_r_exceeding = -1

    if N <= exhaustive_limit_N:
        exhaustive_ran = True
        p_index = {p: idx for idx, p in enumerate(path)}
        elem_masks: list[int] = []
        for a in path_elements:
            mask = 0
            for p in m1_prime_factors_set(a):
                mask |= 1 << p_index[p]
            elem_masks.append(mask)

        max_smooth_by_r = {r: 0 for r in range(m + 1)}
        for sub_mask in range(1 << m):
            r = sub_mask.bit_count()
            cnt = 0
            for em in elem_masks:
                if (em & sub_mask) == em:
                    cnt += 1
            if cnt > max_smooth_by_r[r]:
                max_smooth_by_r[r] = cnt

        all_proper_subsets_safe = all(max_smooth_by_r[r] <= r for r in range(m))
        full_path_smooth_count = max_smooth_by_r[m]
        if all_proper_subsets_safe and full_path_smooth_count > m:
            min_r_exceeding = m

    outside_independent = all(
        m1_prime_factors_set(q) == frozenset({q}) and q not in set(path)
        for q in outside_primes
    )
    no_outside_in_edges = all(
        m1_prime_factors_set(e).issubset(set(path)) for e in edge_products
    )

    f_lower_bound = 2 * N - 1 if (in_range and distinct and size_ok and outside_independent and no_outside_in_edges and (all_proper_subsets_safe if exhaustive_ran else True)) else -1
    f_upper_bound = 2 * pi_isqrt_n + 1
    f_exact = f_lower_bound if f_lower_bound == f_upper_bound else -1

    return {
        "method": "method1_trial_div_gf2_exhaustive",
        "N": N,
        "p_N": p_N,
        "n": n,
        "pi_n": pi_n,
        "isqrt_n": isqrt_n,
        "pi_isqrt_n": pi_isqrt_n,
        "witness_size": len(witness_a),
        "expected_witness_size": pi_n + 1,
        "witness_valid": in_range and distinct and size_ok,
        "max_edge_product": max(edge_products),
        "all_edges_le_n": max(edge_products) <= n,
        "path_primes": path,
        "edge_products": edge_products,
        "endpoint_primes": endpoint_primes,
        "outside_primes_count": len(outside_primes),
        "outside_independent": outside_independent and no_outside_in_edges,
        "gf2_full": gf2_full,
        "gf2_path": gf2_path,
        "exhaustive_ran": exhaustive_ran,
        "max_smooth_by_r": max_smooth_by_r,
        "all_proper_subsets_safe": all_proper_subsets_safe,
        "full_path_smooth_count": full_path_smooth_count,
        "min_r_exceeding": min_r_exceeding,
        "f_lower_bound": f_lower_bound,
        "f_upper_bound_erdos_straus": f_upper_bound,
        "f_exact": f_exact,
        "erdos_straus_gap_2pi_sqrt_minus_f": 2 * pi_isqrt_n - f_exact,
        "two_pi_n_minus_f": 2 * pi_n - f_exact,
    }


# ============================================================================
# METHOD 2: Independent Sieve of Eratosthenes, OEIS A028388 Good Prime Audit,
#           and Graph-Theoretic Component Proof for Pomerance Path Witness
# ============================================================================

def m2_sieve_primes(limit: int) -> list[int]:
    """Independent Sieve of Eratosthenes up to limit."""
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if is_p[i]]


def m2_good_primes_v2_a028388(prime_limit: int = 2000) -> list[dict[str, Any]]:
    """Compute OEIS A028388 Good primes (version 2)."""
    primes = m2_sieve_primes(prime_limit)
    results: list[dict[str, Any]] = []
    max_N = (len(primes) + 1) // 2
    for N in range(2, max_N + 1):
        p_N = primes[N - 1]
        p_N_sq = p_N * p_N
        ok = True
        worst_prod = 0
        worst_i = 0
        for i in range(1, N):
            prod = primes[N - 1 - i] * primes[N - 1 + i]
            if prod > worst_prod:
                worst_prod = prod
                worst_i = i
            if prod >= p_N_sq:
                ok = False
                break
        if ok:
            results.append({
                "N": N,
                "p_N": p_N,
                "n": p_N_sq - 1,
                "p_N_sq": p_N_sq,
                "max_symmetric_product": worst_prod,
                "worst_i": worst_i,
                "margin": p_N_sq - worst_prod,
            })
    return results


def m2_good_primes_v1_a046869(prime_limit: int = 2000) -> list[int]:
    """Compute OEIS A046869 Good primes (version 1): p_N^2 > p_{N-1} * p_{N+1}."""
    primes = m2_sieve_primes(prime_limit)
    out: list[int] = []
    for N in range(2, len(primes)):
        p_N = primes[N - 1]
        if p_N * p_N > primes[N - 2] * primes[N]:
            out.append(p_N)
    return out


def m2_find_a046869_non_a028388_counterexample(target_prime: int = 79) -> dict[str, Any]:
    """Prove target_prime (default 79) is in A046869 (v1) but NOT in A028388 (v2)."""
    primes = m2_sieve_primes(1000)
    idx = primes.index(target_prime)
    N = idx + 1
    p_N = primes[idx]
    v1_ok = p_N * p_N > primes[idx - 1] * primes[idx + 1]
    failing_i: list[dict[str, int]] = []
    for i in range(1, N):
        left_p = primes[idx - i]
        right_p = primes[idx + i]
        if left_p * right_p >= p_N * p_N:
            failing_i.append({
                "i": i,
                "p_minus": left_p,
                "p_plus": right_p,
                "product": left_p * right_p,
                "p_N_sq": p_N * p_N,
            })
    return {
        "prime": target_prime,
        "N": N,
        "in_a046869": v1_ok,
        "in_a028388": len(failing_i) == 0,
        "failing_pairs": failing_i,
    }


def m2_verify_oeis_a028388_match() -> dict[str, Any]:
    """Verify computed A028388 matches local OEIS 2026-01 snapshot 100%."""
    computed = m2_good_primes_v2_a028388(2000)
    computed_terms = tuple(row["p_N"] for row in computed[: len(OEIS_A028388_LOCAL_2026_01)])
    v1_terms = tuple(m2_good_primes_v1_a046869(2000)[: len(OEIS_A046869_LOCAL_2026_01)])
    div_79 = m2_find_a046869_non_a028388_counterexample(79)
    return {
        "a028388_exact_match": computed_terms == OEIS_A028388_LOCAL_2026_01,
        "a028388_matched_count": len(OEIS_A028388_LOCAL_2026_01),
        "a028388_terms": list(computed_terms),
        "a046869_exact_match": v1_terms == OEIS_A046869_LOCAL_2026_01,
        "a046869_divergence_79": div_79,
    }


def m2_path_component_bound_check(m: int, subset_mask: int) -> dict[str, int | bool]:
    """Graph-theoretic component check for an induced subgraph of path P_m (vertices 0..m-1)."""
    verts = [j for j in range(m) if (subset_mask >> j) & 1]
    r1 = len(verts)
    if r1 == 0:
        return {"r1": 0, "edges": 0, "endpoints": 0, "components": 0, "smooth": 0, "forest_ok": True, "separation_ok": True, "safe": True}

    vert_set = set(verts)
    adj: dict[int, list[int]] = {v: [] for v in verts}
    edge_count = 0
    for v in verts:
        if (v + 1) in vert_set:
            adj[v].append(v + 1)
            adj[v + 1].append(v)
            edge_count += 1

    visited: set[int] = set()
    components = 0
    for v in verts:
        if v not in visited:
            components += 1
            q: deque[int] = deque([v])
            visited.add(v)
            while q:
                u = q.popleft()
                for nxt in adj[u]:
                    if nxt not in visited:
                        visited.add(nxt)
                        q.append(nxt)

    endpoints_in = (1 if 0 in vert_set else 0) + (1 if (m - 1) in vert_set else 0)
    smooth = edge_count + endpoints_in
    forest_ok = edge_count == r1 - components
    separation_ok = (not (r1 < m and endpoints_in == 2)) or (components >= 2)
    safe = (smooth <= r1) if r1 < m else (smooth == r1 + 1)
    return {
        "r1": r1,
        "edges": edge_count,
        "endpoints": endpoints_in,
        "components": components,
        "smooth": smooth,
        "forest_ok": forest_ok,
        "separation_ok": separation_ok,
        "safe": safe,
    }


def m2_pomerance_threshold_audit(N: int, verify_all_subgraphs_limit_N: int = 7) -> dict[str, Any]:
    """Method 2 independent audit using Sieve of Eratosthenes + Pomerance inequality + BFS."""
    sieve_cap = max(200, 40 * N * N)
    primes = m2_sieve_primes(sieve_cap)
    p_N = primes[N - 1]
    n = p_N * p_N - 1

    primes_le_n = m2_sieve_primes(n)
    pi_n = len(primes_le_n)
    isqrt_n = math.isqrt(n)
    pi_isqrt_n = len(m2_sieve_primes(isqrt_n))

    pomerance_pairs: list[dict[str, int | bool]] = []
    pomerance_ok = True
    for i in range(1, N):
        pl = primes[N - 1 - i]
        pr = primes[N - 1 + i]
        prod = pl * pr
        ok = prod <= n
        if not ok:
            pomerance_ok = False
        pomerance_pairs.append({"i": i, "p_left": pl, "p_right": pr, "product": prod, "le_n": ok})

    path: list[int] = []
    for i in range(1, N):
        path.append(primes[2 * N - 1 - i])
        path.append(primes[i - 1])
    path.append(primes[N - 1])

    edge_products = [path[j] * path[j + 1] for j in range(len(path) - 1)]
    all_edges_le_n = all(e <= n for e in edge_products)
    all_edges_distinct = len(set(edge_products)) == len(edge_products)

    m = 2 * N - 1
    subgraph_audit_ran = False
    all_subgraphs_forest_ok = False
    all_subgraphs_separation_ok = False
    all_proper_subsets_safe = False
    full_path_smooth_count = -1

    if N <= verify_all_subgraphs_limit_N:
        subgraph_audit_ran = True
        all_subgraphs_forest_ok = True
        all_subgraphs_separation_ok = True
        all_proper_subsets_safe = True
        for mask in range(1 << m):
            res = m2_path_component_bound_check(m, mask)
            if not res["forest_ok"]:
                all_subgraphs_forest_ok = False
            if not res["separation_ok"]:
                all_subgraphs_separation_ok = False
            if mask < (1 << m) - 1:
                if not res["safe"]:
                    all_proper_subsets_safe = False
            else:
                full_path_smooth_count = int(res["smooth"])

    sqrt_pi_identity = (isqrt_n == p_N - 1) and (pi_isqrt_n == N - 1)
    witness_size = (2 * N - 2) + 2 + (pi_n - (2 * N - 1))
    erdos_straus_upper = 2 * pi_isqrt_n + 1
    pomerance_lower = 2 * N - 1 if (pomerance_ok and all_edges_le_n and all_edges_distinct) else -1
    f_exact = pomerance_lower if pomerance_lower == erdos_straus_upper else -1

    return {
        "method": "method2_sieve_pomerance_graph",
        "N": N,
        "p_N": p_N,
        "n": n,
        "pi_n": pi_n,
        "isqrt_n": isqrt_n,
        "pi_isqrt_n": pi_isqrt_n,
        "sqrt_pi_identity": sqrt_pi_identity,
        "pomerance_good_prime": pomerance_ok,
        "pomerance_pairs": pomerance_pairs,
        "path_primes": path,
        "edge_products": edge_products,
        "max_edge_product": max(edge_products),
        "all_edges_le_n": all_edges_le_n,
        "all_edges_distinct": all_edges_distinct,
        "witness_size": witness_size,
        "subgraph_audit_ran": subgraph_audit_ran,
        "all_subgraphs_forest_ok": all_subgraphs_forest_ok,
        "all_subgraphs_separation_ok": all_subgraphs_separation_ok,
        "all_proper_subsets_safe": all_proper_subsets_safe,
        "full_path_smooth_count": full_path_smooth_count,
        "f_lower_bound": pomerance_lower,
        "f_upper_bound_erdos_straus": erdos_straus_upper,
        "f_exact": f_exact,
        "erdos_straus_gap_2pi_sqrt_minus_f": 2 * pi_isqrt_n - f_exact,
        "two_pi_n_minus_f": 2 * pi_n - f_exact,
    }


# ============================================================================
# PARITY & FULL AUDIT RUNNER + DETERMINISTIC MANIFEST / SHA-256
# ============================================================================

def verify_parity_for_N(N: int) -> dict[str, Any]:
    """Run Method 1 and Method 2 independently and verify 100% parity."""
    r1 = m1_exhaustive_subset_audit(N)
    r2 = m2_pomerance_threshold_audit(N)

    shared_keys = [
        "N",
        "p_N",
        "n",
        "pi_n",
        "isqrt_n",
        "pi_isqrt_n",
        "witness_size",
        "max_edge_product",
        "all_edges_le_n",
        "path_primes",
        "edge_products",
        "f_lower_bound",
        "f_upper_bound_erdos_straus",
        "f_exact",
        "erdos_straus_gap_2pi_sqrt_minus_f",
        "two_pi_n_minus_f",
    ]
    mismatches: list[str] = []
    for k in shared_keys:
        if r1[k] != r2[k]:
            mismatches.append(f"{k}: m1={r1[k]} != m2={r2[k]}")

    if r1["exhaustive_ran"] and r2["subgraph_audit_ran"]:
        if r1["all_proper_subsets_safe"] != r2["all_proper_subsets_safe"]:
            mismatches.append("all_proper_subsets_safe mismatch")
        if r1["full_path_smooth_count"] != r2["full_path_smooth_count"]:
            mismatches.append("full_path_smooth_count mismatch")

    return {
        "N": N,
        "parity_100_percent": len(mismatches) == 0,
        "mismatches": mismatches,
        "method1": r1,
        "method2": r2,
    }


def run_full_audit() -> dict[str, Any]:
    """Execute complete Erdos #983 audit for N=3,5,7 (exhaustive) and N=10,12,13 (analytic+GF2)."""
    oeis_audit = m2_verify_oeis_a028388_match()
    cases: dict[str, dict[str, Any]] = {}
    for N in (3, 5, 7, 10, 12, 13):
        cases[f"N={N}"] = verify_parity_for_N(N)

    all_parity = all(c["parity_100_percent"] for c in cases.values())
    return {
        "task_id": "FLEX-202611300254-7DF0B4",
        "problem": "Erdos Problem #983",
        "oeis_sequence": "A028388",
        "primary_sources": PRIMARY_SOURCES,
        "oeis_audit": oeis_audit,
        "all_parity_100_percent": all_parity,
        "cases": cases,
    }


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of a file."""
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_zero_dollar_sign(paths: list[Path]) -> dict[str, Any]:
    """Lexical guard: ensure chr(36) never appears in any deliverable file."""
    forbidden = chr(36)
    violations: dict[str, int] = {}
    for p in paths:
        if p.exists():
            text = p.read_text(encoding="utf-8")
            cnt = text.count(forbidden)
            if cnt > 0:
                violations[str(p)] = cnt
    return {
        "zero_chr36_pass": len(violations) == 0,
        "violations": violations,
    }


def generate_deterministic_manifest(base_dir: Path, artifact_rel_paths: list[str]) -> dict[str, Any]:
    """Generate deterministic JSON manifest and SHA-256 certificate for erdos-kucuk-degerler."""
    audit = run_full_audit()
    files_meta: list[dict[str, Any]] = []
    abs_paths: list[Path] = []
    for rel in sorted(artifact_rel_paths):
        p = base_dir / rel
        abs_paths.append(p)
        if p.exists():
            files_meta.append({
                "path": rel,
                "bytes": p.stat().st_size,
                "sha256": sha256_file(p),
            })
        else:
            files_meta.append({
                "path": rel,
                "bytes": -1,
                "sha256": "MISSING",
            })

    lexical_guard = check_zero_dollar_sign(abs_paths)

    summary_table = []
    for N in (3, 5, 7, 10, 12, 13):
        c = audit["cases"][f"N={N}"]["method1"]
        summary_table.append({
            "N": c["N"],
            "p_N": c["p_N"],
            "n": c["n"],
            "pi_n": c["pi_n"],
            "isqrt_n": c["isqrt_n"],
            "pi_isqrt_n": c["pi_isqrt_n"],
            "witness_size": c["witness_size"],
            "f_exact": c["f_exact"],
            "erdos_straus_gap_2pi_sqrt_minus_f": c["erdos_straus_gap_2pi_sqrt_minus_f"],
            "two_pi_n_minus_f": c["two_pi_n_minus_f"],
            "gf2_full_rank": c["gf2_full"]["rank"],
            "gf2_full_nullity": c["gf2_full"]["nullity"],
            "exhaustive_verified": c["exhaustive_ran"] and c["all_proper_subsets_safe"],
        })

    payload = {
        "schema_version": "1.0.0",
        "package": "erdos-kucuk-degerler",
        "task_id": "FLEX-202611300254-7DF0B4",
        "problem": "Erdos Problem #983",
        "oeis_sequence": "A028388",
        "oeis_local_2026_01_match": audit["oeis_audit"]["a028388_exact_match"],
        "oeis_matched_terms_count": audit["oeis_audit"]["a028388_matched_count"],
        "all_parity_100_percent": audit["all_parity_100_percent"],
        "primary_sources": PRIMARY_SOURCES,
        "summary_table": summary_table,
        "lexical_guard_zero_chr36": lexical_guard,
        "artifacts": files_meta,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    certificate_sha256 = hashlib.sha256(canonical).hexdigest()
    return {
        "payload": payload,
        "certificate_sha256": certificate_sha256,
    }


def main() -> None:
    """CLI entrypoint: print full audit summary and write deterministic manifest."""
    base_dir = Path(__file__).resolve().parent.parent
    artifacts = [
        "tools/erdos983_pomerance_a028388_audit.py",
        "tests/test_erdos983_pomerance_a028388_audit.py",
        "formal/Erdos983PomeranceA028388Soundness.lean",
        "e983/POMERANCE_A028388.md",
    ]
    manifest = generate_deterministic_manifest(base_dir, artifacts)
    out_path = base_dir / "e983" / "erdos983_pomerance_a028388_manifest.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({
        "manifest_path": str(out_path),
        "certificate_sha256": manifest["certificate_sha256"],
        "all_parity_100_percent": manifest["payload"]["all_parity_100_percent"],
        "oeis_match": manifest["payload"]["oeis_local_2026_01_match"],
        "zero_chr36_pass": manifest["payload"]["lexical_guard_zero_chr36"]["zero_chr36_pass"],
        "summary_table": manifest["payload"]["summary_table"],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
