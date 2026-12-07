"""KONU-12 MASA-1 Discovery: Exact p-Spectral Radius Phase Transition p*(q) -> 2+
between the Friendship Graph F_{(q^2+q)/2} (SPEX(n, C_4)) and the Erdos-Renyi Polarity Graph ER_q (EX(n, C_4)).

Primary references:
- Kang & Nikiforov (2014), arXiv:1402.3239, DOI 10.37236/4113
- Zhai & Wang (2012), Linear Algebra Appl. 437:1641-1647
- Furedi (1996), J. Combin. Theory Ser. B 68:1-6

Zero external dependencies, deterministic, 0 chr(36).
"""
from __future__ import annotations

import json
import math
from typing import Any, Dict, List, Sequence, Tuple


def build_er_q_prime(q: int) -> Tuple[int, int, List[List[int]]]:
    """Construct exact Erdos-Renyi polarity graph ER_q over F_q (prime q)."""
    pts: List[Tuple[int, int, int]] = []
    for y in range(q):
        for z in range(q):
            pts.append((1, y, z))
    for z in range(q):
        pts.append((0, 1, z))
    pts.append((0, 0, 1))
    n = len(pts)
    if n != q * q + q + 1:
        raise ValueError(f"Expected n={q*q+q+1}, got {n}")
    adj: List[List[int]] = [[] for _ in range(n)]
    edges = 0
    for i in range(n):
        x1, y1, z1 = pts[i]
        for j in range(i + 1, n):
            x2, y2, z2 = pts[j]
            if (x1 * x2 + y1 * y2 + z1 * z2) % q == 0:
                adj[i].append(j)
                adj[j].append(i)
                edges += 1
    expected_edges = q * (q + 1) * (q + 1) // 2
    if edges != expected_edges:
        raise ValueError(f"Expected edges={expected_edges}, got {edges}")
    return n, edges, adj


def is_c4_free(adj: Sequence[Sequence[int]]) -> bool:
    """Exact deterministic C_4-free check via common-neighbor pairs."""
    n = len(adj)
    for u in range(n):
        seen = set()
        for w in adj[u]:
            for v in adj[w]:
                if v > u:
                    if v in seen:
                        return False
                    seen.add(v)
    return True


def lambda_p_friendship(n: int, p: float) -> float:
    """Exact p-spectral radius of Friendship graph F_{(n-1)/2} on odd n >= 3."""
    m = n - 1

    def val(t: float) -> float:
        a = t ** (1.0 / p)
        b = ((1.0 - t) / m) ** (1.0 / p)
        return 2.0 * m * a * b + m * b * b

    lo, hi = 1e-12, 1.0 - 1e-12
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(90):
        c = hi - gr * (hi - lo)
        d = lo + gr * (hi - lo)
        if val(c) < val(d):
            lo = c
        else:
            hi = d
    return val(0.5 * (lo + hi))


def lambda_p_graph(adj: Sequence[Sequence[int]], p: float, iters: int = 250) -> float:
    """Globally convergent p-power iteration for lambda^(p)(G) (p >= 2)."""
    n = len(adj)
    x = [n ** (-1.0 / p)] * n
    inv_pm1 = 1.0 / (p - 1.0)
    for _ in range(iters):
        ax = [sum(x[v] for v in adj[u]) for u in range(n)]
        y = ax if p == 2.0 else [v ** inv_pm1 for v in ax]
        norm = (sum(v ** p for v in y)) ** (1.0 / p)
        x_new = [v / norm for v in y]
        if max(abs(x_new[i] - x[i]) for i in range(n)) < 1e-13:
            x = x_new
            break
        x = x_new
    ax = [sum(x[v] for v in adj[u]) for u in range(n)]
    return sum(x[i] * ax[i] for i in range(n))


def find_crossover_p_star(q: int) -> Dict[str, Any]:
    n, edges_er, adj = build_er_q_prime(q)
    edges_f = 3 * (n - 1) // 2
    c4f = is_c4_free(adj)
    degs = [len(adj[u]) for u in range(n)]
    abs_cnt = sum(1 for d in degs if d == q)
    nonabs_cnt = sum(1 for d in degs if d == q + 1)

    l2_f = lambda_p_friendship(n, 2.0)
    l2_er = lambda_p_graph(adj, 2.0)
    gap2 = l2_f - l2_er

    if q == 2:
        p_star = None  # Tie at p = inf (e(ER_2) = e(F_3) = 9); F_3 dominates all finite p >= 2
    else:
        lo, hi = 2.0, 4.0
        for _ in range(42):
            mid = 0.5 * (lo + hi)
            if lambda_p_graph(adj, mid, 120) > lambda_p_friendship(n, mid):
                hi = mid
            else:
                lo = mid
        p_star = round(0.5 * (lo + hi), 6)

    return {
        "q": q,
        "n": n,
        "edges_er": edges_er,
        "edges_f": edges_f,
        "edge_ratio": round(edges_er / edges_f, 6),
        "c4_free": c4f,
        "deg_q_count": abs_cnt,
        "deg_q1_count": nonabs_cnt,
        "lambda2_f": round(l2_f, 6),
        "lambda2_er": round(l2_er, 6),
        "gap_lambda2": round(gap2, 6),
        "inv_q_plus_1": round(1.0 / (q + 1), 6),
        "p_star": p_star,
    }


def run_prime_sweep(primes: Sequence[int] = (2, 3, 5, 7, 11, 13)) -> List[Dict[str, Any]]:
    return [find_crossover_p_star(q) for q in primes]


if __name__ == "__main__":
    print(json.dumps(run_prime_sweep(), indent=2))
