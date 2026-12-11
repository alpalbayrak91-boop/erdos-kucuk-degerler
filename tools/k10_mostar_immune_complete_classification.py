"""Complete Classification and O(1) Quasi-Polynomial for Mostar-Braess-Immune Trees.

Proved formally in Pure-Init Lean 4.36.0 across three modules:
  - formal/Konu10MostarImmuneDiam5Barrier.lean (diam <= 5 universally)
  - formal/Konu10MostarDiam5Uniqueness.lean (D5(n) = 1 iff n >= 14 even)
  - formal/Konu10MostarDiam4Classification.lean (complete D3 and D4 classification)

For all n >= 21:
  MB_Immune(n) = (n^2 + 22*n + RES60[n % 60]) // 120
  MB_Immune(n + 60) - MB_Immune(n) = n + 41
"""

from collections import deque
from typing import Dict, List, Tuple

EXACT_MB_IMMUNE_3_20: Tuple[int, ...] = (
    1, 2, 3, 4, 6, 9, 8, 10, 7, 10, 10, 13, 9, 13, 10, 14, 10, 15
)

RES60: Tuple[int, ...] = (
    840, 577, 792, 405, 856, 585, 792, 397, 840, 561,
    880, 357, 792, 625, 816, 405, 832, 537, 840, 421,
    840, 537, 832, 405, 816, 625, 792, 357, 880, 561,
    840, 397, 792, 585, 856, 405, 792, 577, 840, 381,
    880, 537, 792, 445, 816, 585, 832, 357, 840, 601,
    840, 357, 832, 585, 816, 445, 792, 537, 880, 381,
)


def delta_a(n: int, x: int) -> int:
    return abs(n - 2 * x + 1) + (x - 2) + (n - x - 1) - abs(n - 2 * x) - (n - 2)


def delta_b(n: int, x: int, y: int) -> int:
    return (
        abs(n - 2 * x - y)
        + abs(n - x - 2 * y)
        + abs(x - y)
        - abs(n - 2 * x)
        - abs(n - 2 * y)
    )


def delta_c(n: int) -> int:
    return 2 * (n - 3) - 2 * (n - 2)


def delta_d(n: int, x: int, y: int) -> int:
    return abs(n - 2 * x) + 2 * abs(n - 2 * y - 2) - abs(n - 2 * y) - (n - 2)


def delta_e(n: int, x: int, y: int) -> int:
    return (
        abs(n - 2 * x - 1)
        + abs(n - 2 * y - 1)
        + abs(n - y - 3)
        + abs(n - x - 3)
        + abs(x - y)
        - abs(n - 2 * x)
        - abs(n - 2 * y)
        - 2 * (n - 2)
    )


def count_d4_k3_direct(n: int) -> int:
    """Exact count of k=3 diam-4 immune triples (a,b,c) for n >= 13."""
    if n < 13:
        raise ValueError("Direct k=3 linear formula applies for n >= 13")
    cnt = 0
    for a in range((n + 1) // 3, n // 2 + 1):
        c_lo = max(1, (a - 1) // 2, n - 1 - 2 * a)
        c_hi = (n - 1 - a) // 2
        if c_lo <= c_hi:
            cnt += c_hi - c_lo + 1
    return cnt


def mb_immune_breakdown_ge21(n: int) -> Dict[str, int]:
    """Exact diameter-by-diameter breakdown of MB_Immune(n) for n >= 21."""
    if n < 21:
        raise ValueError("Complete asymptotic classification applies for n >= 21")
    d2 = 1
    d3 = 3 if n % 2 == 0 else 2
    d4_k3 = count_d4_k3_direct(n)
    d4_k4 = 1 if (n % 4 in (0, 1, 2)) else 0
    d4 = d4_k3 + d4_k4
    d5 = 1 if n % 2 == 0 else 0
    return {"d2": d2, "d3": d3, "d4_k3": d4_k3, "d4_k4": d4_k4, "d4": d4, "d5": d5, "total": d2 + d3 + d4 + d5}


def mb_immune_exact(n: int) -> int:
    """Exact O(1) count of Mostar-Braess-immune unlabeled trees on n >= 3 vertices."""
    if n < 3:
        raise ValueError("n must be >= 3")
    if n <= 20:
        return EXACT_MB_IMMUNE_3_20[n - 3]
    num = n * n + 22 * n + RES60[n % 60]
    assert num % 120 == 0
    return num // 120


def mostar_index_bfs(n: int, edges: List[Tuple[int, int]]) -> int:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dists: List[List[int]] = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if d[y] == -1:
                    d[y] = d[x] + 1
                    q.append(y)
        dists.append(d)
    tot = 0
    for u, v in edges:
        nu = sum(1 for w in range(n) if dists[u][w] < dists[v][w])
        nv = sum(1 for w in range(n) if dists[v][w] < dists[u][w])
        tot += abs(nu - nv)
    return tot


def build_diam4_tree(branches: Tuple[int, ...]):
    edges: List[Tuple[int, int]] = []
    u_nodes: List[int] = []
    leaves: List[List[int]] = []
    nxt = 1
    for bi in branches:
        u = nxt
        nxt += 1
        u_nodes.append(u)
        edges.append((0, u))
        ls = []
        for _ in range(bi - 1):
            leaf = nxt
            nxt += 1
            ls.append(leaf)
            edges.append((u, leaf))
        leaves.append(ls)
    return nxt, edges, u_nodes, leaves


if __name__ == "__main__":
    seq = [mb_immune_exact(n) for n in range(3, 61)]
    print("MB_Immune(3..60):", ",".join(map(str, seq)))
    print("MB_Immune(100):", mb_immune_exact(100))
    print("MB_Immune(1000):", mb_immune_exact(1000))
