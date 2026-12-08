"""Symmetric Division Deg Index (SDD) Ring-Closure Paradox & Tree Enumeration.

Analyzes single-chord ring closure Delta SDD = SDD(T + uv) - SDD(T) for the
Symmetric Division Deg Index SDD(G) = sum_{uv in E} (d_u/d_v + d_v/d_u)
(Vukicevic & Gasperov, Croat. Chem. Acta 83(3):243-260, 2010).

Exact rational (Fraction) enumeration across all unlabeled trees on n = 4..15
vertices (13,185 trees) partitions trees into:
  - SDD_neg:     trees admitting at least one SDD-decreasing chord (Delta < 0)
  - SDD_zero:    trees admitting at least one SDD-neutral chord (Delta == 0)
  - SDD_all_pos: strictly SDD-monotone trees (Delta > 0 for every chord)
"""
from fractions import Fraction
from functools import lru_cache


@lru_cache(maxsize=None)
def sdd_edge(a: int, b: int) -> Fraction:
    """Exact rational SDD weight a/b + b/a = (a^2 + b^2)/(a*b)."""
    if a < 1 or b < 1:
        raise ValueError("Vertex degrees must be >= 1")
    return Fraction(a * a + b * b, a * b)


def sdd_index(adj: list[list[int]]) -> Fraction:
    """Exact rational Symmetric Division Deg Index SDD(G)."""
    total = Fraction(0)
    for u, nbrs in enumerate(adj):
        du = len(nbrs)
        for v in nbrs:
            if u < v:
                total += sdd_edge(du, len(adj[v]))
    return total


def sdd_ring_closure_delta(adj: list[list[int]], u: int, v: int) -> Fraction:
    """Exact rational Delta SDD = SDD(G + uv) - SDD(G) in O(d_u + d_v) time."""
    if u == v or v in adj[u]:
        raise ValueError("uv must be a non-edge")
    du, dv = len(adj[u]), len(adj[v])
    val = sdd_edge(du + 1, dv + 1)
    for w in adj[u]:
        dw = len(adj[w])
        val += sdd_edge(du + 1, dw) - sdd_edge(du, dw)
    for w in adj[v]:
        dw = len(adj[w])
        val += sdd_edge(dv + 1, dw) - sdd_edge(dv, dw)
    return val


def gen_rooted_trees(max_n: int) -> dict[int, list[tuple]]:
    trees: dict[int, list[tuple]] = {1: [()]}
    for n in range(2, max_n + 1):
        res: list[tuple] = []

        def build(rem: int, max_sz: int, min_idx: int, cur: list[tuple]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for sz in range(min(rem, max_sz), 0, -1):
                start = min_idx if sz == max_sz else 0
                for idx in range(start, len(trees[sz])):
                    build(rem - sz, sz, idx, cur + [trees[sz][idx]])

        build(n - 1, n - 1, 0, [])
        trees[n] = res
    return trees


def rooted_to_adj(t: tuple) -> list[list[int]]:
    adj: list[list[int]] = []

    def dfs(node: tuple, parent: int) -> None:
        u = len(adj)
        adj.append([])
        if parent != -1:
            adj[u].append(parent)
            adj[parent].append(u)
        for ch in node:
            dfs(ch, u)

    dfs(t, -1)
    return adj


def free_tree_canon(adj: list[list[int]]) -> tuple:
    n = len(adj)
    if n == 1:
        return ()
    deg = [len(a) for a in adj]
    leaves = [i for i in range(n) if deg[i] <= 1]
    rem = n
    while rem > 2:
        rem -= len(leaves)
        nleaves = []
        for u in leaves:
            deg[u] = 0
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    nleaves.append(v)
        leaves = nleaves

    def encode(u: int, p: int) -> tuple:
        return tuple(sorted(encode(v, u) for v in adj[u] if v != p))

    return min(encode(c, -1) for c in leaves)


def enumerate_sdd_ring_closure(max_n: int = 15) -> dict[int, dict]:
    rt = gen_rooted_trees(max_n)
    out: dict[int, dict] = {}
    for n in range(4, max_n + 1):
        seen: set[tuple] = set()
        total = c_neg = c_zero = c_all_pos = a_neg = a_all_pos = 0
        for t in rt[n]:
            adj = rooted_to_adj(t)
            c = free_tree_canon(adj)
            if c in seen:
                continue
            seen.add(c)
            total += 1
            has_neg = has_zero = False
            all_pos = True
            for u in range(n):
                nu = set(adj[u])
                for v in range(u + 1, n):
                    if v in nu:
                        continue
                    d = sdd_ring_closure_delta(adj, u, v)
                    if d < 0:
                        has_neg = True
                        all_pos = False
                    elif d == 0:
                        has_zero = True
                        all_pos = False
            c_neg += int(has_neg)
            c_zero += int(has_zero)
            c_all_pos += int(all_pos)
            if max(len(a) for a in adj) <= 4:
                a_neg += int(has_neg)
                a_all_pos += int(all_pos)
        out[n] = {
            "total_trees": total,
            "sdd_neg": c_neg,
            "sdd_zero": c_zero,
            "sdd_all_pos": c_all_pos,
            "alkane_sdd_neg": a_neg,
            "alkane_sdd_all_pos": a_all_pos,
        }
    return out


if __name__ == "__main__":
    res = enumerate_sdd_ring_closure(max_n=14)
    for n in range(4, 15):
        r = res[n]
        print(
            f"n={n:2d}: total={r['total_trees']:4d} "
            f"sdd_neg={r['sdd_neg']:4d} sdd_zero={r['sdd_zero']:3d} "
            f"sdd_all_pos={r['sdd_all_pos']:3d} alk_neg={r['alkane_sdd_neg']:4d} "
            f"alk_all_pos={r['alkane_sdd_all_pos']:3d}"
        )
    print("SEQ_SDD_NEG_4_14:", ",".join(str(res[n]["sdd_neg"]) for n in range(4, 15)))
    print("SEQ_SDD_ZERO_4_14:", ",".join(str(res[n]["sdd_zero"]) for n in range(4, 15)))
    print("SEQ_SDD_ALL_POS_4_14:", ",".join(str(res[n]["sdd_all_pos"]) for n in range(4, 15)))
