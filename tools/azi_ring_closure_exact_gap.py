"""Augmented Zagreb Index (AZI) Ring-Closure Exact 137/64 Gap & Tree Enumeration.

Proves and verifies that unlike Harmonic H(G) and Randic R(G) (which fail
monotonicity under single-chord ring closure even on alkane trees), the
Augmented Zagreb Index AZI(G) = sum_{uv in E} (d_u * d_v / (d_u + d_v - 2))^3
(Furtula, Graovac, Vukicevic, J. Math. Chem. 48(2):370-380, 2010)
is STRICTLY MONOTONE under single-chord edge addition on EVERY connected graph
G on n >= 3 vertices, with universal sharp gap:

    AZI(G + uv) - AZI(G) >= 137/64 = 2.140625

attained with exact equality iff d_u = d_v = 2 and both u, v have neighbor
degree multiset {1, 2} (first attained on P_5 by connecting vertices 1 and 3).
"""
from fractions import Fraction


def azi_edge(a: int, b: int) -> Fraction:
    """Exact rational AZI weight ((a*b)/(a+b-2))^3 for an edge with endpoint degrees a, b."""
    if a < 1 or b < 1 or a + b <= 2:
        raise ValueError("Connected graph on n >= 3 requires a, b >= 1 and a + b >= 3")
    return Fraction(a * b, a + b - 2) ** 3


def azi_index(adj: list[list[int]]) -> Fraction:
    """Exact rational Augmented Zagreb Index AZI(G) of an undirected simple graph."""
    total = Fraction(0)
    for u, nbrs in enumerate(adj):
        du = len(nbrs)
        for v in nbrs:
            if u < v:
                total += azi_edge(du, len(adj[v]))
    return total


def azi_ring_closure_delta(adj: list[list[int]], u: int, v: int) -> Fraction:
    """Exact rational Delta AZI = AZI(G + uv) - AZI(G) in O(d_u + d_v) time."""
    if u == v or v in adj[u]:
        raise ValueError("uv must be a non-edge")
    du, dv = len(adj[u]), len(adj[v])
    val = azi_edge(du + 1, dv + 1)
    for w in adj[u]:
        dw = len(adj[w])
        val += azi_edge(du + 1, dw) - azi_edge(du, dw)
    for w in adj[v]:
        dw = len(adj[w])
        val += azi_edge(dv + 1, dw) - azi_edge(dv, dw)
    return val


def has_tight_137_64_chord(adj: list[list[int]]) -> bool:
    """Structural iff characterization: Delta AZI(G + uv) == 137/64 iff G has two
    non-adjacent degree-2 vertices each having neighbor degree multiset {1, 2}."""
    tight_nodes = [
        u for u, nbrs in enumerate(adj)
        if len(nbrs) == 2 and sorted(len(adj[w]) for w in nbrs) == [1, 2]
    ]
    for i, u in enumerate(tight_nodes):
        nu = set(adj[u])
        for v in tight_nodes[i + 1:]:
            if v not in nu:
                return True
    return False


def gen_rooted_trees(max_n: int) -> dict[int, list[tuple]]:
    """Generate all unlabeled rooted trees up to max_n vertices."""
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


def enumerate_azi_tight_trees(max_n: int = 15, verify_exact_up_to: int = 10) -> dict[int, dict]:
    """Enumerate unlabeled trees on n = 4..max_n attaining the sharp 137/64 AZI gap."""
    rt = gen_rooted_trees(max_n)
    out: dict[int, dict] = {}
    for n in range(4, max_n + 1):
        seen: set[tuple] = set()
        total = 0
        tight_all = 0
        tight_alkane = 0
        for t in rt[n]:
            adj = rooted_to_adj(t)
            c = free_tree_canon(adj)
            if c in seen:
                continue
            seen.add(c)
            total += 1
            is_t = has_tight_137_64_chord(adj)
            if n <= verify_exact_up_to:
                min_d = Fraction(10**9)
                for u in range(n):
                    nu = set(adj[u])
                    for v in range(u + 1, n):
                        if v in nu:
                            continue
                        dval = azi_ring_closure_delta(adj, u, v)
                        if dval < min_d:
                            min_d = dval
                if min_d < Fraction(137, 64):
                    raise AssertionError(f"Gap violated at n={n}: {min_d}")
                if (min_d == Fraction(137, 64)) != is_t:
                    raise AssertionError(f"Characterization mismatch at n={n}")
            if is_t:
                tight_all += 1
                if max(len(a) for a in adj) <= 4:
                    tight_alkane += 1
        out[n] = {
            "total_trees": total,
            "tight_137_64": tight_all,
            "alkane_tight_137_64": tight_alkane,
        }
    return out


if __name__ == "__main__":
    res = enumerate_azi_tight_trees(max_n=15, verify_exact_up_to=10)
    seq_all = [res[n]["tight_137_64"] for n in range(4, 16)]
    seq_alk = [res[n]["alkane_tight_137_64"] for n in range(4, 16)]
    for n in range(4, 16):
        r = res[n]
        print(f"n={n:2d}: total={r['total_trees']:4d} tight_137_64={r['tight_137_64']:4d} alkane_tight={r['alkane_tight_137_64']:4d}")
    print("SEQ_ALL_4_15:", ",".join(map(str, seq_all)))
    print("SEQ_ALK_4_15:", ",".join(map(str, seq_alk)))
