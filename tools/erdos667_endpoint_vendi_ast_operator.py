"""Erdos #667 Endpoint Clique Extractor & CreativeDC/IaI Vendi AST-Operator Portfolio.

KONU-4-ONCU-ARGE-VITRIN companion package for:
  formal/Erdos667VariantsEndpointProof.lean
  (google-deepmind/formal-conjectures: Erdos667.erdos_667.variants.endpoint).

Implements:
  1. Exact (p, q)-local density checker and complement-degree bound verifier.
  2. Greedy complement-neighborhood elimination clique extractor matching
     the Lean 4 theorem `div_le_H_endpoint` (clique size >= n // (p - 1)
     whenever q = comb(p - 1, 2) + 1 and p >= 2).
  3. CreativeDC + Incumbent-as-Ingredient (IaI) AST-operator portfolio over
     6 structurally orthogonal Python AST clique-extraction paradigms
     (bitmask peel, recursive generator, class-based Turan peeler, two-hop
     dict-comprehension scorer, sorted functional fold, complement-coloring
     partition) with 3-round WL AST subtree-hash WL-RBF Gram matrix and
     Vendi Score (VS_1, VS_2) computed via pure-Python symmetric Jacobi
     eigendecomposition (zero external dependencies, zero chr(36)).
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from typing import Dict, List, Sequence, Set, Tuple


@dataclass(frozen=True)
class Graph:
    n: int
    adj: Tuple[frozenset[int], ...]

    @staticmethod
    def from_edges(n: int, edges: Sequence[Tuple[int, int]]) -> "Graph":
        sets: List[Set[int]] = [set() for _ in range(n)]
        for u, v in edges:
            if u != v and 0 <= u < n and 0 <= v < n:
                sets[u].add(v)
                sets[v].add(u)
        return Graph(n=n, adj=tuple(frozenset(s) for s in sets))

    @staticmethod
    def complete_minus_locally_sparse_complement(n: int, p: int) -> "Graph":
        """Construct a (p, C(p-1, 2) + 1)-locally dense graph on n vertices.

        For p = 2: complete graph K_n (complement has 0 edges).
        For p = 3: K_n minus a single edge (every 3-subset misses <= 1 edge).
        For p >= 4: K_n minus a maximum matching (every p-subset misses <= floor(p/2) <= p - 2 edges).
        """
        comp_edges: Set[Tuple[int, int]] = set()
        if p == 3 and n >= 2:
            comp_edges.add((0, 1))
        elif p >= 4:
            for i in range(0, n - 1, 2):
                comp_edges.add((i, i + 1))
        edges = [
            (u, v)
            for u in range(n)
            for v in range(u + 1, n)
            if (u, v) not in comp_edges
        ]
        return Graph.from_edges(n, edges)

    def complement_degree(self, v: int) -> int:
        return (self.n - 1) - len(self.adj[v])

    def max_complement_degree(self) -> int:
        if self.n == 0:
            return 0
        return max(self.complement_degree(v) for v in range(self.n))

    def induced_edge_count(self, subset: Sequence[int]) -> int:
        s = set(subset)
        total = 0
        for u in s:
            for v in self.adj[u]:
                if v in s and u < v:
                    total += 1
        return total

    def is_locally_dense(self, p: int, q: int) -> bool:
        if p > self.n:
            return True
        for subset in itertools.combinations(range(self.n), p):
            if self.induced_edge_count(subset) < q:
                return False
        return True

    def is_clique(self, vertices: Sequence[int]) -> bool:
        verts = list(vertices)
        if len(verts) != len(set(verts)):
            return False
        for i, u in enumerate(verts):
            for v in verts[i + 1 :]:
                if v not in self.adj[u]:
                    return False
        return True


def endpoint_q(p: int) -> int:
    if p < 2:
        raise ValueError("p must be >= 2")
    return math.comb(p - 1, 2) + 1


def greedy_clique_endpoint(g: Graph) -> List[int]:
    """Greedy clique extractor matching Lean lemma `exists_clique_of_nonadj_lt`."""
    remaining: Set[int] = set(range(g.n))
    clique: List[int] = []
    while remaining:
        v = min(remaining)
        clique.append(v)
        remaining = remaining.intersection(g.adj[v])
    return clique


# 6 structurally orthogonal CreativeDC + Incumbent-as-Ingredient AST operator paradigms
AST_OPERATOR_VARIANTS: Dict[str, str] = {
    "op_01_incumbent_bitmask_peel": """
def extract_clique(n, adj):
    masks = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= 1 << v
        masks[u] = m
    rem = (1 << n) - 1
    out = []
    while rem:
        lsb = rem & -rem
        v = lsb.bit_length() - 1
        out.append(v)
        rem &= masks[v]
    return out
""",
    "op_02_iai_class_turan_peeler": """
class TuranPeeler:
    def __init__(self, n, adj):
        self.n = n
        self.adj = adj
        self.chosen = []

    def step(self, pool):
        best = max(pool, key=lambda u: (len(self.adj[u]), -u))
        self.chosen.append(best)
        return [w for w in pool if w in self.adj[best]]

    def solve(self):
        cur = list(range(self.n))
        while cur:
            cur = self.step(cur)
        return self.chosen

def extract_clique(n, adj):
    return TuranPeeler(n, adj).solve()
""",
    "op_03_creative_dc_recursive_generator": """
def _stream_clique(cands, adj):
    if not cands:
        return
    pivot = cands[0]
    yield pivot
    rest = tuple(x for x in cands[1:] if x in adj[pivot])
    yield from _stream_clique(rest, adj)

def extract_clique(n, adj):
    return list(_stream_clique(tuple(range(n)), adj))
""",
    "op_04_iai_two_hop_dict_scorer": """
def extract_clique(n, adj):
    deg = {u: len(adj[u]) for u in range(n)}
    two_hop = {u: sum(deg[w] for w in adj[u]) for u in range(n)}
    active = set(range(n))
    clique = []
    try:
        while True:
            if not active:
                raise StopIteration
            pick = max(active, key=lambda u: (two_hop[u], deg[u], -u))
            clique.append(pick)
            active.intersection_update(adj[pick])
    except StopIteration:
        return clique
""",
    "op_05_complement_color_partition": """
def extract_clique(n, adj):
    buckets = []
    for v in range(n):
        for b in buckets:
            if all(v in adj[u] for u in b):
                b.append(v)
                break
        else:
            buckets.append([v])
    return max(buckets, key=len) if buckets else []
""",
    "op_06_functional_reduce_filter": """
from functools import reduce

def extract_clique(n, adj):
    ordered = sorted(range(n), key=lambda u: ((n - 1) - len(adj[u]), u))
    def folder(acc, v):
        return acc + (v,) if all(v in adj[w] for w in acc) else acc
    return list(reduce(folder, ordered, ()))
""",
}



def _op_01_incumbent_bitmask_peel(n: int, adj: Sequence[frozenset[int]]) -> List[int]:
    masks = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= 1 << v
        masks[u] = m
    rem = (1 << n) - 1
    out: List[int] = []
    while rem:
        lsb = rem & -rem
        v = lsb.bit_length() - 1
        out.append(v)
        rem &= masks[v]
    return out


class _TuranPeeler:
    def __init__(self, n: int, adj: Sequence[frozenset[int]]) -> None:
        self.n = n
        self.adj = adj
        self.chosen: List[int] = []

    def step(self, pool: List[int]) -> List[int]:
        best = max(pool, key=lambda u: (len(self.adj[u]), -u))
        self.chosen.append(best)
        return [w for w in pool if w in self.adj[best]]

    def solve(self) -> List[int]:
        cur = list(range(self.n))
        while cur:
            cur = self.step(cur)
        return self.chosen


def _op_02_iai_class_turan_peeler(n: int, adj: Sequence[frozenset[int]]) -> List[int]:
    return _TuranPeeler(n, adj).solve()


def _stream_clique(cands: Tuple[int, ...], adj: Sequence[frozenset[int]]):
    if not cands:
        return
    pivot = cands[0]
    yield pivot
    rest = tuple(x for x in cands[1:] if x in adj[pivot])
    yield from _stream_clique(rest, adj)


def _op_03_creative_dc_recursive_generator(n: int, adj: Sequence[frozenset[int]]) -> List[int]:
    return list(_stream_clique(tuple(range(n)), adj))


def _op_04_iai_two_hop_dict_scorer(n: int, adj: Sequence[frozenset[int]]) -> List[int]:
    deg = {u: len(adj[u]) for u in range(n)}
    two_hop = {u: sum(deg[w] for w in adj[u]) for u in range(n)}
    active = set(range(n))
    clique: List[int] = []
    try:
        while True:
            if not active:
                raise StopIteration
            pick = max(active, key=lambda u: (two_hop[u], deg[u], -u))
            clique.append(pick)
            active.intersection_update(adj[pick])
    except StopIteration:
        return clique


def _op_05_complement_color_partition(n: int, adj: Sequence[frozenset[int]]) -> List[int]:
    buckets: List[List[int]] = []
    for v in range(n):
        for b in buckets:
            if all(v in adj[u] for u in b):
                b.append(v)
                break
        else:
            buckets.append([v])
    return max(buckets, key=len) if buckets else []


def _op_06_functional_reduce_filter(n: int, adj: Sequence[frozenset[int]]) -> List[int]:
    ordered = sorted(range(n), key=lambda u: ((n - 1) - len(adj[u]), u))

    def folder(acc: Tuple[int, ...], v: int) -> Tuple[int, ...]:
        return acc + (v,) if all(v in adj[w] for w in acc) else acc

    return list(reduce(folder, ordered, ()))


AST_OPERATOR_CALLABLES = {
    "op_01_incumbent_bitmask_peel": _op_01_incumbent_bitmask_peel,
    "op_02_iai_class_turan_peeler": _op_02_iai_class_turan_peeler,
    "op_03_creative_dc_recursive_generator": _op_03_creative_dc_recursive_generator,
    "op_04_iai_two_hop_dict_scorer": _op_04_iai_two_hop_dict_scorer,
    "op_05_complement_color_partition": _op_05_complement_color_partition,
    "op_06_functional_reduce_filter": _op_06_functional_reduce_filter,
}


def _ast_wl_composite_multiset(source: str, rounds: int = 3) -> Counter[str]:
    """Extract depth-2..3 WL composite AST subtree hashes capturing structural idioms."""
    tree = ast.parse(source)
    nodes: List[ast.AST] = []
    children_map: Dict[int, List[int]] = {}

    def visit(node: ast.AST) -> int:
        idx = len(nodes)
        nodes.append(node)
        kids = [visit(ch) for ch in ast.iter_child_nodes(node) if not isinstance(ch, (ast.Load, ast.Store, ast.Del))]
        children_map[idx] = kids
        return idx

    visit(tree)
    labels: List[str] = [type(nd).__name__ for nd in nodes]
    hist: Counter[str] = Counter()
    for r in range(1, rounds + 1):
        new_labels: List[str] = []
        for i, lbl in enumerate(labels):
            kids = children_map[i]
            kid_sig = ",".join(sorted(labels[c] for c in kids))
            digest = hashlib.sha256(f"{lbl}|[{kid_sig}]".encode("utf-8")).hexdigest()[:12]
            new_labels.append(digest)
            if r >= 2 and kids:
                hist[f"r{r}:{digest}"] += 1
        labels = new_labels
    return hist


def _wl_rbf_similarity(c1: Counter[str], c2: Counter[str], gamma: float = 2.5) -> float:
    """Positive-definite WL-RBF kernel exp(-gamma * ||u1 - u2||_2^2) on L2-normalized WL histograms."""
    n1 = math.sqrt(sum(v * v for v in c1.values()))
    n2 = math.sqrt(sum(v * v for v in c2.values()))
    if n1 == 0.0 or n2 == 0.0:
        return 0.0
    dot = sum(v * c2.get(k, 0) for k, v in c1.items())
    cos = max(0.0, min(1.0, dot / (n1 * n2)))
    sq_dist = max(0.0, 2.0 - 2.0 * cos)
    return math.exp(-gamma * sq_dist)


def _jacobi_eigenvalues(mat: List[List[float]], max_iter: int = 400, tol: float = 1e-12) -> List[float]:
    """Pure-Python Jacobi eigenvalue solver for real symmetric matrices."""
    n = len(mat)
    a = [row[:] for row in mat]
    for _ in range(max_iter):
        p, q = 0, 1
        max_val = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < tol:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = c * akp - s * akq
                a[p][k] = a[k][p]
                a[k][q] = s * akp + c * akq
                a[q][k] = a[k][q]
    return sorted((a[i][i] for i in range(n)), reverse=True)


def compute_vendi_scores(sources: Dict[str, str], gamma: float = 2.5) -> Dict[str, object]:
    """Compute 3-round WL AST WL-RBF Gram matrix and Vendi Scores VS_1 (q=1) and VS_2 (q=2)."""
    names = list(sources.keys())
    multisets = [_ast_wl_composite_multiset(sources[name]) for name in names]
    m = len(names)
    gram = [
        [_wl_rbf_similarity(multisets[i], multisets[j], gamma=gamma) for j in range(m)]
        for i in range(m)
    ]
    eigs = _jacobi_eigenvalues(gram)
    probs = [max(0.0, ev) / m for ev in eigs]
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(entropy)
    vs2 = 1.0 / sum(p * p for p in probs if p > 1e-15)
    return {
        "count": m,
        "names": names,
        "gamma": gamma,
        "eigenvalues": [round(ev, 6) for ev in eigs],
        "vs1": round(vs1, 6),
        "vs2": round(vs2, 6),
    }


def run_benchmark() -> Dict[str, object]:
    """Run end-to-end Erdos #667 endpoint + Vendi AST-operator benchmark."""
    vendi = compute_vendi_scores(AST_OPERATOR_VARIANTS)
    clone_vendi = compute_vendi_scores(
        {f"clone_{i}": AST_OPERATOR_VARIANTS["op_01_incumbent_bitmask_peel"] for i in range(6)}
    )
    cases = []
    for p, n in [(2, 8), (3, 10), (4, 12), (5, 20)]:
        q = endpoint_q(p)
        g = Graph.complete_minus_locally_sparse_complement(n, p)
        dense = g.is_locally_dense(p, q) if n <= 12 else None
        max_cdeg = g.max_complement_degree()
        lower_bound = n // (p - 1)
        variant_sizes: Dict[str, int] = {}
        for name in AST_OPERATOR_VARIANTS:
            fn = AST_OPERATOR_CALLABLES[name]
            clique = fn(g.n, g.adj)
            assert g.is_clique(clique), f"{name} produced invalid clique"
            assert len(clique) >= lower_bound, f"{name} below n//(p-1)"
            variant_sizes[name] = len(clique)
        best_k = max(variant_sizes.values())
        cases.append(
            {
                "p": p,
                "q": q,
                "n": n,
                "exact_locally_dense_checked": dense,
                "max_complement_degree": max_cdeg,
                "complement_degree_bound_ok": max_cdeg <= p - 2,
                "lean_lower_bound": lower_bound,
                "min_variant_clique": min(variant_sizes.values()),
                "max_variant_clique": best_k,
                "log_ratio": round(math.log(best_k) / math.log(n), 6),
            }
        )
    return {
        "vendi": vendi,
        "clone_collapse_vs1": clone_vendi["vs1"],
        "vendi_gate_pass_ge_3_0": bool(vendi["vs1"] >= 3.0),
        "benchmark_cases": cases,
    }


if __name__ == "__main__":
    print(json.dumps(run_benchmark(), indent=2))
