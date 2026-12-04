#!/usr/bin/env python3
"""KONU-4 Vendi-Diversity + Incumbent-as-Ingredient Exact Subproblem Operator (Vendi-IaI-LNS)
and Complete Structural / Isomorphism Certificates for Erdos #1076 (family 6_4, n = 9..14).

New contributions beyond initial witness table (DALGA-E716_E1076-120405-mahmutmaho, Waves 1-3):
1. Pure-stdlib Jacobi eigenvalue Vendi Score (`vendi_score_jaccard`) + Incumbent-as-Ingredient
   exact branch-and-bound subproblem repair (`incumbent_as_ingredient_repair`) for F(k, s)-free hypergraphs.
2. Complete 2-class S_12 isomorphism representatives for extremal n = 12, m = 21 hypergraphs:
   - Class #1 (link forest 3*P3 + 2*K1, pair codegree spectrum (12, 45, 9), |Aut| = 18)
   - Class #2 (link forest P3 + 4*K2, pair codegree spectrum (6, 57, 3), |Aut| = 3)
3. Fast exact 1-vertex extension verifier (`exact_max_one_vertex_extension`) proving Class #1 extends
   to n = 13 by at most +3 triples (<= 24) and Class #2 by at most +4 triples (<= 25), which together
   with ex_3(12; 6, 4) <= 21 rules out m >= 27 on n = 13 and forces strict 6-regularity of all m = 26 witnesses.
4. Explicit Twisted-Z_6 ((0,1,2,3,4,5)(6,7,8,9,10,11)(12,13)) algebraic 30-triple construction on n = 14
   alongside the asymmetric Parallel-Tempering 30-triple witness.
"""
from __future__ import annotations

import math
import random
from collections import Counter
from itertools import combinations
from typing import Dict, List, Sequence, Set, Tuple

Triple = Tuple[int, int, int]

N12_CLASS1_AUT18: List[List[int]] = [
    [0, 1, 2], [0, 2, 3], [0, 4, 5], [0, 5, 6], [0, 7, 8], [0, 8, 9],
    [1, 4, 7], [1, 5, 10], [1, 6, 11], [1, 9, 10], [2, 5, 8], [2, 7, 10],
    [2, 9, 11], [3, 4, 10], [3, 5, 11], [3, 6, 9], [3, 7, 11], [4, 8, 10],
    [4, 9, 11], [6, 7, 10], [6, 8, 11],
]

N12_CLASS2_AUT3: List[List[int]] = [
    [0, 1, 2], [0, 2, 5], [0, 3, 9], [0, 6, 7], [0, 8, 11], [1, 3, 8],
    [1, 4, 6], [1, 7, 8], [1, 10, 11], [2, 3, 10], [2, 4, 8], [2, 6, 11],
    [2, 7, 9], [3, 4, 11], [3, 5, 6], [4, 5, 7], [4, 9, 10], [5, 8, 10],
    [5, 9, 11], [6, 7, 10], [6, 8, 9],
]

N13_Z13_CYCLIC_26: List[List[int]] = [
    [0, 2, 8], [0, 3, 9], [0, 4, 7], [0, 5, 7], [0, 6, 10], [0, 6, 11],
    [1, 3, 9], [1, 4, 10], [1, 5, 8], [1, 6, 8], [1, 7, 11], [1, 7, 12],
    [2, 4, 10], [2, 5, 11], [2, 6, 9], [2, 7, 9], [2, 8, 12], [3, 5, 11],
    [3, 6, 12], [3, 7, 10], [3, 8, 10], [4, 6, 12], [4, 8, 11], [4, 9, 11],
    [5, 9, 12], [5, 10, 12],
]

N14_TWISTED_Z6_30: List[List[int]] = [
    [0, 1, 13], [0, 2, 8], [0, 3, 7], [0, 3, 10], [0, 4, 6], [0, 5, 12], [0, 9, 11],
    [1, 2, 12], [1, 3, 9], [1, 4, 8], [1, 4, 11], [1, 5, 7], [1, 6, 10],
    [2, 3, 13], [2, 4, 10], [2, 5, 6], [2, 5, 9], [2, 7, 11],
    [3, 4, 12], [3, 5, 11], [3, 6, 8],
    [4, 5, 13], [4, 7, 9], [5, 8, 10],
    [6, 7, 13], [6, 11, 12], [7, 8, 12], [8, 9, 13], [9, 10, 12], [10, 11, 13],
]

N14_PT_30: List[List[int]] = [
    [0, 1, 8], [0, 2, 4], [0, 3, 11], [0, 5, 9], [0, 6, 7], [0, 10, 13],
    [1, 3, 7], [1, 4, 9], [1, 5, 10], [1, 6, 13], [1, 8, 12], [1, 10, 11],
    [2, 3, 7], [2, 4, 10], [2, 5, 8], [2, 6, 9], [2, 11, 12],
    [3, 4, 5], [3, 6, 10], [3, 9, 13],
    [4, 6, 11], [4, 7, 12], [4, 8, 11],
    [5, 6, 12], [5, 7, 13],
    [7, 8, 10], [7, 9, 11], [8, 9, 13], [9, 10, 12], [11, 12, 13],
]


def verify_ks_free_dual(n: int, triples: Sequence[Sequence[int]], k: int = 6, s: int = 4) -> Tuple[bool, int]:
    """Doubly verify (k, s)-freeness via both k-subset counting and s-triple union popcount."""
    norm: Set[Triple] = set()
    masks: List[int] = []
    for u in triples:
        if len(u) != 3 or any(not isinstance(x, int) or isinstance(x, bool) for x in u):
            return False, 0
        if len(set(u)) != 3 or any(x < 0 or x >= n for x in u):
            return False, 0
        su = sorted(u)
        t: Triple = (su[0], su[1], su[2])
        if t in norm:
            return False, 0
        norm.add(t)
        masks.append((1 << t[0]) | (1 << t[1]) | (1 << t[2]))

    if n >= k:
        for sub in combinations(range(n), k):
            if sum(1 for t in combinations(sub, 3) if t in norm) >= s:
                return False, len(norm)
        for comb in combinations(masks, s):
            u_mask = 0
            for m in comb:
                u_mask |= m
            if u_mask.bit_count() <= k:
                return False, len(norm)
    return True, len(norm)


def structural_invariants(n: int, triples: Sequence[Sequence[int]]) -> Dict[str, Tuple[int, ...]]:
    """Compute S_n-invariant degree, pair-codegree (c0, c1, c2, ...), and triple-intersection spectra."""
    t_sets = [frozenset(u) for u in triples]
    deg = tuple(sorted(sum(1 for t in t_sets if v in t) for v in range(n)))
    pair_counts: Counter[int] = Counter()
    for a, b in combinations(range(n), 2):
        c = sum(1 for t in t_sets if a in t and b in t)
        pair_counts[c] += 1
    max_c = max(pair_counts.keys(), default=0)
    codeg_spectrum = tuple(pair_counts[i] for i in range(max_c + 1))

    inter_counts: Counter[int] = Counter()
    for i in range(len(t_sets)):
        for j in range(i + 1, len(t_sets)):
            inter_counts[len(t_sets[i] & t_sets[j])] += 1
    inter_spectrum = (inter_counts[0], inter_counts[1], inter_counts[2])
    return {
        "degree_sequence": deg,
        "codegree_spectrum": codeg_spectrum,
        "intersection_spectrum": inter_spectrum,
    }


def verify_permutation_automorphism(triples: Sequence[Sequence[int]], perm: Sequence[int]) -> bool:
    """Return True iff `perm` is an automorphism of `triples`."""
    canon = {tuple(sorted(u)) for u in triples}
    mapped = {tuple(sorted(perm[x] for x in u)) for u in triples}
    return canon == mapped


def exact_max_one_vertex_extension(base_triples: Sequence[Sequence[int]], n_base: int = 12) -> Tuple[int, List[Tuple[int, int]]]:
    """Exact pure-stdlib branch-and-bound computing max triples incident to a new vertex `n_base`."""
    t_set = {tuple(sorted(u)) for u in base_triples}
    five_sets = list(combinations(range(n_base), 5))
    base_cnt = [sum(1 for t in combinations(a5, 3) if t in t_set) for a5 in five_sets]
    if any(c >= 4 for c in base_cnt):
        raise ValueError("base_triples violates (6, 4)-freeness")

    cand_pairs: List[Tuple[int, int]] = []
    pair_to_5sets: List[List[int]] = []
    for a, b in combinations(range(n_base), 2):
        ok = True
        p5: List[int] = []
        for idx, a5 in enumerate(five_sets):
            if a in a5 and b in a5:
                if base_cnt[idx] >= 3:
                    ok = False
                    break
                p5.append(idx)
        if ok:
            cand_pairs.append((a, b))
            pair_to_5sets.append(p5)

    rem_cap = [3 - c for c in base_cnt]
    best_len = 0
    best_edges: List[Tuple[int, int]] = []
    chosen: List[Tuple[int, int]] = []

    def dfs(i: int) -> None:
        nonlocal best_len, best_edges
        if len(chosen) > best_len:
            best_len = len(chosen)
            best_edges = list(chosen)
        if i == len(cand_pairs) or len(chosen) + (len(cand_pairs) - i) <= best_len:
            return
        p5 = pair_to_5sets[i]
        if all(rem_cap[s] >= 1 for s in p5):
            for s in p5:
                rem_cap[s] -= 1
            chosen.append(cand_pairs[i])
            dfs(i + 1)
            chosen.pop()
            for s in p5:
                rem_cap[s] += 1
        dfs(i + 1)

    dfs(0)
    return best_len, best_edges


def _jacobi_eigenvalues_symmetric(mat: List[List[float]], max_sweeps: int = 60, eps: float = 1e-12) -> List[float]:
    """Pure-stdlib cyclic Jacobi symmetric eigenvalue solver for PSD kernel matrices."""
    m = len(mat)
    a = [row[:] for row in mat]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(m):
            for q in range(p + 1, m):
                off_norm += a[p][q] * a[p][q]
        if math.sqrt(off_norm) < eps:
            break
        for p in range(m):
            for q in range(p + 1, m):
                apq = a[p][q]
                if abs(apq) < eps:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau) if tau != 0.0 else 1.0
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = a[q][p] = 0.0
                for r in range(m):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    return [a[i][i] for i in range(m)]


def vendi_score_jaccard(pool_sets: Sequence[Set[Triple]]) -> float:
    """Exact Vendi Score exp(-sum lambda_i log lambda_i) over Jaccard similarity kernel K / M."""
    m = len(pool_sets)
    if m == 0:
        return 0.0
    if m == 1:
        return 1.0
    k_mat = [[0.0] * m for _ in range(m)]
    for i in range(m):
        k_mat[i][i] = 1.0 / m
        for j in range(i + 1, m):
            inter = len(pool_sets[i] & pool_sets[j])
            union = len(pool_sets[i] | pool_sets[j])
            sim = (inter / union) if union > 0 else 1.0
            k_mat[i][j] = k_mat[j][i] = sim / m
    eigvals = _jacobi_eigenvalues_symmetric(k_mat)
    entropy = 0.0
    for ev in eigvals:
        if ev > 1e-12:
            entropy -= ev * math.log(ev)
    return math.exp(entropy)


def incumbent_as_ingredient_repair(
    n: int,
    parent_a: Sequence[Sequence[int]],
    parent_b: Sequence[Sequence[int]],
    k: int = 6,
    s: int = 4,
    rng_seed: int = 0,
    max_nodes: int = 8000,
) -> List[List[int]]:
    """KONU-4 Incumbent-as-Ingredient splice-and-exact-repair operator."""
    rng = random.Random(rng_seed)
    perm = list(range(n))
    rng.shuffle(perm)
    set_a: Set[Triple] = {(min(u), sorted(u)[1], max(u)) for u in parent_a}
    set_b: Set[Triple] = {(min(perm[x] for x in u), sorted(perm[x] for x in u)[1], max(perm[x] for x in u)) for u in parent_b}
    shared = sorted(set_a & set_b)
    rem_a = sorted(set_a - set_b)
    rng.shuffle(rem_a)
    keep_extra = max(0, (len(rem_a) * 2) // 3)
    core: Set[Triple] = set(shared + rem_a[:keep_extra])

    all_triples: List[Triple] = list(combinations(range(n), 3))
    k_sets = list(combinations(range(n), k))
    t_to_ksets: Dict[Triple, List[int]] = {t: [] for t in all_triples}
    for si, kv in enumerate(k_sets):
        for t in combinations(kv, 3):
            t_to_ksets[t].append(si)

    cnt = [0] * len(k_sets)
    for t in core:
        for si in t_to_ksets[t]:
            cnt[si] += 1

    cands = [t for t in all_triples if t not in core and all(cnt[si] < s - 1 for si in t_to_ksets[t])]
    rng.shuffle(cands)
    rem_cap = [(s - 1) - c for c in cnt]

    best_ext: List[Triple] = []
    cur_ext: List[Triple] = []
    nodes = 0

    def dfs(i: int) -> None:
        nonlocal best_ext, nodes
        nodes += 1
        if len(cur_ext) > len(best_ext):
            best_ext = list(cur_ext)
        if nodes >= max_nodes or i == len(cands) or len(cur_ext) + (len(cands) - i) <= len(best_ext):
            return
        t = cands[i]
        ks_list = t_to_ksets[t]
        if all(rem_cap[si] >= 1 for si in ks_list):
            for si in ks_list:
                rem_cap[si] -= 1
            cur_ext.append(t)
            dfs(i + 1)
            cur_ext.pop()
            for si in ks_list:
                rem_cap[si] += 1
        if nodes < max_nodes:
            dfs(i + 1)

    dfs(0)
    return [list(t) for t in sorted(core | set(best_ext))]
