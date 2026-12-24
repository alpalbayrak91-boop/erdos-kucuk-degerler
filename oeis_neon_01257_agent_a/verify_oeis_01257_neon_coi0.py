#!/usr/bin/env python3
"""
COI=0 NEON Blind Referee Verifier for OEIS-01257-76EC19-1
Sequence: b(m) = alpha_{2^k - 1}(Z/(2m - 1)Z), m = 1..72
Definition: Maximum size of a subset A of Z/(2m-1)Z such that for all distinct
x, y in A and all k >= 1, (x - y) mod (2m - 1) != (2^k - 1) mod (2m - 1).

Implements TWO independent exact solvers from scratch without reading any
upstream generator code:
  1. Pure-Python exact Tomita MCQD (coloring-bounded branch-and-bound max clique
     on the complement Cayley graph, with vertex-transitivity 0 in A).
  2. SciPy HiGHS MILP (clique-cover strengthened ILP) and/or OR-Tools CP-SAT
     when available in the runtime, plus pure-Python independent branch-and-bound
     without coloring (Ostergard-style backward DP cliquer) as a zero-dependency
     second exact solver for offline sandboxes.
"""

import hashlib
import json
import sys
import time
import unittest
from typing import List, Set, Tuple

EXPECTED_M1_72 = [
    1, 1, 1, 2, 1, 1, 1, 4, 2, 1, 5, 3, 1, 1, 1, 8, 5, 4, 1, 7, 3, 5, 4, 5,
    2, 11, 1, 6, 5, 1, 1, 16, 10, 1, 6, 4, 16, 4, 4, 3, 1, 1, 21, 7, 16, 13,
    17, 7, 4, 5, 1, 4, 17, 1, 8, 7, 9, 6, 24, 11, 1, 20, 1, 32, 20, 1, 14, 4,
    5, 1, 7, 7,
]
EXPECTED_SHA256_JSON = "0894f1845eb86e78c71ff2df4a5db583b83c90c1052f45d37f511e8a6231240a"
EXPECTED_SHA256_CSV = "cc7f7f0033a389be0a3eebce868667b140bb1e926e91760b134f6bcd2fce1f54"


def forbidden_diffs(n: int) -> Set[int]:
    """Return undirected forbidden difference set S_n = {+-(2^k - 1) mod n : k >= 1} \\ {0}."""
    if n == 1:
        return set()
    s: Set[int] = set()
    p = 2 % n
    while p != 1:
        d = (p - 1) % n
        if d != 0:
            s.add(d)
            s.add((-d) % n)
        p = (p * 2) % n
    return s


def verify_witness(n: int, witness: List[int], S: Set[int]) -> bool:
    """Independently verify that witness is a valid Mersenne-difference-free subset of Z/nZ."""
    if len(witness) != len(set(witness)):
        return False
    for x in witness:
        if not (0 <= x < n):
            return False
    for i in range(len(witness)):
        for j in range(i + 1, len(witness)):
            if (witness[i] - witness[j]) % n in S:
                return False
    return True


def _build_complement_adj_bits(n: int, S: Set[int]) -> Tuple[List[int], List[int]]:
    """Fix 0 in A by vertex transitivity; return allowed vertices and bitmask adjacency of complement."""
    allowed = [v for v in range(1, n) if v not in S]
    k = len(allowed)
    adj = [0] * k
    for i in range(k):
        u = allowed[i]
        mask = 0
        for j in range(k):
            if i != j and ((allowed[j] - u) % n) not in S:
                mask |= 1 << j
        adj[i] = mask
    return allowed, adj


def solve_tomita_mcqd(n: int, S: Set[int]) -> Tuple[int, List[int]]:
    """Solver A: Pure-Python exact Tomita MCQD bitset branch-and-bound max clique."""
    if n == 1:
        return 1, [0]
    allowed, adj = _build_complement_adj_bits(n, S)
    k = len(allowed)
    if k == 0:
        return 1, [0]

    best_clq: List[int] = []
    cur_clq: List[int] = []

    def color_sort(cand: List[int]) -> Tuple[List[int], List[int]]:
        color_masks: List[int] = []
        buckets: List[List[int]] = []
        for v in cand:
            av = adj[v]
            c = 0
            while c < len(color_masks) and (av & color_masks[c]):
                c += 1
            if c == len(color_masks):
                color_masks.append(0)
                buckets.append([])
            color_masks[c] |= 1 << v
            buckets[c].append(v)
        P: List[int] = []
        C: List[int] = []
        for c, b in enumerate(buckets):
            col = c + 1
            for v in b:
                P.append(v)
                C.append(col)
        return P, C

    def expand(P: List[int], C: List[int]) -> None:
        nonlocal best_clq
        while P:
            if len(cur_clq) + C[-1] <= len(best_clq):
                return
            v = P.pop()
            C.pop()
            cur_clq.append(v)
            av = adj[v]
            Rp = [u for u in P if (av >> u) & 1]
            if Rp:
                Pn, Cn = color_sort(Rp)
                expand(Pn, Cn)
            elif len(cur_clq) > len(best_clq):
                best_clq = list(cur_clq)
            cur_clq.pop()

    order = sorted(range(k), key=lambda i: adj[i].bit_count(), reverse=True)
    P0, C0 = color_sort(order)
    expand(P0, C0)
    witness = [0] + [allowed[i] for i in best_clq]
    return len(witness), witness


def solve_ostergard_cliquer(n: int, S: Set[int]) -> Tuple[int, List[int]]:
    """Solver B: Pure-Python exact Ostergard (2002) backward-DP max clique solver."""
    if n == 1:
        return 1, [0]
    allowed, adj = _build_complement_adj_bits(n, S)
    k = len(allowed)
    if k == 0:
        return 1, [0]

    perm = sorted(range(k), key=lambda i: adj[i].bit_count())
    inv = [0] * k
    for new_i, old_i in enumerate(perm):
        inv[old_i] = new_i
    adj2 = [0] * k
    for new_i, old_i in enumerate(perm):
        m = adj[old_i]
        m2 = 0
        while m:
            lsb = m & -m
            old_j = lsb.bit_length() - 1
            m2 |= 1 << inv[old_j]
            m ^= lsb
        adj2[new_i] = m2

    c_dp = [0] * k
    best_size = 0
    best_nodes: List[int] = []
    found = False

    def clique(U_mask: int, size: int, path: List[int]) -> None:
        nonlocal best_size, best_nodes, found
        if U_mask == 0:
            if size > best_size:
                best_size = size
                best_nodes = list(path)
                found = True
            return
        while U_mask:
            if size + U_mask.bit_count() <= best_size:
                return
            lsb = U_mask & -U_mask
            i = lsb.bit_length() - 1
            if size + c_dp[i] <= best_size:
                return
            U_mask ^= lsb
            path.append(i)
            clique(U_mask & adj2[i], size + 1, path)
            path.pop()
            if found:
                return

    for i in range(k - 1, -1, -1):
        found = False
        higher_mask = ((1 << k) - 1) ^ ((1 << (i + 1)) - 1)
        clique(adj2[i] & higher_mask, 1, [i])
        c_dp[i] = best_size

    witness = [0] + [allowed[perm[i]] for i in best_nodes]
    return len(witness), witness


def solve_milp_highs(n: int, S: Set[int]):
    """Optional Solver C: SciPy HiGHS MILP with greedy clique-cover cuts."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csc_matrix

    if n == 1:
        return 1, [0]
    allowed = [v for v in range(1, n) if v not in S]
    if not allowed:
        return 1, [0]
    k = len(allowed)
    adj = [set() for _ in range(k)]
    edges = []
    for i in range(k):
        u = allowed[i]
        for j in range(i + 1, k):
            if (allowed[j] - u) % n in S:
                adj[i].add(j)
                adj[j].add(i)
                edges.append((i, j))
    uncovered = set(edges)
    cliques = []
    for u, v in edges:
        if (u, v) not in uncovered:
            continue
        clq = [u, v]
        cand = adj[u].intersection(adj[v])
        while cand:
            w = max(cand, key=lambda x: len(adj[x].intersection(cand)))
            clq.append(w)
            cand = cand.intersection(adj[w])
        cliques.append(clq)
        for a in range(len(clq)):
            for b in range(a + 1, len(clq)):
                uncovered.discard((min(clq[a], clq[b]), max(clq[a], clq[b])))
    rows, cols, data = [], [], []
    for r, clq in enumerate(cliques):
        for v in clq:
            rows.append(r)
            cols.append(v)
            data.append(1.0)
    A_mat = csc_matrix((data, (rows, cols)), shape=(len(cliques), k))
    res = milp(
        c=-np.ones(k),
        integrality=np.ones(k, dtype=int),
        bounds=Bounds(lb=np.zeros(k), ub=np.ones(k)),
        constraints=LinearConstraint(A_mat, -np.inf, np.ones(len(cliques))),
        options={"mip_rel_gap": 0.0},
    )
    assert res.success and res.status == 0, f"HiGHS failed at n={n}: {res.message}"
    witness = [0] + [allowed[i] for i in range(k) if res.x[i] > 0.5]
    return len(witness), witness


def verify_range(m_max: int = 72, use_ostergard_max_m: int = 45, use_highs: bool = False):
    t0 = time.time()
    seq_a = []
    for m in range(1, m_max + 1):
        n = 2 * m - 1
        S = forbidden_diffs(n)
        val_a, w_a = solve_tomita_mcqd(n, S)
        assert verify_witness(n, w_a, S), f"Invalid Tomita witness at m={m}"
        if m <= use_ostergard_max_m:
            val_b, w_b = solve_ostergard_cliquer(n, S)
            assert verify_witness(n, w_b, S), f"Invalid Ostergard witness at m={m}"
            assert val_a == val_b, f"Tomita vs Ostergard mismatch at m={m}: {val_a} != {val_b}"
        if use_highs:
            val_c, w_c = solve_milp_highs(n, S)
            assert verify_witness(n, w_c, S), f"Invalid HiGHS witness at m={m}"
            assert val_a == val_c, f"Tomita vs HiGHS mismatch at m={m}: {val_a} != {val_c}"
        seq_a.append(val_a)
    elapsed = time.time() - t0
    return seq_a, elapsed


class TestOEIS01257MersenneCore(unittest.TestCase):
    def test_m1_to_72_exact_and_sha256(self):
        use_highs = False
        try:
            import scipy  # noqa: F401
            use_highs = True
        except ImportError:
            use_highs = False
        seq, elapsed = verify_range(m_max=72, use_ostergard_max_m=45, use_highs=use_highs)
        self.assertEqual(seq, EXPECTED_M1_72)
        sha_json = hashlib.sha256(json.dumps(seq, separators=(",", ":")).encode()).hexdigest()
        sha_csv = hashlib.sha256(",".join(map(str, seq)).encode()).hexdigest()
        self.assertEqual(sha_json, EXPECTED_SHA256_JSON)
        self.assertEqual(sha_csv, EXPECTED_SHA256_CSV)

    def test_mersenne_lower_bound_construction(self):
        """For n = 2^r - 1 (r >= 2), A = {0, 2, 4, ..., 2^(r-1) - 2} is independent of size 2^(r-2)."""
        for r in range(2, 10):
            n = (1 << r) - 1
            S = forbidden_diffs(n)
            A = list(range(0, 1 << (r - 1), 2))
            self.assertEqual(len(A), 1 << (r - 2))
            self.assertTrue(verify_witness(n, A, S))


if __name__ == "__main__":
    if "--unittest" in sys.argv:
        sys.argv.remove("--unittest")
        unittest.main()
    else:
        use_highs = False
        try:
            import scipy  # noqa: F401
            use_highs = True
        except ImportError:
            use_highs = False
        seq, elapsed = verify_range(m_max=72, use_ostergard_max_m=45, use_highs=use_highs)
        sha_json = hashlib.sha256(json.dumps(seq, separators=(",", ":")).encode()).hexdigest()
        sha_csv = hashlib.sha256(",".join(map(str, seq)).encode()).hexdigest()
        assert seq == EXPECTED_M1_72, "Sequence mismatch!"
        assert sha_json == EXPECTED_SHA256_JSON, "JSON SHA-256 mismatch!"
        assert sha_csv == EXPECTED_SHA256_CSV, "CSV SHA-256 mismatch!"
        print(f"OK: m=1..72 verified in {elapsed:.2f}s (Tomita MCQD + Ostergard m<=45 + HiGHS={use_highs})")
        print(f"SHA256_JSON={sha_json}")
        print(f"SHA256_CSV={sha_csv}")
        print("TERMS=" + ",".join(map(str, seq)))
