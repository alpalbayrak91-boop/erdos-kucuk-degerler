"""CI verification suite for Erdos Problem 643 (t = 3) Multi-Gap k = n - 3 obstructions.

Stdlib-only, zero bare assert (ast.Assert == 0), zero ASCII-36 (chr(36) == 0),
and warning-clean under python -O -W error::DeprecationWarning.
"""

from __future__ import annotations

import ast
import itertools
from pathlib import Path
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_PATH = REPO_ROOT / "e643" / "Erdos643MultiGapKn3Obstruction20261213.lean"


def star_matching_base(n: int) -> int:
    return ((n - 1) * (n - 2)) // 2 + (n - 1) // 3


def is_valid_643_family(triples: list[tuple[int, int, int]]) -> bool:
    seen_triples = set()
    norm = []
    for t in triples:
        st = tuple(sorted(t))
        if len(set(st)) != 3 or st in seen_triples:
            return False
        seen_triples.add(st)
        norm.append(frozenset(st))
    union_pairs: dict[frozenset[int], tuple[frozenset[int], frozenset[int]]] = {}
    m = len(norm)
    for i in range(m):
        ti = norm[i]
        for j in range(i + 1, m):
            tj = norm[j]
            if not (ti & tj):
                u = ti | tj
                prev = union_pairs.get(u)
                if prev is not None and prev[0] != ti and prev[1] != ti:
                    return False
                union_pairs[u] = (ti, tj)
    return True


def exact_max_offstar_for_missing_graph(n: int, missing_edges: set[tuple[int, int]]) -> int:
    u_vertices = list(range(1, n))
    m_norm = {(min(a, b), max(a, b)) for a, b in missing_edges}
    adj_m = {u: set() for u in u_vertices}
    for a, b in m_norm:
        adj_m[a].add(b)
        adj_m[b].add(a)

    uncov_pair = {}
    for u1, u2 in itertools.combinations(u_vertices, 2):
        cov = adj_m[u1] | adj_m[u2]
        uncov_pair[(u1, u2)] = frozenset(
            x for x in u_vertices if x != u1 and x != u2 and x not in cov
        )

    triples = list(itertools.combinations(u_vertices, 3))
    t_sets = [frozenset(t) for t in triples]
    m_t = len(triples)
    opp_in_m = [
        {
            t[0]: ((t[1], t[2]) in m_norm),
            t[1]: ((t[0], t[2]) in m_norm),
            t[2]: ((t[0], t[1]) in m_norm),
        }
        for t in triples
    ]

    compat = [0] * m_t
    for i in range(m_t):
        si = t_sets[i]
        mask = 0
        for j in range(m_t):
            if i == j:
                continue
            sj = t_sets[j]
            inter = si & sj
            ilen = len(inter)
            if ilen == 0:
                ok = True
            elif ilen == 1:
                w = next(iter(inter))
                ok = opp_in_m[i][w] or opp_in_m[j][w]
            else:
                u1 = next(iter(si - sj))
                u2 = next(iter(sj - si))
                pair = (u1, u2) if u1 < u2 else (u2, u1)
                ok = uncov_pair[pair].issubset(inter)
            if ok:
                mask |= 1 << j
        compat[i] = mask

    best = 0

    def creates_offstar_quad(chosen: list[int], cand: int) -> bool:
        s_new = t_sets[cand]
        targets = {t_sets[idx] | s_new for idx in chosen if not (t_sets[idx] & s_new)}
        if not targets:
            return False
        L = len(chosen)
        for a_i in range(L):
            sa = t_sets[chosen[a_i]]
            for b_i in range(a_i + 1, L):
                sb = t_sets[chosen[b_i]]
                if not (sa & sb) and (sa | sb) in targets:
                    return True
        return False

    def dfs(chosen: list[int], cand_mask: int) -> None:
        nonlocal best
        if len(chosen) > best:
            best = len(chosen)
        rem = cand_mask
        while rem:
            if len(chosen) + rem.bit_count() <= best:
                break
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            if not creates_offstar_quad(chosen, v):
                chosen.append(v)
                dfs(chosen, rem & compat[v])
                chosen.pop()

    dfs([], (1 << m_t) - 1)
    return best


class TestErdos643MultiGapKn3(unittest.TestCase):
    def test_01_lean_file_hygiene_and_44_theorems(self) -> None:
        self.assertTrue(LEAN_PATH.is_file())
        text = LEAN_PATH.read_text(encoding="utf-8")
        self.assertEqual(text.count(chr(36)), 0)
        for forbidden in ("sorry", "admit", "native_decide", "decide", "import Mathlib"):
            self.assertEqual(text.count(forbidden), 0)
        thm_count = sum(1 for line in text.splitlines() if line.startswith("theorem "))
        print_ax_count = sum(
            1 for line in text.splitlines() if line.startswith("#print axioms ")
        )
        self.assertEqual(thm_count, 44)
        self.assertEqual(print_ax_count, 44)

    def test_02_residue_exact_division_and_n14_k11_threshold(self) -> None:
        for n in range(6, 60):
            lhs = (2 * n - 4) // 3 + (2 * n - 5) // 3
            rhs = (n - 3) + (n - 1) // 3
            self.assertEqual(lhs, rhs)
            s_n = star_matching_base(n)
            max_tau_strict = (2 * n - 5) // 3 - 1
            if max_tau_strict >= 0:
                ceil_val = ((n - 1) * (n - 2)) // 2 - (n - 3) + (2 * n - 4) // 3 + max_tau_strict
                self.assertLess(ceil_val, s_n)
        # At n = 14, k = 11: S(14) = 82, linear f0 <= 8, |F| <= 75 + tau
        self.assertEqual(star_matching_base(14), 82)
        for tau in range(0, 7):
            self.assertLess(78 - 11 + 8 + tau, 82)

    def test_03_exact_small_n7_n8_kn3_and_split_pasch_witness(self) -> None:
        # Split-Pasch zero-slack tau=0 block on 7 link vertices (n = 8, k = 5): 4 triples, 20 total
        split_pasch_offstar = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 7)]
        missing_5 = {(2, 3), (4, 5), (4, 6), (5, 7), (1, 6)}  # wait: check exact opposite pairs
        # Opposite pairs at shared vertices: w=1 -> {2,3} or {4,5}; w=2 -> {1,3} or {4,6};
        # w=3 -> {1,2} or {5,7}; w=4 -> {1,5} or {2,6}; w=5 -> {1,4} or {3,7}.
        exact_5_missing = {(2, 3), (4, 6), (5, 7), (1, 5), (1, 4)}
        star_triples = [
            (0, a, b)
            for a, b in itertools.combinations(range(1, 8), 2)
            if (a, b) not in exact_5_missing
        ]
        fam = star_triples + split_pasch_offstar
        self.assertEqual(len(fam), 20)
        self.assertTrue(is_valid_643_family(fam))
        self.assertEqual(exact_max_offstar_for_missing_graph(8, exact_5_missing), 4)

    def test_04_self_zero_ast_assert_and_zero_chr36(self) -> None:
        src = Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(src.count(chr(36)), 0)
        tree = ast.parse(src)
        assert_nodes = sum(isinstance(node, ast.Assert) for node in ast.walk(tree))
        self.assertEqual(assert_nodes, 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
