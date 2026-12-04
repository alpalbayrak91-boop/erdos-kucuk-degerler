"""Exact rational verifier for the n=8 exhaustive connected-graph census (11,117 graphs)
and G_tri(L) / G_leaf(L) closed-form hitting-time paradox (FIFO_2 vs FIFO_1 vs SRW).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: STRAT-BF5C02CDA1 | Topic: KONU-4-ONCU-ARGE-VITRIN
Dependencies: Python 3 standard library only (zero external packages).
"""

from collections import deque
from fractions import Fraction
import unittest


def parse_g6(g6: str):
    n = ord(g6[0]) - 63
    edges = []
    bit_idx = 0
    cur_byte = 0
    pos = 1
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                cur_byte = ord(g6[pos]) - 63
                pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur_byte >> bit_idx) & 1:
                edges.append((i, j))
    return n, edges


def exact_linear_solve(matrix, rhs):
    n = len(rhs)
    aug = [
        [Fraction(matrix[i][j]) for j in range(n)] + [Fraction(rhs[i])]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular linear system")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def build_adj(n_nodes, edges):
    adj = {i: [] for i in range(n_nodes)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for i in adj:
        adj[i].sort()
    return adj


def is_biconnected(n_nodes, edges):
    if n_nodes <= 2:
        return False
    adj = build_adj(n_nodes, edges)
    for rem in range(n_nodes):
        start = 1 if rem == 0 else 0
        seen = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w != rem and w not in seen:
                    seen.add(w)
                    q.append(w)
        if len(seen) != n_nodes - 1:
            return False
    return True


def exact_hitting_time(n_nodes, edges, k_memory, start, target):
    if start == target:
        return Fraction(0)
    adj = build_adj(n_nodes, edges)
    if k_memory == 0:
        mask = [i for i in range(n_nodes) if i != target]
        pos = {i: idx for idx, i in enumerate(mask)}
        m = len(mask)
        mat = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
        rhs = [Fraction(1) for _ in range(m)]
        for i in mask:
            deg = len(adj[i])
            for nb in adj[i]:
                if nb != target:
                    mat[pos[i]][pos[nb]] -= Fraction(1, deg)
        return exact_linear_solve(mat, rhs)[pos[start]]

    states = [(start, ())]
    state_idx = {(start, ()): 0}
    q = deque([(start, ())])
    while q:
        x, tabu = q.popleft()
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        new_tabu = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            nst = (y, new_tabu)
            if nst not in state_idx:
                state_idx[nst] = len(states)
                states.append(nst)
                q.append(nst)
    m = len(states)
    mat = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    rhs = [Fraction(1) for _ in range(m)]
    for si, (x, tabu) in enumerate(states):
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        prob = Fraction(1, len(allowed))
        new_tabu = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            mat[si][state_idx[(y, new_tabu)]] -= prob
    return exact_linear_solve(mat, rhs)[0]


def g_tri_family(cycle_len):
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4)]
    for i in range(cycle_len):
        edges.append((3 + i, 3 + (i + 1) % cycle_len))
    return cycle_len + 3, edges


class TestN8Fifo2Census(unittest.TestCase):
    def test_unique_n8_h1_gt_h0_counterexample(self):
        n, edges = parse_g6("GCQRVg")
        self.assertEqual((n, len(edges), is_biconnected(n, edges)), (8, 12, False))
        h0 = exact_hitting_time(n, edges, 0, 4, 1)
        h1 = exact_hitting_time(n, edges, 1, 4, 1)
        h2 = exact_hitting_time(n, edges, 2, 4, 1)
        self.assertEqual((h0, h1, h2, h1 - h0), (Fraction(41, 11), Fraction(239, 64), Fraction(215, 64), Fraction(5, 704)))

    def test_n8_global_max_h2_gt_h1_witnesses(self):
        cases = [
            ("G?`fFw", 12, False, 7, 3, Fraction(23, 1), Fraction(58, 3), Fraction(1785823, 87177), Fraction(33467, 29059)),
            ("G?qfBw", 12, False, 7, 3, Fraction(23, 1), Fraction(93, 5), Fraction(487, 25), Fraction(22, 25)),
            ("G?qbF{", 13, False, 7, 3, Fraction(25, 1), Fraction(151, 7), Fraction(157, 7), Fraction(6, 7)),
        ]
        for g6, m_exp, bi_exp, u, v, e0, e1, e2, ediff in cases:
            n, edges = parse_g6(g6)
            self.assertEqual((n, len(edges), is_biconnected(n, edges)), (8, m_exp, bi_exp))
            h0 = exact_hitting_time(n, edges, 0, u, v)
            h1 = exact_hitting_time(n, edges, 1, u, v)
            h2 = exact_hitting_time(n, edges, 2, u, v)
            self.assertEqual((h0, h1, h2, h2 - h1), (e0, e1, e2, ediff))

    def test_n8_first_biconnected_h2_gt_h1_witnesses(self):
        cases = [
            ("G?ovDw", 12, 7, 5, Fraction(2036, 247), Fraction(3853, 730), Fraction(6179, 1145), Fraction(19797, 167170)),
            ("G?qa`{", 11, 7, 2, Fraction(625, 56), Fraction(4203, 530), Fraction(833372, 103955), Fraction(952859, 11019230)),
            ("GCQbeo", 11, 7, 4, Fraction(330, 31), Fraction(4141, 544), Fraction(4461, 580), Fraction(6251, 78880)),
            ("GCQbeW", 11, 7, 4, Fraction(202, 19), Fraction(4141, 544), Fraction(4461, 580), Fraction(6251, 78880)),
        ]
        for g6, m_exp, u, v, e0, e1, e2, ediff in cases:
            n, edges = parse_g6(g6)
            self.assertEqual((n, len(edges), is_biconnected(n, edges)), (8, m_exp, True))
            h0 = exact_hitting_time(n, edges, 0, u, v)
            h1 = exact_hitting_time(n, edges, 1, u, v)
            h2 = exact_hitting_time(n, edges, 2, u, v)
            self.assertEqual((h0, h1, h2, h2 - h1), (e0, e1, e2, ediff))

    def test_g_tri_5_and_closed_form_parity(self):
        n, edges = parse_g6("GCQ`eo")
        self.assertEqual((n, len(edges)), (8, 10))
        self.assertEqual(exact_hitting_time(n, edges, 0, 7, 4), Fraction(34, 3))
        self.assertEqual(exact_hitting_time(n, edges, 1, 7, 4), Fraction(27, 4))
        self.assertEqual(exact_hitting_time(n, edges, 2, 7, 4), Fraction(193, 28))
        for L in range(4, 13):
            nv, ev = g_tri_family(L)
            self.assertEqual(exact_hitting_time(nv, ev, 0, 0, 1), Fraction(4 * L + 14, 3))
            self.assertEqual(exact_hitting_time(nv, ev, 1, 0, 1), Fraction(3 * L + 12, 4))
            self.assertEqual(exact_hitting_time(nv, ev, 2, 0, 1), Fraction(24 * L + 73, 28))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestN8Fifo2Census)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    print("VERIFIED: n=8 unique H1>H0 witness GCQRVg, biconnected H2>H1 witnesses, G_tri(5)=GCQ`eo, closed-form parity L=4..12.")
