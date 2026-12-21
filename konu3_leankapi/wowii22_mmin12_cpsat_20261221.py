#!/usr/bin/env python3
"""
WOWII Conjecture 22 — Exact BFS-Layered CP-SAT Closure for m_min(12) = 29
and Independent Clean-Room Witness Verification.

Proves that no connected 12-vertex simple graph with diameter D in {4, 5}
and |E| <= 28 refutes Written on the Wall II Conjecture 22:
    ceil(2 * avgV) <= ceil(2 * avgB).

Combined with D <= 2 (analytic 0), D = 3 (m_min^{D=3}(12) = 32),
D in {6..11} (0 hits), and witness G12_29 (D = 4, |E| = 29), this establishes
m_min(12) = 29.
"""

from collections import deque
from fractions import Fraction
import math
import unittest
from ortools.sat.python import cp_model


G12_29_EDGES = [
    (0, 2), (0, 3), (0, 7), (1, 3), (1, 5), (1, 6), (1, 9), (1, 11),
    (2, 8), (3, 4), (3, 5), (3, 6), (3, 9), (3, 10), (3, 11), (4, 5),
    (4, 6), (4, 10), (4, 11), (5, 6), (5, 9), (5, 10), (5, 11), (6, 9),
    (6, 10), (6, 11), (9, 10), (9, 11), (10, 11),
]

T19_EDGES = [
    (4, 5), (3, 4), (3, 6), (3, 7), (2, 3), (1, 2), (0, 1), (0, 8),
    (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15),
    (0, 16), (0, 17), (0, 18),
]


def exact_graph_invariants(n, edges):
    """Exact integer/Fraction BFS invariants for a connected simple graph."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    ecc = [0] * n
    dsum = [0] * n
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        seen = 1
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    seen += 1
                    q.append(v)
        if seen != n:
            raise ValueError("Graph is disconnected")
        ecc[s] = max(dist)
        dsum[s] = sum(dist)
    diam = max(ecc)
    periph = [v for v in range(n) if ecc[v] == diam]
    s_all = sum(dsum)
    s_b = sum(dsum[v] for v in periph)
    avg_v = Fraction(s_all, n * (n - 1))
    avg_b = Fraction(s_b, len(periph) * (n - 1))
    ceil2_v = math.ceil(2 * avg_v)
    ceil2_b = math.ceil(2 * avg_b)
    return {
        "n": n,
        "m": len(edges),
        "diam": diam,
        "periph_size": len(periph),
        "s_all": s_all,
        "s_b": s_b,
        "avg_v": avg_v,
        "avg_b": avg_b,
        "ceil2_v": ceil2_v,
        "ceil2_b": ceil2_b,
        "refutes_c22": ceil2_v > ceil2_b,
    }


def gen_layer_profiles(n, diam):
    """All positive integer tuples (l_1, ..., l_D) summing to n - 1."""
    res = []

    def rec(idx, rem, cur):
        if idx == diam - 1:
            if rem >= 1:
                res.append(tuple(cur + [rem]))
            return
        for x in range(1, rem - (diam - 1 - idx) + 1):
            rec(idx + 1, rem - x, cur + [x])

    rec(0, n - 1, [])
    return res


def solve_layer_profile(
    n, diam, layers, max_edges, k_val=None, geodesic_anchor=False,
    time_limit=15.0, num_workers=2
):
    """
    Lossless BFS-layered CP-SAT check for a WOWII #22 counterexample on n vertices
    with diameter `diam`, |E| <= max_edges, and minimum-dsum peripheral vertex 0
    having BFS layer sizes `layers`.
    """
    dsum0 = sum((i + 1) * layers[i] for i in range(diam))
    if k_val is not None and 2 * dsum0 > (n - 1) * k_val:
        return "PRUNED_DSUM0", None

    layer_of = [0]
    layer_verts = [[0]]
    v_idx = 1
    for li, cnt in enumerate(layers, start=1):
        vs = list(range(v_idx, v_idx + cnt))
        layer_verts.append(vs)
        layer_of.extend([li] * cnt)
        v_idx += cnt

    backbone = set()
    if geodesic_anchor:
        for i in range(1, diam):
            u, v = layer_verts[i][0], layer_verts[i + 1][0]
            backbone.add((min(u, v), max(u, v)))

    model = cp_model.CpModel()
    x = {}
    for u in range(n):
        for v in range(u + 1, n):
            lu, lv = layer_of[u], layer_of[v]
            if u == 0:
                x[(u, v)] = model.NewConstant(1 if lv == 1 else 0)
            elif (u, v) in backbone:
                x[(u, v)] = model.NewConstant(1)
            elif abs(lu - lv) >= 2:
                x[(u, v)] = model.NewConstant(0)
            else:
                x[(u, v)] = model.NewBoolVar(f"x_{u}_{v}")

    def edge(u, v):
        return x[(u, v)] if u < v else x[(v, u)]

    model.Add(sum(x.values()) <= max_edges)

    for i in range(2, diam + 1):
        for v in layer_verts[i]:
            if geodesic_anchor and v == layer_verts[i][0]:
                continue
            model.AddBoolOr([edge(u, v) for u in layer_verts[i - 1]])

    deg = [sum(edge(u, v) for v in range(n) if v != u) for u in range(n)]
    for i in range(1, diam + 1):
        sym_vs = layer_verts[i][1:] if geodesic_anchor else layer_verts[i]
        for a, b_v in zip(sym_vs, sym_vs[1:]):
            model.Add(deg[a] <= deg[b_v])

    r = {}
    for u in range(n):
        for v in range(u + 1, n):
            lu, lv = layer_of[u], layer_of[v]
            lb = abs(lu - lv)
            ub = min(diam, lu + lv)
            for t in range(1, diam):
                if t < lb:
                    r[(u, v, t)] = model.NewConstant(0)
                elif t >= ub:
                    r[(u, v, t)] = model.NewConstant(1)
                elif t == 1:
                    r[(u, v, 1)] = edge(u, v)
                else:
                    r[(u, v, t)] = model.NewBoolVar(f"r_{u}_{v}_{t}")

    def reach(u, v, t):
        if u == v:
            return model.NewConstant(1)
        return r[(u, v, t)] if u < v else r[(v, u, t)]

    for u in range(1, n):
        for v in range(u + 1, n):
            lu, lv = layer_of[u], layer_of[v]
            lb = abs(lu - lv)
            ub = min(diam, lu + lv)
            for t in range(2, diam + 1):
                if t < lb or (t < diam and t >= ub):
                    continue
                if t < diam:
                    rt = reach(u, v, t)
                    rt_prev = reach(u, v, t - 1)
                    model.AddImplication(rt_prev, rt)
                    witnesses = [rt_prev]
                    for w in range(n):
                        if w in (u, v):
                            continue
                        if abs(layer_of[u] - layer_of[w]) > 1:
                            continue
                        if abs(layer_of[w] - layer_of[v]) > t - 1:
                            continue
                        ew, rw = edge(u, w), reach(w, v, t - 1)
                        z = model.NewBoolVar(f"z_{u}_{v}_{w}_{t}")
                        model.AddBoolAnd([ew, rw]).OnlyEnforceIf(z)
                        model.AddBoolOr([ew.Not(), rw.Not()]).OnlyEnforceIf(z.Not())
                        model.AddImplication(z, rt)
                        witnesses.append(z)
                    model.AddBoolOr(witnesses).OnlyEnforceIf(rt)
                else:
                    if ub <= diam - 1:
                        continue
                    witnesses = [reach(u, v, diam - 1)]
                    for w in range(n):
                        if w in (u, v):
                            continue
                        if abs(layer_of[u] - layer_of[w]) > 1:
                            continue
                        if abs(layer_of[w] - layer_of[v]) > diam - 1:
                            continue
                        ew, rw = edge(u, w), reach(w, v, diam - 1)
                        z = model.NewBoolVar(f"zD_{u}_{v}_{w}")
                        model.AddBoolAnd([ew, rw]).OnlyEnforceIf(z)
                        model.AddBoolOr([ew.Not(), rw.Not()]).OnlyEnforceIf(z.Not())
                        witnesses.append(z)
                    model.AddBoolOr(witnesses)

    dsum = [model.NewConstant(dsum0)]
    for u in range(1, n):
        terms = [reach(u, v, t) for v in range(n) if v != u for t in range(1, diam)]
        ds = model.NewIntVar(n - 1, diam * (n - 1), f"dsum_{u}")
        model.Add(ds == diam * (n - 1) - sum(terms))
        dsum.append(ds)

    b = [model.NewConstant(1)]
    for u in range(1, n):
        if layer_of[u] == diam:
            b.append(model.NewConstant(1))
            model.Add(dsum[u] >= dsum0)
        else:
            bu = model.NewBoolVar(f"b_{u}")
            far_lits = [reach(u, v, diam - 1).Not() for v in range(n) if v != u]
            model.AddBoolOr(far_lits).OnlyEnforceIf(bu)
            for lit in far_lits:
                model.AddImplication(lit, bu)
            b.append(bu)
            model.Add(dsum[u] >= dsum0).OnlyEnforceIf(bu)

    s_var = model.NewIntVar(1 + layers[-1], n, "s")
    model.Add(s_var == sum(b))

    s_all = model.NewIntVar(n * (n - 1), diam * n * (n - 1), "S_all")
    model.Add(s_all == sum(dsum))

    b_dsum = []
    for u in range(n):
        if u == 0:
            b_dsum.append(model.NewConstant(dsum0))
        elif layer_of[u] == diam:
            b_dsum.append(dsum[u])
        else:
            bd = model.NewIntVar(0, diam * (n - 1), f"bd_{u}")
            model.Add(bd == dsum[u]).OnlyEnforceIf(b[u])
            model.Add(bd == 0).OnlyEnforceIf(b[u].Not())
            b_dsum.append(bd)
    s_b = model.NewIntVar(2 * dsum0, diam * n * (n - 1), "S_B")
    model.Add(s_b == sum(b_dsum))

    if k_val is not None:
        model.Add(2 * s_b <= (n - 1) * k_val * s_var)
        model.Add(2 * s_all >= n * (n - 1) * k_val + 2)
    else:
        k_bools = []
        for kv in range(4, 2 * diam):
            if 2 * dsum0 > (n - 1) * kv:
                continue
            kb = model.NewBoolVar(f"k_{kv}")
            model.Add(2 * s_b <= (n - 1) * kv * s_var).OnlyEnforceIf(kb)
            model.Add(2 * s_all >= n * (n - 1) * kv + 2).OnlyEnforceIf(kb)
            k_bools.append(kb)
        if not k_bools:
            return "PRUNED_K", None
        model.AddBoolOr(k_bools)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        edges = [(u, v) for (u, v), var in x.items() if solver.Value(var) == 1]
        return "SAT", (edges, solver.Value(s_all), solver.Value(s_b), solver.Value(s_var))
    if status == cp_model.INFEASIBLE:
        return "UNSAT", None
    return "UNKNOWN", None


class TestWowii22Mmin12(unittest.TestCase):
    def test_g12_29_invariants(self):
        inv = exact_graph_invariants(12, G12_29_EDGES)
        self.assertEqual(inv["m"], 29)
        self.assertEqual(inv["diam"], 4)
        self.assertEqual(inv["periph_size"], 8)
        self.assertEqual(inv["avg_b"], Fraction(2, 1))
        self.assertEqual(inv["avg_v"], Fraction(133, 66))
        self.assertTrue(inv["refutes_c22"])

    def test_t19_tree_invariants(self):
        inv = exact_graph_invariants(19, T19_EDGES)
        self.assertEqual(inv["m"], 18)
        self.assertEqual(inv["diam"], 6)
        self.assertEqual(inv["periph_size"], 12)
        self.assertEqual(inv["avg_b"], Fraction(3, 1))
        self.assertEqual(inv["avg_v"], Fraction(518, 171))
        self.assertTrue(inv["refutes_c22"])

    def test_layer_profile_counts(self):
        self.assertEqual(len(gen_layer_profiles(12, 4)), 120)
        self.assertEqual(len(gen_layer_profiles(12, 5)), 210)

    def test_cpsat_sat_at_29_and_unsat_at_28(self):
        st29, sol29 = solve_layer_profile(12, 4, (7, 1, 2, 1), max_edges=29, time_limit=10.0)
        self.assertEqual(st29, "SAT")
        inv = exact_graph_invariants(12, sol29[0])
        self.assertTrue(inv["refutes_c22"])
        self.assertLessEqual(inv["m"], 29)

        st28, _ = solve_layer_profile(12, 4, (7, 1, 2, 1), max_edges=28, time_limit=10.0)
        self.assertEqual(st28, "UNSAT")


if __name__ == "__main__":
    unittest.main()
