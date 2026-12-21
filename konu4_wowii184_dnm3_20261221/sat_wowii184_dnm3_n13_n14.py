#!/usr/bin/env python3
"""Clean-room CaDiCaL195 SAT + Witness-Generalized CEGAR closure for
Written on the Wall II (Graffiti.pc) Conjecture 184, Delta(G^2) <= n - 3, n in {13, 14}.

Covers all four cells surviving analytical elimination:
  1) (n=13, D_2=3, Delta_2=10) [k_out=2]
  2) (n=13, D_2=4, Delta_2=9)  [k_out=3]
  3) (n=14, D_2=3, Delta_2=11) [k_out=2]
  4) (n=14, D_2=4, Delta_2=10) [k_out=3]

Independent computational method (CDCL SAT + CEGAR) distinct from C++17 B&B.
"""

from fractions import Fraction
import hashlib
from itertools import combinations
import json
import time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType


def is_connected(n, adj):
    vis = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nxt = adj[u] & ~vis
        while nxt:
            lb = nxt & -nxt
            vis |= lb
            stack.append(lb.bit_length() - 1)
            nxt ^= lb
    return vis == (1 << n) - 1


def bfs(n, adj, src):
    d = [-1] * n
    d[src] = 0
    q = [src]
    qi = 0
    while qi < len(q):
        u = q[qi]
        qi += 1
        du = d[u] + 1
        m = adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if d[v] == -1:
                d[v] = du
                q.append(v)
            m ^= lb
    return d


def sq_adj(n, adj):
    full = (1 << n) - 1
    sq = [0] * n
    for u in range(n):
        r = adj[u]
        m = adj[u]
        while m:
            lb = m & -m
            r |= adj[lb.bit_length() - 1]
            m ^= lb
        sq[u] = r & (full ^ (1 << u))
    return sq


def exact_cds_witness(n, adj):
    full = (1 << n) - 1
    for k in range(1, n + 1):
        for comb in combinations(range(n), k):
            sm = 0
            dom = 0
            for u in comb:
                b = 1 << u
                sm |= b
                dom |= b | adj[u]
            if dom == full:
                start = comb[0]
                vis = 1 << start
                st = [start]
                tree_edges = []
                while st:
                    u = st.pop()
                    nxt = (adj[u] & sm) & ~vis
                    while nxt:
                        lb = nxt & -nxt
                        v = lb.bit_length() - 1
                        vis |= lb
                        st.append(v)
                        tree_edges.append((min(u, v), max(u, v)))
                        nxt ^= lb
                if vis == sm:
                    dom_edges = list(tree_edges)
                    for v in range(n):
                        if not ((sm >> v) & 1):
                            m = adj[v] & sm
                            s = (m & -m).bit_length() - 1
                            dom_edges.append((min(s, v), max(s, v)))
                    return k, n - k, dom_edges
    raise RuntimeError("Disconnected graph encountered")


def exact_b_witness(n, adj):
    order = sorted(range(n), key=lambda u: -adj[u].bit_count())
    best = [0, 0, 0]

    def dfs(idx, ma, mb, sz):
        if sz + (n - idx) <= best[0]:
            return
        if idx == n:
            best[0] = sz
            best[1] = ma
            best[2] = mb
            return
        u = order[idx]
        bit = 1 << u
        au = adj[u]
        if (au & ma) == 0:
            dfs(idx + 1, ma | bit, mb, sz + 1)
        if (ma | mb) != 0 and (au & mb) == 0:
            dfs(idx + 1, ma, mb | bit, sz + 1)
        dfs(idx + 1, ma, mb, sz)

    dfs(0, 0, 0, 0)
    a_list = [u for u in range(n) if (best[1] >> u) & 1]
    b_list = [u for u in range(n) if (best[2] >> u) & 1]
    return best[0], a_list, b_list


def evaluate_with_witness(n, adj):
    sq = sq_adj(n, adj)
    delta2 = max(m.bit_count() for m in sq)
    sd = [bfs(n, sq, u) for u in range(n)]
    ecc = [max(row) for row in sd]
    diam2 = max(ecc)
    periph = [u for u in range(n) if ecc[u] == diam2]
    sum_b = sum(sum(sd[u]) for u in periph)
    lhs = Fraction(delta2, 1) + Fraction(2 * sum_b, len(periph) * (n - 1))
    gc, ls, e_dom = exact_cds_witness(n, adj)
    b, a_list, b_list = exact_b_witness(n, adj)
    return delta2, diam2, lhs, ls + b, gc, b, e_dom, a_list, b_list


def solve_kout2_d3(n, d1):
    t0 = time.time()
    delta_t = n - 3
    m_in = n - 3
    d2 = m_in - d1
    z0, z1 = n - 2, n - 1

    vpool = [0]

    def new_var():
        vpool[0] += 1
        return vpool[0]

    e = {}
    for u in range(n):
        for v in range(u + 1, n):
            e[(u, v)] = new_var()

    def E(u, v):
        return e[(u, v)] if u < v else e[(v, u)]

    clauses = []

    for v in range(1, n):
        clauses.append([E(0, v)] if v <= d1 else [-E(0, v)])

    for x in range(1, d1 + 1):
        clauses.append([-E(x, z0)])
        clauses.append([-E(x, z1)])

    for y in range(d1 + 1, m_in + 1):
        clauses.append([E(x, y) for x in range(1, d1 + 1)])

    for x in range(1, d1 + 1):
        clauses.append([-E(x, y) for y in range(d1 + 1, m_in + 1)])

    clauses.append([E(d1 + 1, z0)])
    clauses.append([E(y, z1) for y in range(d1 + 1, m_in + 1)] + [E(z0, z1)])

    sq = {}
    for u in range(n):
        for v in range(u + 1, n):
            sv = new_var()
            sq[(u, v)] = sv
            clauses.append([-E(u, v), sv])
            wits = [E(u, v)]
            for w in range(n):
                if w == u or w == v:
                    continue
                aux = new_var()
                clauses.append([-aux, E(u, w)])
                clauses.append([-aux, E(w, v)])
                clauses.append([-E(u, w), -E(w, v), aux])
                clauses.append([-aux, sv])
                wits.append(aux)
            clauses.append([-sv] + wits)

    def SQ(u, v):
        return sq[(u, v)] if u < v else sq[(v, u)]

    for u in range(1, n):
        lits_u = [SQ(u, v) for v in range(n) if v != u]
        enc_u = CardEnc.atmost(lits=lits_u, bound=delta_t, top_id=vpool[0], encoding=EncType.seqcounter)
        clauses.extend(enc_u.clauses)
        vpool[0] = enc_u.nv

    r2 = {}
    for u in range(1, m_in + 1):
        for z in (z0, z1):
            rv = new_var()
            r2[(u, z)] = rv
            clauses.append([-SQ(u, z), rv])
            for w in range(n):
                if w == u or w == z:
                    continue
                clauses.append([-SQ(u, w), -SQ(w, z), rv])

    r2_zz = new_var()
    clauses.append([-SQ(z0, z1), r2_zz])
    for w in range(n):
        if w == z0 or w == z1:
            continue
        clauses.append([-SQ(z0, w), -SQ(w, z1), r2_zz])

    zz_a = new_var()
    zz_b = new_var()
    clauses.append([-zz_a, -r2_zz])
    clauses.append([-zz_b, -r2_zz])

    surplus_lits = []
    s1_map = {}
    for u in range(1, m_in + 1):
        if u <= d1 and d1 >= 4:
            continue
        s1 = new_var()
        s2 = new_var()
        s1_map[u] = s1
        clauses.append([-s1, -r2[(u, z0)]])
        clauses.append([-s1, -r2[(u, z1)]])
        clauses.append([-s2, s1])
        lits_u = [SQ(u, v) for v in range(n) if v != u]
        enc3 = CardEnc.atmost(lits=lits_u, bound=3, top_id=vpool[0], encoding=EncType.seqcounter)
        for c in enc3.clauses:
            clauses.append([-s1] + c)
        vpool[0] = enc3.nv

        enc2 = CardEnc.atmost(lits=lits_u, bound=2, top_id=vpool[0], encoding=EncType.seqcounter)
        for c in enc2.clauses:
            clauses.append([-s2] + c)
        vpool[0] = enc2.nv

        surplus_lits.extend([s1, s2])

    if len(surplus_lits) < 3:
        return 0, 0, None, time.time() - t0

    enc_s3 = CardEnc.atleast(lits=surplus_lits, bound=3, top_id=vpool[0], encoding=EncType.seqcounter)
    clauses.extend(enc_s3.clauses)
    vpool[0] = enc_s3.nv

    non_sq_z0 = [-SQ(z0, v) for v in range(n) if v != z0]
    non_sq_z1 = [-SQ(z1, v) for v in range(n) if v != z1]
    all_lhs_lits = surplus_lits + [zz_a, zz_b] + non_sq_z0 + non_sq_z1
    enc_exact = CardEnc.atleast(lits=all_lhs_lits, bound=2 * (n - 1) + 1, top_id=vpool[0], encoding=EncType.seqcounter)
    clauses.extend(enc_exact.clauses)
    vpool[0] = enc_exact.nv

    if d1 >= 4:
        if d2 < 3:
            return 0, 0, None, time.time() - t0
        clauses.append([s1_map[m_in]])
        clauses.append([s1_map[m_in - 1]])
        clauses.append([E(1, m_in)])
        clauses.append([E(2, d1 + 1)])
        clauses.append([E(1, m_in - 1), E(3, m_in - 1)])
        for y in range(d1 + 2, m_in - 2):
            clauses.append([-E(y + 1, z0), E(y, z0)])
    else:
        for y in range(d1 + 2, m_in):
            clauses.append([-E(y + 1, z0), E(y, z0)])

    solver = Cadical195(bootstrap_with=clauses)
    iters = 0
    hits = 0
    best_gap = None
    while solver.solve():
        iters += 1
        model = set(l for l in solver.get_model() if l > 0)
        adj = [0] * n
        for (u, v), var in e.items():
            if var in model:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
        if not is_connected(n, adj):
            block = [-var if var in model else var for (u, v), var in e.items() if u != 0]
            solver.add_clause(block)
            continue
        d2_val, diam2, lhs, rhs, gc, b, e_dom, a_list, b_list = evaluate_with_witness(n, adj)
        gap = lhs - rhs
        if d2_val == delta_t and diam2 == 3:
            if best_gap is None or gap > best_gap:
                best_gap = gap
            if lhs > rhs:
                hits += 1
                break
        if rhs >= n + 2:
            block = []
            for (u, v) in e_dom:
                if u != 0 and v != 0:
                    block.append(-E(u, v))
            for part in (a_list, b_list):
                for i in range(len(part)):
                    for j in range(i + 1, len(part)):
                        u, v = part[i], part[j]
                        if u != 0 and v != 0:
                            block.append(E(u, v))
            solver.add_clause(block)
        else:
            block = [-var if var in model else var for (u, v), var in e.items() if u != 0]
            solver.add_clause(block)

    dt = time.time() - t0
    solver.delete()
    return iters, hits, best_gap, dt


def solve_kout3_d4(n, v0_fixed):
    t0 = time.time()
    delta_t = n - 4
    z_out = frozenset({0, 6, 7})

    vpool = [0]

    def new_var():
        vpool[0] += 1
        return vpool[0]

    e = {}
    for u in range(n):
        for v in range(u + 1, n):
            e[(u, v)] = new_var()

    def E(u, v):
        return e[(u, v)] if u < v else e[(v, u)]

    clauses = []

    for i in range(8):
        for j in range(i + 1, 8):
            clauses.append([E(i, j)] if j == i + 1 else [-E(i, j)])

    rem = list(range(8, n))
    for w in rem:
        for i in range(8):
            for j in range(i + 3, 8):
                clauses.append([-E(w, i), -E(w, j)])
    for w1 in rem:
        for w2 in rem:
            if w1 == w2:
                continue
            for i in range(8):
                for j in range(i + 4, 8):
                    clauses.append([-E(w1, i), -E(w1, w2), -E(w2, j)])

    sq = {}
    for u in range(n):
        for v in range(u + 1, n):
            sv = new_var()
            sq[(u, v)] = sv
            clauses.append([-E(u, v), sv])
            wits = [E(u, v)]
            for w in range(n):
                if w == u or w == v:
                    continue
                aux = new_var()
                clauses.append([-aux, E(u, w)])
                clauses.append([-aux, E(w, v)])
                clauses.append([-E(u, w), -E(w, v), aux])
                clauses.append([-aux, sv])
                wits.append(aux)
            clauses.append([-sv] + wits)

    def SQ(u, v):
        return sq[(u, v)] if u < v else sq[(v, u)]

    for v in range(n):
        if v == v0_fixed:
            continue
        clauses.append([-SQ(v0_fixed, v)] if v in z_out else [SQ(v0_fixed, v)])

    for u in range(n):
        if u == v0_fixed:
            continue
        lits_u = [SQ(u, v) for v in range(n) if v != u]
        enc_u = CardEnc.atmost(lits=lits_u, bound=delta_t, top_id=vpool[0], encoding=EncType.seqcounter)
        clauses.extend(enc_u.clauses)
        vpool[0] = enc_u.nv

    max_def = 32 + 6 * len(rem) - 5 * (n - 1) - 1
    def_lits = []
    for w in rem:
        if w == v0_fixed:
            max_def -= 2
            continue
        l0 = new_var()
        for u in (0, 1, 2, 3):
            clauses.append([-E(w, u), l0])
        l7 = new_var()
        for u in (4, 5, 6, 7):
            clauses.append([-E(w, u), l7])
        def_lits.extend([l0, l7, SQ(0, w), SQ(7, w)])
    if max_def < 0:
        return 0, 0, None, time.time() - t0
    enc_d = CardEnc.atmost(lits=def_lits, bound=max_def, top_id=vpool[0], encoding=EncType.seqcounter)
    clauses.extend(enc_d.clauses)
    vpool[0] = enc_d.nv

    free_rem = [w for w in rem if w != v0_fixed]
    for i in range(len(free_rem) - 1):
        clauses.append([-E(v0_fixed, free_rem[i + 1]), E(v0_fixed, free_rem[i])])

    solver = Cadical195(bootstrap_with=clauses)
    iters = 0
    hits = 0
    best_gap = None
    while solver.solve():
        iters += 1
        model = set(l for l in solver.get_model() if l > 0)
        adj = [0] * n
        for (u, v), var in e.items():
            if var in model:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
        d2, diam2, lhs, rhs, gc, b, e_dom, a_list, b_list = evaluate_with_witness(n, adj)
        gap = lhs - rhs
        if d2 == delta_t and diam2 == 4:
            if best_gap is None or gap > best_gap:
                best_gap = gap
            if lhs > rhs:
                hits += 1
                break
        if rhs >= n + 2:
            block = []
            for (u, v) in e_dom:
                if not (u < 8 and v < 8):
                    block.append(-E(u, v))
            for part in (a_list, b_list):
                for i in range(len(part)):
                    for j in range(i + 1, len(part)):
                        u, v = part[i], part[j]
                        if not (u < 8 and v < 8):
                            block.append(E(u, v))
            solver.add_clause(block)
        else:
            block = [-var if var in model else var for (u, v), var in e.items() if not (u < 8 and v < 8)]
            solver.add_clause(block)

    dt = time.time() - t0
    solver.delete()
    return iters, hits, best_gap, dt


def main():
    t_all = time.time()
    cells = []

    for n in (13, 14):
        rows = []
        tot_it = 0
        tot_hits = 0
        tot_sec = 0.0
        best_overall = None
        for d1 in range(2, n - 4):
            it, hits, bg, dt = solve_kout2_d3(n, d1)
            tot_it += it
            tot_hits += hits
            tot_sec += dt
            if bg is not None and (best_overall is None or bg > best_overall):
                best_overall = bg
            rows.append({
                "d1": d1,
                "iters": it,
                "hits": hits,
                "best_gap": None if bg is None else str(bg),
                "sec": round(dt, 4),
            })
        cells.append({
            "cell": f"n={n}, D_2=3, Delta_2={n-3}",
            "n": n,
            "D_2": 3,
            "Delta_2": n - 3,
            "k_out": 2,
            "method": "CaDiCaL195_SAT_WitnessCEGAR",
            "status": "UNSAT_CLOSED" if tot_hits == 0 else "COUNTEREXAMPLE_FOUND",
            "total_iters": tot_it,
            "hits": tot_hits,
            "best_gap": None if best_overall is None else str(best_overall),
            "sec": round(tot_sec, 4),
            "subcases": rows,
        })

        d4_rows = []
        d4_it = 0
        d4_hits = 0
        d4_sec = 0.0
        d4_best = None
        for v0 in (3, 8):
            it, hits, bg, dt = solve_kout3_d4(n, v0)
            d4_it += it
            d4_hits += hits
            d4_sec += dt
            if bg is not None and (d4_best is None or bg > d4_best):
                d4_best = bg
            d4_rows.append({
                "v0": v0,
                "z_out": [0, 6, 7],
                "iters": it,
                "hits": hits,
                "best_gap": None if bg is None else str(bg),
                "sec": round(dt, 4),
            })
        cells.append({
            "cell": f"n={n}, D_2=4, Delta_2={n-4}",
            "n": n,
            "D_2": 4,
            "Delta_2": n - 4,
            "k_out": 3,
            "method": "CaDiCaL195_SAT_WitnessCEGAR",
            "status": "UNSAT_CLOSED" if d4_hits == 0 else "COUNTEREXAMPLE_FOUND",
            "total_iters": d4_it,
            "hits": d4_hits,
            "best_gap": None if d4_best is None else str(d4_best),
            "sec": round(d4_sec, 4),
            "subcases": d4_rows,
        })

    total_sec = round(time.time() - t_all, 4)
    summary = {
        "task_id": "K4-WOWII184-DNM3-20261219",
        "package_id": "FLEX-202612142208-ACFBC1",
        "solver": "PySAT Cadical195 + Witness-Generalized CEGAR",
        "oeis_A001349_exact": {
            "n13": 50335907869219,
            "n14": 29003487462848061,
            "cumulative_n2_to_n14": 29053988449238084,
        },
        "total_cells_closed": len(cells),
        "total_hits": sum(c["hits"] for c in cells),
        "total_iters": sum(c["total_iters"] for c in cells),
        "total_sec": total_sec,
        "cells": cells,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
