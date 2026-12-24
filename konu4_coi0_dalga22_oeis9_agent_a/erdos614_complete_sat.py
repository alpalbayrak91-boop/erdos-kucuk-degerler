#!/usr/bin/env python3
"""
Complete cleanroom PySAT CaDiCaL195 exact verifier for Erdos Problem #614 (k=4):
1. Verifies g(1..14, 4) and f(6..14, 4) = C(n,2) - g(n, 4) from scratch.
2. Verifies g_tf(0..14, 4) (triangle-free F4-free maximum edges) from scratch.
3. Completely closes g(15, 4) = 25, f(15, 4) = 80 by proving n=15, m=26 is UNSAT
   for Delta(H)=5 e0>=1 (10 templates) and Delta(H)=6..14 (124 templates),
   combining with erdos614_n15_case3.cpp (Delta<=5, no deg-5 triangle).
"""
import sys
import time
from itertools import combinations, permutations
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

def get_4v_templates():
    pairs4 = list(combinations(range(4), 2))
    perms4 = list(permutations(range(4)))
    seen = {}
    for mask in range(1 << 6):
        edges = [pairs4[i] for i in range(6) if (mask >> i) & 1]
        canon = min(
            sum(1 << pairs4.index((min(p[u], p[v]), max(p[u], p[v]))) for u, v in edges)
            for p in perms4
        )
        if canon not in seen:
            adj4 = [0] * 4
            for u, v in edges:
                adj4[u] |= 1 << v
                adj4[v] |= 1 << u
            order = sorted(range(4), key=lambda x: adj4[x].bit_count(), reverse=True)
            inv = {old: new for new, old in enumerate(order)}
            e_norm = sorted(tuple(sorted((inv[u] + 1, inv[v] + 1))) for u, v in edges)
            seen[canon] = e_norm
    return sorted(seen.values(), key=lambda e: (len(e), e))

def get_nh_templates(d0, templates4, triangle_free=False):
    if triangle_free:
        return [[]]
    res = []
    seen = set()
    for e4 in templates4:
        max_v = max((v for pair in e4 for v in pair), default=0)
        if max_v > d0:
            continue
        t = tuple(e4)
        if t not in seen:
            seen.add(t)
            res.append(list(e4))
    for t in range(3, d0 // 2 + 1):
        res.append([(2 * i + 1, 2 * i + 2) for i in range(t)])
    return res

def find_minimal_f4_in_subset(adj, S):
    sub_edges = []
    deg = [0] * 6
    for i in range(6):
        u = S[i]
        for j in range(i + 1, 6):
            v = S[j]
            if (adj[u] >> v) & 1:
                sub_edges.append((i, j))
                deg[i] += 1
                deg[j] += 1
    kept = []
    for i, j in sub_edges:
        if deg[i] >= 3 and deg[j] >= 3:
            deg[i] -= 1
            deg[j] -= 1
        else:
            kept.append((S[i], S[j]))
    return kept

def solve_slice(n, m, d0, hn_edges, min_deg=0, triangle_free=False, all_subs6=None):
    t0 = time.perf_counter()
    R = list(range(d0 + 1, n))
    N0 = list(range(1, d0 + 1))
    fixed_edges = set((0, u) for u in N0)
    for u, v in hn_edges:
        fixed_edges.add((min(u, v), max(u, v)))

    deg_fixed = [0] * n
    for u, v in fixed_edges:
        deg_fixed[u] += 1
        deg_fixed[v] += 1
    if any(deg_fixed[u] > d0 for u in range(n)):
        return False, 0, time.perf_counter() - t0, None

    need_rem_edges = m - len(fixed_edges)
    if need_rem_edges < 0:
        return False, 0, time.perf_counter() - t0, None

    var_map = {}
    inv_var = {}
    nxt_v = 1
    all_free_vars = []
    for u in N0:
        for w in R:
            var_map[(u, w)] = nxt_v
            inv_var[nxt_v] = (u, w)
            all_free_vars.append(nxt_v)
            nxt_v += 1
    for i in range(len(R)):
        for j in range(i + 1, len(R)):
            u, w = R[i], R[j]
            var_map[(u, w)] = nxt_v
            inv_var[nxt_v] = (u, w)
            all_free_vars.append(nxt_v)
            nxt_v += 1

    if need_rem_edges > len(all_free_vars):
        return False, 0, time.perf_counter() - t0, None

    top_id = nxt_v - 1
    def get_var(u, v):
        if u > v:
            u, v = v, u
        return var_map.get((u, v), 0)

    solver = Cadical195()

    if need_rem_edges > 0:
        cnf = CardEnc.atleast(lits=all_free_vars, bound=need_rem_edges, top_id=top_id, encoding=EncType.totalizer)
        top_id = cnf.nv
        for cl in cnf.clauses:
            solver.add_clause(cl)

    for u in range(1, n):
        inc = [get_var(u, v) for v in range(1, n) if v != u and get_var(u, v)]
        rem_max = d0 - deg_fixed[u]
        rem_min = max(0, min_deg - deg_fixed[u])
        if rem_min > len(inc) or rem_max < 0:
            solver.delete()
            return False, 0, time.perf_counter() - t0, None
        if rem_max < len(inc):
            cnf = CardEnc.atmost(lits=inc, bound=rem_max, top_id=top_id, encoding=EncType.seqcounter)
            top_id = cnf.nv
            for cl in cnf.clauses:
                solver.add_clause(cl)
        if rem_min > 0:
            cnf = CardEnc.atleast(lits=inc, bound=rem_min, top_id=top_id, encoding=EncType.seqcounter)
            top_id = cnf.nv
            for cl in cnf.clauses:
                solver.add_clause(cl)

    if d0 >= 4:
        for w in R:
            lits = [get_var(u, w) for u in N0]
            cnf = CardEnc.atmost(lits=lits, bound=3, top_id=top_id, encoding=EncType.seqcounter)
            top_id = cnf.nv
            for cl in cnf.clauses:
                solver.add_clause(cl)

    if d0 >= 4 and len(hn_edges) > 0:
        deg_in_14 = {u: 0 for u in (1, 2, 3, 4)}
        for u, v in hn_edges:
            if u in deg_in_14: deg_in_14[u] += 1
            if v in deg_in_14: deg_in_14[v] += 1
        if all(deg_in_14[u] >= 1 for u in (1, 2, 3, 4)):
            for w in R:
                lits = [get_var(u, w) for u in (1, 2, 3, 4)]
                for a, b in combinations(lits, 2):
                    solver.add_clause([-a, -b])

    if triangle_free:
        for x, y, z in combinations(R, 3):
            solver.add_clause([-get_var(x, y), -get_var(y, z), -get_var(x, z)])
        for u in N0:
            for x, y in combinations(R, 2):
                solver.add_clause([-get_var(u, x), -get_var(u, y), -get_var(x, y)])
    elif hn_edges:
        for x, y, z in combinations(R, 3):
            solver.add_clause([-get_var(x, y), -get_var(y, z), -get_var(x, z)])
        for u in N0:
            if any(u != a and u != b for a, b in hn_edges):
                for x, y in combinations(R, 2):
                    solver.add_clause([-get_var(u, x), -get_var(u, y), -get_var(x, y)])
        for u, v in hn_edges:
            if any(u != a and u != b and v != a and v != b for a, b in hn_edges):
                for x in R:
                    solver.add_clause([-get_var(u, x), -get_var(v, x)])

    for idx in range(len(R) - 1):
        w1, w2 = R[idx], R[idx + 1]
        prev_eq = None
        for bit_i, u in enumerate(N0):
            a = get_var(u, w1)
            b = get_var(u, w2)
            if prev_eq is None:
                solver.add_clause([a, -b])
            else:
                solver.add_clause([-prev_eq, a, -b])
            if bit_i < len(N0) - 1:
                top_id += 1
                eq_cur = top_id
                if prev_eq is None:
                    solver.add_clause([a, b, eq_cur])
                    solver.add_clause([-a, -b, eq_cur])
                else:
                    solver.add_clause([-prev_eq, a, b, eq_cur])
                    solver.add_clause([-prev_eq, -a, -b, eq_cur])
                prev_eq = eq_cur

    if all_subs6 is None:
        all_subs6 = [(S, sum(1 << v for v in S)) for S in combinations(range(n), 6)]

    cuts = 0
    while True:
        if not solver.solve():
            dt = time.perf_counter() - t0
            solver.delete()
            return False, cuts, dt, None
        model = solver.get_model()
        adj = [0] * n
        for u, v in fixed_edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        for vid in all_free_vars:
            if model[vid - 1] > 0:
                u, v = inv_var[vid]
                adj[u] |= 1 << v
                adj[v] |= 1 << u

        added = 0
        for S, sm in all_subs6:
            ok = False
            for v in S:
                if (adj[v] & sm).bit_count() <= 1:
                    ok = True
                    break
            if not ok:
                min_edges = find_minimal_f4_in_subset(adj, S)
                cl = [-get_var(u, v) for u, v in min_edges if get_var(u, v)]
                solver.add_clause(cl)
                added += 1
                cuts += 1
                if added >= 64:
                    break
        if added == 0:
            dt = time.perf_counter() - t0
            edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
            solver.delete()
            return True, cuts, dt, edges

def check_graph_exact(n, edges, triangle_free=False):
    adj = [0] * n
    for u, v in edges:
        if not (0 <= u < v < n):
            raise RuntimeError(f"Invalid edge {(u,v)}")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    if triangle_free:
        for a, b, c in combinations(range(n), 3):
            if ((adj[a] >> b) & 1) and ((adj[b] >> c) & 1) and ((adj[a] >> c) & 1):
                raise RuntimeError(f"Triangle found in tf witness: {(a,b,c)}")
    for S in combinations(range(n), 6):
        sm = sum(1 << v for v in S)
        if all((adj[v] & sm).bit_count() >= 2 for v in S):
            raise RuntimeError(f"F4 violation on {S}")
    return True

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "d6_14"
    templates4 = get_4v_templates()
    if mode == "d5_pos":
        subs6 = [(S, sum(1 << v for v in S)) for S in combinations(range(15), 6)]
        t_all = time.perf_counter()
        for idx, hn in enumerate(templates4):
            if not hn:
                continue
            sat, cuts, dt, edges = solve_slice(15, 26, 5, hn, min_deg=2, triangle_free=False, all_subs6=subs6)
            print(f"T{idx:02d} e0={len(hn)} -> {'SAT' if sat else 'UNSAT'} cuts={cuts} dt={dt:.3f}s", flush=True)
            if sat:
                return 1
        print(f"ALL 10 d0=5 e0>=1 TEMPLATES UNSAT! total_dt={time.perf_counter()-t_all:.3f}s", flush=True)
    elif mode == "d6_14":
        subs6 = [(S, sum(1 << v for v in S)) for S in combinations(range(15), 6)]
        t_all = time.perf_counter()
        for d0 in range(6, 15):
            t_d = time.perf_counter()
            tlist = get_nh_templates(d0, templates4)
            tot_cuts = 0
            for hn in tlist:
                sat, cuts, dt, edges = solve_slice(15, 26, d0, hn, min_deg=2, triangle_free=False, all_subs6=subs6)
                tot_cuts += cuts
                if sat:
                    return 1
            print(f"n=15 m=26 d0={d0:2d} ({len(tlist):2d} templates) -> UNSAT cuts={tot_cuts} dt={time.perf_counter()-t_d:.3f}s", flush=True)
        print(f"ALL d0=6..14 UNSAT! total_dt={time.perf_counter()-t_all:.3f}s", flush=True)
    elif mode == "exact_n6_14":
        t_all = time.perf_counter()
        g_val = {1: 0, 2: 1, 3: 3, 4: 6, 5: 10}
        for n in range(6, 15):
            tn = time.perf_counter()
            subs6 = [(S, sum(1 << v for v in S)) for S in combinations(range(n), 6)]
            m = g_val[n - 1] + 1
            best = g_val[n - 1]
            while True:
                min_deg = max(0, m - g_val[n - 1])
                min_d0 = max(min_deg, (2 * m + n - 1) // n)
                found = False
                for d0 in range(min_d0, n):
                    for hn in get_nh_templates(d0, templates4):
                        sat, cuts, dt, edges = solve_slice(n, m, d0, hn, min_deg=min_deg, triangle_free=False, all_subs6=subs6)
                        if sat:
                            check_graph_exact(n, edges, triangle_free=False)
                            found = True
                            best = m
                            break
                    if found:
                        break
                if found:
                    m += 1
                else:
                    break
            g_val[n] = best
            f_val = n * (n - 1) // 2 - best
            print(f"n={n:2d}: g={best:2d} f={f_val:2d} dt={time.perf_counter()-tn:.3f}s", flush=True)
        print(f"g(1..14,4)={[g_val[i] for i in range(1,15)]}", flush=True)
        print(f"f(6..14,4)={[i*(i-1)//2 - g_val[i] for i in range(6,15)]}", flush=True)
        print(f"total_dt={time.perf_counter()-t_all:.3f}s", flush=True)
    elif mode == "gtf_0_14":
        t_all = time.perf_counter()
        gtf = {0: 0, 1: 0, 2: 1, 3: 2, 4: 4, 5: 6}
        for n in range(6, 15):
            tn = time.perf_counter()
            subs6 = [(S, sum(1 << v for v in S)) for S in combinations(range(n), 6)]
            m = gtf[n - 1] + 1
            best = gtf[n - 1]
            while True:
                min_deg = max(0, m - gtf[n - 1])
                min_d0 = max(min_deg, (2 * m + n - 1) // n)
                found = False
                for d0 in range(min_d0, n):
                    sat, cuts, dt, edges = solve_slice(n, m, d0, [], min_deg=min_deg, triangle_free=True, all_subs6=subs6)
                    if sat:
                        check_graph_exact(n, edges, triangle_free=True)
                        found = True
                        best = m
                        break
                if found:
                    m += 1
                else:
                    break
            gtf[n] = best
            print(f"tf n={n:2d}: g_tf={best:2d} dt={time.perf_counter()-tn:.3f}s", flush=True)
        print(f"g_tf(0..14)={[gtf[i] for i in range(15)]}", flush=True)
        print(f"total_dt={time.perf_counter()-t_all:.3f}s", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
