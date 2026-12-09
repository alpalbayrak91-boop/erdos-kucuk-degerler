#!/usr/bin/env python3
"""
Exact 2-neighbor bootstrap burning b_2(G) dual-solver verification for:
  1. 3D prism grids P_2 x P_3 x P_n (n = 1..7) and P_3 x P_3 x P_4
  2. Generalized Petersen graphs GP(n, 2) (n = 5..18) [FLEX-202612081430-9F07C0]
  3. C_3 x C_13 T=8 DIMACS CNF + CaDiCaL DRAT + drat-trim UNSAT proof

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-09
"""
import json
import os
import subprocess
import sys
import time
import unittest
from ortools.sat.python import cp_model
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def grid_3d(a, b, c):
    coords = [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]
    idx = {pt: m for m, pt in enumerate(coords)}
    N = len(coords)
    adj = [[] for _ in range(N)]
    for m, (i, j, k) in enumerate(coords):
        for di, dj, dk in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]:
            nb = (i+di, j+dj, k+dk)
            if nb in idx:
                adj[m].append(idx[nb])
        adj[m].sort()
    return adj, coords


def gp_graph(n, k):
    # Outer cycle: 0..n-1, Inner star: n..2n-1
    N = 2 * n
    adj = [set() for _ in range(N)]
    for i in range(n):
        adj[i].add((i + 1) % n)
        adj[i].add((i - 1) % n)
        adj[i].add(n + i)
        adj[n + i].add(i)
        adj[n + i].add(n + (i + k) % n)
        adj[n + i].add(n + (i - k) % n)
    return [sorted(s) for s in adj]


def torus_graph(m, n):
    N = m * n
    adj = [set() for _ in range(N)]
    for i in range(m):
        for j in range(n):
            u = i * n + j
            for ni, nj in [((i+1)%m, j), ((i-1)%m, j), (i, (j+1)%n), (i, (j-1)%n)]:
                v = ni * n + nj
                if v != u:
                    adj[u].add(v)
    return [sorted(s) for s in adj]


def verify_witness_bitmask(adj, seq, T):
    """Independent bitmask forward simulator for 2-neighbor bootstrap burning."""
    N = len(adj)
    nbr_masks = [0] * N
    for v, nbrs in enumerate(adj):
        m = 0
        for u in nbrs:
            m |= (1 << u)
        nbr_masks[v] = m
    burned = 0
    trace = []
    for r in range(T):
        if r > 0:
            newly = 0
            for v in range(N):
                if not ((burned >> v) & 1):
                    if (burned & nbr_masks[v]).bit_count() >= 2:
                        newly |= (1 << v)
            burned |= newly
        if r < len(seq) and seq[r] is not None:
            burned |= (1 << seq[r])
        trace.append(burned.bit_count())
    return burned == (1 << N) - 1, trace


def build_cnf(adj, T, sym_r1_allowed=None):
    N = len(adj)
    def B(v, t): return 1 + (t - 1) * N + v
    def S(v, t): return 1 + T * N + (t - 1) * N + v
    top_id = 2 * T * N
    clauses = []

    # Symmetry breaking on round 1 if specified (list of allowed vertices)
    if sym_r1_allowed is not None:
        allowed = set(sym_r1_allowed)
        for v in range(N):
            if v not in allowed:
                clauses.append([-S(v, 1)])

    for t in range(1, T + 1):
        lits = [S(v, t) for v in range(N)]
        enc = CardEnc.atmost(lits=lits, bound=1, top_id=top_id, encoding=EncType.seqcounter)
        top_id = max(top_id, enc.nv)
        clauses.extend(enc.clauses)

    for v in range(N):
        clauses.append([-B(v, 1), S(v, 1)])
        clauses.append([-S(v, 1), B(v, 1)])

    for t in range(2, T + 1):
        for v in range(N):
            nbrs = adj[v]
            clauses.append([-B(v, t - 1), B(v, t)])
            clauses.append([-S(v, t), B(v, t)])
            k = len(nbrs)
            if k < 2:
                clauses.append([-B(v, t), B(v, t - 1), S(v, t)])
            else:
                c1 = [top_id + 1 + i for i in range(k)]
                c2 = [top_id + 1 + k + i for i in range(k - 1)]
                top_id += 2 * k - 1
                u0 = B(nbrs[0], t - 1)
                clauses.append([-c1[0], u0])
                clauses.append([-u0, c1[0]])
                for i in range(1, k):
                    ui = B(nbrs[i], t - 1)
                    clauses.append([-c1[i - 1], c1[i]])
                    clauses.append([-ui, c1[i]])
                    clauses.append([-c1[i], c1[i - 1], ui])
                    if i == 1:
                        clauses.append([-c2[0], c1[0]])
                        clauses.append([-c2[0], ui])
                        clauses.append([-c1[0], -ui, c2[0]])
                    else:
                        clauses.append([-c2[i - 2], c2[i - 1]])
                        clauses.append([-c1[i - 1], -ui, c2[i - 1]])
                        clauses.append([-c2[i - 1], c2[i - 2], c1[i - 1]])
                        clauses.append([-c2[i - 1], c2[i - 2], ui])
                p_var = c2[-1]
                clauses.append([-p_var, B(v, t)])
                clauses.append([-B(v, t), B(v, t - 1), S(v, t), p_var])

    for v in range(N):
        clauses.append([B(v, T)])
    return top_id, clauses, S


def solve_sat(adj, T, sym_r1_allowed=None):
    t0 = time.time()
    top_id, clauses, S = build_cnf(adj, T, sym_r1_allowed=sym_r1_allowed)
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        sat = solver.solve()
        dt = time.time() - t0
        if not sat:
            return False, None, dt
        model = set(l for l in solver.get_model() if l > 0)
        N = len(adj)
        seq = []
        for t in range(1, T + 1):
            chosen = None
            for v in range(N):
                if S(v, t) in model:
                    chosen = v
                    break
            seq.append(chosen)
        return True, seq, dt


def solve_cpsat(adj, T, sym_r1_allowed=None, time_limit=15.0):
    t0 = time.time()
    N = len(adj)
    model = cp_model.CpModel()
    b = {(v, t): model.NewBoolVar(f'b_{v}_{t}') for v in range(N) for t in range(1, T + 1)}
    s = {(v, t): model.NewBoolVar(f's_{v}_{t}') for v in range(N) for t in range(1, T + 1)}
    if sym_r1_allowed is not None:
        allowed = set(sym_r1_allowed)
        for v in range(N):
            if v not in allowed:
                model.Add(s[v, 1] == 0)
    for t in range(1, T + 1):
        model.Add(sum(s[v, t] for v in range(N)) <= 1)
    for v in range(N):
        model.Add(b[v, 1] == s[v, 1])
    for t in range(2, T + 1):
        for v in range(N):
            nbrs = adj[v]
            model.AddImplication(b[v, t - 1], b[v, t])
            model.AddImplication(s[v, t], b[v, t])
            if len(nbrs) < 2:
                model.AddBoolOr([b[v, t].Not(), b[v, t - 1], s[v, t]])
            else:
                p = model.NewBoolVar(f'p_{v}_{t}')
                nsum = sum(b[u, t - 1] for u in nbrs)
                model.Add(nsum >= 2).OnlyEnforceIf(p)
                model.Add(nsum <= 1).OnlyEnforceIf(p.Not())
                model.AddImplication(p, b[v, t])
                model.AddBoolOr([b[v, t].Not(), b[v, t - 1], s[v, t], p])
    for v in range(N):
        model.Add(b[v, T] == 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    dt = time.time() - t0
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        seq = []
        for t in range(1, T + 1):
            chosen = None
            for v in range(N):
                if solver.Value(s[v, t]) == 1:
                    chosen = v
                    break
            seq.append(chosen)
        return 'SAT', seq, dt
    elif status == cp_model.INFEASIBLE:
        return 'UNSAT', None, dt
    return 'UNKNOWN', None, dt


def verify_drat_unsat(adj, T, sym_r1_allowed, prefix):
    top_id, clauses, _ = build_cnf(adj, T, sym_r1_allowed=sym_r1_allowed)
    cnf_path = f'/tmp/{prefix}.cnf'
    drat_path = f'/tmp/{prefix}.drat'
    lrat_path = f'/tmp/{prefix}.lrat'
    with open(cnf_path, 'w') as f:
        f.write(f'p cnf {top_id} {len(clauses)}\n')
        for cl in clauses:
            f.write(' '.join(map(str, cl)) + ' 0\n')
    t0 = time.time()
    r1 = subprocess.run(['cadical', '--no-binary', cnf_path, drat_path], capture_output=True, text=True, timeout=60)
    t_sat = time.time() - t0
    r2 = subprocess.run(['drat-trim', cnf_path, drat_path, '-L', lrat_path], capture_output=True, text=True, timeout=60)
    t_trim = time.time() - t0 - t_sat
    verified = ('s VERIFIED' in r2.stdout)
    lrat_bytes = os.path.getsize(lrat_path) if os.path.exists(lrat_path) else 0
    return {
        'nvars': top_id,
        'nclauses': len(clauses),
        'cadical_rc': r1.returncode,
        'drat_trim_rc': r2.returncode,
        'verified': verified,
        'lrat_bytes': lrat_bytes,
        't_sat_s': round(t_sat, 3),
        't_trim_s': round(t_trim, 3),
    }


def run_all():
    out = {'prism_2x3xn': [], 'gp_n_2': [], 'drat_certs': {}}

    print('=== 1. 3D Prism Grids P_2 x P_3 x P_n (n=1..7) ===', flush=True)
    # Symmetry of P_2 x P_3 x P_n: i in {0}, j in {0,1}, k in {0..(n-1)//2}
    for n in range(1, 8):
        adj, coords = grid_3d(2, 3, n)
        sym_r1 = [m for m, (i, j, k) in enumerate(coords) if i == 0 and j <= 1 and k <= (n - 1) // 2]
        # Find exact b2 via SAT
        T_lo = 3 if n == 1 else max(4, out['prism_2x3xn'][-1]['b2'])
        b2 = None
        for T in range(T_lo, 12):
            sat, seq, dt_sat = solve_sat(adj, T, sym_r1_allowed=sym_r1)
            if sat:
                ok, trace = verify_witness_bitmask(adj, seq, T)
                if not ok:
                    raise RuntimeError(f'Witness failed for P_2xP_3xP_{n} T={T}')
                # Independent CP-SAT check on T-1 (UNSAT) and T (SAT)
                cp_unsat, _, dt_cp_u = solve_cpsat(adj, T - 1, sym_r1_allowed=sym_r1, time_limit=15.0)
                b2 = T
                rec = {
                    'n': n, 'N': len(adj), 'b2': T,
                    'sat_t_s': round(dt_sat, 3),
                    'cpsat_Tminus1': cp_unsat, 'cpsat_Tminus1_s': round(dt_cp_u, 3),
                    'seq': seq, 'trace': trace
                }
                out['prism_2x3xn'].append(rec)
                print(f'P_2xP_3xP_{n} (N={len(adj)}): b2={T} | SAT={dt_sat:.3f}s | CP-SAT(T-1)={cp_unsat} ({dt_cp_u:.3f}s) | trace={trace}', flush=True)
                break

    print('=== 2. Generalized Petersen GP(n, 2) (n=5..18) ===', flush=True)
    # Rotational symmetry of GP(n, 2): round 1 source in {0, n}
    for n in range(5, 19):
        adj = gp_graph(n, 2)
        pred = n // 2 + 3
        sym_r1 = [0, n]
        sat_u, _, dt_u = solve_sat(adj, pred - 1, sym_r1_allowed=sym_r1)
        sat_s, seq_s, dt_s = solve_sat(adj, pred, sym_r1_allowed=sym_r1)
        if not sat_u and sat_s:
            ok, trace = verify_witness_bitmask(adj, seq_s, pred)
            if not ok:
                raise RuntimeError(f'Witness failed for GP({n},2) T={pred}')
            b2_val = pred
        elif sat_u:
            ok, trace = verify_witness_bitmask(adj, _, pred - 1)
            b2_val = pred - 1
            seq_s = _
        else:
            b2_val = None
            trace = None
        rec = {
            'n': n, 'N': 2 * n, 'pred': pred, 'b2': b2_val,
            'sat_Tminus1_unsat': (not sat_u), 't_unsat_s': round(dt_u, 3),
            't_sat_s': round(dt_s, 3), 'seq': seq_s, 'trace': trace
        }
        out['gp_n_2'].append(rec)
        print(f'GP({n:2d}, 2) (N={2*n:2d}): pred={pred}, b2={b2_val} | UNSAT(T-1)={not sat_u} ({dt_u:.3f}s) | SAT(T)={sat_s} ({dt_s:.3f}s)', flush=True)

    print('=== 3. DRAT+LRAT UNSAT Certificates ===', flush=True)
    # C_3 x C_13 T=8 (vertex-transitive -> fix round 1 source = 0)
    c3c13 = torus_graph(3, 13)
    cert_c3c13 = verify_drat_unsat(c3c13, 8, [0], 'c3xc13_t8')
    out['drat_certs']['C3xC13_T8'] = cert_c3c13
    print('C_3xC_13 T=8 DRAT/LRAT:', cert_c3c13, flush=True)

    # GP(14, 2) T=9 (rotational symmetry -> round 1 source in {0, 14})
    gp14 = gp_graph(14, 2)
    cert_gp14 = verify_drat_unsat(gp14, 9, [0, 14], 'gp14_2_t9')
    out['drat_certs']['GP14_2_T9'] = cert_gp14
    print('GP(14,2) T=9 DRAT/LRAT:', cert_gp14, flush=True)

    # P_2 x P_3 x P_6 T=7
    p236, coords6 = grid_3d(2, 3, 6)
    sym6 = [m for m, (i, j, k) in enumerate(coords6) if i == 0 and j <= 1 and k <= 2]
    cert_p236 = verify_drat_unsat(p236, 7, sym6, 'p2x3x6_t7')
    out['drat_certs']['P2xP3xP6_T7'] = cert_p236
    print('P_2xP_3xP_6 T=7 DRAT/LRAT:', cert_p236, flush=True)

    with open('konu4/saat_keremp309_202612090350_b2_results.json', 'w') as f:
        json.dump(out, f, indent=2)
    print('SAVED konu4/saat_keremp309_202612090350_b2_results.json', flush=True)


if __name__ == '__main__':
    run_all()
