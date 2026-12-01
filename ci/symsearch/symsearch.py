#!/usr/bin/python3
"""Maximum-weight K33-free m x n 0/1 matrices invariant under a cyclic group Z/p acting on rows and columns.

Rows:   (m - fr)/p orbits of size p, then fr fixed rows.   Columns: (n - fc)/p orbits of size p, then fc fixed columns.
The generator maps row (a, x) -> (a, x+1) and column (b, y) -> (b, y+1).  A matrix is invariant iff the entry depends
only on the orbit of the cell; one Boolean variable per cell orbit.  K33-freeness: for every triple of rows (one
representative per group orbit of row triples) and every triple of columns, not all nine cells are 1.
Exact optimisation with CP-SAT; the result is re-checked by brute force on the explicit matrix.

usage: symsearch.py m n p fr fc [time_limit] [workers] [lower_bound]
"""
import sys, itertools, time
from ortools.sat.python import cp_model


def cell_orbits(m, n, p, fr, fc):
    A, B = (m - fr) // p, (n - fc) // p
    assert A * p + fr == m and B * p + fc == n
    def rperm(i):
        if i >= A * p: return i
        a, x = divmod(i, p); return a * p + (x + 1) % p
    def cperm(j):
        if j >= B * p: return j
        b, y = divmod(j, p); return b * p + (y + 1) % p
    var = {}
    sizes = []
    for i in range(m):
        for j in range(n):
            if (i, j) in var: continue
            vid = len(sizes); cnt = 0
            a, b = i, j
            while (a, b) not in var:
                var[(a, b)] = vid; cnt += 1
                a, b = rperm(a), cperm(b)
            sizes.append(cnt)
    return var, sizes, rperm


def row_triple_reps(m, rperm):
    seen = set(); reps = []
    for t in itertools.combinations(range(m), 3):
        if t in seen: continue
        reps.append(t)
        u = t
        while True:
            u = tuple(sorted(rperm(x) for x in u))
            if u in seen: break
            seen.add(u)
        seen.add(t)
    return reps


def k33_free(M):
    rows = [int(''.join(map(str, r)), 2) for r in M]
    return all(bin(a & b & c).count('1') <= 2 for a, b, c in itertools.combinations(rows, 3))


def solve(m, n, p, fr, fc, tl=600, workers=4, lb=0, log=False):
    var, sizes, rperm = cell_orbits(m, n, p, fr, fc)
    reps = row_triple_reps(m, rperm)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f'v{i}') for i in range(len(sizes))]
    clauses = set()
    for (r1, r2, r3) in reps:
        rowvars = [[var[(r, j)] for j in range(n)] for r in (r1, r2, r3)]
        for cols in itertools.combinations(range(n), 3):
            s = frozenset(rv[c] for rv in rowvars for c in cols)
            clauses.add(s)
    # drop clauses that are supersets of smaller ones is unnecessary; add all
    for s in clauses:
        model.AddBoolOr([x[v].Not() for v in s])
    obj = sum(sizes[i] * x[i] for i in range(len(sizes)))
    if lb: model.Add(obj >= lb)
    model.Maximize(obj)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = tl
    s.parameters.num_search_workers = workers
    s.parameters.log_search_progress = log
    t0 = time.time()
    st = s.Solve(model)
    name = s.StatusName(st)
    res = {'m': m, 'n': n, 'p': p, 'fr': fr, 'fc': fc, 'vars': len(sizes), 'clauses': len(clauses), 'status': name,
           'time': round(time.time() - t0, 1)}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        M = [[int(s.Value(x[var[(i, j)]])) for j in range(n)] for i in range(m)]
        w = sum(map(sum, M))
        assert k33_free(M), 'brute-force check failed'
        res.update(weight=w, bound=int(s.BestObjectiveBound()), matrix=[''.join(map(str, r)) for r in M])
    return res


if __name__ == '__main__':
    m, n, p, fr, fc = map(int, sys.argv[1:6])
    tl = float(sys.argv[6]) if len(sys.argv) > 6 else 600
    wk = int(sys.argv[7]) if len(sys.argv) > 7 else 4
    lb = int(sys.argv[8]) if len(sys.argv) > 8 else 0
    r = solve(m, n, p, fr, fc, tl, wk, lb)
    mat = r.pop('matrix', None)
    print(r, flush=True)
    if mat:
        print('\n'.join(mat), flush=True)
