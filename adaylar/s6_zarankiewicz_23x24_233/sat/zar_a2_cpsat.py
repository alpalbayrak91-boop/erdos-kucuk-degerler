#!/usr/bin/python3
"""z(23,24;3,3) <= 233: the remaining cases a = 2 (two 9-rows), b in {9,10}, after the structural reduction.

Setting. M is a 23x24 0/1 matrix of weight 234 without a 3x3 all-ones submatrix. Inputs taken from the paper /
referee report (all independently reproduced there): r_i >= 9, c_j >= 9, the zero block M[R9 x C9] = 0,
two rows share <= 5 columns of degree >= 10 (and <= 6 columns in all, 6 only if all are 9-columns), and the
computational lemmas R1, R2, T1, T2, T3.

Reduction used here (a = 2, rows 0 and 1 are the 9-rows, supports P0, P1 inside X = non-9 columns):
 * T3 with a = 2: a column of degree >= 11 meets at most 9 high rows and at most 2 nine-rows, so it has degree
   exactly 11, contains both 9-rows (it lies in U = P0 n P1), and its nine high rows all have degree 10.
 * column excess: sum_{j in X} (c_j - 10) = b - 6, so there are exactly b-6 eleven-columns, all in U, and every
   other column of X has degree exactly 10.
 * capacity of U: sum_{j in U} c_j <= 2|U| + 42 gives |U| <= 4 for b = 9, 10 and kills b = 11 (|U| = 5 forced).
 * row excess: the 21 high rows have total degree 216, i.e. excess 6 over degree 10.
 * R1: a row of degree >= 11 meets at most 5 columns of X, and it meets no 11-column.
 * T1: in every 9-column the rows it contains have sum (r_i - 9) <= 13, i.e. the long rows in it have total
   (r_i - 10) <= 4.  T2: same for 10-columns with bound 12, i.e. total long excess <= 3.
 * R2: a high row with >= 5 ones in X has sum over those columns of (c_j - 9) <= 8.

This script enumerates the admissible (b, |U|, long-row profile) cases and decides each one with CP-SAT on the
full 23x24 matrix (K33-freeness on all row triples). It is a decision aid; certificates come separately.
usage: zar_a2.py [time_per_case] [workers] [case_filter]
"""
import sys, time, itertools, json
from ortools.sat.python import cp_model

TL = float(sys.argv[1]) if len(sys.argv) > 1 else 600
WK = int(sys.argv[2]) if len(sys.argv) > 2 else 4
FILT = sys.argv[3] if len(sys.argv) > 3 else ''


def lex_leq(m, A, B):
    """A <=lex B for equal-length lists of BoolVars/ints (A, B may contain Python ints)."""
    n = len(A)
    eq = m.NewBoolVar('')          # prefix equal so far
    m.Add(eq == 1)
    for i in range(n):
        a, b = A[i], B[i]
        # if prefix equal then a <= b
        m.Add(a <= b).OnlyEnforceIf(eq)
        neq = m.NewBoolVar('')
        # neq true iff prefix equal and a == b
        m.Add(a == b).OnlyEnforceIf(neq)
        m.AddImplication(neq, eq)
        # if eq and a == b then neq:  not eq or a != b or neq  -> use: eq and not neq => a < b
        m.Add(a + 1 <= b).OnlyEnforceIf([eq, neq.Not()])
        eq = neq


def solve_case(b, k, profile, label):
    """b nine-columns, |U| = k, profile = tuple of long-row degrees (rest of the 21 high rows have degree 10)."""
    R, C = 23, 24
    nX = 24 - b
    n11 = b - 6
    # column classes (indices)
    C9 = list(range(b))
    U11 = list(range(b, b + n11))                       # eleven-columns, in U
    U10 = list(range(b + n11, b + k))                   # ten-columns in U (k - n11 of them)
    A0 = list(range(b + k, b + k + (9 - k)))            # P0 \ U
    A1 = list(range(b + k + (9 - k), b + k + 2 * (9 - k)))
    Y = list(range(b + k + 2 * (9 - k), 24))            # X columns outside P0 u P1
    assert len(C9) + len(U11) + len(U10) + len(A0) + len(A1) + len(Y) == 24 and len(Y) >= 0
    cdeg = [9] * b + [11] * n11 + [10] * (24 - b - n11)
    assert sum(cdeg) == 234
    rdeg = [9, 9] + list(profile) + [10] * (21 - len(profile))
    assert sum(rdeg) == 234, sum(rdeg)
    X = set(range(b, 24))
    m = cp_model.CpModel()
    x = [[None] * C for _ in range(R)]
    for j in range(C):
        x[0][j] = 1 if (j in U11 or j in U10 or j in A0) else 0
        x[1][j] = 1 if (j in U11 or j in U10 or j in A1) else 0
    for i in range(2, R):
        for j in range(C):
            x[i][j] = m.NewBoolVar(f'x{i}_{j}')
    long_rows = [i for i in range(2, R) if rdeg[i] >= 11]
    for i in range(2, R):
        m.Add(sum(x[i]) == rdeg[i])
    for j in range(C):
        m.Add(sum(x[i][j] for i in range(R)) == cdeg[j])
    for i in long_rows:
        for j in U11:
            m.Add(x[i][j] == 0)                         # T3: high rows of an 11-column have degree 10
        m.Add(sum(x[i][j] for j in X) <= 5)             # R1
    for j in C9:                                        # T1
        m.Add(sum((rdeg[i] - 10) * x[i][j] for i in long_rows) <= 4)
    import os
    for j in (range(b, 24) if not os.environ.get('NO_T2') else []):   # T2 (optional; not used in the paper)
        if cdeg[j] == 10:
            h = 10 - (x[0][j] + x[1][j])                # number of high rows in the column (8, 9 or 10)
            m.Add(sum((rdeg[i] - 10) * x[i][j] for i in long_rows) <= 12 - h)
    for i in range(2, R):                               # R2
        ge5 = m.NewBoolVar('')
        sX = sum(x[i][j] for j in X)
        m.Add(sX >= 5).OnlyEnforceIf(ge5)
        m.Add(sX <= 4).OnlyEnforceIf(ge5.Not())
        m.Add(sum((cdeg[j] - 9) * x[i][j] for j in X) <= 8).OnlyEnforceIf(ge5)
    # pair products
    p = {}
    def prod(i1, i2, j):
        a, bb = x[i1][j], x[i2][j]
        if isinstance(a, int) and isinstance(bb, int):
            return a * bb
        if isinstance(a, int):
            return bb if a else 0
        if isinstance(bb, int):
            return a if bb else 0
        key = (i1, i2, j)
        if key not in p:
            v = m.NewBoolVar('')
            m.AddBoolAnd([a, bb]).OnlyEnforceIf(v)
            m.AddBoolOr([a.Not(), bb.Not(), v])
            p[key] = v
        return p[key]
    for i1 in range(R):
        for i2 in range(i1 + 1, R):
            pr = [prod(i1, i2, j) for j in range(C)]
            if i1 == 0 and i2 == 1:
                continue
            # capacity: sum over common columns of (c_j - 2) <= 42
            m.Add(sum((cdeg[j] - 2) * pr[j] for j in range(C)) <= 42)
            for i3 in range(i2 + 1, R):
                terms = []
                for j in range(C):
                    q = pr[j]; c3 = x[i3][j]
                    if isinstance(q, int) and q == 0:
                        continue
                    if isinstance(c3, int) and c3 == 0:
                        continue
                    if isinstance(q, int) and isinstance(c3, int):
                        terms.append(1); continue
                    if isinstance(q, int):
                        terms.append(c3); continue
                    if isinstance(c3, int):
                        terms.append(q); continue
                    t = m.NewBoolVar('')
                    m.AddBoolOr([q.Not(), c3.Not(), t])
                    terms.append(t)
                if terms:
                    m.Add(sum(terms) <= 2)
    # column-pair capacity: common rows T satisfy sum (r_i - 2) <= 44
    # symmetry breaking: double lex inside classes
    def col(j):
        return [x[i][j] for i in range(2, R)]
    for cls in (C9, U11, U10, A0, A1, Y):
        for a_, b_ in zip(cls, cls[1:]):
            lex_leq(m, col(a_), col(b_))
    groups = {}
    for i in range(2, R):
        groups.setdefault(rdeg[i], []).append(i)
    for g in groups.values():
        for a_, b_ in zip(g, g[1:]):
            lex_leq(m, x[a_], x[b_])
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = TL
    s.parameters.num_search_workers = WK
    t0 = time.time()
    st = s.Solve(m)
    name = s.StatusName(st)
    print(f'{label}: b={b} |U|={k} profile={profile} -> {name} ({time.time()-t0:.0f}s, conflicts={s.NumConflicts()})', flush=True)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        M = [[int(x[i][j] if isinstance(x[i][j], int) else s.Value(x[i][j])) for j in range(C)] for i in range(R)]
        json.dump(M, open(f'zar_a2_SAT_{label}.json', 'w'))
        print('   !!! SAT: matrix saved', flush=True)
    return name


if __name__ == '__main__':
    cases = []
    for b in (9, 10):
        for k in (3, 4, 5):
            if k < b - 6 or 18 - k > 24 - b:
                continue
            # capacity of U: 10k + (b-6) <= 2k + 42
            if 10 * k + (b - 6) > 2 * k + 42:
                continue
            for prof in [(11,) * 6, (12, 11, 11, 11, 11), (12, 12, 11, 11), (13, 11, 11, 11), (12, 12, 12), (13, 12, 11), (14, 11, 11), (13, 13), (14, 12), (15, 11), (16,)]:
                # T1 counting filter: sum over long rows e(e+5) <= 4b
                if sum((d - 10) * (d - 10 + 5) for d in prof) > 4 * b:
                    continue
                cases.append((b, k, prof))
    print('cases:', cases, flush=True)
    res = {}
    for (b, k, prof) in cases:
        label = f'b{b}_k{k}_' + '-'.join(map(str, prof))
        if FILT and FILT not in label:
            continue
        res[label] = solve_case(b, k, prof, label)
    print(json.dumps(res, indent=1))
