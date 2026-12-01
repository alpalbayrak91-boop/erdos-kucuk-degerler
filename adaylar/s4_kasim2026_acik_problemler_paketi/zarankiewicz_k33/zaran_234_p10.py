#!/usr/bin/env python3
"""Test p=10 tot=89 le5 exclusion at weight 234 on 23x24, then test ALL surviving degree/incidence profiles via CP-SAT!"""
import sys, time
from pathlib import Path
from ortools.sat.python import cp_model

ROOT = Path('/home/alp/workspace/alplab-2026-frontier-math/sources/zaran_repo')
CACHE = Path('/home/alp/workspace/alplab-2026-frontier-math/zaran_cache')
sys.path.insert(0, str(ROOT / 'z21x23-k33'))
from verify_209 import projections, reject
from verify_parent_bound import compatible_groups

def main():
    fives = CACHE / 'fives'
    marks = CACHE / 'ten_points'
    borders = CACHE / 'borders'

    cfile = CACHE / 'proj_p10_b22_t89_f8_c22.txt'
    t0 = time.time()
    if cfile.exists():
        entries = cfile.read_bytes().splitlines()
    else:
        entries = projections(fives, marks, 10, 22, 89, 8, 22)
        cfile.write_bytes(b'\n'.join(entries) + b'\n')
    keep_p10_le5 = []
    for line in entries:
        blocks = tuple(map(int, line.split()))
        loads = [sum((b >> j) & 1 for b in blocks) for j in range(10)]
        if loads.count(8) <= 5:
            assert next(compatible_groups(blocks, 8), None) is None
            keep_p10_le5.append(line)
    print(f'[Row mark p=10 tot=89] raw={len(entries)} le5={len(keep_p10_le5)} ({time.time()-t0:.2f}s)', flush=True)

    t1 = time.time()
    p10_excluded = False
    try:
        reject(borders, ('inside', 10, 22, 14, 9, 22, 234, '--gain'), keep_p10_le5, len(keep_p10_le5), jobs=4)
        print(f'  *** w=234 p=10 le5: ALL {len(keep_p10_le5)} EXCLUDED! ({time.time()-t1:.2f}s) ***', flush=True)
        p10_excluded = True
    except Exception as ex:
        print(f'  w=234 p=10 le5: some completion survived ({ex}) ({time.time()-t1:.2f}s)', flush=True)

    # Now test degree-profile + 9-row/9-col + long-row/high-col incidence feasibility via OR-Tools CP-SAT!
    # Proved unconditionally so far at w=234 on 23x24:
    # 1. r_i >= 9 (i=0..22), sum r_i = 234; c_j >= 9 (j=0..23), sum c_j = 234.
    # 2. Lemma Z1 (from w=234 p=11 le5 excluded 389): Every row with r_i >= 11 meets AT MOST 5 high columns (c_j >= 10)!
    # 3. Lemma Z2 (2x2 deletion -> 21x22 of weight 202 > z(21,22)=201): Induced submatrix on (9-rows x 9-cols) is K_{2,2}-free!
    # 4. If p10_excluded is True: On ANY row i, NO 10-subset of supp(row i) can contain >= 5 high columns and have sum_{j in S}(c_j - 9) >= 9!
    #    Equivalently: if row i has r_i >= 10, let H_i be the high columns in row i.
    #    If |H_i| >= 5, pick the top min(10, |H_i|) heaviest columns + (10 - min(10, |H_i|)) nine-columns in row i:
    #    sum of top min(10, |H_i|) values of (c_j - 9) for j in H_i MUST BE <= 8!
    print(f'=== Testing 23x24 weight-234 degree profiles (p10_excluded={p10_excluded}) ===', flush=True)
    surviving_ab = []
    for a in range(0, 16): # number of 9-rows
        for b in range(6, 18): # number of 9-cols (b = 6 + E_col >= 6)
            # Quick CP-SAT feasibility check of a 23x24 K_{3,3}-free degree-constrained incidence skeleton?
            # Wait: let's check a necessary incidence + K_{3,3}-free submatrix model on (long rows + 9-rows) x (9-cols + high-cols)!
            m = cp_model.CpModel()
            r = [m.NewIntVar(9, 17, f'r_{i}') for i in range(23)]
            c = [m.NewIntVar(9, 17, f'c_{j}') for j in range(24)]
            for i in range(a): m.Add(r[i] == 9)
            for i in range(a, 23): m.Add(r[i] >= 10)
            for i in range(a, 22): m.Add(r[i] <= r[i+1])
            for j in range(b): m.Add(c[j] == 9)
            for j in range(b, 24): m.Add(c[j] >= 10)
            for j in range(b, 23): m.Add(c[j] <= c[j+1])
            m.Add(sum(r) == 234)
            m.Add(sum(c) == 234)

            # Binary matrix X[i][j]? No, full K_{3,3}-free SAT on 23x24 is hard, EXCEPT restricted to:
            # - K_{2,2}-free on [0..a-1] x [0..b-1] (9-rows x 9-cols)!
            # - Pairwise intersections of rows inside the b nine-columns (`[0..22] x [0..b-1]` is K_{3,3}-free!)
            # - Lemma Z1: for any row i with r[i] >= 11, sum_{j=b..23} X[i][j] <= 5!
            # - And if p10_excluded: for any row i with r[i] >= 10, if sum_{j=b..23} X[i][j] >= 5, then sum_{j=b..23} X[i][j]*(c[j]-9) <= 8 (when <=10 high cols, i.e. always if <=10)!
            X9 = [[m.NewBoolVar(f'x9_{i}_{j}') for j in range(b)] for i in range(23)]
            XH = [[m.NewBoolVar(f'xh_{i}_{j}') for j in range(24 - b)] for i in range(23)]
            for i in range(23):
                m.Add(sum(X9[i]) + sum(XH[i]) == r[i])
                is_long = m.NewBoolVar(f'lg_{i}')
                m.Add(r[i] >= 11).OnlyEnforceIf(is_long)
                m.Add(r[i] <= 10).OnlyEnforceIf(is_long.Not())
                m.Add(sum(XH[i]) <= 5).OnlyEnforceIf(is_long)
                if p10_excluded and i >= a:
                    ge5 = m.NewBoolVar(f'ge5_{i}')
                    m.Add(sum(XH[i]) >= 5).OnlyEnforceIf(ge5)
                    m.Add(sum(XH[i]) <= 4).OnlyEnforceIf(ge5.Not())
                    # Note: if sum(XH[i]) > 10, impossible since r[i]>=11 forces sum(XH[i])<=5, and r[i]==10 has sum(XH[i])<=10!
                    # So sum(XH[i]) is ALWAYS <= 10 for i >= a! Thus sum_{j in H_i} (c_j - 9) <= 8 is EXACT!
                    w_terms = []
                    for jh in range(24 - b):
                        wt = m.NewIntVar(0, 8, f'wt_{i}_{jh}')
                        m.Add(wt == c[b + jh] - 9).OnlyEnforceIf(XH[i][jh])
                        m.Add(wt == 0).OnlyEnforceIf(XH[i][jh].Not())
                        w_terms.append(wt)
                    m.Add(sum(w_terms) <= 8).OnlyEnforceIf(ge5)

            for j in range(b):
                m.Add(sum(X9[i][j] for i in range(23)) == 9)
            for jh in range(24 - b):
                m.Add(sum(XH[i][jh] for i in range(23)) == c[b + jh])

            # K_{2,2}-free on 9-rows x 9-cols:
            for i1 in range(a):
                for i2 in range(i1 + 1, a):
                    ov = [m.NewBoolVar(f'ov9_{i1}_{i2}_{j}') for j in range(b)]
                    for j in range(b):
                        m.AddBoolOr([X9[i1][j].Not(), X9[i2][j].Not(), ov[j]])
                    m.Add(sum(ov) <= 1)

            # K_{3,3}-free column-pair capacity on the 9-columns: sum_{i} C(row_sum_9[i], 2) <= ... wait:
            # Even stronger: no two columns share >= ... wait: any 3 columns of [0..b-1] share <= 2 rows, or
            # pairwise intersections of rows on [0..23]: any 3 rows share <= 2 columns!
            # Just check pairwise row overlap bound: sum_{j=0..b-1} C(9, 2) = 36*b, etc. Let's check column triples on 9-cols if b <= 10:
            if b <= 9:
                for j1 in range(b):
                    for j2 in range(j1+1, b):
                        for j3 in range(j2+1, b):
                            tri = [m.NewBoolVar(f't_{j1}_{j2}_{j3}_{i}') for i in range(23)]
                            for i in range(23):
                                m.AddBoolOr([X9[i][j1].Not(), X9[i][j2].Not(), X9[i][j3].Not(), tri[i]])
                            m.Add(sum(tri) <= 2)

            sol = cp_model.CpSolver()
            sol.parameters.max_time_in_seconds = 3.0
            sol.parameters.num_search_workers = 4
            st = sol.Solve(m)
            if st != cp_model.INFEASIBLE:
                surviving_ab.append((a, b, sol.StatusName(st)))
                print(f'  (a={a}, b={b}) -> {sol.StatusName(st)}', flush=True)
    print(f'Total surviving/undecided (a,b) pairs: {len(surviving_ab)} -> {surviving_ab}', flush=True)

if __name__ == '__main__':
    main()
