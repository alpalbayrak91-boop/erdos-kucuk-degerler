#!/usr/bin/python3
"""Positive / negative controls for the encoder (enc.py) and the solver/proof pipeline (run.py)."""
import json, subprocess, os, sys
import enc, run

B = run.BASE
res = []

def case_semantic_ok(M, tag):
    name = tag[len('case_'):-len('_noK33')]
    b, k, prof = enc.CASES[name]
    _, X, meta = enc.build_case(b, k, prof, fam=(), sb=False, no_k33=True)
    rdeg, cdeg, cls = meta['rdeg'], meta['cdeg'], meta['classes']
    ok = [sum(r) for r in M] == rdeg and [sum(M[i][j] for i in range(23)) for j in range(24)] == cdeg
    ok &= all(M[i][j] == int(X[i][j]) for i in (0, 1) for j in range(24))
    longr = [i for i in range(2, 23) if rdeg[i] >= 11]
    Xc = [j for j in range(24) if cdeg[j] >= 10]
    ok &= all(M[i][j] == 0 for i in longr for j in cls['U11'])
    ok &= all(sum(M[i][j] for j in Xc) <= 5 for i in longr)
    ok &= all(sum((rdeg[i] - 10) * M[i][j] for i in longr) <= 4 for j in cls['C9'])
    for j in range(24):
        if cdeg[j] == 10:
            ok &= sum((rdeg[i] - 10) * M[i][j] for i in longr) <= 12 - (10 - M[0][j] - M[1][j])
    for i in range(2, 23):
        s_ = sum(M[i][j] for j in Xc)
        if s_ >= 5: ok &= sum((cdeg[j] - 9) * M[i][j] for j in Xc) <= 8
    return ok

def go(tag, cnf, X, expect, check_args=None):
    path = f'{B}/cnf/ctl_{tag}.cnf'
    cnf.write(path)
    proof = f'{B}/proofs/ctl_{tag}.drat'
    st, dt, model = run.solve(path, proof, tlim=3000)
    line = dict(tag=tag, vars=cnf.nv, clauses=len(cnf.cl), status=st, time=round(dt, 1), expect=expect)
    if st == 'SATISFIABLE':
        M = run.matrix_from_model(X, model)
        mp = f'{B}/models/ctl_{tag}.json'
        json.dump(M, open(mp, 'w'))
        out = subprocess.run(['/usr/bin/python3', f'{B}/check_matrix.py', mp] + (check_args or []),
                             capture_output=True, text=True).stdout
        line['check'] = out.strip().splitlines()[-1]
        if tag.endswith('noK33'):
            # K33 not encoded here: check degrees and lemma families semantically instead
            line['k33_count_info'] = out.strip().splitlines()[0]
            line['check'] = 'CHECK OK' if case_semantic_ok(M, tag) else 'CHECK FAILED'
    elif st == 'UNSATISFIABLE':
        v, dtc, _ = run.drat_check(path, proof, tlim=3000)
        line['drat'] = v; line['drat_time'] = round(dtc, 1)
        line['proof_bytes'] = os.path.getsize(proof)
    os.remove(proof)
    line['ok'] = (st == expect) and ('check' not in line or line['check'] == 'CHECK OK') and \
                 ('drat' not in line or line['drat'] == 's VERIFIED')
    print(json.dumps(line), flush=True)
    res.append(line)

# (b) small squares, total weight mode
for n, z in ((4, 13), (5, 20), (6, 26)):
    for w, exp in ((z, 'SATISFIABLE'), (z + 1, 'UNSATISFIABLE')):
        cnf, X = enc.build_generic(None, None, total=w, R=n, C=n)
        go(f'z{n}_{w}', cnf, X, exp, [str(w)])
    # also with full row/col symmetry double-lex (sound for Sym(n) x Sym(n))
    for w, exp in ((z, 'SATISFIABLE'), (z + 1, 'UNSATISFIABLE')):
        cnf, X = enc.build_generic(None, None, total=w, R=n, C=n, sb=True,
                                   rowcls={0: list(range(n))}, colcls={0: list(range(n))})
        go(f'z{n}_{w}_sb', cnf, X, exp, [str(w)])

# (a) the known 230-one 23x24 matrix: circulant 24x24, first row support S, delete one row
import itertools
S = {0, 1, 2, 3, 5, 8, 11, 13, 17, 18}
W = [[1 if (j - i) % 24 in S else 0 for j in range(24)] for i in range(24)]

def dlex_sort(M, rowcls_key, colcls_key, fixed_rows=()):
    """alternately sort rows (inside classes) and columns (inside classes) ascending lexicographically until
    a fixpoint: the result is in the same orbit and satisfies the double-lex constraints of add_sb."""
    M = [r[:] for r in M]; R, C = len(M), len(M[0])
    for it in range(1000):
        old = [r[:] for r in M]
        groups = {}
        for i in range(R):
            if i in fixed_rows: continue
            groups.setdefault(rowcls_key(M, i), []).append(i)
        for idx in groups.values():
            rows = sorted(M[i] for i in idx)
            for i, r in zip(idx, rows): M[i] = r[:]
        groups = {}
        for j in range(C): groups.setdefault(colcls_key(M, j), []).append(j)
        for idx in groups.values():
            cols = sorted([M[i][j] for i in range(R)] for j in idx)
            for j, c in zip(idx, cols):
                for i in range(R): M[i][j] = c[i]
        if M == old: return M
    raise RuntimeError('no fixpoint')

for drop in (0, 7):
    M = [W[i] for i in range(24) if i != drop]
    rd = [sum(r) for r in M]; cd = [sum(M[i][j] for i in range(23)) for j in range(24)]
    assert sum(rd) == 230
    ca = [','.join(map(str, rd)), ','.join(map(str, cd))]
    # a1: witness injection, no symmetry breaking
    fixall = {(i, j): bool(M[i][j]) for i in range(23) for j in range(24)}
    cnf, X = enc.build_generic(rd, cd, fixed=fixall)
    go(f'w230_drop{drop}_inject', cnf, X, 'SATISFIABLE', ['230'] + ca)
    # a2: double-lex sorted copy (row classes = degrees, column classes = degrees), injected WITH sb
    Ms = dlex_sort(M, lambda A, i: sum(A[i]), lambda A, j: sum(A[i][j] for i in range(23)))
    rds = [sum(r) for r in Ms]; cds = [sum(Ms[i][j] for i in range(23)) for j in range(24)]
    rc = {}; cc = {}
    for i, d in enumerate(rds): rc.setdefault(d, []).append(i)
    for j, d in enumerate(cds): cc.setdefault(d, []).append(j)
    cas = [','.join(map(str, rds)), ','.join(map(str, cds))]
    fixall = {(i, j): bool(Ms[i][j]) for i in range(23) for j in range(24)}
    cnf, X = enc.build_generic(rds, cds, fixed=fixall, sb=True, rowcls=rc, colcls=cc)
    go(f'w230_drop{drop}_sorted_inject_sb', cnf, X, 'SATISFIABLE', ['230'] + cas)
    # a3: same, only the first 12 rows fixed; the solver must complete 11 rows under degrees+K33+sb
    fixp = {(i, j): bool(Ms[i][j]) for i in range(12) for j in range(24)}
    cnf, X = enc.build_generic(rds, cds, fixed=fixp, sb=True, rowcls=rc, colcls=cc)
    go(f'w230_drop{drop}_sorted_fix12_sb', cnf, X, 'SATISFIABLE', ['230', cas[0], cas[1]])
    # a4: case-like: rows 0,1 = two witness rows kept on top as constants; columns classed by
    # (degree, M0j, M1j); rows 2.. classed by degree; sorted to a double-lex representative; fix rows 0..11
    Mc = dlex_sort(M, lambda A, i: sum(A[i]), lambda A, j: (sum(A[i][j] for i in range(23)), A[0][j], A[1][j]),
                   fixed_rows=(0, 1))
    rdc = [sum(r) for r in Mc]; cdc = [sum(Mc[i][j] for i in range(23)) for j in range(24)]
    cc = {}
    for j in range(24): cc.setdefault((cdc[j], Mc[0][j], Mc[1][j]), []).append(j)
    rc = {}
    for i in range(2, 23): rc.setdefault(rdc[i], []).append(i)
    fixed = {(i, j): bool(Mc[i][j]) for i in range(12) for j in range(24)}
    cnf, X = enc.build_generic(rdc, cdc, fixed=fixed, sb=True, rowcls=rc, colcls=cc)
    go(f'w230_drop{drop}_case_like_fix12_sb', cnf, X, 'SATISFIABLE',
       ['230', ','.join(map(str, rdc)), ','.join(map(str, cdc))])
    # a5: mutation: witness + one extra one that creates a K33 -> UNSAT with verified DRAT
    M2 = [r[:] for r in M]
    rows = [set(j for j in range(24) if M[i][j]) for i in range(23)]
    done = False
    for i in range(23):
        for j in range(24):
            if M[i][j]: continue
            r = rows[i] | {j}
            for a, b in itertools.combinations([x for x in range(23) if x != i], 2):
                if len(r & rows[a] & rows[b]) >= 3:
                    M2[i][j] = 1; done = True; break
            if done: break
        if done: break
    rd2 = [sum(r) for r in M2]; cd2 = [sum(M2[i][j] for i in range(23)) for j in range(24)]
    fixall = {(i, j): bool(M2[i][j]) for i in range(23) for j in range(24)}
    cnf, X = enc.build_generic(rd2, cd2, fixed=fixall)
    go(f'w230_drop{drop}_inject_plusK33', cnf, X, 'UNSATISFIABLE')

# (c) the five case CNFs WITHOUT the K33 clauses must be SAT (degrees + rows 0,1 + lemma families + sb are
# mutually consistent; the UNSAT therefore needs K33)
for name, (b, k, prof) in enc.CASES.items():
    cnf, X, meta = enc.build_case(b, k, prof, sb=True, no_k33=True)
    go(f'case_{name}_noK33', cnf, X, 'SATISFIABLE', ['234', ','.join(map(str, meta['rdeg'])), ','.join(map(str, meta['cdeg']))])
print('CONTROLS', 'ALL OK' if all(r['ok'] for r in res) else 'SOME FAILED')
json.dump(res, open(f'{B}/logs/controls.json', 'w'), indent=1)
