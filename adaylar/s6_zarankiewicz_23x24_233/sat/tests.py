#!/usr/bin/python3
"""Exhaustive / randomized unit tests of the encoder pieces in enc.py (uses PySAT only as an oracle)."""
import itertools, random, sys
from pysat.solvers import Solver
import enc

def sat(cnf, assumptions=()):
    with Solver(name='minisat22', bootstrap_with=cnf.cl) as s:
        return s.solve(assumptions=list(assumptions))

fails = 0; checks = 0
def check(cond, msg):
    global fails, checks
    checks += 1
    if not cond:
        fails += 1
        print('FAIL', msg)

# 1. card(): every n<=8, every (lo,hi), every assignment; plus totalizer output semantics
for n in range(1, 9):
    for lo in [None] + list(range(0, n + 2)):
        for hi in [None] + list(range(-1, n + 1)):
            cnf = enc.CNF(); xs = [cnf.new() for _ in range(n)]
            enc.card(cnf, xs, lo, hi)
            with Solver(name='minisat22', bootstrap_with=cnf.cl) as s:
                for bits in range(2 ** n):
                    asg = [xs[i] if bits >> i & 1 else -xs[i] for i in range(n)]
                    w = bin(bits).count('1')
                    want = (lo is None or w >= lo) and (hi is None or w <= hi)
                    check(s.solve(assumptions=asg) == want, f'card n={n} lo={lo} hi={hi} bits={bits}')
    for K in range(1, n + 1):
        cnf = enc.CNF(); xs = [cnf.new() for _ in range(n)]
        o = enc.totalizer(cnf, xs, K)
        with Solver(name='minisat22', bootstrap_with=cnf.cl) as s:
            for bits in range(2 ** n):
                asg = [xs[i] if bits >> i & 1 else -xs[i] for i in range(n)]
                w = bin(bits).count('1')
                for t, ot in o.items():
                    # o_t is forced to (w >= t): the opposite value must be UNSAT
                    check(not s.solve(assumptions=asg + [(-ot if w >= t else ot)]), f'tot n={n} K={K} t={t}')
print('card/totalizer checks', checks, 'fails', fails, flush=True)

# 1b. card with bool constants mixed in
for n in range(1, 6):
    for consts in itertools.product([True, False, None], repeat=n):
        for lo in range(0, n + 1):
            for hi in range(lo, n + 1):
                cnf = enc.CNF(); lits = []; vs = []
                for c in consts:
                    if c is None: v = cnf.new(); lits.append(v); vs.append(v)
                    else: lits.append(c)
                enc.card(cnf, lits, lo, hi)
                with Solver(name='minisat22', bootstrap_with=cnf.cl) as s:
                    for bits in range(2 ** len(vs)):
                        asg = [vs[i] if bits >> i & 1 else -vs[i] for i in range(len(vs))]
                        w = bin(bits).count('1') + sum(1 for c in consts if c is True)
                        check(s.solve(assumptions=asg) == (lo <= w <= hi), 'card-const')
print('card-const checks', checks, 'fails', fails, flush=True)

# 2. lex_leq exhaustive n<=5, with constants
for n in range(1, 6):
    for pa in itertools.product([None, True, False], repeat=n):
        if random.random() < 0.7 and n >= 4: continue
        for pb in itertools.product([None, True, False], repeat=n):
            if random.random() < 0.7 and n >= 4: continue
            cnf = enc.CNF()
            A = [cnf.new() if p is None else p for p in pa]
            B = [cnf.new() if p is None else p for p in pb]
            vs = [v for v in A + B if not isinstance(v, bool)]
            enc.lex_leq(cnf, A, B)
            with Solver(name='minisat22', bootstrap_with=cnf.cl) as s:
                for bits in range(2 ** len(vs)):
                    val = {v: bool(bits >> i & 1) for i, v in enumerate(vs)}
                    av = [x if isinstance(x, bool) else val[x] for x in A]
                    bv = [x if isinstance(x, bool) else val[x] for x in B]
                    asg = [v if val[v] else -v for v in vs]
                    check(s.solve(assumptions=asg) == (tuple(map(int, av)) <= tuple(map(int, bv))), 'lex')
print('lex checks', checks, 'fails', fails, flush=True)

# 3. weighted_atmost exhaustive
for n in range(1, 7):
    for ws in itertools.product([1, 2, 3], repeat=n):
        for bound in range(0, 7):
            cnf = enc.CNF(); xs = [cnf.new() for _ in range(n)]
            enc.weighted_atmost(cnf, list(zip(xs, ws)), bound)
            with Solver(name='minisat22', bootstrap_with=cnf.cl) as s:
                for bits in range(2 ** n):
                    asg = [xs[i] if bits >> i & 1 else -xs[i] for i in range(n)]
                    w = sum(ws[i] for i in range(n) if bits >> i & 1)
                    check(s.solve(assumptions=asg) == (w <= bound), 'wam')
print('weighted checks', checks, 'fails', fails, flush=True)

# 4. k33 on random small matrices vs brute force (incl. constants)
def has_k33(M):
    R, C = len(M), len(M[0])
    for rs in itertools.combinations(range(R), 3):
        common = [j for j in range(C) if all(M[i][j] for i in rs)]
        if len(common) >= 3: return True
    return False
random.seed(1)
for trial in range(3000):
    R = random.randint(3, 6); C = random.randint(3, 6); p = random.choice([0.4, 0.6, 0.75, 0.9])
    M = [[random.random() < p for _ in range(C)] for _ in range(R)]
    cnf = enc.CNF()
    X = [[None] * C for _ in range(R)]
    asg = []
    for i in range(R):
        for j in range(C):
            if random.random() < 0.2: X[i][j] = M[i][j]          # constant cell
            else:
                v = cnf.new(); X[i][j] = v; asg.append(v if M[i][j] else -v)
    enc.k33(cnf, X)
    check(sat(cnf, asg) == (not has_k33(M)), f'k33 trial {trial}')
print('k33 checks', checks, 'fails', fails, flush=True)

# 5. lemma families: CNF of ONE family with x fixed to a random matrix  <=>  semantic evaluator
def evaluate(fam, M, meta):
    rdeg, cdeg, cls = meta['rdeg'], meta['cdeg'], meta['classes']
    longr = [i for i in range(2, 23) if rdeg[i] >= 11]
    Xc = [j for j in range(24) if cdeg[j] >= 10]
    if fam == 'T3':
        return all(M[i][j] == 0 for i in longr for j in cls['U11'])
    if fam == 'R1':
        return all(sum(M[i][j] for j in Xc) <= 5 for i in longr)
    if fam == 'T1':
        return all(sum((rdeg[i] - 10) * M[i][j] for i in longr) <= 4 for j in cls['C9'])
    if fam == 'T2':
        ok = True
        for j in range(24):
            if cdeg[j] != 10: continue
            h = 10 - M[0][j] - M[1][j]
            ok &= sum((rdeg[i] - 10) * M[i][j] for i in longr) <= 12 - h
        return ok
    if fam == 'R2':
        for i in range(2, 23):
            s = sum(M[i][j] for j in Xc)
            if s >= 5 and sum((cdeg[j] - 9) * M[i][j] for j in Xc) > 8: return False
        return True

random.seed(2)
for name, (b, k, prof) in enc.CASES.items():
    for fam in enc.FAMILIES:
        cnf, X, meta = enc.build_case(b, k, prof, fam=(fam,), sb=False, no_k33=True)
        # strip degree clauses: rebuild a CNF containing only this family's clauses
        # (build_case adds families after degrees; we rebuild with a fresh CNF object instead)
        base, _, _ = enc.build_case(b, k, prof, fam=(), sb=False, no_k33=True)
        nbase = len(base.cl)
        famcl = cnf.cl[nbase:]
        assert sum(cnf.tag.get(f, 0) for f in [fam]) == len(famcl), (name, fam)
        res = {True: 0, False: 0}
        with Solver(name='minisat22', bootstrap_with=famcl) as s:
            for trial in range(400):
                p = random.choice([0.2, 0.35, 0.45, 0.6])
                M = [[int(X[i][j]) if isinstance(X[i][j], bool) else int(random.random() < p) for j in range(24)] for i in range(23)]
                asg = [X[i][j] if M[i][j] else -X[i][j] for i in range(2, 23) for j in range(24)]
                want = evaluate(fam, M, meta)
                res[want] += 1
                check(s.solve(assumptions=asg) == want, f'family {fam} {name}')
        print(f'  {name} {fam}: clauses={len(famcl)} evaluator true/false = {res[True]}/{res[False]}', flush=True)
print('ALL checks', checks, 'fails', fails)
