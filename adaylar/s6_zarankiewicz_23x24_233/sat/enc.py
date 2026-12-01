#!/usr/bin/python3
"""Independent CNF encoder for the five remaining cases of z(23,24;3,3) <= 233 with a = 2 (two 9-rows).

Written from scratch for the referee check (zar_sertifika). It does NOT reuse zar_a2.py.

Cell values are either a positive DIMACS variable or a Python bool constant (rows 0, 1 are constants).
Cardinality: own totalizer (Bailleux-Boufkhad) with both directions, o_t <=> (sum >= t), truncated at K.
K_{3,3}: for every row triple and column j, aux y >= AND of the three cells; at most 2 of the y's
(sound: y only appears positively in the AND clause and inside an at-most-2, so a model of the CNF
exists iff no row triple shares 3 columns).
"""
import itertools, sys, gzip, json

class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []
        self.tag = {}          # family name -> number of clauses
        self.cur = 'misc'
    def new(self):
        self.nv += 1
        return self.nv
    def add(self, c):
        self.cl.append(list(c))
        self.tag[self.cur] = self.tag.get(self.cur, 0) + 1
    def write(self, path):
        op = gzip.open if path.endswith('.gz') else open
        with op(path, 'wt') as f:
            f.write(f'p cnf {self.nv} {len(self.cl)}\n')
            for c in self.cl:
                f.write(' '.join(map(str, c)) + ' 0\n')


def norm(lits):
    """split a list of literals/bools into (variable literals, number of True constants)."""
    vs, t = [], 0
    for l in lits:
        if l is True: t += 1
        elif l is False: continue
        else: vs.append(l)
    return vs, t


def totalizer(cnf, lits, K):
    """returns o (dict t->literal) for t=1..min(len,K), o[t] <=> sum(lits) >= t."""
    n = len(lits)
    if n == 0:
        return {}
    if n == 1:
        return {1: lits[0]}
    L = totalizer(cnf, lits[:n // 2], K)
    R = totalizer(cnf, lits[n // 2:], K)
    m1, m2 = len(L), len(R)
    m = min(n, K)
    o = {t: cnf.new() for t in range(1, m + 1)}
    for a in range(0, m1 + 1):
        for b in range(0, m2 + 1):
            if a + b >= 1:          # sum >= a+b  =>  o[min(a+b,m)]
                c = []
                if a: c.append(-L[a])
                if b: c.append(-R[b])
                c.append(o[min(a + b, m)])
                cnf.add(c)
            if a + b + 1 <= m:      # o[a+b+1] => left >= a+1 or right >= b+1
                c = [-o[a + b + 1]]
                if a + 1 <= m1: c.append(L[a + 1])
                if b + 1 <= m2: c.append(R[b + 1])
                cnf.add(c)
    return o


def card(cnf, lits, lo=None, hi=None):
    """lo <= sum(lits) <= hi (lits may include bool constants). Returns False if trivially infeasible."""
    vs, t = norm(lits)
    lo2 = None if lo is None else lo - t
    hi2 = None if hi is None else hi - t
    if hi2 is not None and hi2 < 0: cnf.add([]); return False
    if lo2 is not None and lo2 > len(vs): cnf.add([]); return False
    need_hi = hi2 is not None and hi2 < len(vs)
    need_lo = lo2 is not None and lo2 > 0
    if not (need_hi or need_lo):
        return True
    if need_hi and hi2 == 0:
        for v in vs: cnf.add([-v])
        if not need_lo: return True
    K = (hi2 + 1) if need_hi else lo2
    if need_lo: K = max(K, lo2)
    o = totalizer(cnf, vs, K)
    if need_lo: cnf.add([o[lo2]])
    if need_hi and hi2 + 1 <= len(vs) and hi2 >= 0: cnf.add([-o[hi2 + 1]])
    return True


def weighted_atmost(cnf, items, bound):
    """items: list of (literal_or_bool, positive weight). Forbid every minimal subset of weight > bound by a clause.
    Only used with <= 6 items."""
    vs = [(l, w) for (l, w) in items if l is not False]
    const = sum(w for (l, w) in vs if l is True)
    vs = [(l, w) for (l, w) in vs if l is not True]
    bnd = bound - const
    if bnd < 0: cnf.add([]); return
    n = len(vs)
    for r in range(1, n + 1):
        for S in itertools.combinations(range(n), r):
            if sum(vs[i][1] for i in S) > bnd and all(sum(vs[i][1] for i in S if i != k) <= bnd for k in S):
                cnf.add([-vs[i][0] for i in S])


def lex_leq(cnf, A, B):
    """A <=lex B (bit vectors, index 0 most significant, False < True). Equisatisfiable with the exact
    constraint: e_i ('prefix 0..i-1 equal') is forced true when the prefix is equal and is otherwise free;
    it only occurs negatively in the 'a_i <= b_i' clauses, so it can always be set false."""
    e = True
    for a, b in zip(A, B):
        # e => (a <= b)  i.e.  (-e or -a or b), with constants simplified
        lits = []
        sat = False
        if e is not True: lits.append(-e)
        if a is False: sat = True
        elif a is not True: lits.append(-a)
        if b is True: sat = True
        elif b is not False: lits.append(b)
        if not sat: cnf.add(lits)
        # next e: forced true if e and a == b
        ne = cnf.new()
        for (va, vb) in ((False, False), (True, True)):
            lits = [ne]; sat = False
            if e is not True: lits.append(-e)
            for lit, val in ((a, va), (b, vb)):
                if lit is True or lit is False:
                    if lit != val: sat = True
                else:
                    lits.append(lit if not val else -lit)   # clause: (a != val) or ...
            if not sat: cnf.add(lits)
        e = ne


def k33(cnf, X, rows=None):
    R = len(X); C = len(X[0])
    rows = range(R) if rows is None else rows
    for (i1, i2, i3) in itertools.combinations(rows, 3):
        ys = []
        for j in range(C):
            cells = (X[i1][j], X[i2][j], X[i3][j])
            if any(c is False for c in cells): continue
            vs = [c for c in cells if c is not True]
            if not vs: ys.append(True); continue
            if len(vs) == 1: ys.append(vs[0]); continue
            y = cnf.new()
            cnf.add([-v for v in vs] + [y])
            ys.append(y)
        card(cnf, ys, hi=2)


def build_generic(rdeg, cdeg, fixed=None, sb=False, total=None, R=None, C=None, rowcls=None, colcls=None):
    """controls: plain K33-free matrix with prescribed row/col degrees (or total weight)."""
    cnf = CNF()
    R = R or len(rdeg); C = C or len(cdeg)
    fixed = fixed or {}
    X = [[fixed.get((i, j), None) for j in range(C)] for i in range(R)]
    for i in range(R):
        for j in range(C):
            if X[i][j] is None: X[i][j] = cnf.new()
    cnf.cur = 'deg'
    if rdeg is not None:
        for i in range(R): card(cnf, X[i], rdeg[i], rdeg[i])
        for j in range(C): card(cnf, [X[i][j] for i in range(R)], cdeg[j], cdeg[j])
    if total is not None:
        card(cnf, [X[i][j] for i in range(R) for j in range(C)], total, total)
    cnf.cur = 'k33'; k33(cnf, X)
    if sb:
        cnf.cur = 'sb'
        rowcls = rowcls or {}
        colcls = colcls or {}
        add_sb(cnf, X, rowcls, colcls)
    return cnf, X


def add_sb(cnf, X, rowcls, colcls):
    """rowcls / colcls: dict key -> sorted list of indices (classes inside which permutation is a symmetry).
    Rows: row a <=lex row b (columns compared in index order). Columns: col a <=lex col b (rows compared in
    index order). Sound for the product group (lex-min of the row-major flattening satisfies both)."""
    R = len(X); C = len(X[0])
    for cls in rowcls.values():
        for a, b in zip(cls, cls[1:]):
            lex_leq(cnf, X[a], X[b])
    for cls in colcls.values():
        for a, b in zip(cls, cls[1:]):
            lex_leq(cnf, [X[i][a] for i in range(R)], [X[i][b] for i in range(R)])


FAMILIES = ('T3', 'R1', 'T1', 'T2', 'R2')


def build_case(b, k, profile, fam=FAMILIES, sb=True, no_k33=False, fixcells=None):
    """The (2,b) case with |U| = k and long-row degree profile. Column classes:
    C9 (deg 9, not in rows 0/1), U11 (deg 11, in both), U10 (deg 10, in both), A0 (deg 10, row 0 only),
    A1 (deg 10, row 1 only), Y (deg 10, in neither)."""
    R, C = 23, 24
    n11 = b - 6
    sizes = [('C9', b, 9, 0, 0), ('U11', n11, 11, 1, 1), ('U10', k - n11, 10, 1, 1),
             ('A0', 9 - k, 10, 1, 0), ('A1', 9 - k, 10, 0, 1), ('Y', 24 - b - (18 - k), 10, 0, 0)]
    assert all(s[1] >= 0 for s in sizes), sizes
    cls = {}; cdeg = []; r0 = []; r1 = []
    j = 0
    for name, n, d, in0, in1 in sizes:
        cls[name] = list(range(j, j + n)); j += n
        cdeg += [d] * n; r0 += [bool(in0)] * n; r1 += [bool(in1)] * n
    assert j == C and sum(cdeg) == 234 and sum(r0) == 9 and sum(r1) == 9
    rdeg = [9, 9] + sorted(profile, reverse=True) + [10] * (21 - len(profile))
    assert len(rdeg) == R and sum(rdeg) == 234
    cnf = CNF()
    X = [[None] * C for _ in range(R)]
    for jj in range(C):
        X[0][jj] = r0[jj]; X[1][jj] = r1[jj]
    for i in range(2, R):
        for jj in range(C):
            X[i][jj] = cnf.new()
    if fixcells:
        cnf.cur = 'fix'
        for (i, jj), v in fixcells.items():
            cnf.add([X[i][jj] if v else -X[i][jj]])
    cnf.cur = 'deg'
    for i in range(2, R): card(cnf, X[i], rdeg[i], rdeg[i])
    for jj in range(C): card(cnf, [X[i][jj] for i in range(R)], cdeg[jj], cdeg[jj])
    if not no_k33:
        cnf.cur = 'k33'; k33(cnf, X)
    longr = [i for i in range(2, R) if rdeg[i] >= 11]
    Xcols = [jj for jj in range(C) if cdeg[jj] >= 10]
    if 'T3' in fam:       # long rows avoid 11-columns
        cnf.cur = 'T3'
        for i in longr:
            for jj in cls['U11']: cnf.add([-X[i][jj]])
    if 'R1' in fam:       # long row meets <= 5 high columns
        cnf.cur = 'R1'
        for i in longr: card(cnf, [X[i][jj] for jj in Xcols], hi=5)
    if 'T1' in fam:       # 9-column: long excess <= 4
        cnf.cur = 'T1'
        for jj in cls['C9']:
            weighted_atmost(cnf, [(X[i][jj], rdeg[i] - 10) for i in longr], 4)
    if 'T2' in fam:       # 10-column with h high rows: long excess <= 12 - h
        cnf.cur = 'T2'
        for jj in range(C):
            if cdeg[jj] != 10: continue
            h = 10 - int(r0[jj]) - int(r1[jj])
            weighted_atmost(cnf, [(X[i][jj], rdeg[i] - 10) for i in longr], 12 - h)
    if 'R2' in fam:       # high row with s>=5 ones in X: s + t <= 8, t = ones in 11-columns
        cnf.cur = 'R2'
        for i in range(2, R):
            sl = [X[i][jj] for jj in Xcols]
            tl = [X[i][jj] for jj in cls['U11']]
            os_ = totalizer(cnf, sl, 9)
            ot = totalizer(cnf, tl, 4) if tl else {}
            for s in range(5, 10):
                t = 9 - s
                c = [-os_[s]]
                if t >= 1:
                    if t not in ot: continue      # t ones in 11-columns impossible
                    c.append(-ot[t])
                cnf.add(c)
    if sb:
        cnf.cur = 'sb'
        rowcls = {}
        for i in range(2, R): rowcls.setdefault(rdeg[i], []).append(i)
        add_sb(cnf, X, rowcls, cls)
    meta = dict(b=b, k=k, profile=list(profile), fam=list(fam), sb=sb, rdeg=rdeg, cdeg=cdeg,
                classes=cls, nv=cnf.nv, ncl=len(cnf.cl), tags=cnf.tag)
    return cnf, X, meta


CASES = {
    'b9_k3_1x6': (9, 3, (11,) * 6),
    'b9_k4_1x6': (9, 4, (11,) * 6),
    'b10_k4_1x6': (10, 4, (11,) * 6),
    'b10_k4_2_1x4': (10, 4, (12, 11, 11, 11, 11)),
    'b10_k4_2x2_1x2': (10, 4, (12, 12, 11, 11)),
}

if __name__ == '__main__':
    # usage: enc.py CASE out.cnf[.gz] [families comma list or 'none'] [nosb]
    name, out = sys.argv[1], sys.argv[2]
    fam = FAMILIES
    if len(sys.argv) > 3:
        fam = () if sys.argv[3] == 'none' else tuple(sys.argv[3].split(','))
    sb = not (len(sys.argv) > 4 and sys.argv[4] == 'nosb')
    b, k, prof = CASES[name]
    cnf, X, meta = build_case(b, k, prof, fam=fam, sb=sb)
    cnf.write(out)
    meta['X'] = X
    json.dump(meta, open(out.replace('.gz', '').replace('.cnf', '') + '.meta.json', 'w'))
    print(name, 'vars', cnf.nv, 'clauses', len(cnf.cl), cnf.tag)
