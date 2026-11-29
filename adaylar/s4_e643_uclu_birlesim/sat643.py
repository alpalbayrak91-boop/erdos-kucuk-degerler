"""Erdos 643, t=3: SAT olurluk: {0..n-1} uzerinde en az T uclu, yasaksiz aile var mi?
Kullanim: sat643.py n T [--sabit] [--coz cadical|glucose] [--kart seqc|tot|mtot]
--sabit: {0,1,2},{3,4,5} ailede (T > C(n-1,2) ise EKR ile genellik bozulmaz)."""
import sys, time, itertools, argparse
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver

ap = argparse.ArgumentParser()
ap.add_argument("n", type=int); ap.add_argument("T", type=int)
ap.add_argument("--sabit", action="store_true")
ap.add_argument("--coz", default="cadical153")
ap.add_argument("--kart", default="seqc")
ap.add_argument("--dimacs", default=None)
ap.add_argument("--miras", default="", help="k:g(k),... her k-li induklenmis altkume en cok g(k) uclu")
a = ap.parse_args()
n, T = a.n, a.T
TR = list(itertools.combinations(range(n), 3)); v = {t: i + 1 for i, t in enumerate(TR)}
cnf = CNF()
for S in itertools.combinations(range(n), 6):
    bol = []
    for A in itertools.combinations(S, 3):
        if S[0] in A:
            B = tuple(x for x in S if x not in A); bol.append((v[A], v[B]))
    for (p, q), (r, s) in itertools.combinations(bol, 2):
        cnf.append([-p, -q, -r, -s])
if a.sabit:
    from math import comb
    assert T > comb(n - 1, 2), "EKR on kosulu saglanmiyor"
    cnf.append([v[(0, 1, 2)]]); cnf.append([v[(3, 4, 5)]])
top = len(TR)
def ekle(cl):
    global top
    cnf.extend(cl.clauses); top = max(top, cl.nv)
enc = {"seqc": EncType.seqcounter, "tot": EncType.totalizer, "mtot": EncType.mtotalizer, "card": EncType.cardnetwrk}[a.kart]
ekle(CardEnc.atleast(lits=list(range(1, len(TR) + 1)), bound=T, top_id=top, encoding=enc))
for parca in [p for p in a.miras.split(",") if p]:
    k, g = map(int, parca.split(":"))
    for W in itertools.combinations(range(n), k):
        Ws = set(W); lits = [v[t] for t in TR if set(t) <= Ws]
        if g < len(lits):
            ekle(CardEnc.atmost(lits=lits, bound=g, top_id=top, encoding=enc))
if a.dimacs:
    cnf.to_file(a.dimacs); print("yazildi", a.dimacs, len(cnf.clauses)); sys.exit()
t0 = time.time()
with Solver(name=a.coz, bootstrap_with=cnf.clauses) as s:
    r = s.solve()
    print(f"n={n} T={T} sabit={a.sabit} sonuc={'SAT' if r else 'UNSAT'} sure={time.time()-t0:.1f}s", flush=True)
    if r:
        m = set(l for l in s.get_model() if l > 0)
        F = [t for t in TR if v[t] in m]
        print(len(F), "; ".join(" ".join(map(str, t)) for t in F))
