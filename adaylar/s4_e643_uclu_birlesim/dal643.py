"""Erdos 643, t=3: en yuksek dereceli kose uzerinden dallanan tam arama.

Soru: {0..n-1} uzerinde en az T uclu yasaksiz aile var mi?
Genellik: T uclu bir F alin. 0 en yuksek dereceli kose olacak bicimde yeniden adlandirin; d = deg(0).
L = 0'in bag cizgesi ({a,b}: {0,a,b} in F), {1..n-1} uzerinde d kenarli cizge. {1..n-1}'i, L nauty-geng'in
verdigi temsilciye esit olacak bicimde yeniden adlandirin. F' = 0'i icermeyen uclular.
Kosullar (hepsi F'nin gecerli olmasinin ve d'nin en yuksek derece olmasinin SONUCU):
 * F' {1..n-1} uzerinde yasaksiz;
 * her 5'li R in {1..n-1} icin: (e, R\\e) bolunmelerinden (e in L, R\\e in F') en cok biri;
 * |F'| >= T - d;
 * her i icin deg_F(i) = deg_L(i) + deg_F'(i) <= d;
 * (--gn1 verilirse) her i icin deg_F(i) >= T - g(n-1)  [i silinince kalan aile n-1 kosede gecerli].
 * d >= tavan(3T/n) (en yuksek derece >= ortalama), d <= C(n-1,2).
Hicbir alt problem olurlu degilse g(n) < T.
Kullanim: dal643.py n T [--gn1 G] [--dmin D] [--dmax D]
"""
import sys, time, itertools, argparse, subprocess
from math import comb
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

ap = argparse.ArgumentParser()
ap.add_argument("n", type=int); ap.add_argument("T", type=int)
ap.add_argument("--gn1", type=int, default=None)
ap.add_argument("--dmin", type=int, default=None); ap.add_argument("--dmax", type=int, default=None)
ap.add_argument("--coz", default="cadical153")
ap.add_argument("--kip", default="maks", choices=["maks", "min"], help="0 = en yuksek (maks) ya da en dusuk (min) dereceli kose")
ap.add_argument("--orn", type=int, default=0, help="zamanlama icin her d de yalniz ilk K cizge (sonuc KESIN DEGIL)")
a = ap.parse_args()
n, T = a.n, a.T
V = list(range(1, n))
TR = list(itertools.combinations(V, 3)); vid = {t: i + 1 for i, t in enumerate(TR)}
NV = len(TR)
taban = []
for S in itertools.combinations(V, 6):
    bol = []
    for A in itertools.combinations(S, 3):
        if S[0] in A:
            B = tuple(x for x in S if x not in A); bol.append((vid[A], vid[B]))
    for (p, q), (r, s) in itertools.combinations(bol, 2):
        taban.append([-p, -q, -r, -s])
BES = list(itertools.combinations(V, 5))
inc = {i: [vid[t] for t in TR if i in t] for i in V}

def geng(m, d):
    out = subprocess.run(["nauty-geng", "-q", str(m), f"{d}:{d}"], capture_output=True, text=True, check=True).stdout
    for s in out.split():
        N = ord(s[0]) - 63
        bits = [(ord(c) - 63) >> (5 - k) & 1 for c in s[1:] for k in range(6)]
        pairs = [(i, j) for j in range(1, N) for i in range(j)]
        yield [(i + 1, j + 1) for (i, j), b in zip(pairs, bits) if b]

def alt(L, d):
    Ls = set(L)
    degL = {i: 0 for i in V}
    for x, y in L: degL[x] += 1; degL[y] += 1
    if max(degL.values()) > d: return None
    cl = list(taban); top = NV
    for R in BES:
        Bs = [vid[tuple(x for x in R if x not in e)] for e in itertools.combinations(R, 2) if e in Ls]
        for p, q in itertools.combinations(Bs, 2): cl.append([-p, -q])
    def ek(c):
        nonlocal top
        cl.extend(c.clauses); top = max(top, c.nv)
    alt_s = max(0, T - d)
    if alt_s > 0:
        ek(CardEnc.atleast(lits=list(range(1, NV + 1)), bound=alt_s, top_id=top, encoding=EncType.seqcounter))
    if a.kip == "min":
        if a.gn1 is not None:
            ek(CardEnc.atmost(lits=list(range(1, NV + 1)), bound=a.gn1, top_id=top, encoding=EncType.seqcounter))
        for i in V:
            lo = d - degL[i]  # 0 en dusuk dereceli: deg_F(i) >= d
            if lo > len(inc[i]): return None
            if lo > 0:
                ek(CardEnc.atleast(lits=inc[i], bound=lo, top_id=top, encoding=EncType.seqcounter))
    for i in (V if a.kip == "maks" else []):
        ust = d - degL[i]
        if ust < 0: return None
        if ust < len(inc[i]):
            ek(CardEnc.atmost(lits=inc[i], bound=ust, top_id=top, encoding=EncType.seqcounter))
        if a.gn1 is not None:
            lo = T - a.gn1 - degL[i]
            if lo > ust: return None
            if lo > 0:
                ek(CardEnc.atleast(lits=inc[i], bound=lo, top_id=top, encoding=EncType.seqcounter))
    with Solver(name=a.coz, bootstrap_with=cl) as s:
        if s.solve():
            m = set(l for l in s.get_model() if l > 0)
            return [t for t in TR if vid[t] in m]
    return False

if a.kip == "maks":
    dmin = -(-3 * T // n); dmax = comb(n - 1, 2)
else:  # en dusuk derece <= ortalama; 0 silinince kalan aile n-1 kosede yasaksiz: T - d <= g(n-1)
    dmin = 0; dmax = 3 * T // n
if a.gn1 is not None: dmin = max(dmin, T - a.gn1)
if a.dmin is not None: dmin = max(dmin, a.dmin)
if a.dmax is not None: dmax = min(dmax, a.dmax)
t0 = time.time(); top_say = 0; bulundu = None
for d in range(dmin, dmax + 1):
    say = el = 0; t1 = time.time()
    for L in geng(n - 1, d):
        say += 1
        if a.orn and say > a.orn: break
        r = alt(L, d)
        if r is None: el += 1; continue
        if r:
            F = [(0,) + e for e in L] + r
            bulundu = F; break
    top_say += say
    print(f"d={d} cizge={say} on_eleme={el} sure={time.time()-t1:.1f}s", flush=True)
    if bulundu: break
print(f"n={n} T={T} kip={a.kip} gn1={a.gn1} toplam_cizge={top_say} sonuc={'OLURLU' if bulundu else 'OLURSUZ'} sure={time.time()-t0:.1f}s")
if bulundu:
    print(len(bulundu), "; ".join(" ".join(map(str, t)) for t in sorted(bulundu)))
