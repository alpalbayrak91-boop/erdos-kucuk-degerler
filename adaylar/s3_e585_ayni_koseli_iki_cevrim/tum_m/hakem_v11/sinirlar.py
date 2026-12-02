#!/usr/bin/env python3
"""Hakem v1.1: (1) T(m)'yi tanimdan kendim kurarim (kenar sayisi; m = 9 dahil);
(2) 'her n >= 73 icin a(n) >= 4.5n - 19' yapisini n = 73..200 icin GERCEKTEN kurup kenarlari sayarim
    (T(m0)'a derece-3 koseler ekleme / T(m0+3)'ten A-koseleri silme), formul ve 4.5n-19 ile karsilastiririm;
(3) uclu sinir ve kubik aile esikleri (erratum a) bagimsiz hesap."""
import math
from fractions import Fraction as Fr

BASE = [[('x', 1), ('x', 11), ('y', 6)], [('x', 8), ('y', 2), ('y', 5)],
        [('x', 7), ('y', 1), ('y', 10)], [('x', 0), ('x', 3), ('y', 9)]]


def T(m):
    """kose adlari: 'u1','u2','w', ('a',t,j), ('x',i), ('y',i)"""
    V = ['u1', 'u2', 'w']
    E = set()
    A = [('a', t, j) for t in range(4) for j in range(m // 3)]
    B = [('x', i) for i in range(m)] + [('y', i) for i in range(m)]
    V += A + B
    def add(p, q):
        assert p != q
        E.add(frozenset((p, q)))
    for v in V:
        if v != 'u1':
            add('u1', v)
        if v not in ('u1', 'u2', 'w'):
            add('u2', v)
    for a in A:
        add('w', a)
    for i in range(m):
        add(('x', i), ('x', (i + 1) % m)); add(('x', i), ('y', i)); add(('y', i), ('y', (i + 2) % m))
    for (_, t, j) in A:
        for c, o in BASE[t]:
            add(('a', t, j), (c, (o + 3 * j) % m))
    return V, E


def deg(V, E):
    d = {v: 0 for v in V}
    for e in E:
        for v in e:
            d[v] += 1
    return d


def add_deg3(V, E, k):
    V = list(V); E = set(E)
    for r in range(k):
        z = ('z', r)
        tgt = V[:3]  # u1,u2,w; herhangi uc kose yeter
        V.append(z)
        for t in tgt:
            E.add(frozenset((z, t)))
    return V, E


def del_A(V, E, k):
    A = [v for v in V if isinstance(v, tuple) and v[0] == 'a'][:k]
    S = set(A)
    return [v for v in V if v not in S], {e for e in E if not (e & S)}


print("# (1) T(m) tanimdan")
for m in range(9, 61, 3):
    V, E = T(m)
    d = deg(V, E)
    print(f"m={m}: n={len(V)} (10m/3+3={10*m//3+3}) e={len(E)} (15m+2={15*m+2})"
          + ("" if m > 9 else "  <- m=9: e = %d" % len(E)),
          "a-dereceleri:", sorted({d[v] for v in V if isinstance(v, tuple) and v[0] == 'a'}))

print("# (2) n = 73..200: yapinin gercek kenar sayisi")
Tcache = {}
bad = []
rows = []
for n in range(73, 201):
    m0 = 21 + 3 * ((n - 73) // 10)
    n0 = 10 * m0 // 3 + 3
    if m0 not in Tcache:
        Tcache[m0] = T(m0)
    if m0 + 3 not in Tcache:
        Tcache[m0 + 3] = T(m0 + 3)
    V0, E0 = Tcache[m0]
    Va, Ea = add_deg3(V0, E0, n - n0)
    best = len(Ea); how = f"T({m0})+{n-n0}"
    assert len(Va) == n
    if n > n0:
        V1, E1 = Tcache[m0 + 3]
        Vb, Eb = del_A(V1, E1, n0 + 10 - n)
        assert len(Vb) == n
        if len(Eb) > best:
            best, how = len(Eb), f"T({m0+3})-{n0+10-n}"
    paper = Fr(9, 2) * n - Fr(23, 2) - Fr(3, 2) * min(n - n0, n0 + 10 - n)
    lb = Fr(9, 2) * n - 19
    rows.append((n, best, how, paper, lb))
    if Fr(best) != paper or Fr(best) < lb:
        bad.append((n, best, paper, lb))
print("formul (4.5n-11.5-1.5*min(n-n0, n0+10-n)) == gercek kenar sayisi, n=73..200:", not bad, bad[:5])
print("her n=73..200 icin gercek >= 4.5n-19:", all(Fr(r[1]) >= r[4] for r in rows))
slack = {}
for n, b, how, p, lb in rows:
    slack.setdefault(n % 10, set()).add(float(Fr(b) - Fr(9, 2) * n))
print("gercek - 4.5n, n mod 10 sinifina gore:", {r: sorted(s) for r, s in sorted(slack.items())})
print("ornekler:", [(r[0], r[1], r[2]) for r in rows if r[0] in (73, 74, 77, 78, 79, 82, 83, 88, 198)])


# (3) uclu sinir ve kubik aile
def D(p):
    return (p * ((p - 1) // 2)) // 3 - (1 if p % 6 == 5 else 0)


def pmin(n):
    p = 0
    while p + D(p) < n - 2:
        p += 1
    return p


def triple(n):
    return 5 * n - 9 - 3 * pmin(n)


def cubic(n):
    # a(4m+3) >= 17m+2 for m = 7 or m >= 9; eksik kose basina -5; en kucuk uygun m >= ceil((n-3)/4)
    m = -(-(n - 3) // 4)
    if m == 8:
        m = 9
    if m < 7:
        return None
    return 17 * m + 2 - 5 * (4 * m + 3 - n)


def hyper(n):
    m0 = 21 + 3 * ((n - 73) // 10)
    n0 = 10 * m0 // 3 + 3
    return Fr(9, 2) * n - Fr(23, 2) - Fr(3, 2) * min(n - n0, n0 + 10 - n)


N = 20000
def last_fail(f, g, lo):
    return max([n for n in range(lo, N) if not f(n) > g(n)], default=lo - 1) + 1
print("# (3) esikler (n < %d)" % N)
print("uclu > 4.25n-13 her n >=", last_fail(triple, lambda n: 4.25 * n - 13, 10))
print("uclu > kubik aile her n >=", last_fail(triple, cubic, 36))
print("n=69..73 uclu:", [triple(n) for n in range(69, 74)], "kubik:", [cubic(n) for n in range(69, 74)],
      "4.25n-13:", [4.25 * n - 13 for n in range(69, 74)])
print("uclu > 4.5n-11.5 her n >=", last_fail(triple, lambda n: 4.5 * n - 11.5, 10))
print("uclu > hiper her n >=", last_fail(triple, hyper, 73))
print("hiper > kubik her n >=", last_fail(hyper, cubic, 73), " hiper > dongu her n >=",
      last_fail(hyper, lambda n: 4 * n - 10 if n % 2 else 4 * n - 11, 73))
print("tablo satirlari:", [(n, triple(n), cubic(n), str(hyper(n))) for n in (73, 78, 83, 103, 123, 153, 183, 203)])
