#!/usr/bin/env python3
"""Checks for ONSAV.md (Erdos 585, triple family T(m)).  Written independently of hiper_aile.py, but
cross-checked against it (same edge set for the T(m) graph).

  python3 onsav_sina.py sabit         constants: index spans of the base triples, index differences of B-edges
  python3 onsav_sina.py capraz        T(m) built here == hiper_aile.py tam M (edge sets), m = 15..60
  python3 onsav_sina.py tasima N      N random tests of the compression map T(m) -> T(m-3) (Lemma C):
                                      random partial structures H (not 4-regular) with a cyclic gap >= 14;
                                      checks injectivity and that every edge of H maps to an edge.
                                      Also with gap 13 to show the threshold is needed (collisions expected).
  python3 onsav_sina.py gercek N      on "bad" variants (random base triples with span <= 10, so that 4-regular
                                      subgraphs exist): find 4-regular H with HiGHS (random objective), check
                                      the counting bounds of Lemma S (k <= 12, s <= 36 - boundary, m <= 72 + 7 n3
                                      when all gaps <= 13), and, when a gap >= 14 exists, map H to T(m-3) and check
                                      that the image is a 4-regular subgraph.
"""
import random
import subprocess
import sys

BASE_TAM = [[(0, 1), (0, 11), (1, 6)], [(0, 8), (1, 2), (1, 5)],
            [(0, 7), (1, 1), (1, 10)], [(0, 0), (0, 3), (1, 9)]]


# ---------------------------------------------------------------- the graph T(m) for a base
class Fam:
    """G(B; N) with B = GP(m,2), triples (t, j) = base[t] shifted by 3j, j in Z_{m/3}.
    Vertices: ('u1',), ('u2',), ('w',), ('a', t, j), ('b', typ, i)  (typ 0 = x_i, 1 = y_i)."""

    def __init__(self, m, base):
        assert m % 3 == 0
        self.m, self.base = m, base
        self.A = [('a', t, j) for t in range(len(base)) for j in range(m // 3)]
        self.B = [('b', c, i) for c in (0, 1) for i in range(m)]
        self.V = [('u1',), ('u2',), ('w',)] + self.A + self.B

    def triple(self, a):
        _, t, j = a
        return {('b', c, (o + 3 * j) % self.m) for c, o in self.base[t]}

    def bedge(self, b1, b2):
        (_, c1, i1), (_, c2, i2) = b1, b2
        d = (i2 - i1) % self.m
        if c1 != c2:
            return d == 0
        if c1 == 0:
            return d in (1, self.m - 1)
        return d in (2, self.m - 2)

    def adj(self, v, w):
        if v == w:
            return False
        k = {v[0], w[0]}
        if 'u1' in k:
            return True
        if 'u2' in k:
            return 'w' not in k
        if 'w' in k:
            return 'a' in k
        if k == {'a'}:
            return False
        if k == {'b'}:
            return self.bedge(v, w)
        a, b = (v, w) if v[0] == 'a' else (w, v)
        return b in self.triple(a)

    def edges(self):
        idx = {v: n for n, v in enumerate(self.V)}
        E = set()
        for n, v in enumerate(self.V):
            for w in self.V[n + 1:]:
                if self.adj(v, w):
                    E.add((idx[v], idx[w]))
        return E


# ---------------------------------------------------------------- the compression map of Lemma C
def gaps(S, m):
    s = sorted(S)
    return [((s[(k + 1) % len(s)] - s[k]) % m) or m for k in range(len(s))], s


def compress(fam, Hv, G=14):
    """Hv: vertex set of H (contains at least one vertex of B).  Returns phi (dict) into Fam(m-3) or None
    if S has no cyclic gap >= G.  Follows the proof in ONSAV.md literally."""
    m = fam.m
    S = {v[2] for v in Hv if v[0] == 'b'}
    g, s = gaps(S, m)
    k = max(range(len(s)), key=lambda k: g[k])
    if g[k] < G:
        return None
    q = s[(k + 1) % len(s)]            # first element of S after the big gap
    rho = -3 * (q // 3)                # rotation by a multiple of 3: q -> q mod 3 in {0,1,2}
    lift = lambda i: (i + rho) % m      # integer representative in [0, m-1]
    phi = {}
    m2 = m - 3
    for v in Hv:
        if v[0] in ('u1', 'u2', 'w'):
            phi[v] = v
        elif v[0] == 'b':
            L = lift(v[2])
            assert L <= m - 4, "S must lie in [0, m-4] after rotation"
            phi[v] = ('b', v[1], L % m2)
    for v in Hv:
        if v[0] != 'a':
            continue
        _, t, j = v
        U = [b for b in Hv if b[0] == 'b' and b in fam.triple(v) and fam.adj(v, b)]
        assert U, "every vertex a of H has a neighbour in B (caller guarantees)"
        Js = set()
        for b in U:
            u = lift(b[2])
            offs = [o for c, o in fam.base[t] if c == b[1] and (o + 3 * j) % m == b[2]]
            assert len(offs) == 1
            # u = o + 3j + m*k + rho  ->  J = (u - o)/3
            assert (u - offs[0]) % 3 == 0
            Js.add((u - offs[0]) // 3)
        assert len(Js) == 1, f"used vertices of one triple got different lifts: {Js}"
        J = Js.pop()
        phi[v] = ('a', t, J % (m2 // 3))
    return phi


def check_map(fam, Hv, HE, phi):
    """phi injective, kinds kept, every edge of H (list of vertex pairs) maps to an edge of Fam(m-3)."""
    fam2 = Fam(fam.m - 3, fam.base)
    img = [phi[v] for v in Hv]
    inj = len(set(img)) == len(img)
    ok_e = all(fam2.adj(phi[x], phi[y]) for x, y in HE)
    return inj, ok_e


# ---------------------------------------------------------------- commands
def cmd_sabit():
    print("base triples of T(m) (hiper_aile.py BASE['tam']):")
    L = 0
    for t, bt in enumerate(BASE_TAM):
        offs = [o for _, o in bt]
        span = max(offs) - min(offs)
        L = max(L, span)
        print(f"  t={t} {bt}: index span {span}")
    print(f"L = max span = {L}")
    # is the span the cyclic span too (no shorter cyclic arc)?  for m >= 2L+1 the shortest arc is the integer one
    for m in (21, 24, 27, 30):
        fam = Fam(m, BASE_TAM)
        diffs = set()
        for b1 in fam.B:
            for b2 in fam.B:
                if fam.bedge(b1, b2):
                    d = (b2[2] - b1[2]) % m
                    diffs.add(min(d, m - d))
        print(f"  m={m}: cyclic index differences of B-edges: {sorted(diffs)}")
    # every vertex of B in exactly two triples, number of triples, distinct triples
    for m in range(15, 61, 3):
        fam = Fam(m, BASE_TAM)
        cnt = {b: 0 for b in fam.B}
        sets = set()
        for a in fam.A:
            T = fam.triple(a)
            assert len(T) == 3
            sets.add(frozenset(T))
            for b in T:
                cnt[b] += 1
        print(f"  m={m}: |A|={len(fam.A)} distinct triples={len(sets)} B-vertex multiplicities={sorted(set(cnt.values()))}")


def cmd_capraz():
    import os
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # adaylar/s3_e585_ayni_koseli_iki_cevrim (hiper_aile.py)
    sys.path.insert(0, here)
    import hiper_aile
    for m in range(15, 61, 3):
        n, e = hiper_aile.graph(m, "tam")
        fam = Fam(m, BASE_TAM)
        # hiper_aile numbering: u1, u2, w, a's base by base (t major, j minor), x_0..x_{m-1}, y_0..y_{m-1}
        assert fam.V[3:3 + len(fam.A)] == [('a', t, j) for t in range(4) for j in range(m // 3)]
        mine = fam.edges()
        theirs = set(map(tuple, e))
        print(f"m={m}: n={n} edges here={len(mine)} hiper_aile={len(theirs)} equal={mine == theirs} 15m+2={15*m+2}")
        assert mine == theirs and len(mine) == 15 * m + 2


def random_structure(fam, G, rng):
    """random vertex set and edge set (H need not be 4-regular): all of S inside an arc of length m - G,
    so that the cyclic gap is exactly >= G.  Includes vertices a whose used vertices sit at both ends."""
    m = fam.m
    start = rng.randrange(m)
    width = m - G                       # S inside {start, ..., start + width}
    Hv = {('u1',), ('u2',), ('w',)}
    HE = [(('u1',), ('u2',)), (('u1',), ('w',))]
    inside = lambda i: (i - start) % m <= width
    # vertices a: pick triples, use a random nonempty subset of their vertices that lie inside the arc
    cand = [a for a in fam.A if any(inside(b[2]) for b in fam.triple(a))]
    for a in rng.sample(cand, min(len(cand), rng.randrange(1, 16))):
        T = [b for b in fam.triple(a) if inside(b[2])]
        U = rng.sample(T, rng.randrange(1, len(T) + 1))
        Hv.add(a)
        Hv.update(U)
        HE += [(a, b) for b in U] + [(a, ('w',)), (('u1',), a), (('u2',), a)]
    # force both ends of the arc to be present
    for i in (start, (start + width) % m):
        Hv.add(('b', rng.randrange(2), i))
    # extra B vertices and all B-edges among chosen B vertices, a random half of them
    for _ in range(rng.randrange(0, 20)):
        Hv.add(('b', rng.randrange(2), (start + rng.randrange(width + 1)) % m))
    Bs = [v for v in Hv if v[0] == 'b']
    for x in Bs:
        if rng.random() < 0.5:
            HE.append((('u1',), x))
        for y in Bs:
            if x < y and fam.bedge(x, y) and rng.random() < 0.7:
                HE.append((x, y))
    return Hv, HE


def cmd_tasima(N):
    rng = random.Random(585)
    bases = [BASE_TAM] + [random_base(rng) for _ in range(5)]
    for G in (14, 13):
        bad_inj = bad_edge = runs = 0
        for it in range(N):
            base = bases[it % len(bases)]
            m = rng.choice([24, 27, 30, 33, 36, 45, 60, 90])
            fam = Fam(m, base)
            Hv, HE = random_structure(fam, G, rng)
            phi = compress(fam, Hv, G)
            if phi is None:
                continue
            runs += 1
            inj, ok = check_map(fam, Hv, HE, phi)
            bad_inj += not inj
            bad_edge += not ok
        print(f"gap threshold {G}: runs={runs} non-injective={bad_inj} edge-not-kept={bad_edge}")
        if G == 14:
            assert bad_inj == 0 and bad_edge == 0


def random_base(rng, L=10, k=4):
    out = []
    while len(out) < k:
        bt = set()
        while len(bt) < 3:
            bt.add((rng.randrange(2), rng.randrange(L + 1)))
        offs = [o for _, o in bt]
        if max(offs) - min(offs) <= L:
            out.append(sorted(bt))
    return out


def four_reg(fam, rng, cuts=False):
    """one 4-regular subgraph of T(m) with a random objective (HiGHS), or None."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    idx = {v: n for n, v in enumerate(fam.V)}
    E = sorted(fam.edges())
    n, me = len(fam.V), len(E)
    a = lil_matrix((n + 1, me + n))
    for k, (i, j) in enumerate(E):
        a[i, k] = a[j, k] = 1
    for v in range(n):
        a[v, me + v] = -4
        a[n, me + v] = 1
    lo = np.zeros(n + 1); hi = np.zeros(n + 1); lo[n], hi[n] = 1, n
    c = np.array([rng.uniform(-1, 1) for _ in range(me + n)])
    r = milp(c=c, constraints=LinearConstraint(a.tocsr(), lo, hi), integrality=np.ones(me + n),
             bounds=Bounds(0, 1), options={"time_limit": 10})
    if r.x is None:
        return None
    x = np.rint(r.x).astype(int)
    Hv = [fam.V[v] for v in range(n) if x[me + v]]
    HE = [(fam.V[i], fam.V[j]) for k, (i, j) in enumerate(E) if x[k]]
    return Hv, HE


def boundary(fam, Bset):
    return sum(1 for b in Bset for c in fam.B if fam.bedge(b, c) and c not in Bset)


def cmd_gercek(N):
    rng = random.Random(1201)
    found = mapped = 0
    worst = {}
    for it in range(N):
        base = random_base(rng)
        m = rng.choice([24, 27, 30])
        fam = Fam(m, base)
        res = four_reg(fam, rng)
        if res is None:
            continue
        Hv, HE = res
        deg = {v: 0 for v in Hv}
        for x, y in HE:
            deg[x] += 1; deg[y] += 1
        assert all(d == 4 for d in deg.values())
        found += 1
        k = sum(v[0] == 'a' for v in Hv)
        Bset = {v for v in Hv if v[0] == 'b'}
        s = len(Bset)
        d = boundary(fam, Bset)
        S = {v[2] for v in Bset}
        g, _ = gaps(S, m)
        n3 = sum(x >= 3 for x in g)
        assert k <= 12 and s <= 2 * k + 12 - d and s <= 36 - d, (k, s, d)
        assert d >= 2 * n3, (d, n3)
        if max(g) <= 13:
            assert m <= 72 + 7 * n3
        if max(g) >= 14:
            phi = compress(fam, Hv, 14)
            inj, ok = check_map(fam, Hv, HE, phi)
            assert inj and ok, "image of a 4-regular subgraph is not a 4-regular subgraph"
            mapped += 1
        worst[it] = (m, k, s, d, n3, max(g))
        print(f"  it={it} m={m} k={k} s={s} boundary={d} n3={n3} maxgap={max(g)} mapped={max(g) >= 14}", flush=True)
    print(f"4-regular subgraphs found: {found}; mapped to T(m-3) and verified: {mapped}")
    if worst:
        print("max k, s, boundary seen:", max(w[1] for w in worst.values()), max(w[2] for w in worst.values()),
              max(w[3] for w in worst.values()))


if __name__ == "__main__":
    c = sys.argv[1] if len(sys.argv) > 1 else ""
    if c == "sabit":
        cmd_sabit()
    elif c == "capraz":
        cmd_capraz()
    elif c == "tasima":
        cmd_tasima(int(sys.argv[2]))
    elif c == "gercek":
        cmd_gercek(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
