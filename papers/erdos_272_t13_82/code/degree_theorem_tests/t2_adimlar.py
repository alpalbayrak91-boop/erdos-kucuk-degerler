#!/usr/bin/env python3
"""T2: check every step of the proof of Theorem thm:degree on many valid families G.

Families G: every member contains z, pairwise intersections are APs (nonempty: contain z),
every member meets Q in a nonempty AP.  Quantities exactly as in the note (Notation paragraph).

Usage: t2_adimlar.py NMIN NMAX FAMILIES_PER_N SEED
"""
import sys, random, itertools, re, glob, os
from math import comb, gcd

def is_ap(elems):
    v = sorted(elems)
    if not v:
        return False
    if len(v) <= 2:
        return True
    d = v[1] - v[0]
    return all(v[i + 1] - v[i] == d for i in range(len(v) - 1))

def bad(u, v):
    # {0,u,v} not an AP  (u,v nonzero, distinct)
    return not is_ap([0, u, v])

def analyse(N, z, Q, G):
    """G: list of frozensets in absolute coords 1..N. Returns dict of checks; raises on invalid family."""
    Qs = frozenset(Q)
    # validity
    assert len(set(G)) == len(G)
    for A in G:
        assert z in A and is_ap(A & Qs) , ("member invalid", A)
    for A, B in itertools.combinations(G, 2):
        assert is_ap(A & B), ("pair invalid", A, B)
    # translate
    T = [frozenset(x - z for x in A) for A in G]
    I = [x - z for x in range(1, N + 1) if x != z]
    Qt = frozenset(x - z for x in Q)
    Ct = frozenset(I) - Qt
    q, c = len(Qt), len(Ct)
    assert q + c == N - 1
    X = [A for A in T if len(A) <= 2]
    Y = [A for A in T if len(A) == 3]
    Z = [A for A in T if len(A) >= 4]
    K = set()
    for A in Z:
        nz = sorted(A - {0})
        for u, v in itertools.combinations(nz, 2):
            if bad(u, v):
                K.add((u, v))
    KQ = {p for p in K if p[0] in Qt or p[1] in Qt}
    KC = {p for p in K if p[0] in Ct and p[1] in Ct}
    assert len(KQ) + len(KC) == len(K)
    # AP members of Z, by difference; two-sided wide
    Sd = {}
    crooked = []
    for A in Z:
        if is_ap(A):
            v = sorted(A)
            d = v[1] - v[0]
            l = -v[0] // d
            r = v[-1] // d
            assert v[0] == -l * d and v[-1] == r * d and l + r >= 3
            Sd.setdefault(d, []).append((A, l, r))
        else:
            crooked.append(A)
    wide_d = {d for d, lst in Sd.items() if any(l >= 2 and r >= 2 for (_, l, r) in lst)}
    g = len(wide_d)
    res = {}
    res['step1'] = len(X) <= q
    res['step2'] = len(Y) <= comb(N - 1, 2) - comb(c, 2) - len(KQ)
    res['step3'] = len(Z) <= len(K) + g
    res['step4'] = g <= c
    res['total'] = len(G) <= comb(N, 2)
    # per-line
    line_ok = True; line_strict_ok = True
    pools = []
    for d, lst in Sd.items():
        Pd = set()
        for (A, l, r) in lst:
            nz = sorted(A - {0})
            for u, v in itertools.combinations(nz, 2):
                if bad(u, v) and gcd(abs(u), abs(v)) == d:
                    Pd.add((u, v))
        pools.append(Pd)
        if not len(lst) <= len(Pd) + 1:
            line_ok = False
        if d not in wide_d and not len(lst) <= len(Pd):
            line_strict_ok = False
    res['line'] = line_ok
    res['line_strict'] = line_strict_ok
    # pools pairwise disjoint and inside K
    allpool = set()
    disj = True
    for P in pools:
        if allpool & P:
            disj = False
        allpool |= P
    res['pools_disjoint_inK'] = disj and allpool <= K
    # Fact 2: each crooked member has a bad pair lying in no other member of Z
    f2 = True; priv_pairs = []
    for A in crooked:
        nz = sorted(A - {0})
        found = None
        for u, v in itertools.combinations(nz, 2):
            if bad(u, v) and not any((u in B and v in B) for B in Z if B != A):
                found = (u, v); break
        if found is None:
            f2 = False
        else:
            priv_pairs.append(found)
    res['fact2'] = f2
    res['priv_disjoint'] = (len(set(priv_pairs)) == len(priv_pairs)) and not (set(priv_pairs) & allpool)
    # Step 4 inner claims
    s4 = True
    for d in wide_d:
        Wd = {-2 * d, -d, d, 2 * d}
        for (A, l, r) in Sd[d]:
            if l >= 2 and r >= 2:
                R = A & Qt
                if not (R and is_ap(R) and 0 not in R and len(R & Wd) <= 2 and Wd <= frozenset(I) and len(Ct & Wd) >= 2):
                    s4 = False
    res['step4_inner'] = s4
    # count of (x,d) pairs
    res['xd_count'] = sum(1 for x in Ct for d in wide_d if x in {-2 * d, -d, d, 2 * d}) >= 2 * g
    info = dict(size=len(G), X=len(X), Y=len(Y), Z=len(Z), K=len(K), KQ=len(KQ), KC=len(KC), g=g, c=c, q=q,
                crooked=len(crooked))
    return res, info

# ---------------- family generators ----------------
def candidates(N, z, Q):
    Qs = frozenset(Q)
    rest = [x for x in range(1, N + 1) if x != z]
    out = []
    for k in range(0, N):
        for cmb in itertools.combinations(rest, k):
            A = frozenset(cmb) | {z}
            if is_ap(A & Qs):
                out.append(A)
    return out

def greedy(order, start=()):
    fam = list(start)
    for A in order:
        if A in fam:
            continue
        if all(is_ap(A & B) for B in fam):
            fam.append(A)
    return fam

def compatible_seed(seed):
    fam = []
    for A in seed:
        if A not in fam and all(is_ap(A & B) for B in fam):
            fam.append(A)
    return fam

def gen_families(N, z, Q, rng, k):
    V = candidates(N, z, Q)
    Vset = set(V)
    fams = []
    for t in range(k):
        mode = t % 6
        if mode == 0:   # prefer large
            order = sorted(V, key=lambda a: -len(a) + rng.random() * 2.5)
            fams.append(greedy(order))
        elif mode == 1:  # prefer small
            order = sorted(V, key=lambda a: len(a) + rng.random() * 2.5)
            fams.append(greedy(order))
        elif mode == 2:  # Szabo-type windows around z: APs z+jd, j in [-2,2], and their sub-APs through z
            seed = []
            ds = list(range(1, N)); rng.shuffle(ds)
            for d in ds[:rng.randint(1, 4)]:
                for lo in range(0, 3):
                    for hi in range(0, 3):
                        A = frozenset(z + j * d for j in range(-lo, hi + 1))
                        if all(1 <= x <= N for x in A) and A in Vset:
                            seed.append(A)
            rng.shuffle(seed); seed.sort(key=lambda a: -len(a))
            fam = compatible_seed(seed)
            order = sorted(V, key=lambda a: len(a) + rng.random() * 3)
            fams.append(greedy(order, fam))
        elif mode == 3:  # many large AP members
            aps = [A for A in V if len(A) >= 4 and is_ap(A)]
            rng.shuffle(aps)
            fam = compatible_seed(aps)
            order = sorted(V, key=lambda a: -len(a) + rng.random() * 4)
            fams.append(greedy(order, fam))
        elif mode == 4:  # crooked members first
            cr = [A for A in V if len(A) >= 4 and not is_ap(A)]
            rng.shuffle(cr)
            fam = compatible_seed(cr[:rng.randint(1, 40)])
            order = V[:]; rng.shuffle(order)
            fams.append(greedy(order, fam))
        else:            # random order, then random sub-family (non-maximal)
            order = V[:]; rng.shuffle(order)
            fam = greedy(order)
            sub = [A for A in fam if rng.random() < rng.choice([0.3, 0.6, 0.9])]
            fams.append(sub if sub else fam)
    return fams

def load_maxima(N):
    path = f't1f_N{N}.txt'
    out = []
    if not os.path.exists(path):
        return out
    for l in open(path):
        m = re.match(r'z=(\d+) Q=([\d,]*) nv=\d+ max=(\d+).*FAM=([\d;]*)', l)
        if not m:
            continue
        z = int(m.group(1)); Q = [int(x) for x in m.group(2).split(',') if x]
        G = [frozenset(i + 1 for i in range(N) if int(mk) >> i & 1) for mk in m.group(4).split(';') if mk]
        out.append((z, Q, G))
    return out

def main():
    nmin, nmax, per, seed = map(int, sys.argv[1:5])
    rng = random.Random(seed)
    keys = ['step1', 'step2', 'step3', 'step4', 'total', 'line', 'line_strict', 'pools_disjoint_inK',
            'fact2', 'priv_disjoint', 'step4_inner', 'xd_count']
    for N in range(nmin, nmax + 1):
        viol = {k: 0 for k in keys}
        n = 0; nmaxfam = 0
        stats = dict(maxZ=0, maxg=0, maxcrooked=0, maxK=0, fams_with_g=0, fams_with_crooked=0, slack3_0=0, slack_total0=0)
        work = []
        for (z, Q, G) in load_maxima(N):
            work.append((z, Q, G)); nmaxfam += 1
        # random (z,Q)
        rest_all = list(range(1, N + 1))
        trials = 0
        while trials < per:
            z = rng.randint(1, N)
            rest = [x for x in rest_all if x != z]
            mode = rng.random()
            if mode < 0.25:
                Q = rest[:]                      # c = 0
            elif mode < 0.5:
                Q = [x for x in rest if rng.random() < 0.85] or [rng.choice(rest)]
            else:
                Q = [x for x in rest if rng.random() < rng.random()] or [rng.choice(rest)]
            for G in gen_families(N, z, Q, rng, 6):
                work.append((z, Q, G)); trials += 1
        for (z, Q, G) in work:
            res, info = analyse(N, z, Q, G)
            n += 1
            for k in keys:
                if not res[k]:
                    viol[k] += 1
                    print('VIOLATION', k, 'N', N, 'z', z, 'Q', Q, 'G', [sorted(A) for A in G], info, flush=True)
            stats['maxZ'] = max(stats['maxZ'], info['Z'])
            stats['maxg'] = max(stats['maxg'], info['g'])
            stats['maxcrooked'] = max(stats['maxcrooked'], info['crooked'])
            stats['maxK'] = max(stats['maxK'], info['K'])
            stats['fams_with_g'] += info['g'] > 0
            stats['fams_with_crooked'] += info['crooked'] > 0
            stats['slack3_0'] += info['Z'] == info['K'] + info['g'] and info['Z'] > 0
            stats['slack_total0'] += info['size'] == comb(N, 2)
        print(f'N={N} families={n} (exact maxima {nmaxfam}) violations={viol} stats={stats}', flush=True)

if __name__ == '__main__':
    main()
