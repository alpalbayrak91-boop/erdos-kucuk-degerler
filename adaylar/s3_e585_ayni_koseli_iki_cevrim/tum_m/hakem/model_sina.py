#!/usr/bin/python3
"""Hakem: T(m) yapisini kendi kurgumla kur, denetim.tm ile karsilastir; taban gercekleri; T(18) tanigi. Yazan: Claude (hakem)."""
import sys
import os
KL = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # repo copy: tum_m/ (was an absolute local path)
sys.path.insert(0, KL)
import denetim as D
P = [[("x",1),("x",11),("y",6)],[("x",8),("y",2),("y",5)],[("x",7),("y",1),("y",10)],[("x",0),("x",3),("y",9)]]

def mine(m):
    V = ["u1","u2","w"] + [("a",t,j) for t in range(4) for j in range(m//3)] + [("x",i) for i in range(m)] + [("y",i) for i in range(m)]
    E = set()
    for v in V:
        if v != "u1": E.add(frozenset(("u1", v)))
        if v not in ("u1","u2","w"): E.add(frozenset(("u2", v)))
        if isinstance(v, tuple) and v[0] == "a":
            E.add(frozenset(("w", v)))
            for c, o in P[v[1]]: E.add(frozenset((v, (c, (o + 3*v[2]) % m))))
    for i in range(m):
        E |= {frozenset((("x",i),("x",(i+1)%m))), frozenset((("x",i),("y",i))), frozenset((("y",i),("y",(i+2)%m)))}
    return V, E

def main():
    bad = []
    for m in range(15, 61, 3):
        V, E = mine(m)
        n, ED, av, bidx = D.tm(m)
        # map denetim numbering -> mine
        na = len(av)
        def lab(k):
            if k < 3: return ["u1","u2","w"][k]
            if k < 3 + na: t, j = divmod(k-3, m//3); return ("a", t, j)
            v = k - 3 - na
            return ("x", v) if v < m else ("y", v - m)
        ED2 = {frozenset((lab(i), lab(j))) for i, j in ED}
        # degree/multiplicity facts
        hA = {}
        for e in E:
            ee = list(e)
            for p, q in (ee, ee[::-1]):
                if isinstance(p, tuple) and p[0] in "xy" and isinstance(q, tuple) and q[0] == "a":
                    hA[p] = hA.get(p, 0) + 1
        tris = [frozenset((c, (o+3*j) % m) for c, o in P[t]) for t in range(4) for j in range(m//3)]
        ok = (ED2 == E and len(E) == 15*m + 2 and all(hA.get((c,i),0) == 2 for c in "xy" for i in range(m))
              and all(len(T) == 3 for T in tris) and len(set(tris)) == len(tris))
        if not ok: bad.append(m)
    print("tm(m) == kendi kurgum, |E|=15m+2, her B kosesi tam 2 a'ya komsu, uclular farkli 3-kume (m=15..60):", not bad, bad)
    print("acikliklar:", [max(o for _, o in p) - min(o for _, o in p) for p in P])
    for c in "xy":
        offs = [o for p in P for cc, o in p if cc == c]
        print(c, "ofsetleri", offs, "mod3 sayimi", [sum(1 for o in offs if o % 3 == r) for r in range(3)])
    # T(18) tanigi
    n, ED, av, bidx = D.tm(18)
    S = [0, 1, 15, 18, 46, 55]
    used = [(0,15),(0,18),(0,46),(0,55),(1,15),(1,18),(1,46),(1,55),(15,46),(15,55),(18,46),(18,55)]
    Es = set(ED)
    deg = {v: 0 for v in S}
    for i, j in used: deg[i] += 1; deg[j] += 1
    print("T(18) tanigi: kenarlar T(18)'de:", all(e in Es for e in used), "derece:", deg)
    Bv = [v for v in S if v in bidx]; Av = [v for v in S if v in av]
    BE = D.bedges(ED, bidx)
    bd = sum(1 for b, c in BE if (b in Bv) != (c in Bv))
    print("  B-indisleri", sorted(bidx[v] for v in Bv), "k =", len(Av), "s =", len(Bv), "sinir =", bd,
          "C1:", any(bidx[v] < 3 for v in Bv), "C2-C5:", len(Av) <= 12 and len(Bv) <= 36 and len(Bv) + bd <= 2*len(Av) + 12)

main()
