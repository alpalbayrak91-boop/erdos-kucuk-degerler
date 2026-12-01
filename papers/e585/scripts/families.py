#!/usr/bin/env python3
"""Independent re-implementation of the explicit families of the note.

Builds, from the definitions in the note (not from the repository generators):
  * the cycle family G(C_b, F), F = C_b(3) and C_b(3) minus one chord;
  * the cubic family G(GP(m,2), F_3);
  * the hyperedge graphs G(GP(m,2); N): T(m), the three-orbit system U(m), and T'(18);
checks vertex and edge counts against the formulas of the note, checks the necessary
conditions (N0)-(N3) and the structural claims (every vertex of B in exactly two triples,
two triples share at most one vertex), and compares each graph with the witness stored in
the repository by canonical labelling (nauty-labelg).  It does NOT test for 4-regular
subgraphs; use --g6 to print graph6 strings and pipe them into a solver.

usage (from the repository root): python3 papers/e585/scripts/families.py [--g6 FAMILY M]
"""
import itertools
import os
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
TANIK = os.path.join(ROOT, "adaylar", "s3_e585_ayni_koseli_iki_cevrim", "tanik")


def enc(n, edges):
    es = {(min(i, j), max(i, j)) for i, j in edges}
    bits = [1 if (i, j) in es else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    head = chr(63 + n) if n <= 62 else "~" + "".join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0))
    return head + "".join(chr(63 + int("".join(map(str, bits[k:k + 6])), 2))
                          for k in range(0, len(bits), 6))


def canon(gs):
    r = subprocess.run(["nauty-labelg", "-q"], input="\n".join(gs) + "\n",
                       capture_output=True, text=True, check=True)
    return r.stdout.split()


def template(B_vertices, B_edges, hyper):
    """G(B; N): u1, u2, w, one vertex per set in `hyper`, and B."""
    names = ["u1", "u2", "w"] + [("a", k) for k in range(len(hyper))] + list(B_vertices)
    idx = {v: i for i, v in enumerate(names)}
    E = set()
    for v in names:
        if v != "u1":
            E.add((idx["u1"], idx[v]))
        if v not in ("u1", "u2", "w"):
            E.add((idx["u2"], idx[v]))
    for k, N in enumerate(hyper):
        a = idx[("a", k)]
        E.add((idx["w"], a))
        for b in N:
            E.add((a, idx[b]))
    for x, y in B_edges:
        E.add((idx[x], idx[y]))
    E = {(min(i, j), max(i, j)) for i, j in E}
    return len(names), sorted(E)


def gp(m):
    V = [("x", i) for i in range(m)] + [("y", i) for i in range(m)]
    E = set()
    for i in range(m):
        E.add(frozenset([("x", i), ("x", (i + 1) % m)]))
        E.add(frozenset([("x", i), ("y", i)]))
        E.add(frozenset([("y", i), ("y", (i + 2) % m)]))
    return V, [tuple(e) for e in E]


def cycle_family(b, drop_one):
    V = [("b", i) for i in range(b)]
    E = [(("b", i), ("b", (i + 1) % b)) for i in range(b)]
    F = sorted({frozenset([i, (i + 3) % b]) for i in range(b)}, key=sorted)
    if drop_one:
        F = [e for e in F if e != frozenset([0, 3])]
    return template(V, E, [[("b", i) for i in e] for e in F]), len(F)


def cubic_family(m):
    V, E = gp(m)
    F = [[("x", i), ("y", (i + 3) % m)] for i in range(m)] + [[("x", i), ("y", (i - 3) % m)] for i in range(m)]
    return template(V, E, F), F


def parse(t, m, s):
    return (t, (int(s) + 3 * 0) % m)


def shifted(base, m):
    out = []
    for j in range(m // 3):
        for T in base:
            out.append([(t, (i + 3 * j) % m) for t, i in T])
    return out


BASE_T = [[("x", 1), ("x", 11), ("y", 6)], [("x", 8), ("y", 2), ("y", 5)],
          [("x", 7), ("y", 1), ("y", 10)], [("x", 0), ("x", 3), ("y", 9)]]
BASE_U = [[("x", 11), ("y", 0), ("y", 7)], [("x", 1), ("x", 5), ("x", 10)],
          [("y", 2), ("y", 3), ("y", 11)]]
BASE_T18 = [[("x", 14), ("y", 1), ("y", 11)], [("x", 13), ("y", 1), ("y", 8)],
            [("x", 6), ("x", 9), ("y", 0)], [("x", 1), ("x", 5), ("y", 9)]]


def hyper_checks(m, H):
    V, E = gp(m)
    adj = {v: set() for v in V}
    for x, y in E:
        adj[x].add(y)
        adj[y].add(x)
    n0 = n1 = 0
    for N in H:
        for b, c in itertools.combinations(N, 2):
            n0 += c in adj[b]
            n1 += bool(adj[b] & adj[c])
    cover = {v: 0 for v in V}
    for N in H:
        for b in N:
            cover[b] += 1
    n2 = sum(1 for v in V if cover[v] >= 3)
    n3 = sum(1 for A, B in itertools.combinations(H, 2) if len(set(A) & set(B)) >= 2)
    distinct = len({frozenset(N) for N in H}) == len(H)
    return dict(N0=n0, N1=n1, N2=n2, N3=n3, cover=sorted(set(cover.values())), distinct=distinct)


def stored(name):
    p = os.path.join(TANIK, name)
    return [l.strip() for l in open(p) if l.strip()]


def main():
    if len(sys.argv) == 4 and sys.argv[1] == "--g6":
        fam, m = sys.argv[2], int(sys.argv[3])
        if fam == "cubic":
            (n, E), _ = cubic_family(m)
        elif fam == "T":
            n, E = template(*gp(m), shifted(BASE_T, m))
        elif fam == "U":
            n, E = template(*gp(m), shifted(BASE_U, m))
        elif fam == "T18":
            n, E = template(*gp(m), shifted(BASE_T18, m))
        else:
            raise SystemExit("family: cubic | T | U | T18")
        print(enc(n, E))
        return
    bad = 0
    for b in range(7, 21):
        for drop in (False, True):
            (n, E), f = cycle_family(b, drop)
            ok = (n == f + b + 3 and len(E) == 5 * f + 3 * b + 2
                  and len(E) == (4 * n - 10 if not drop else 4 * n - 11))
            bad += not ok
    print(f"cycle family b=7..20: counts {'ok' if not bad else 'FAIL'}")
    for m in [7] + list(range(9, 19)):
        (n, E), F = cubic_family(m)
        ok = n == 4 * m + 3 and len(E) == 17 * m + 2
        hc = hyper_checks(m, F)
        f = [x for x in os.listdir(TANIK) if x.startswith(f"kubik_m{m}_")]
        same = (canon([enc(n, E)])[0] in set(canon(stored(f[0])))) if f else None
        print(f"cubic m={m}: n={n} e={len(E)} counts={'ok' if ok else 'FAIL'} {hc} stored_witness_same={same}")
        bad += not ok
    for fam, base, ms, fn in (("T", BASE_T, [12, 15, 18, 21, 24, 27, 30], "hiper_tam_m{m}_n{n}_e{e}.g6"),
                              ("U", BASE_U, [12, 15, 18, 21, 24, 27, 30], "hiper_uc_m{m}_n{n}_e{e}.g6"),
                              ("T'", BASE_T18, [18], "hiper_tam18_m{m}_n{n}_e{e}.g6")):
        for m in ms:
            H = shifted(base, m)
            n, E = template(*gp(m), H)
            k = len(H)
            if fam == "U":
                ok = n == 3 * m + 3 and len(E) == 13 * m + 2
            else:
                ok = n == 10 * m // 3 + 3 and len(E) == 15 * m + 2
            hc = hyper_checks(m, H)
            name = fn.format(m=m, n=n, e=len(E))
            same = None
            if os.path.exists(os.path.join(TANIK, name)):
                same = canon([enc(n, E)])[0] in set(canon(stored(name)))
            print(f"{fam}({m}): |A|={k} n={n} e={len(E)} counts={'ok' if ok else 'FAIL'} {hc} stored_witness_same={same}")
            bad += not ok
    print("FAILURES", bad)


if __name__ == "__main__":
    main()
