#!/usr/bin/env python3
"""Build the lower-bound table of the note from data/lower_bounds.csv.

Input  data/lower_bounds.csv : one witness per n (snapshot of the record table, 1 <= n <= 80).
Output data/table.csv        : the table after closing it under two operations that preserve
                               "no nonempty 4-regular subgraph" (and goodness):
                                 (D) delete a vertex of minimum degree  (n+1 -> n, edges - delta);
                                 (P) add a vertex of degree 3            (n-1 -> n, edges + 3).
                               A row is replaced only if the operation gives strictly more edges;
                               the derived witness graph6 is written out.
       table.tex             : the LaTeX table included by main.tex.
Nothing is typed by hand: every number in table.tex is read from a decoded graph6 string.

usage (from the repository root): python3 papers/e585/scripts/make_table.py
"""
import csv
import os

HERE = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))


def dec(s):
    if ord(s[0]) == 126:
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
        body = s[4:]
    else:
        n = ord(s[0]) - 63
        body = s[1:]
    bits = [(ord(c) - 63) >> (5 - k) & 1 for c in body for k in range(6)]
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    return n, [p for p, b in zip(pairs, bits) if b]


def enc(n, edges):
    es = {(min(i, j), max(i, j)) for i, j in edges}
    bits = [1 if (i, j) in es else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    if n <= 62:
        head = chr(63 + n)
    else:
        head = "~" + "".join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0))
    return head + "".join(chr(63 + int("".join(map(str, bits[k:k + 6])), 2))
                          for k in range(0, len(bits), 6))


def delete_min_degree(n, edges):
    deg = [0] * n
    for i, j in edges:
        deg[i] += 1
        deg[j] += 1
    v = min(range(n), key=lambda x: (deg[x], x))
    rel = lambda x: x - (x > v)  # noqa: E731
    return n - 1, [(rel(i), rel(j)) for i, j in edges if v not in (i, j)], deg[v]


def add_degree3(n, edges):
    return n + 1, edges + [(0, n), (1, n), (2, n)]


# A006856(k), k = 0..14: maximum number of edges of a graph on k vertices with no 3- or 4-cycle (OEIS).
A006856 = [0, 0, 1, 2, 3, 5, 6, 8, 10, 12, 15, 16, 18, 21, 23]


# A001839(p), p = 0..40: packing numbers D(p), the maximum number of triples on p points pairwise
# sharing at most one point (OEIS b-file; D(0) = 0).
A001839 = [0, 0, 0, 1, 1, 2, 4, 7, 8, 12, 13, 17, 20, 26, 28, 35, 37, 44, 48, 57, 60, 70, 73, 83, 88,
           100, 104, 117, 121, 134, 140, 155, 160, 176, 181, 197, 204, 222, 228, 247, 253]


def triple_bound(n):
    """Proposition 5.6 with a maximum packing: max over p of 2p + 5l + 1, l = min(D(p), n - 2 - p) >= 0."""
    best = 0
    for p in range(0, min(n - 2, len(A001839) - 1) + 1):
        l = min(A001839[p], n - 2 - p)
        if l >= 0:
            best = max(best, 2 * p + 5 * l + 1)
    return best


def proved(n):
    """P(n): the maximum of the bounds of the hand-proved results of the note, namely
    Corollary 4.2 (join K_2 v H, n <= 16), Theorem 5.2 (cycle family: 4n - 10 for odd n >= 17,
    4n - 11 for even n >= 16) and Proposition 5.6 (join with a maximum triple packing),
    closed under Lemma 2.1(d) (adding a vertex of degree 3)."""
    best = {}
    for k in range(1, n + 1):
        v = 0
        if 2 <= k <= 16:
            v = 2 * k - 3 + A006856[k - 2]
        if k >= 16:
            v = max(v, 4 * k - 10 if k % 2 else 4 * k - 11)
        if k >= 2:
            v = max(v, triple_bound(k))
        if k >= 4:
            v = max(v, best[k - 1] + 3)
        best[k] = v
    return best[n]


def label(how):
    """LaTeX wording of the provenance column."""
    import re
    fixed = {
        "exhaustive": "extremal graph",
        "K_2 join Petersen": "$K_2\\vee{}$Petersen",
        "K_2 join H": "$K_2\\vee H$",
        "search": "search",
        "search; also K_2 join H": "search; also $K_2\\vee H$",
        "+3 step": "row $n-1$ plus a vertex of degree 3",
        "pair merge": "pair merge",
        "cubic family m=10": "cubic family, $m=10$",
        "pair merge minus 1 hyperedge vertex": "pair merge minus one vertex $a$",
        "pair merge minus 2 hyperedge vertices": "pair merge minus two vertices $a$",
        "three-orbit system m=15": "$U(15)$",
    }
    if how in fixed:
        return fixed[how]
    m = re.fullmatch(r"(T\(\d+\)|T'\(18\))( minus (\d))?", how)
    if m:
        return f"${m.group(1)}$" + (f" minus {m.group(3)} vertex $a$" if m.group(3) == "1" else (f" minus {m.group(3)} vertices $a$" if m.group(2) else ""))
    m = re.fullmatch(r"degree-3 vertex added to the n=(\d+) row", how)
    if m:
        return f"row {m.group(1)} plus a vertex of degree 3$^*$"
    m = re.fullmatch(r"n=(\d+) row minus a vertex of degree (\d+)", how)
    if m:
        return f"row {m.group(1)} minus a vertex of degree {m.group(2)}$^*$"
    raise ValueError(how)


def main():
    rows = list(csv.DictReader(open(os.path.join(HERE, "data/lower_bounds.csv"))))
    T = {}
    for r in rows:
        n, edges = dec(r["graph6"])
        assert n == int(r["n"]) and len(edges) == int(r["edges"]), r["n"]
        T[n] = dict(edges=len(edges), g6=r["graph6"], status=r["status"],
                    how=r["construction"], file=r["witness_file"], derived="")
    N = max(T)
    changed = True
    while changed:
        changed = False
        for n in range(2, N + 1):          # (P) from n-1
            m, e = dec(T[n - 1]["g6"])
            if m >= 3 and len(e) + 3 > T[n]["edges"]:
                m2, e2 = add_degree3(m, e)
                T[n].update(edges=len(e2), g6=enc(m2, e2), status="lower",
                            how=f"degree-3 vertex added to the n={n - 1} row",
                            file="papers/e585/data/table.csv", derived="P")
                changed = True
        for n in range(N - 1, 0, -1):       # (D) from n+1
            m, e = dec(T[n + 1]["g6"])
            m2, e2, d = delete_min_degree(m, e)
            if len(e2) > T[n]["edges"]:
                T[n].update(edges=len(e2), g6=enc(m2, e2), status="lower",
                            how=f"n={n + 1} row minus a vertex of degree {d}",
                            file="papers/e585/data/table.csv", derived="D")
                changed = True
    for n in T:                             # sanity: decode again
        m, e = dec(T[n]["g6"])
        assert m == n and len(e) == T[n]["edges"]
    with open(os.path.join(HERE, "data/table.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["n", "edges", "status", "construction", "derived", "witness_file", "graph6"])
        for n in sorted(T):
            t = T[n]
            w.writerow([n, t["edges"], t["status"], t["how"], t["derived"], t["file"], t["g6"]])
    tex = []
    for n in sorted(T):
        t = T[n]
        if t["file"].endswith(".csv"):
            f = "CSV"
        else:
            f = "\\texttt{" + os.path.basename(t["file"]).replace("_", "\\_") + "}"
        val = str(t["edges"]) if t["status"] == "exact" else "$\\ge " + str(t["edges"]) + "$"
        tex.append(f"{n} & {val} & {proved(n)} & {label(t['how'])} & {f} \\\\")
    open(os.path.join(HERE, "table.tex"), "w").write("\n".join(tex) + "\n")
    print("rows", len(T), "derived", sum(1 for t in T.values() if t["derived"]))
    for n in sorted(T):
        if T[n]["derived"]:
            print(n, T[n]["edges"], T[n]["how"])


if __name__ == "__main__":
    main()
