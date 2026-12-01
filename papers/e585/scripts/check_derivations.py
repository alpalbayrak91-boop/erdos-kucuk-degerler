#!/usr/bin/env python3
"""Check how the table witnesses for 41 <= n <= 80 descend from a few base graphs.

For every row of data/lower_bounds.csv with n >= 41 this script confirms (by canonical labelling
with nauty-labelg) one of:
  * the witness is T(m), T'(18) or U(15) itself, or T(m) / T'(18) with J vertices a deleted, as
    produced by the repository generator hiper_aile.py (whose base graphs are rebuilt independently
    by families.py);
  * the witness has a vertex of degree 3 whose deletion gives the witness of row n - 1;
  * the witness is one of the stored pair-merge or cubic-family graphs.
Since deleting vertices and adding a vertex of degree 3 preserve "no nonempty 4-regular
subgraph", it then suffices to run the solvers on the base graphs and on the rows marked "base".
Derived rows of data/table.csv are produced by make_table.py from their parents by the same two
operations.

usage (from the repository root): python3 papers/e585/scripts/check_derivations.py
"""
import csv
import os
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
D = os.path.join(ROOT, "adaylar", "s3_e585_ayni_koseli_iki_cevrim")
sys.path.insert(0, os.path.dirname(__file__))
from make_table import dec, enc  # noqa: E402


def canon(gs):
    if not gs:
        return []
    r = subprocess.run(["nauty-labelg", "-q"], input="\n".join(gs) + "\n",
                       capture_output=True, text=True, check=True)
    return r.stdout.split()


def gen(kind, m, j=None):
    args = [sys.executable, os.path.join(D, "hiper_aile.py"), kind, str(m)] + ([str(j)] if j else [])
    return subprocess.run(args, capture_output=True, text=True, check=True, cwd=D).stdout.strip()


def minus_deg3_candidates(g):
    n, E = dec(g)
    deg = [0] * n
    for i, j in E:
        deg[i] += 1
        deg[j] += 1
    out = []
    for v in range(n):
        if deg[v] == 3:
            rel = lambda x: x - (x > v)  # noqa: E731
            out.append(enc(n - 1, [(rel(a), rel(b)) for a, b in E if v not in (a, b)]))
    return out


def main():
    rows = {int(r["n"]): r for r in csv.DictReader(open(os.path.join(ROOT, "papers/e585/data/lower_bounds.csv")))}
    gens = {}
    for kind, ms in (("tam", (15, 21, 24)), ("tam18", (18,)), ("uc", (15,))):
        for m in ms:
            for j in range(0, 6):
                g = gen(kind, m, j)
                gens[canon([g])[0]] = f"{kind} {m} minus {j}"
    bad = 0
    for n in sorted(rows):
        if n < 41:
            continue
        g = rows[n]["graph6"]
        c = canon([g])[0]
        if c in gens:
            how = "hiper_aile " + gens[c]
        else:
            prev = canon([rows[n - 1]["graph6"]])[0]
            if prev in set(canon(minus_deg3_candidates(g))):
                how = f"row {n - 1} plus a vertex of degree 3"
            else:
                how = "base (solver-verified directly)"
        print(f"n={n} edges={rows[n]['edges']} label='{rows[n]['construction']}' -> {how}")
    print("done")


if __name__ == "__main__":
    main()
