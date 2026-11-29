#!/usr/bin/env python3
"""Checks the table "Best lower bounds known here" (n = 14..80) and the three values n = 83, 93, 103 against the witness files.

usage: hiper_tablo_kontrol.py > out/hiper_tablo_kontrol.log
For each n it decodes the witness with the most edges (tanik/arama_n<n>_m*.g6 for n <= 40, tanik/tablo_n<n>_e*.g6 for
n >= 41, tanik/hiper_tam_* for n = 83, 93, 103), checks the vertex and edge counts, and compares with the older
constructions of this README: the joins K_2 v H (n <= 18), the cycle family, the triple systems (Proposition), the cubic
family (with deleted vertices a) and the +3 step.  It does not test goodness; hiper_sina.sh does.
"""
import glob
import os
import re

from dort_duzenli import dec

A006856 = {12: 18, 13: 21, 14: 23}                      # values quoted in the README (t = 12, 13, 14)
JOIN = {14: 43, 15: 48, 16: 52, 17: 56, 18: 61}          # README: a(14) >= 43, ..., a(18) >= 61


def packing(a):                                          # A001839: Schonheim bound, attained
    return (a * ((a - 1) // 2)) // 3 - (1 if a % 6 == 5 else 0)


def older(n):
    c = {}
    if n in JOIN:
        c["join"] = JOIN[n]
    a = 0
    while a + packing(a) < n - 2:
        a += 1
    c["triple systems"] = 5 * n - 9 - 3 * a
    best = 0
    for m in [7] + list(range(9, 40)):
        for j in range(0, 2 * m + 1):
            if 4 * m + 3 - j == n:
                best = max(best, 17 * m + 2 - 5 * j)
    if best:
        c["cubic family"] = best
    if n >= 16:
        c["cycle family"] = 4 * n - 10 if n % 2 else 4 * n - 11
    return c


def best_witness(n):
    pats = [f"tanik/arama_n{n}_m*.g6"] if n <= 40 else [f"tanik/tablo_n{n}_e*.g6", f"tanik/hiper_tam_*_n{n}_e*.g6"]
    best = None
    for p in pats:
        for f in glob.glob(p):
            nn, e = dec(open(f).read().strip())
            assert nn == n, f
            assert len(e) == int(re.search(r"_[me](\d+)\.g6$", f).group(1)), f
            if best is None or len(e) > best[0]:
                best = (len(e), f)
    return best


if __name__ == "__main__":
    prev = None
    bad = 0
    for n in list(range(14, 81)) + [83, 93, 103]:
        e, f = best_witness(n)
        o = older(n)
        top = max(o.values())
        flag = "ok" if e >= top else "OLDER IS LARGER"
        bad += e < top
        step = "" if prev is None or n - 1 != prev[0] else (" +3rule_ok" if e >= prev[1] + 3 else " below_+3rule")
        print(f"n={n} witness_edges={e} file={os.path.basename(f)} best_older={top} ({max(o, key=o.get)}) {flag}{step}")
        prev = (n, e)
    print(f"rows where an older construction is larger: {bad}")
