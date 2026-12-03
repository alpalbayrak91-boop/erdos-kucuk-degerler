#!/usr/bin/env python3
"""Checks, directly from the definition, the small explicit claims of the note:
  (1) the N = 3 example is a non-starred AP-intersecting family of size 4;
  (2) Proposition 2.1: for 3 <= N <= 14 and every z, the family {[N] minus z} plus all 2- and 3-subsets through z
      is AP-intersecting, non-starred, of size C(N,2)+1;
  (3) by brute force over all families (no pruning tricks): t(N) and t_ns(N) for N = 3, 4, 5;
  (4) the 82-set family W_82 (file given as argv[1], one set per line, integers separated by spaces or commas).
No bit tricks: sets are Python frozensets, progressions are tested on sorted lists.
"""
import itertools, re, sys
from math import comb

def is_ap(s):
    v = sorted(s)
    if not v: return False
    if len(v) <= 2: return True
    d = v[1] - v[0]
    return all(v[i + 1] - v[i] == d for i in range(len(v) - 1))

def ok_family(fam):
    fam = list(fam)
    return len(set(fam)) == len(fam) and all(is_ap(a & b) for a, b in itertools.combinations(fam, 2))

def starred(fam):
    return bool(frozenset.intersection(*fam))

# (1)
ex = [frozenset(x) for x in ({1, 2}, {1, 3}, {2, 3}, {1, 2, 3})]
assert ok_family(ex) and not starred(ex) and len(ex) == 4
print("(1) N=3 example: AP-intersecting, non-starred, size 4: OK")

# (2)
for N in range(3, 15):
    for z in range(1, N + 1):
        rest = [x for x in range(1, N + 1) if x != z]
        fam = [frozenset(rest)] + [frozenset({z, x}) for x in rest] + [frozenset({z, x, y}) for x, y in itertools.combinations(rest, 2)]
        assert ok_family(fam) and not starred(fam) and len(fam) == comb(N, 2) + 1, (N, z)
print("(2) Proposition 2.1 construction, 3 <= N <= 14, all z: OK")

# (3) brute force by plain backtracking over all cliques (tiny N only)
def brute(N):
    V = [frozenset(c) for k in range(1, N + 1) for c in itertools.combinations(range(1, N + 1), k)]
    adj = {a: {b for b in V if b != a and is_ap(a & b)} for a in V}
    best = [0, 0]  # all, non-starred
    def rec(cl, cand):
        if cl:
            best[0] = max(best[0], len(cl))
            if not starred(cl): best[1] = max(best[1], len(cl))
        for i, v in enumerate(cand):
            rec(cl + [v], [u for u in cand[i + 1:] if u in adj[v]])
    rec([], V)
    return best
for N, (t, tns) in {3: (4, 4), 4: (7, 7), 5: (12, 11)}.items():
    got = brute(N)
    assert got == [t, tns], (N, got)
    print(f"(3) brute force N={N}: t={got[0]} t_ns={got[1]}: OK")

# (4)
if len(sys.argv) > 1:
    fam = []
    for line in open(sys.argv[1]):
        nums = [int(x) for x in re.findall(r"\d+", line.split('#')[0])]
        if nums: fam.append(frozenset(nums))
    assert len(fam) == 82 and all(max(a) <= 13 and min(a) >= 1 for a in fam)
    assert ok_family(fam) and frozenset.intersection(*fam) == frozenset({7})
    prof = [sum(1 for a in fam if len(a) == k) for k in range(1, 6)]
    assert prof == [1, 12, 58, 8, 3], prof
    print("(4) W_82: 82 distinct sets, all 3321 pairs meet in a nonempty AP, common element 7, size profile", prof, ": OK")
