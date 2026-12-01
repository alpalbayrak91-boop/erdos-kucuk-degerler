#!/usr/bin/python3
"""Independent brute-force checker (shares no code with enc.py).
usage: check_matrix.py matrix.json [weight] [rowdeg,comma] [coldeg,comma]"""
import sys, json, itertools
M = json.load(open(sys.argv[1]))
R, C = len(M), len(M[0])
w = sum(map(sum, M))
bad = 0
rows = [frozenset(j for j in range(C) if M[i][j]) for i in range(R)]
for a, b, c in itertools.combinations(range(R), 3):
    if len(rows[a] & rows[b] & rows[c]) >= 3: bad += 1
# column-side as a second, independent count
cols = [frozenset(i for i in range(R) if M[i][j]) for j in range(C)]
badc = sum(1 for a, b, c in itertools.combinations(range(C), 3) if len(cols[a] & cols[b] & cols[c]) >= 3)
rd = [len(r) for r in rows]; cd = [len(c) for c in cols]
print(f'{R}x{C} weight={w} K33(row triples)={bad} K33(col triples)={badc}')
print('rowdeg', rd); print('coldeg', cd)
ok = bad == 0 and badc == 0
if len(sys.argv) > 2 and sys.argv[2] != '-': ok &= (w == int(sys.argv[2]))
if len(sys.argv) > 3: ok &= (rd == list(map(int, sys.argv[3].split(','))))
if len(sys.argv) > 4: ok &= (cd == list(map(int, sys.argv[4].split(','))))
print('CHECK', 'OK' if ok else 'FAILED')
