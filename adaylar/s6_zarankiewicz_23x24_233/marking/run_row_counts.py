"""Referee: re-enumerate the row-side projection catalogues (no completion test) to check the paper's counts
R1a=389, R1b=844 (from p=11, 22 blocks, load>=94) and R2=1390 (p=10, 22 blocks, load>=89), plus the no-8-clique checks."""
import sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zarlib import projections, loads_of, has_clique, stamp
for p, tot in ((10, 89), (11, 94)):
    t = time.time()
    e = projections(p, 22, tot, 8, 22, ten='ten_points')
    le5 = eq6 = clq = 0
    for line in e:
        b, L = loads_of(line, p)
        c8 = L.count(8)
        if c8 <= 5 or (p == 11 and c8 == 6):
            if has_clique(b, 8):
                clq += 1
            if c8 <= 5: le5 += 1
            else: eq6 += 1
    print(stamp(), f'p={p} total>={tot}: raw={len(e)} c8<=5: {le5} c8=6: {eq6} with 8-clique: {clq} [{time.time()-t:.1f}s]', flush=True)
