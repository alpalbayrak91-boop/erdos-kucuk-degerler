"""Referee re-run: toolchain positive controls, then T1 and T2 of the paper (transposed marks, 23 blocks)."""
import sys, time
from itertools import combinations
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zarlib import BIN, catalogue, projections, loads_of, has_clique, border_run, stamp

t0 = time.time()
# ---- T1: 9-column, W_j >= 14 : p=9, 23 blocks, load >= 86, floor 9, cap 23
t1 = time.time()
e1 = projections(9, 23, 86, 9, 23)
print(stamp(), f'T1 projections = {len(e1)} (paper: 276) [{time.time()-t1:.1f}s]', flush=True)
outs, sizes = border_run('borders24', ('inside', 9, 23, 14, 9, 23, 234, '--gain'), e1, jobs=2)
print(stamp(), 'T1 border outputs:', outs, sizes, f'[{time.time()-t1:.1f}s]', flush=True)

# ---- T2: high column, 7<=h<=10, W>=13 : p=10, 23 blocks, load >= 93, floor 8, c8 <= 3
t2 = time.time()
e2 = projections(10, 23, 93, 8, 23)
keep = []
for line in e2:
    b, L = loads_of(line, 10)
    if L.count(8) <= 3:
        assert not has_clique(b, 8), 'T2: an extra row through the column is possible'
        keep.append(line)
print(stamp(), f'T2 raw = {len(e2)} filtered = {len(keep)} (paper: 24/24) [{time.time()-t2:.1f}s]', flush=True)
outs, sizes = border_run('borders24', ('inside', 10, 23, 13, 9, 23, 234, '--gain'), keep, jobs=2)
print(stamp(), 'T2 border outputs:', outs, sizes, f'[{time.time()-t2:.1f}s]', flush=True)
print(stamp(), f'DONE total {time.time()-t0:.1f}s', flush=True)
