"""Referee re-run of T3: long column, >=10 high rows or (h in {8,9} and W>=10): p=11, 23 blocks, load>=98, floor 8, c8<=3."""
import sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zarlib import projections, loads_of, has_clique, border_run, stamp
t = time.time()
e = projections(11, 23, 98, 8, 23)
keep = []
for line in e:
    b, L = loads_of(line, 11)
    if L.count(8) <= 3:
        assert not has_clique(b, 8), 'T3: extra row through the column possible'
        keep.append(line)
print(stamp(), f'T3 raw = {len(e)} filtered = {len(keep)} (paper: 1193/489) [{time.time()-t:.1f}s]', flush=True)
outs, sizes = border_run('borders24', ('inside', 11, 23, 12, 9, 23, 234, '--gain'), keep, jobs=2)
print(stamp(), 'T3 border outputs:', outs, sizes, f'[{time.time()-t:.1f}s]', flush=True)
