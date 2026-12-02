"""Second execution of the row-side completion tests R1a, R1b (p=11, 22 blocks, load >= 94) and R2 (p=10, load >= 89)
with the referee's toolchain wrapper (zarlib) and Davies's binaries. Weight 234 on 23x24."""
import sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zarlib import projections, loads_of, has_clique, border_run, stamp
t0 = time.time()
e = projections(11, 22, 94, 8, 22)
le5, eq6 = [], []
for line in e:
    b, L = loads_of(line, 11)
    c8 = L.count(8)
    if c8 <= 5:
        assert not has_clique(b, 8); le5.append(line)
    elif c8 == 6:
        assert not has_clique(b, 8); eq6.append(line)
print(stamp(), f'R1 raw={len(e)} le5={len(le5)} eq6={len(eq6)} (paper 1696/389/844) [{time.time()-t0:.0f}s]', flush=True)
for name, keep in (('R1a', le5), ('R1b', eq6)):
    t1 = time.time()
    outs, sizes = border_run('borders', ('inside', 11, 22, 13, 9, 22, 234, '--gain'), keep, jobs=3)
    print(stamp(), name, 'border outputs:', outs, sizes, f'[{time.time()-t1:.0f}s]', flush=True)
t2 = time.time()
e2 = projections(10, 22, 89, 8, 22)
keep = []
for line in e2:
    b, L = loads_of(line, 10)
    if L.count(8) <= 5:
        assert not has_clique(b, 8); keep.append(line)
print(stamp(), f'R2 raw={len(e2)} le5={len(keep)} (paper 1391/1390) [{time.time()-t2:.0f}s]', flush=True)
outs, sizes = border_run('borders', ('inside', 10, 22, 14, 9, 22, 234, '--gain'), keep, jobs=3)
print(stamp(), 'R2 border outputs:', outs, sizes, f'[{time.time()-t2:.0f}s]', flush=True)
print(stamp(), 'DONE', f'{time.time()-t0:.0f}s', flush=True)
