#!/usr/bin/python3
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
OUT = sys.argv[1] if len(sys.argv) > 1 else '.'   # output directory for base_*.g6
from egopt import to_g6
def lcf(n, pattern, reps):
    adj=[set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i+1)%n); adj[(i+1)%n].add(i)
    seq=pattern*reps
    assert len(seq)==n
    for i,s in enumerate(seq):
        j=(i+s)%n; adj[i].add(j); adj[j].add(i)
    assert all(len(a)==3 for a in adj)
    return [sorted(a) for a in adj]
G={'mcgee':lcf(24,[12,7,-7],8),'heawood':lcf(14,[5,-5],7),'tutte_coxeter':lcf(30,[-13,-9,7,-7,9,13],5),
   'pappus':lcf(18,[5,7,-7,7,-7,-5],3),'desargues':lcf(20,[5,-5,9,-9],5),'nauru':lcf(24,[5,-9,7,-7,9,-5],4),
   'coxeter_like_F26A':lcf(26,[-7,7],13),'dodecahedron':lcf(20,[10,7,4,-4,-7,10,-4,7,-7,4],2)}
for k,a in G.items():
    open(os.path.join(OUT, f'base_{k}.g6'),'w').write(to_g6(a)+'\n')
    from egopt import girth
    print(k,len(a),'girth',girth(a))
