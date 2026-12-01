#!/usr/bin/python3
"""Exact optimum of {V1,T3,H7,H15}-expansions of the Tutte-Coxeter graph for target 32 (all 41,400 base cycles)."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from egopt import read_g6_line, solve, expand, to_g6
adj=read_g6_line(open(os.path.join(HERE, '..', 'bases', 'base_tutte_coxeter.g6')).readline())
t0=time.time()
r=solve(adj, 5, ['V1','T3','H7','H15'], time_limit=float(sys.argv[1]), workers=int(sys.argv[2]), upper=int(sys.argv[3]), log=True)
print('RESULT', json.dumps({k:v for k,v in r.items() if k!='g6'}), f'{time.time()-t0:.0f}s', flush=True)
if r.get('order'):
    A=expand(adj, r['types'], r['u_edge'])
    open(f"tc_full_{r['order']}.g6",'w').write(to_g6(A)+'\n')
    json.dump(r, open(f"tc_full_{r['order']}.json",'w'))
