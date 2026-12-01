#!/usr/bin/python3
"""Pure H15 orientation feasibility for target 64 on a cubic base (Garcia's condition a(C) <= 3l-33),
plus Garcia's counting obstruction. usage: orient6.py file.g6 [time] [workers]"""
import sys, os, subprocess, time, json
HERE = os.path.dirname(os.path.abspath(__file__))
CYC = os.path.join(HERE, 'bin', 'cyc')
sys.path.insert(0, HERE)
from egopt import read_g6_line
from collections import Counter
from ortools.sat.python import cp_model
f = sys.argv[1]; T = float(sys.argv[2]) if len(sys.argv) > 2 else 300; W = int(sys.argv[3]) if len(sys.argv) > 3 else 3
adj = read_g6_line(open(f).readline()); n = len(adj)
inp = f'{n}\n' + '\n'.join(' '.join(map(str, a)) for a in adj) + '\n'
t0 = time.time()
out = subprocess.run([CYC, '16'], input=inp, capture_output=True, text=True).stdout
cyc = [tuple(map(int, l.split()[1:])) for l in out.splitlines()]
cnt = Counter(map(len, cyc))
print(f, 'n', n, 'cycles<=16', dict(sorted(cnt.items())), f'{time.time()-t0:.0f}s', flush=True)
idx = [{w: i for i, w in enumerate(adj[x])} for x in range(n)]
# counting obstruction per length
load = {l: [[0, 0, 0] for _ in range(n)] for l in cnt}
for C in cyc:
    l = len(C)
    for a in range(l):
        x = C[a]
        load[l][x][idx[x][C[a-1]]] += 1; load[l][x][idx[x][C[(a+1) % l]]] += 1
for l in sorted(cnt):
    cap = 3 * l - 33
    smin = sum(min(load[l][x]) for x in range(n))
    print(f'  l={l}: N={cnt[l]} cap={cap} sum c_min={smin} vs cap*N={cap*cnt[l]} -> {"BLOCKED" if smin > cap*cnt[l] or cap < 0 else "passes"}', flush=True)
m = cp_model.CpModel()
o = [[m.NewBoolVar(f'o{x}_{i}') for i in range(3)] for x in range(n)]
for x in range(n): m.AddExactlyOne(o[x])
for C in cyc:
    l = len(C)
    terms = [o[C[a]][3 - idx[C[a]][C[a-1]] - idx[C[a]][C[(a+1) % l]]] for a in range(l)]
    m.Add(sum(terms) >= 33 - 2 * l)        # number of v-w visits >= l - (3l-33)
s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = T; s.parameters.num_search_workers = W
st = s.Solve(m)
print('  orientation:', s.StatusName(st), f'{time.time()-t0:.0f}s', flush=True)
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    u = [adj[x][[s.Value(v) for v in o[x]].index(1)] for x in range(n)]
    json.dump(dict(n=n, u_neighbor=u, order=15 * n), open(os.path.basename(f).replace('.g6', '') + '_h15_orient.json', 'w'))
    print('  => pure H15 expansion order', 15 * n, flush=True)
