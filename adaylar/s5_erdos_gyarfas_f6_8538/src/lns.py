#!/usr/bin/python3
"""Large-neighbourhood search for {H7,H15} designs (target 64): repeatedly free a ball of base vertices and
re-optimise it exactly with CP-SAT, all other vertices fixed.  Every cycle constraint W(C) >= 65 that involves a
free vertex is kept exactly.  usage: lns702.py base.adj cycles.txt init_design out_design total_seconds seed"""
import sys, random, time, collections
from ortools.sat.python import cp_model
adjf, cycf, initf, outf = sys.argv[1:5]
TOTAL = float(sys.argv[5]); SEED = int(sys.argv[6]) if len(sys.argv) > 6 else 1
rnd = random.Random(SEED)
L = open(adjf).read().split('\n'); n = int(L[0]); adj = [list(map(int, L[1 + i].split())) for i in range(n)]
cycles = []
for line in open(cycf):
    c = list(map(int, line.split()))
    if len(c) < 4: continue
    c = c[1:]
    if 3 * len(c) >= 65: continue
    cycles.append(c)
vc = [[] for _ in range(n)]
for ci, c in enumerate(cycles):
    k = len(c)
    for i, x in enumerate(c): vc[x].append((ci, c[i - 1], c[(i + 1) % k]))
t7 = [0] * n; un = [None] * n
for line in open(initf):
    if line.startswith('#') or not line.strip(): continue
    x, t, u = map(int, line.split()); t7[x] = t; un[x] = u
def wt(t, u, a, b):
    on = (u == a or u == b)
    return (3 if on else 4) if t else (4 if on else 6)
W = [0] * len(cycles)
for x in range(n):
    for (ci, a, b) in vc[x]: W[ci] += wt(t7[x], un[x], a, b)
assert min(W) >= 65, 'initial design invalid'
best = sum(t7); t0 = time.time(); it = 0
print(f'start H7={best} order={15*n-8*best} cycles={len(cycles)} minW={min(W)}', flush=True)
def save():
    with open(outf, 'w') as f:
        f.write(f'# H7={sum(t7)} order={15*n-8*sum(t7)}\n')
        for x in range(n): f.write(f'{x} {t7[x]} {un[x]}\n')
while time.time() - t0 < TOTAL:
    it += 1
    size = rnd.choice((24, 32, 40, 48, 60))
    tight = [ci for ci in range(len(cycles)) if W[ci] <= 66]
    start = rnd.choice(cycles[rnd.choice(tight)]) if tight and rnd.random() < 0.7 else rnd.randrange(n)
    F = [start]; seen = {start}; q = collections.deque([start])
    while q and len(F) < size:
        x = q.popleft()
        nb = adj[x][:]; rnd.shuffle(nb)
        for y in nb:
            if y not in seen and len(F) < size: seen.add(y); F.append(y); q.append(y)
    Fs = set(F)
    m = cp_model.CpModel()
    y = {x: [m.NewBoolVar('') for _ in range(6)] for x in F}
    for x in F:
        m.AddExactlyOne(y[x])
        cur = (3 if t7[x] else 0) + adj[x].index(un[x])
        for o in range(6): m.AddHint(y[x][o], int(o == cur))
    terms = collections.defaultdict(list); fixed = collections.Counter(); nfree = collections.Counter()
    for x in F:
        for (ci, a, b) in vc[x]:
            nfree[ci] += 1
            for o in range(6):
                terms[ci].append((wt(o >= 3, adj[x][o % 3], a, b), y[x][o]))
            fixed[ci] -= wt(t7[x], un[x], a, b)
    ncons = 0
    for ci in terms:
        base = W[ci] + fixed[ci]                      # contribution of the fixed vertices
        if base + 3 * nfree[ci] >= 65: continue
        m.Add(sum(w * v for w, v in terms[ci]) >= 65 - base); ncons += 1
    m.Maximize(sum(1000 * y[x][o] for x in F for o in (3, 4, 5)) + sum(rnd.randrange(4) * y[x][o] for x in F for o in range(6)))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 40; s.parameters.num_search_workers = 2
    s.parameters.random_seed = rnd.randrange(10**6)
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): continue
    old = sum(t7[x] for x in F)
    new = {x: next(o for o in range(6) if s.Value(y[x][o])) for x in F}
    cnt = sum(1 for x in F if new[x] >= 3)
    if cnt < old: continue
    for x in F:
        for (ci, a, b) in vc[x]: W[ci] -= wt(t7[x], un[x], a, b)
        t7[x] = int(new[x] >= 3); un[x] = adj[x][new[x] % 3]
        for (ci, a, b) in vc[x]: W[ci] += wt(t7[x], un[x], a, b)
    assert min(W) >= 65
    if sum(t7) > best:
        best = sum(t7); save()
        print(f'{time.time()-t0:.0f}s it={it} |F|={len(F)} cons={ncons} H7={best} order={15*n-8*best} status={s.StatusName(st)}', flush=True)
    elif it % 50 == 0:
        print(f'{time.time()-t0:.0f}s it={it} H7={sum(t7)} (best {best}) tight={sum(1 for w in W if w==65)}', flush=True)
save(); print('END best', best, flush=True)
