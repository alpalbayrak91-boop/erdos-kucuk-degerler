import json, pathlib, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pysat.card import CardEnc, EncType

KISSAT = '/home/alp/.local/bin/kissat'
DRAT_TRIM = '/home/alp/.local/bin/drat-trim'

def grid3d(a, b, c):
    verts = [(x, y, z) for x in range(a) for y in range(b) for z in range(c)]
    idx = {v: i for i, v in enumerate(verts)}
    adj = [[] for _ in verts]
    for i, (x, y, z) in enumerate(verts):
        for dx, dy, dz in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]:
            nb = (x+dx, y+dy, z+dz)
            if nb in idx:
                adj[i].append(idx[nb])
    return verts, adj

def verify_b2(verts, adj, sources):
    burned = set()
    for src in sources:
        nxt = set(burned)
        if src is not None: nxt.add(src)
        for v in range(len(verts)):
            if v not in nxt and sum(1 for u in adj[v] if u in burned) >= 2:
                nxt.add(v)
        burned = nxt
    return len(burned) == len(verts)

def write_cnf(a, b, c, T, cnf_path):
    verts, adj = grid3d(a, b, c)
    n = len(verts)
    def B(v, t): return 1 + (t - 1) * n + v
    def S(v, t): return 1 + T * n + (t - 1) * n + v
    top = 2 * T * n
    clauses = []
    for t in range(1, T + 1):
        lits = [S(v, t) for v in range(n)]
        clauses.append(lits)
        cnf = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        top = max(top, cnf.nv)
        clauses.extend(cnf.clauses)
    for v, (x, y, z) in enumerate(verts):
        bad = (x >= (a + 1) // 2 or y >= (b + 1) // 2 or z >= (c + 1) // 2)
        if a == b and x > y: bad = True
        if b == c and y > z: bad = True
        if bad: clauses.append([-S(v, 1)])
    for v in range(n):
        clauses.append([-B(v, 1), S(v, 1)])
        clauses.append([-S(v, 1), B(v, 1)])
    for t in range(2, T + 1):
        for v in range(n):
            nbs = adj[v]
            clauses.append([-B(v, t - 1), B(v, t)])
            clauses.append([-S(v, t), B(v, t)])
            for i in range(len(nbs)):
                for j in range(i + 1, len(nbs)):
                    clauses.append([-B(nbs[i], t - 1), -B(nbs[j], t - 1), B(v, t)])
            if len(nbs) <= 1:
                clauses.append([-B(v, t), B(v, t - 1), S(v, t)])
            else:
                for wi in range(len(nbs)):
                    cl = [-B(v, t), B(v, t - 1), S(v, t)]
                    for wj, u in enumerate(nbs):
                        if wj != wi: cl.append(B(u, t - 1))
                    clauses.append(cl)
    for v in range(n):
        clauses.append([B(v, T)])
    with open(cnf_path, 'w') as f:
        f.write(f'p cnf {top} {len(clauses)}\n')
        for cl in clauses:
            f.write(' '.join(map(str, cl)) + ' 0\n')
    return verts, adj, n, top, len(clauses)

def run_case(args):
    a, b, c, T, tlim = args
    tag = f'P{a}xP{b}xP{c}_T{T}'
    cnf_path = f'/tmp/b2_3d/{tag}.cnf'
    drat_path = f'/tmp/b2_3d/{tag}.drat'
    verts, adj, n, nv, nc = write_cnf(a, b, c, T, cnf_path)
    t0 = time.time()
    p = subprocess.run([KISSAT, f'--time={tlim}', cnf_path, drat_path], text=True, capture_output=True)
    dt = time.time() - t0
    if p.returncode == 10:
        vals = set()
        for ln in p.stdout.splitlines():
            if ln.startswith('v '):
                for tok in ln.split()[1:]:
                    x = int(tok)
                    if x > 0: vals.add(x)
        srcs = []
        for t in range(1, T + 1):
            chosen = [v for v in range(n) if (1 + T * n + (t - 1) * n + v) in vals]
            srcs.append(chosen[0] if chosen else None)
        ok = verify_b2(verts, adj, srcs)
        coords = [verts[v] if v is not None else None for v in srcs]
        print(f'{tag}: SAT ({dt:.2f}s) ok={ok} coords={coords}', flush=True)
        return {'tag': tag, 'status': 'SAT', 'dt': round(dt, 2), 'ok': ok, 'coords': coords, 'nv': nv, 'nc': nc}
    elif p.returncode == 20:
        t1 = time.time()
        chk = subprocess.run([DRAT_TRIM, cnf_path, drat_path], text=True, capture_output=True)
        ver = ('s VERIFIED' in chk.stdout)
        print(f'{tag}: UNSAT ({dt:.2f}s) drat_verified={ver} ({time.time()-t1:.2f}s) nv={nv} nc={nc}', flush=True)
        return {'tag': tag, 'status': 'UNSAT', 'dt': round(dt, 2), 'drat_verified': ver, 'nv': nv, 'nc': nc}
    else:
        print(f'{tag}: TIMEOUT/UNKNOWN rc={p.returncode} ({dt:.2f}s)', flush=True)
        return {'tag': tag, 'status': 'TIMEOUT', 'dt': round(dt, 2), 'nv': nv, 'nc': nc}

if __name__ == '__main__':
    cases = [
        (2, 2, 11, 9, 120),
        (2, 2, 12, 10, 120),
        (3, 3, 6, 8, 120),
        (4, 4, 4, 8, 120),
    ]
    with ThreadPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(run_case, cases))
    pathlib.Path('/tmp/b2_3d/kissat_res.json').write_text(json.dumps(res, indent=2))
    print('KISSAT_ALL_DONE', flush=True)
