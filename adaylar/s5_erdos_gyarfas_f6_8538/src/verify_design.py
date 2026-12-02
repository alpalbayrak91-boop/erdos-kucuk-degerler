#!/usr/bin/python3
"""Independent verification of a mixed {H7,H15} design.

usage: verify_design.py designs/F6_8538.json [--work DIR] [--k 6]

The design file holds the base graph (path relative to the design file; graph6), the gadget type of every
base vertex (is_h7) and the base edge that carries the distinguished attachment u (u_neighbor).

1. The explicit expanded graph is rebuilt with the expander of egopt.py (src/egopt.py) and compared with the
   shipped graphs/<label>.g6.gz when that file exists.
2. The explicit graph is handed to the second verifier, written independently of the optimiser (src/referee/):
   - decomp.py: recovers the partition into blocks from the graph itself, checks every block against H7/H15,
     the quotient against the base graph, recomputes all path sets inside blocks and the exact set of lifted
     lengths of every base cycle of length <= 21 (listed by referee enumcyc);
   - cyc_mitm: direct meet-in-the-middle count of cycles of length 3, 4, 8, 16 on the explicit graph.
3. A PASS/FAIL verdict line is printed:  VERDICT <label> PASS|FAIL

C++ tools are built into src/bin/ if the binaries are missing (g++ -O2 -std=c++20 -fopenmp).
Needs a python3 with networkx (referee) and ortools (egopt import).
"""
import sys, os, json, gzip, subprocess, time, argparse

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'bin')
REF = os.path.join(HERE, 'referee')
sys.path.insert(0, HERE)
sys.path.insert(0, REF)


def build_tools():
    os.makedirs(BIN, exist_ok=True)
    for name in ('enumcyc', 'cyc_mitm'):
        exe = os.path.join(BIN, name)
        if not os.path.exists(exe):
            cmd = ['g++', '-O2', '-std=c++20', '-fopenmp', os.path.join(REF, name + '.cpp'), '-o', exe]
            print('building', ' '.join(cmd), flush=True)
            subprocess.run(cmd, check=True)


ap = argparse.ArgumentParser()
ap.add_argument('design')
ap.add_argument('--work', default=os.path.join(os.getcwd(), 'work'))
ap.add_argument('--k', type=int, default=6)
a = ap.parse_args()

build_tools()
from egopt import expand, to_g6, read_g6_line
from g6 import read_g6
from decomp import analyse

design_path = os.path.abspath(a.design)
label = os.path.basename(design_path)[:-5]
d = json.load(open(design_path))
base_g6 = os.path.normpath(os.path.join(os.path.dirname(design_path), d['base']))
adj = read_g6_line(open(base_g6).readline())
n = len(adj)
t7, un = d['is_h7'], d['u_neighbor']
assert len(t7) == n == len(un)
types = ['H7' if t else 'H15' for t in t7]
A = expand(adj, types, un)
N = len(A)
expected = 15 * n - 8 * sum(t7)
print(f'{label}: base n={n} ({os.path.relpath(base_g6)}), H7={sum(t7)}, H15={n - sum(t7)}, '
      f'expanded order={N} (expected {expected}, json says {d["order"]})', flush=True)
ok_all = (N == expected == d['order'])

os.makedirs(a.work, exist_ok=True)
g6p = os.path.join(a.work, f'{label}.g6'); adjp = os.path.join(a.work, f'{label}.adj')
open(g6p, 'w').write(to_g6(A) + '\n')
open(adjp, 'w').write(f'{N}\n' + '\n'.join(' '.join(map(str, x)) for x in A) + '\n')
shipped = os.path.join(HERE, '..', 'graphs', label + '.g6.gz')
if os.path.exists(shipped):
    same = gzip.open(shipped, 'rt').read().strip() == open(g6p).read().strip()
    print(f'rebuilt graph identical to shipped graphs/{label}.g6.gz: {same}', flush=True)
    ok_all &= same

sizes = [7 if t else 15 for t in t7]
n2, adj2, _ = read_g6(g6p)
block_of = []
for b, sz in enumerate(sizes):
    block_of += [b] * sz
q = [set() for _ in range(n)]
for v in range(n2):
    for w in adj2[v]:
        if block_of[v] != block_of[w]:
            q[block_of[v]].add(block_of[w])
qa = os.path.join(a.work, f'{label}_quot.adj')
open(qa, 'w').write(f'{n}\n' + '\n'.join(' '.join(map(str, sorted(q[b]))) for b in range(n)) + '\n')
cf = os.path.join(a.work, f'{label}_quot_cyc21.txt')
t0 = time.time()
print(subprocess.run([os.path.join(BIN, 'enumcyc'), qa, '21', cf], capture_output=True, text=True).stdout.strip(), flush=True)
res, blocks = analyse(g6p, sizes, cyc_file=cf, base_g6=base_g6, label=label)
print(json.dumps(res, indent=1, default=str), flush=True)
print(f'window verification time {time.time() - t0:.0f}s', flush=True)
print('SUMMARY', json.dumps({k: res.get(k) for k in ('blocks', 'types', 'H7_count', 'H7_edges_inside_I', 'base_cycle_counts',
      'min_lift_over_enumerated_cycles', 'lmin_histogram_low', 'forbidden_hits_from_base_cycles', 'internal_forbidden',
      'quotient_equals_base_identity')}, default=str), flush=True)
ok_all &= bool(res.get('partition_valid') and res.get('all_blocks_match_garcia') and res.get('quotient_cubic')
               and res.get('quotient_equals_base_identity') and not res.get('internal_forbidden')
               and not res.get('forbidden_hits_from_base_cycles'))

t0 = time.time()
env = dict(os.environ); env.setdefault('OMP_NUM_THREADS', '2')
out = subprocess.run([os.path.join(BIN, 'cyc_mitm'), adjp, '3', '4', '8', '16'], capture_output=True, text=True, env=env)
print('direct counts (cyc_mitm):', out.stdout.strip(), out.stderr.strip()[-300:], f'[{time.time() - t0:.0f}s]', flush=True)
cnt = {}
for line in out.stdout.splitlines():
    if line.startswith('L='):
        L, c = line.split()[0][2:], line.split()[1].split('=')[1]
        cnt[int(L)] = int(c)
ok_all &= (out.returncode == 0 and all(cnt.get(L) == 0 for L in (4, 8, 16)) and 4 in cnt and 8 in cnt and 16 in cnt)
print(f'triangles (L=3): {cnt.get(3)}')
print(f'VERDICT {label} {"PASS" if ok_all else "FAIL"}', flush=True)
sys.exit(0 if ok_all else 1)
