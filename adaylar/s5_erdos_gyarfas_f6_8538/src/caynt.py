#!/usr/bin/python3
import sys, os, subprocess
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
CYC = os.path.join(HERE, 'bin', 'cyc')
sys.path.insert(0, HERE)
src = open(os.path.join(HERE, 'cayscan.py')).read().split("seen = set()")[0]
ns = {'__file__': os.path.join(HERE, 'cayscan.py')}
exec(src.replace("NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 720","NMAX=0").replace("TL = float(sys.argv[2]) if len(sys.argv) > 2 else 60","TL=0"), ns)
for (p, m, a) in [(29,14,4),(43,14,8),(43,14,32),(23,22,5),(37,36,17),(37,12,8),(37,12,23)]:
    gen = next(x for x in range(2, p) if all(pow(x, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and all(q % r for r in range(2, int(q ** 0.5) + 1))))
    h0 = pow(gen, (p - 1) // m, p)
    H = {pow(h0, i, p) for i in range(m)}
    if a not in H:
        print(p, m, a, 'a not in H'); continue
    adj = ns['build'](p, H, a); n = len(adj)
    inp = f'{n}\n' + '\n'.join(' '.join(map(str, x)) for x in adj) + '\n'
    out = subprocess.run([CYC, '16'], input=inp, capture_output=True, text=True).stdout
    prof = Counter()
    for l in out.splitlines():
        C = list(map(int, l.split()[1:])); L = len(C)
        nt = sum(1 for i in range(L) if adj[C[i]][0] == C[(i + 1) % L])
        prof[(L, nt)] += 1
    print(f'p={p} m={m} a={a} N={n} girth={ns["girth"](adj)} (len,n_t):count ->', dict(sorted(prof.items())))
