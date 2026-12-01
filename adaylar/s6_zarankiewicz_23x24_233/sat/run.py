#!/usr/bin/python3
"""Solve a CNF with CaDiCaL 2.1.2 (binary DRAT proof), verify UNSAT with drat-trim, extract SAT models."""
import subprocess, time, os, hashlib, json, sys, gzip

BASE = os.path.dirname(os.path.abspath(__file__))
CADICAL = os.environ.get('CADICAL', 'cadical')        # CaDiCaL 2.1.2 was used
DRATTRIM = os.environ.get('DRATTRIM', 'drat-trim')

def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''): h.update(blk)
    return h.hexdigest()

def solve(cnf_path, proof_path=None, tlim=None, extra=()):
    cmd = ['nice', '-n', '10']
    if tlim: cmd += ['timeout', str(tlim)]
    cmd += [CADICAL, '-q'] + list(extra) + [cnf_path]
    if proof_path: cmd += [proof_path]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    out = p.stdout
    status = 'UNKNOWN'
    model = {}
    for line in out.splitlines():
        if line.startswith('s '):
            status = line[2:].strip()
        elif line.startswith('v '):
            for t in line[2:].split():
                v = int(t)
                if v != 0: model[abs(v)] = v > 0
    return status, dt, model

def drat_check(cnf_path, proof_path, tlim=None):
    cmd = ['nice', '-n', '10']
    if tlim: cmd += ['timeout', str(tlim)]
    cmd += [DRATTRIM, cnf_path, proof_path, '-t', str(tlim or 100000)]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    lines = [l for l in p.stdout.splitlines() if l.startswith('s ')]
    return (lines[-1] if lines else 'NO RESULT (rc=%d)' % p.returncode), dt, p.stdout[-600:]

def matrix_from_model(X, model):
    return [[int(c) if isinstance(c, bool) else int(model.get(c, False)) for c in row] for row in X]
