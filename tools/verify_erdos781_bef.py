#!/usr/bin/env python3
"""Independent verifier for Erdos #781 Brown-Erdos-Freedman bounds and patch."""
import hashlib
import itertools
import json
import os
import subprocess
import sys

BASE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(BASE, 'Erdos781BrownErdosFreedman.lean')
PATCH_FILE = os.path.join(BASE, '781_brown_erdos_freedman.patch')

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(65536), b''):
            h.update(chunk)
    return h.hexdigest()

def bef_coloring(k):
    c = []
    for m in range(k - 1):
        L = k - 1 - m
        c.extend([0] * L)
        c.extend([1] * L)
    return c

def max_desc_wave_len(seq):
    m = len(seq)
    if m <= 2:
        return m
    dp = {}
    best = 2
    for j in range(1, m):
        for i in range(j):
            dp[(i, j)] = 2
            gap = seq[j] - seq[i]
            for p in range(i):
                if seq[i] - seq[p] >= gap:
                    v = dp[(p, i)] + 1
                    if v > dp[(i, j)]:
                        dp[(i, j)] = v
            if dp[(i, j)] > best:
                best = dp[(i, j)]
    return best

def has_mono_k_desc_wave(coloring, k):
    for col in (0, 1):
        pos = [i for i, v in enumerate(coloring) if v == col]
        if max_desc_wave_len(pos) >= k:
            return True
    return False

def exact_f_exhaustive(k, max_n):
    for n in range(1, max_n + 1):
        ok = True
        for bits in itertools.product((0, 1), repeat=n):
            if not has_mono_k_desc_wave(bits, k):
                ok = False
                break
        if ok:
            return n
    return None

def main():
    # 1. Decreasing-block lower bound check for k = 2..10
    lb_checks = []
    for k in range(2, 11):
        c = bef_coloring(k)
        assert len(c) == k * k - k
        l0 = max_desc_wave_len([i for i, v in enumerate(c) if v == 0])
        l1 = max_desc_wave_len([i for i, v in enumerate(c) if v == 1])
        assert l0 < k and l1 < k, f'Counterexample at k={k}: {l0}, {l1}'
        lb_checks.append({'k': k, 'n': len(c), 'max_c0': l0, 'max_c1': l1})

    # 2. Upper bound polynomial check for k = 1..100
    for k in range(1, 101):
        assert (k**3 + 5 * k) % 6 == 0
        nk = (k**3 + 5 * k) // 6
        assert 3 * nk <= k**3 - 4 * k + 9

    # 3. Exhaustive exact values for k = 2 and k = 3
    f2 = exact_f_exhaustive(2, 5)
    f3 = exact_f_exhaustive(3, 8)
    assert f2 == 3, f'Expected f(2)=3, got {f2}'
    assert f3 == 7, f'Expected f(3)=7, got {f3}'

    # 4. OPSEC / chr(36) check on standalone Lean file and script
    lean_txt = open(LEAN_FILE, 'r', encoding='utf-8').read()
    assert chr(36) not in lean_txt, 'Dollar sign found in standalone Lean file'
    assert 'sorry' not in lean_txt.split('-/', 1)[1], 'sorry found in Lean proof body'

    # 5. git apply --check if /tmp/fc_clean exists
    git_apply_ok = None
    if os.path.isdir('/tmp/fc_clean/.git'):
        r = subprocess.run(['git', '-C', '/tmp/fc_clean', 'apply', '--check', PATCH_FILE], capture_output=True, text=True)
        git_apply_ok = (r.returncode == 0)
        assert git_apply_ok, f'git apply --check failed: {r.stderr}'

    report = {
        'status': 'PASS',
        'lean_file': os.path.basename(LEAN_FILE),
        'lean_sha256': sha256_file(LEAN_FILE),
        'lean_bytes': os.path.getsize(LEAN_FILE),
        'patch_file': os.path.basename(PATCH_FILE),
        'patch_sha256': sha256_file(PATCH_FILE),
        'patch_bytes': os.path.getsize(PATCH_FILE),
        'exact_f_exhaustive': {'f(2)': f2, 'f(3)': f3},
        'lb_k2_to_k10_all_below_k': True,
        'ub_k1_to_k100_all_valid': True,
        'git_apply_check': git_apply_ok,
        'chr36_in_lean': 0,
    }
    out = json.dumps(report, indent=2, sort_keys=True)
    print(out)
    print('OUTPUT_SHA256=' + hashlib.sha256(out.encode('utf-8')).hexdigest())

if __name__ == '__main__':
    main()
