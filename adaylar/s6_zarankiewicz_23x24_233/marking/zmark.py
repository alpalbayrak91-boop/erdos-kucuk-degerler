"""Parallel drivers around Davies's programs (fives, ten_points, borders) for marked-line exclusions.
A projection is a multiset of blocks on `points` marked ones of a line; `ten_points` enumerates them up to
isomorphism for a prescribed number of blocks, minimum total size and load range; `borders` searches for the
remaining lines of the other kind."""
import os, subprocess, time, itertools
from concurrent.futures import ThreadPoolExecutor
BIN = os.environ.get('ZBIN', '.')
J = int(os.environ.get('ZJOBS', os.cpu_count() or 2))

def stamp(): return time.strftime('%H:%M:%S')

def families(points, first):
    r = subprocess.run([f'{BIN}/fives', str(points), str(max(1, first))], capture_output=True, check=True)
    return r.stdout.splitlines()

def catalogue(points, blocks, total, floor, cap, timeout=None, log=None):
    """All projections; parallel over five-block families (output lines are canonical, so the union is exact).
    Returns None if a family exceeds `timeout` seconds."""
    need = total - 4 * blocks
    fam = families(points, need)
    if need <= 0: fam.insert(0, b'')
    def one(line):
        try:
            r = subprocess.run([f'{BIN}/ten_points24', str(cap), str(blocks), str(total), str(floor), str(points)],
                               input=line + b'\n', capture_output=True, check=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None
        out = r.stdout.splitlines()
        if log: print(stamp(), f'  family of {len(line.split())} fives -> {len(out)}', file=log, flush=True)
        return out
    res = set(); bad = False
    with ThreadPoolExecutor(max_workers=J) as pool:
        for out in pool.map(one, fam):
            if out is None: bad = True
            else: res.update(out)
    return None if bad else sorted(res)

def loads_of(line, points):
    b = list(map(int, line.split()))
    return b, [sum((x >> j) & 1 for x in b) for j in range(points)]

def has_clique(blocks, size):
    n = len(blocks); nb = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if bin(blocks[i] & blocks[j]).count('1') <= 1: nb[i] |= 1 << j
    def rec(pool, left):
        if left == 0: return True
        while bin(pool).count('1') >= left:
            bit = pool & -pool; pool ^= bit
            if rec(pool & nb[bit.bit_length() - 1], left - 1): return True
        return False
    return rec((1 << n) - 1, size)

def border(params, entries, chunk=200, log=None, binary='borders'):
    """Run the completion search on all entries; returns (number excluded, list of completion lines)."""
    chunks = [entries[i:i + chunk] for i in range(0, len(entries), chunk)]
    def one(rows):
        r = subprocess.run([f'{BIN}/{binary}', *map(str, params)], input=b'\n'.join(rows) + b'\n', capture_output=True, check=True)
        return r.stdout.decode().strip(), len(rows)
    excluded = 0; comps = []; done = 0
    with ThreadPoolExecutor(max_workers=J) as pool:
        for out, k in pool.map(one, chunks):
            done += 1
            if out == f'excluded {k}': excluded += k
            else: comps.append(out)
            if log and (done % 10 == 0 or done == len(chunks)):
                print(stamp(), f'  border chunks {done}/{len(chunks)} excluded={excluded} completions={len(comps)}', file=log, flush=True)
    return excluded, comps
