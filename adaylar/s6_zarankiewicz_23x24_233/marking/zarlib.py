"""Independent re-implementation of the thin Python drivers around Davies' C++ tools
(fives / ten_points / borders).  Binaries are the ones compiled by the referee in ../bin."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
import time

import os
BIN = Path(os.environ.get('ZBIN', Path(__file__).resolve().parent / 'bin'))
NICE = ['nice', '-n', '19']


def catalogue(binary, *args):
    r = run(NICE + [str(binary), *map(str, args)], capture_output=True, check=True)
    return r.stdout.splitlines()


def projections(points, blocks, total, floor, cap, ten='ten_points24'):
    required = total - 4 * blocks
    five_sets = catalogue(BIN / 'fives', points, max(1, required))
    if required <= 0:
        five_sets.insert(0, b'')
    args = NICE + [str(BIN / ten), *map(str, (cap, blocks, total, floor, points))]
    r = run(args, input=b'\n'.join(five_sets) + b'\n', capture_output=True, check=True)
    return r.stdout.splitlines()


def loads_of(line, points):
    blocks = list(map(int, line.split()))
    return blocks, [sum((b >> j) & 1 for b in blocks) for j in range(points)]


def has_clique(blocks, size):
    """Is there a set of `size` blocks pairwise meeting in <= 1 point?"""
    n = len(blocks)
    nb = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if (blocks[i] & blocks[j]).bit_count() <= 1:
                nb[i] |= 1 << j

    def rec(pool, left):
        if left == 0:
            return True
        while pool.bit_count() >= left:
            bit = pool & -pool
            pool ^= bit
            if rec(pool & nb[bit.bit_length() - 1], left - 1):
                return True
        return False
    return rec((1 << n) - 1, size)


def border_run(binary, params, entries, jobs=2):
    """Returns list of outputs per shard (each either 'excluded k' or 'completion ...')."""
    shards = [entries[i::jobs] for i in range(min(jobs, len(entries)))]

    def one(rows):
        text = b'\n'.join(rows) + b'\n'
        r = run(NICE + [str(BIN / binary), *map(str, params)], input=text,
                capture_output=True, check=True)
        return r.stdout.decode().strip()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        outs = list(pool.map(one, shards))
    return outs, [len(s) for s in shards]


def stamp():
    return time.strftime('%H:%M:%S')
