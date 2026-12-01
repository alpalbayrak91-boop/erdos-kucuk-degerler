#!/usr/bin/env python3
"""Cached parallel Zarankiewicz 23x24 weight 234 & 233 line-marking exclusion test."""
import os, sys, time
from pathlib import Path
from subprocess import run

ROOT = Path('/home/alp/workspace/alplab-2026-frontier-math/sources/zaran_repo')
CACHE = Path('/home/alp/workspace/alplab-2026-frontier-math/zaran_cache')
CACHE.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT / 'z21x23-k33'))
from verify_209 import compile_cpp, projections, reject
from verify_parent_bound import compatible_groups

def get_cached_projections(fives, marks, points, blocks, total, floor, cap):
    cfile = CACHE / f'proj_p{points}_b{blocks}_t{total}_f{floor}_c{cap}.txt'
    if cfile.exists():
        return cfile.read_bytes().splitlines()
    entries = projections(fives, marks, points, blocks, total, floor, cap)
    cfile.write_bytes(b'\n'.join(entries) + b'\n')
    return entries

def main():
    t0 = time.time()
    fives = compile_cpp(ROOT / 'z17x18-k33/fives.cpp', CACHE, True)
    marks = compile_cpp(ROOT / 'z18-k33/ten_points.cpp', CACHE, True)
    borders = compile_cpp(ROOT / 'z16x18-k33/borders.cpp', CACHE)
    print(f'Compiled C++20/nauty binaries in {time.time()-t0:.2f}s', flush=True)

    for points, total in ((11, 94), (10, 89)):
        t1 = time.time()
        entries = get_cached_projections(fives, marks, points, 22, total, 8, 22)
        keep_le5 = []
        keep_eq6 = []
        for line in entries:
            blocks = tuple(map(int, line.split()))
            loads = [sum((b >> j) & 1 for b in blocks) for j in range(points)]
            c8 = loads.count(8)
            if c8 <= 5:
                assert next(compatible_groups(blocks, 8), None) is None
                keep_le5.append(line)
            elif points == 11 and c8 == 6:
                assert next(compatible_groups(blocks, 8), None) is None
                keep_eq6.append(line)
        print(f'[Row mark p={points} tot={total}] raw={len(entries)} le5={len(keep_le5)} eq6={len(keep_eq6)} ({time.time()-t1:.2f}s)', flush=True)
        for w in (234, 233):
            t2 = time.time()
            try:
                reject(borders, ('inside', points, 22, 24 - points, 9, 22, w, '--gain'),
                       keep_le5, len(keep_le5), jobs=4)
                print(f'  *** w={w} p={points} le5: ALL {len(keep_le5)} EXCLUDED! ({time.time()-t2:.2f}s) ***', flush=True)
            except Exception as ex:
                # Run single call to see actual completion!
                res = run([str(borders), 'inside', str(points), '22', str(24 - points), '9', '22', str(w), '--gain'],
                          input=b'\n'.join(keep_le5) + b'\n', capture_output=True)
                print(f'  w={w} p={points} le5 -> SURVIVED/COMPLETION! out={res.stdout.decode()[:160]} ({time.time()-t2:.2f}s)', flush=True)
            if points == 11 and keep_eq6:
                t2 = time.time()
                try:
                    reject(borders, ('inside', 11, 22, 13, 9, 22, w, '--gain'),
                           keep_eq6, len(keep_eq6), jobs=4)
                    print(f'  *** w={w} p=11 eq6: ALL {len(keep_eq6)} EXCLUDED! ({time.time()-t2:.2f}s) ***', flush=True)
                except Exception as ex:
                    res6 = run([str(borders), 'inside', '11', '22', '13', '9', '22', str(w), '--gain'],
                               input=b'\n'.join(keep_eq6) + b'\n', capture_output=True)
                    print(f'  w={w} p=11 eq6 -> SURVIVED/COMPLETION! out={res6.stdout.decode()[:160]} ({time.time()-t2:.2f}s)', flush=True)

if __name__ == '__main__':
    main()
