#!/usr/bin/env python3
"""The four line-marking exclusions at weight 234 on 23 x 24 (Lemma 3 of the note), in one script.
Needs the binaries fives, ten_points24, borders, borders24 (build.sh) in ./bin or in $ZBIN.
Each stage: catalogue of block systems -> filter on the number of loads equal to 8 -> (optional) test that no 8
blocks pairwise meet in <= 1 point -> completion search.  Expected: every retained system is excluded."""
import os, sys, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('ZBIN', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bin'))
import zmark, zcontrols
B = os.environ['ZBIN']
res = {}
print('control fives(11,>=7)      :', len(zmark.families(11, 7)), '(expected 21)')
print('control catalogue(10,22,89):', len(zmark.catalogue(10, 22, 89, 8, 9)), '(expected 98)')
print('control 137-one completion :', zcontrols.control_137(f'{B}/borders', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'witness-137.txt')))
print('control 20x20 circulant    :', zcontrols.control_cyclic20(f'{B}/borders'), zcontrols.control_cyclic20(f'{B}/borders24'))
STAGES = [  # name, points, blocks, total, floor, cap, max number of loads equal to 8, clique size, binary, parameters, expected (raw, kept)
    ('R1', 11, 22, 94, 8, 22, 5, 8, 'borders',   ('inside', 11, 22, 13, 9, 22, 234, '--gain'), (1696, 389)),
    ('R2', 10, 22, 89, 8, 22, 5, 0, 'borders',   ('inside', 10, 22, 14, 9, 22, 234, '--gain'), (1391, 1390)),
    ('T1',  9, 23, 86, 9, 23, 9, 0, 'borders24', ('inside',  9, 23, 14, 9, 23, 234, '--gain'), (276, 276)),
    ('T3', 11, 23, 98, 8, 23, 3, 8, 'borders24', ('inside', 11, 23, 12, 9, 23, 234, '--gain'), (1193, 489)),
]
ok = True
for name, pts, blk, tot, fl, cap, c8, clique, binary, params, expect in STAGES:
    t = time.time()
    cat = zmark.catalogue(pts, blk, tot, fl, cap)
    kept = [l for l in cat if zmark.loads_of(l, pts)[1].count(8) <= c8]
    cl = sum(1 for l in kept if clique and zmark.has_clique(zmark.loads_of(l, pts)[0], clique))
    ex, comps = zmark.border(params, kept, chunk=20, binary=binary)
    good = (len(cat), len(kept)) == expect and cl == 0 and ex == len(kept) and not comps
    ok &= good
    res[name] = dict(raw=len(cat), kept=len(kept), with_clique=cl, excluded=ex, completions=len(comps), seconds=round(time.time() - t))
    print(name, res[name], 'OK' if good else 'MISMATCH', flush=True)
json.dump(res, open('run_lemmas_result.json', 'w'), indent=1)
sys.exit(0 if ok else 1)
