#!/usr/bin/env python3
"""Colab job. ONERI [Claude, 2026-12-02].  Zarankiewicz K33, order 24 chain.
(A1) weight 225 on 22 x 24: column degrees >= 9 (z(22,23)=216), some row has degree >= 11, two rows share <= 5
     columns (7*6 > 2*20).  Mark 11 ones of that row: 21 blocks of size <= 5 pairwise meeting in <= 2 points, loads
     8..17, total >= 88.  List all such block systems, check that no 8 blocks pairwise meet in <= 1 point (so the
     marked row has no further ones), and search for the 13 missing columns (degrees 9..18, total weight 225).
     If every system is excluded then z(22,24;3,3) <= 224.
(L)  independent re-execution, on this machine, of the four line-marking exclusions at weight 234 on 23 x 24.
(X)  sizes of catalogues needed for later stages (with a time limit each).
Controls: counts known from Davies's notes (21, 98, 338), his 137-one completion control, a circulant 20x20 control."""
import os, sys, subprocess, time, pathlib, json
from collections import Counter
IS = pathlib.Path(__file__).resolve().parent
K = IS / 'kaynak'; C = IS / 'cikti'; C.mkdir(exist_ok=True)
log = open(C / 'gunluk.txt', 'a')
def P(*a):
    print(*a, flush=True); print(*a, file=log, flush=True)
def run(args, **kw):
    P('+', ' '.join(map(str, args))); return subprocess.run(list(map(str, args)), **kw)
for pkg in ('libnauty-dev', 'libnauty2-dev'):
    if run(['apt-get', 'install', '-y', '-qq', pkg], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0: break
B = IS / 'bin'; B.mkdir(exist_ok=True)
for src, nauty in (('z17x18-k33/fives.cpp', True), ('z18-k33/ten_points24.cpp', True), ('z16x18-k33/borders.cpp', False), ('z16x18-k33/borders24.cpp', False)):
    out = B / pathlib.Path(src).stem
    run(['c++', '-std=c++20', '-O3', '-march=native', K / src, '-o', out] + (['-lnauty'] if nauty else []), check=True)
os.environ['ZBIN'] = str(B)
sys.path.insert(0, str(K))
import zmark, zcontrols
from zmark import stamp
P(stamp(), 'cores', os.cpu_count(), 'jobs', zmark.J, 'mem', open('/proc/meminfo').readline().strip())
res = {}
def save(): (C / 'sonuc.json').write_text(json.dumps(res, indent=1))

# ---- controls --------------------------------------------------------------------------------------------
res['control_fives_11_ge7'] = len(zmark.families(11, 7)); P(stamp(), 'control: fives(11, >=7) =', res['control_fives_11_ge7'], '(Davies: 21)')
res['control_cat_10_22_89_cap9'] = len(zmark.catalogue(10, 22, 89, 8, 9)); P(stamp(), 'control: catalogue(10,22,>=89,cap 9) =', res['control_cat_10_22_89_cap9'], '(Davies: 98)')
res['control_137'] = zcontrols.control_137(str(B / 'borders'), str(K / 'witness-137.txt')); P(stamp(), 'control: 137-one completion recovered:', res['control_137'])
res['control_cyclic20'] = zcontrols.control_cyclic20(str(B / 'borders')); P(stamp(), 'control: 20x20 circulant (completion at 180, none at 181):', res['control_cyclic20'])
res['control_cyclic20_b24'] = zcontrols.control_cyclic20(str(B / 'borders24')); P(stamp(), 'control: same with borders24:', res['control_cyclic20_b24'])
t = time.time(); e = zmark.catalogue(11, 21, 90, 8, 17); res['control_cat_11_21_90'] = len(e)
P(stamp(), f'control: catalogue(11,21,>=90) = {len(e)} (Davies: 338) [{time.time()-t:.0f}s]'); save()

def stage(name, points, blocks, total, floor, cap, keep, clique, binary, params, chunk=100):
    """catalogue -> filter -> clique test -> completion search; everything is logged and saved."""
    t = time.time()
    cat = zmark.catalogue(points, blocks, total, floor, cap, log=log)
    kept = [l for l in cat if keep(zmark.loads_of(l, points)[1])]
    res[name + '_raw'] = len(cat); res[name + '_kept'] = len(kept)
    res[name + '_by_total'] = dict(sorted(Counter(sum(zmark.loads_of(l, points)[1]) for l in kept).items()))
    (C / f'{name}_proj.txt').write_bytes(b'\n'.join(kept) + b'\n')
    P(stamp(), f'{name}: catalogue({points},{blocks},>={total},load {floor}..{cap}) raw={len(cat)} kept={len(kept)} by total {res[name + "_by_total"]} [{time.time()-t:.0f}s]'); save()
    if clique:
        t = time.time(); wc = [l for l in kept if zmark.has_clique(zmark.loads_of(l, points)[0], clique)]
        res[name + f'_with_{clique}_clique'] = len(wc)
        (C / f'{name}_with_clique.txt').write_bytes(b'\n'.join(wc) + b'\n')
        P(stamp(), f'{name}: projections with {clique} blocks pairwise meeting in <=1 point: {len(wc)} [{time.time()-t:.0f}s]'); save()
    t = time.time(); ex, comps = zmark.border(params, kept, chunk=chunk, log=log, binary=binary)
    res[name + '_excluded'] = ex; res[name + '_completions'] = len(comps)
    (C / f'{name}_completions.txt').write_text('\n'.join(comps) + '\n')
    P(stamp(), f'{name}: completion search {params}: excluded {ex} of {len(kept)}, completions {len(comps)} [{time.time()-t:.0f}s]'); save()

# ---- (A1) 22 x 24, weight 225 ------------------------------------------------------------------------------
stage('A1', 11, 21, 88, 8, 17, lambda L: True, 8, 'borders', ('inside', 11, 21, 13, 9, 18, 225, '--gain'))
# ---- (L) the four exclusions at weight 234 on 23 x 24 -----------------------------------------------------
stage('R1', 11, 22, 94, 8, 22, lambda L: L.count(8) <= 5, 8, 'borders', ('inside', 11, 22, 13, 9, 22, 234, '--gain'), chunk=20)
stage('R2', 10, 22, 89, 8, 22, lambda L: L.count(8) <= 5, 0, 'borders', ('inside', 10, 22, 14, 9, 22, 234, '--gain'), chunk=40)
stage('T1', 9, 23, 86, 9, 23, lambda L: True, 0, 'borders24', ('inside', 9, 23, 14, 9, 23, 234, '--gain'), chunk=10)
stage('T3', 11, 23, 98, 8, 23, lambda L: L.count(8) <= 3, 8, 'borders24', ('inside', 11, 23, 12, 9, 23, 234, '--gain'), chunk=20)
# ---- (X) catalogue sizes for later stages ------------------------------------------------------------------
for (pts, blk, tot, fl, cap) in [(11, 21, 87, 7, 17), (11, 21, 86, 7, 17), (10, 21, 86, 8, 17), (10, 21, 84, 8, 17), (10, 21, 84, 7, 17),
                                 (11, 22, 92, 8, 17), (11, 22, 92, 7, 17), (11, 22, 90, 8, 17), (10, 22, 90, 8, 17), (10, 22, 88, 8, 17),
                                 (9, 21, 78, 7, 17), (9, 22, 82, 8, 17), (9, 23, 84, 9, 23), (9, 23, 82, 9, 23)]:
    t = time.time(); e = zmark.catalogue(pts, blk, tot, fl, cap, timeout=1500)
    res[f'size_{pts}_{blk}_{tot}_{fl}_{cap}'] = (None if e is None else len(e))
    P(stamp(), f'size: catalogue({pts},{blk},>={tot},load {fl}..{cap}) = {"TIMEOUT" if e is None else len(e)} [{time.time()-t:.0f}s]'); save()
(C / 'BITTI.txt').write_text(json.dumps(res))
P(stamp(), 'DONE zar_22x24_225')
