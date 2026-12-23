#!/usr/bin/env python3
"""Head-to-head 100-leaf (50 delta=14 + 50 delta=13) benchmark: DRAT-only vs LRAT (time & compressed size)."""
import gzip, hashlib, itertools, json, os, pathlib, shutil, statistics, subprocess, tempfile, time
from multiprocessing import Pool

BASE = pathlib.Path(__file__).resolve().parent
WORK = pathlib.Path(tempfile.gettempdir()) / 'e643_bench_dvl'
GENG = shutil.which('geng') or 'geng'
CADICAL = shutil.which('cadical') or 'cadical'
DRAT_TRIM = shutil.which('drat-trim') or 'drat-trim'
SKIP = {14: {'J????B?wF}_'}, 13: {'J????A?{N\\?'}}

def decode_g6(s):
    n = ord(s[0]) - 63; edges = set(); bit_idx = 0; cur = 0; pos = 1
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0: cur = ord(s[pos]) - 63; pos += 1; bit_idx = 6
            bit_idx -= 1
            if (cur >> bit_idx) & 1: edges.add((i, j))
    return n, edges

M = 11; TRIS = list(itertools.combinations(range(M), 3)); TID = {t: i+1 for i, t in enumerate(TRIS)}; NT = len(TRIS)
C1 = []
for U in itertools.combinations(range(M), 6):
    Us = set(U); u0 = U[0]
    pairs = [(TID[tuple(sorted((u0,)+c))], TID[tuple(sorted(Us - set((u0,)+c)))]) for c in itertools.combinations(U[1:], 2)]
    for i in range(len(pairs)):
        for j in range(i+1, len(pairs)):
            a1,b1 = pairs[i]; a2,b2 = pairs[j]; C1.append(f'{-a1} {-b1} {-a2} {-b2} 0')
F5 = [[(e, TID[tuple(sorted(set(R)-set(e)))]) for e in itertools.combinations(R, 2)] for R in itertools.combinations(range(M), 5)]

CARD_CACHE = {}
def get_card(T):
    if T not in CARD_CACHE:
        NEXT_V = NT + 1
        S = [[NEXT_V + i*T + j for j in range(T)] for i in range(NT)]
        NVARS = NEXT_V + NT*T - 1
        CARD = [f'{-S[0][0]} 1 0'] + [f'{-S[0][j]} 0' for j in range(1, T)]
        for i in range(1, NT):
            x = i + 1
            CARD.append(f'{-S[i][0]} {S[i-1][0]} {x} 0')
            for j in range(1, T):
                CARD.append(f'{-S[i][j]} {S[i-1][j]} {x} 0')
                CARD.append(f'{-S[i][j]} {S[i-1][j-1]} 0')
        CARD.append(f'{S[NT-1][T-1]} 0')
        CARD_CACHE[T] = (NVARS, CARD)
    return CARD_CACHE[T]

def measure(args):
    delta, idx, g6 = args
    T = 59 - delta
    nvars, card = get_card(T)
    _, L = decode_g6(g6)
    c2 = []
    for fs in F5:
        hit = [t for e, t in fs if e in L]
        for i in range(len(hit)):
            for j in range(i+1, len(hit)): c2.append(f'{-hit[i]} {-hit[j]} 0')
    cnf_bytes = (f'p cnf {nvars} {len(c2)+len(C1)+len(card)}\n' + '\n'.join(c2 + C1 + card) + '\n').encode('ascii')
    cnf_gz_b = len(gzip.compress(cnf_bytes, compresslevel=6))
    wdir = WORK / f'w_{os.getpid()}'; wdir.mkdir(parents=True, exist_ok=True)
    cnf_p = wdir / f'd{delta}_{idx}.cnf'; drat_p = wdir / f'd{delta}_{idx}.drat'; lrat_p = wdir / f'd{delta}_{idx}.lrat'
    cnf_p.write_bytes(cnf_bytes)
    t0 = time.time()
    r = subprocess.run([CADICAL, '-q', str(cnf_p), str(drat_p)], capture_output=True)
    sat_s = time.time() - t0
    drat_raw_b = drat_p.stat().st_size if drat_p.exists() else 0
    drat_gz_b = len(gzip.compress(drat_p.read_bytes(), compresslevel=6)) if drat_raw_b else 0
    t1 = time.time()
    vd = subprocess.run([DRAT_TRIM, str(cnf_p), str(drat_p)], capture_output=True, text=True)
    drat_ver_s = time.time() - t1
    drat_ok = (vd.returncode == 0 and 's VERIFIED' in vd.stdout)
    t2 = time.time()
    vl = subprocess.run([DRAT_TRIM, str(cnf_p), str(drat_p), '-L', str(lrat_p)], capture_output=True, text=True)
    lrat_ver_s = time.time() - t2
    lrat_ok = (vl.returncode == 0 and 's VERIFIED' in vl.stdout and lrat_p.exists())
    lrat_raw_b = lrat_p.stat().st_size if lrat_ok else 0
    lrat_gz_b = len(gzip.compress(lrat_p.read_bytes(), compresslevel=6)) if lrat_raw_b else 0
    for p in (cnf_p, drat_p, lrat_p): p.unlink(missing_ok=True)
    return {
        'delta': delta, 'idx': idx, 'g6': g6, 'sat_rc': r.returncode,
        'drat_ok': drat_ok, 'lrat_ok': lrat_ok,
        'sat_s': round(sat_s, 3), 'drat_ver_s': round(drat_ver_s, 3), 'lrat_ver_s': round(lrat_ver_s, 3),
        'cnf_raw_b': len(cnf_bytes), 'cnf_gz_b': cnf_gz_b,
        'drat_raw_b': drat_raw_b, 'drat_gz_b': drat_gz_b,
        'lrat_raw_b': lrat_raw_b, 'lrat_gz_b': lrat_gz_b,
    }

def main():
    t_all = time.time()
    out = {}
    for delta, n_s, tot_rem in [(14, 50, 192787), (13, 50, 75414)]:
        r = subprocess.run([GENG, '-q', '11', f'{delta}:{delta}'], capture_output=True, text=True, check=True)
        gs = [(i, g) for i, g in enumerate(r.stdout.splitlines()) if g and g not in SKIP[delta]]
        step = max(1, len(gs) // n_s)
        sample = [(delta, gs[i*step][0], gs[i*step][1]) for i in range(n_s)]
        with Pool(6) as pool:
            recs = list(pool.imap_unordered(measure, sample))
        recs.sort(key=lambda x: x['idx'])
        ok = [x for x in recs if x['sat_rc'] == 20 and x['drat_ok'] and x['lrat_ok']]
        n = len(ok)
        m_sat = statistics.mean(x['sat_s'] for x in ok)
        m_dver = statistics.mean(x['drat_ver_s'] for x in ok)
        m_lver = statistics.mean(x['lrat_ver_s'] for x in ok)
        m_cnf_gz = statistics.mean(x['cnf_gz_b'] for x in ok)
        m_drat_raw = statistics.mean(x['drat_raw_b'] for x in ok)
        m_drat_gz = statistics.mean(x['drat_gz_b'] for x in ok)
        m_lrat_raw = statistics.mean(x['lrat_raw_b'] for x in ok)
        m_lrat_gz = statistics.mean(x['lrat_gz_b'] for x in ok)
        out[f'delta_{delta}'] = {
            'sample_n': n_s, 'ok': n, 'remaining_leaves': tot_rem,
            'mean_sat_s': round(m_sat, 3), 'mean_drat_ver_s': round(m_dver, 3), 'mean_lrat_ver_s': round(m_lver, 3),
            'mean_cnf_gz_b': round(m_cnf_gz),
            'mean_drat_raw_b': round(m_drat_raw), 'mean_drat_gz_b': round(m_drat_gz),
            'mean_lrat_raw_b': round(m_lrat_raw), 'mean_lrat_gz_b': round(m_lrat_gz),
            'size_ratio_lrat_gz_over_drat_gz': round(m_lrat_gz / max(1, m_drat_gz), 2),
            'proj_drat_gz_plus_cnf_gz_gb': round(tot_rem * (m_drat_gz + m_cnf_gz) / 1e9, 2),
            'proj_drat_gz_only_gb': round(tot_rem * m_drat_gz / 1e9, 2),
            'proj_lrat_gz_only_gb': round(tot_rem * m_lrat_gz / 1e9, 2),
            'proj_drat_cpu_hours': round(tot_rem * (m_sat + m_dver) / 3600.0, 2),
            'proj_lrat_cpu_hours': round(tot_rem * (m_sat + m_lver) / 3600.0, 2),
            'proj_drat_wall_hours_8w': round(tot_rem * (m_sat + m_dver) / (3600.0 * 8), 2),
        }
        print(f'DVL delta={delta}: ok={n}/{n_s} drat_gz={m_drat_gz/1024:.1f}KB vs lrat_gz={m_lrat_gz/1024:.1f}KB ({m_lrat_gz/max(1,m_drat_gz):.2f}x) | proj_drat+cnf={out[f"delta_{delta}"]["proj_drat_gz_plus_cnf_gz_gb"]}GB vs lrat={out[f"delta_{delta}"]["proj_lrat_gz_only_gb"]}GB | drat_8w={out[f"delta_{delta}"]["proj_drat_wall_hours_8w"]}h', flush=True)
        (BASE / f'bench_dvl_d{delta}.jsonl').write_text('\n'.join(json.dumps(x) for x in recs) + '\n')
    (BASE / 'bench_drat_vs_lrat_100.json').write_text(json.dumps({'elapsed_s': round(time.time()-t_all, 2), 'results': out}, indent=2) + '\n')
    print(f'DONE 100-leaf DRAT vs LRAT in {time.time()-t_all:.2f}s', flush=True)

if __name__ == '__main__':
    main()
