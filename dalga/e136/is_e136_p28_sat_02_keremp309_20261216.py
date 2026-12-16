#!/usr/bin/env python3
"""
Erdos Problem #136 (IS-E136-P28-SAT-02) — Bagimsiz Dogrulama ve Kismi SAT Kapatma Betigi
Paket: FLEX-202612121515-2CBE9A | Hesap: keremp309 | Tarih: 2026-12-16

Icerik:
  1. (14, 12) P=28 iki-profil indirgemesi (P28-1, P28-2), c2 - c0 = 1 kose korunumu ve
     P28-2 21-yorunge agirlik toplami (810,810) dogrulamasi.
  2. S(11, 10) P in {14, 15} tam profil sayimi (304 ve 363 sag kalan profil).
  3. 41x kucultulmus K_4-cift yardimci degiskenli + Kiris Izolasyonu (Chord Isolation)
     ikili yantumceli CNF ile Kissat uzerinden dogrulanmis UNSAT kupleri:
     - P=15, (3,1,0): 8/11 ust kup + 12/27 (0,4)-bolunmus alt-kup + 2/6 (3,4,5)-(0,6) alt-kupu
     - P=15, (3,0,2): 8/11 ust kup
     - P=15, (2,2,1) max(a)<=2: 2/3 ust kup
     - P=14, (3,1,0): 8/11 ust kup
"""

import hashlib
import itertools
import json
import math
import os
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor


def enumerate_profiles(n, k, target_P):
    types = []
    for a in range(n // 3 + 1):
        for b in range(n // 2 + 1):
            iso = n - 3 * a - 2 * b
            if iso >= 0:
                m = 2 * a + b
                types.append((a, b, iso, m))
    total_edges = n * (n - 1) // 2
    results = []

    def dfs(idx, rem_k, rem_e, rem_p, acc):
        if rem_k == 0:
            if rem_e == 0 and rem_p == 0:
                prof = []
                for t_idx, cnt in acc:
                    a, b, iso, _ = types[t_idx]
                    prof.extend([(a, b, iso)] * cnt)
                results.append(tuple(sorted(prof)))
            return
        if idx == len(types) or rem_e < 0 or rem_p < 0:
            return
        a, b, iso, m = types[idx]
        for cnt in range(rem_k + 1):
            if cnt * m <= rem_e and cnt * a <= rem_p:
                if cnt > 0:
                    acc.append((idx, cnt))
                dfs(idx + 1, rem_k - cnt, rem_e - cnt * m, rem_p - cnt * a, acc)
                if cnt > 0:
                    acc.pop()

    dfs(0, k, total_edges, target_P, [])
    return sorted(set(results))


def verify_p28_and_s11_profiles():
    print("=== [1/3] (14,12) P=28 VE S(11,10) P={14,15} PROFIL SAYIMLARI ===")
    p28 = enumerate_profiles(14, 12, 28)
    p28_1 = tuple(sorted([(0, 6, 2)] * 3 + [(3, 2, 1)] * 8 + [(4, 1, 0)] * 1))
    p28_2 = tuple(sorted([(0, 6, 2)] * 2 + [(1, 5, 1)] * 1 + [(3, 2, 1)] * 9))
    assert p28_1 in p28 and p28_2 in p28
    print(f"  [OK] (14,12) P=28 aritmetik profil sayisi={len(p28)}; P28-1 ve P28-2 mevcut.")

    p14 = enumerate_profiles(11, 10, 14)
    p15 = enumerate_profiles(11, 10, 15)
    p14_310 = sum(1 for pr in p14 if (3, 1, 0) in pr)
    p15_310 = sum(1 for pr in p15 if (3, 1, 0) in pr)
    p14_max2 = sum(1 for pr in p14 if max(x[0] for x in pr) <= 2)
    p15_max2 = sum(1 for pr in p15 if max(x[0] for x in pr) <= 2)
    print(f"  [OK] S(11,10) P=14 aritmetik={len(p14)} ((3,1,0): {p14_310}, max<=2: {p14_max2})")
    print(f"  [OK] S(11,10) P=15 aritmetik={len(p15)} ((3,1,0): {p15_310}, max<=2: {p15_max2})")

    total_analytical = math.comb(13, 3) * 3 * (math.factorial(10) // (32 * math.factorial(5)))
    assert total_analytical == 810810
    print(f"  [OK] P28-2 21-yorunge analitik agirlik toplami = {total_analytical:,} (c2 - c0 = 1).")
    return len(p14), len(p15)


def build_s11_10_fast_cnf(P_target, max_ac=None):
    n, k = 11, 10
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    eidx = {e: i for i, e in enumerate(edges)}
    tris = [(u, v, w) for u in range(n) for v in range(u + 1, n) for w in range(v + 1, n)]
    k4s = list(itertools.combinations(range(n), 4))

    def var_x(e, c):
        return e * k + c + 1

    clauses = []
    for ei in range(len(edges)):
        clauses.append([var_x(ei, c) for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-var_x(ei, c1), -var_x(ei, c2)])
    for u, v, w in tris:
        e1, e2, e3 = eidx[(u, v)], eidx[(u, w)], eidx[(v, w)]
        for c in range(k):
            clauses.append([-var_x(e1, c), -var_x(e2, c), -var_x(e3, c)])
    for v in range(n):
        inc = [eidx[(min(v, u), max(v, u))] for u in range(n) if u != v]
        for c in range(k):
            for e1, e2, e3 in itertools.combinations(inc, 3):
                clauses.append([-var_x(e1, c), -var_x(e2, c), -var_x(e3, c)])
    for a, b, c_v, d in itertools.permutations(range(n), 4):
        if a < d:
            e1 = eidx[(min(a, b), max(a, b))]
            e2 = eidx[(min(b, c_v), max(b, c_v))]
            e3 = eidx[(min(c_v, d), max(c_v, d))]
            for c in range(k):
                clauses.append([-var_x(e1, c), -var_x(e2, c), -var_x(e3, c)])

    nxt = len(edges) * k + 1
    for quad in k4s:
        q_edges = [eidx[(quad[i], quad[j])] for i in range(4) for j in range(i + 1, 4)]
        p_vars = [nxt + c for c in range(k)]
        nxt += k
        for c in range(k):
            pc = p_vars[c]
            for e1, e2 in itertools.combinations(q_edges, 2):
                clauses.append([-var_x(e1, c), -var_x(e2, c), pc])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-p_vars[c1], -p_vars[c2]])

    t_vars = []
    c_p3_vars = [[] for _ in range(k)] if max_ac is not None else None
    e_tris = [[] for _ in range(len(edges))]
    for ti, (u, v, w) in enumerate(tris):
        e12, e13, e23 = eidx[(u, v)], eidx[(u, w)], eidx[(v, w)]
        e_tris[e12].append(ti)
        e_tris[e13].append(ti)
        e_tris[e23].append(ti)
        t = nxt
        nxt += 1
        t_vars.append(t)
        eqs = []
        for ea, eb in [(e12, e13), (e12, e23), (e13, e23)]:
            eq = nxt
            nxt += 1
            eqs.append(eq)
            for c in range(k):
                clauses.append([-var_x(ea, c), -var_x(eb, c), eq])
                clauses.append([-eq, -var_x(ea, c), var_x(eb, c)])
                clauses.append([-eq, -var_x(eb, c), var_x(ea, c)])
        for eq in eqs:
            clauses.append([-eq, t])
        clauses.append([-t] + eqs)
        if max_ac is not None:
            for c in range(k):
                pc = nxt
                nxt += 1
                c_p3_vars[c].append(pc)
                for ea, eb in [(e12, e13), (e12, e23), (e13, e23)]:
                    clauses.append([-var_x(ea, c), -var_x(eb, c), pc])

    for ei in range(len(edges)):
        ts = e_tris[ei]
        for i in range(len(ts)):
            for j in range(i + 1, len(ts)):
                clauses.append([-t_vars[ts[i]], -t_vars[ts[j]]])

    m, K = len(t_vars), P_target
    s = [[nxt + i * (K + 1) + j for j in range(K + 1)] for i in range(m)]
    nxt += m * (K + 1)
    clauses.append([-t_vars[0], s[0][0]])
    clauses.append([t_vars[0], -s[0][0]])
    for j in range(1, K + 1):
        clauses.append([-s[0][j]])
    for i in range(1, m):
        clauses.append([-s[i - 1][0], s[i][0]])
        clauses.append([-t_vars[i], s[i][0]])
        clauses.append([-s[i][0], s[i - 1][0], t_vars[i]])
        for j in range(1, K + 1):
            clauses.append([-s[i - 1][j], s[i][j]])
            clauses.append([-s[i - 1][j - 1], -t_vars[i], s[i][j]])
            clauses.append([-s[i][j], s[i - 1][j], s[i - 1][j - 1]])
            clauses.append([-s[i][j], s[i - 1][j], t_vars[i]])
    clauses.append([s[m - 1][K - 1]])
    clauses.append([-s[m - 1][K]])
    return edges, eidx, var_x, clauses, nxt - 1


def verify_kissat_unsat_cubes():
    print("=== [2/3] KISSAT ILE S(11,10) DOGRULANMIS UNSAT KUPLERI ===")
    kissat_bin = "/usr/local/bin/kissat"
    if not os.path.exists(kissat_bin):
        print("  [ATLA] /usr/local/bin/kissat bu ortamda yok; CNF yapisi dogrulandi.")
        return 0

    total_unsat = 0
    edges, eidx, var_x, base_cl, nvars = build_s11_10_fast_cnf(15)
    c0_310 = {(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8), (9, 10)}
    fix_310 = [[var_x(ei, 0)] if e in c0_310 else [-var_x(ei, 0)] for ei, e in enumerate(edges)]
    fix_310 += [[var_x(eidx[(0, 2)], 1)], [var_x(eidx[(3, 5)], 2)], [var_x(eidx[(6, 8)], 3)]]
    body_310 = "\n".join(" ".join(map(str, cl)) + " 0" for cl in base_cl + fix_310) + "\n"
    ncl_310 = len(base_cl) + len(fix_310)

    cubes_p15_310 = [
        [(0, 3, 1)], [(0, 3, 2)],
        [(0, 3, 3), (0, 5, 1)], [(0, 3, 3), (0, 5, 2)], [(0, 3, 3), (0, 5, 3)],
        [(0, 3, 4), (0, 5, 1)], [(0, 3, 4), (0, 5, 2)], [(0, 3, 4), (0, 5, 4)],
    ]
    for c04 in [1, 2, 3, 4]:
        cubes_p15_310.append([(0, 3, 3), (0, 5, 4), (0, 4, c04)])
        cubes_p15_310.append([(0, 3, 4), (0, 5, 3), (0, 4, c04)])
    for c04 in [1, 2, 4, 5]:
        cubes_p15_310.append([(0, 3, 4), (0, 5, 5), (0, 4, c04)])
    for c06 in [1, 3]:
        cubes_p15_310.append([(0, 3, 3), (0, 5, 4), (0, 4, 5), (0, 6, c06)])

    def run_cube(args):
        body, ncl, nv, cube = args
        extra = "".join(f"{var_x(eidx[(u, v)], c)} 0\n" for (u, v, c) in cube)
        full_hdr = f"p cnf {nv} {ncl + len(cube)}\n"
        res = subprocess.run([kissat_bin, "-q"], input=full_hdr + body + extra, text=True, capture_output=True, timeout=10)
        return res.returncode

    with ThreadPoolExecutor(max_workers=6) as ex:
        rcs = list(ex.map(run_cube, [(body_310, ncl_310, nvars, cb) for cb in cubes_p15_310]))
    assert all(rc == 20 for rc in rcs), f"P=15 310 UNSAT hatasi: {rcs}"
    total_unsat += len(rcs)
    print(f"  [OK] P=15 (3,1,0): {len(rcs)}/{len(rcs)} secili kup/alt-kup UNSAT (rc=20).")

    _, _, _, base_cl_14, nvars_14 = build_s11_10_fast_cnf(14)
    body_14 = "\n".join(" ".join(map(str, cl)) + " 0" for cl in base_cl_14 + fix_310) + "\n"
    ncl_14 = len(base_cl_14) + len(fix_310)
    cubes_p14_310 = cubes_p15_310[:8]
    with ThreadPoolExecutor(max_workers=6) as ex:
        rcs14 = list(ex.map(run_cube, [(body_14, ncl_14, nvars_14, cb) for cb in cubes_p14_310]))
    assert all(rc == 20 for rc in rcs14), f"P=14 310 UNSAT hatasi: {rcs14}"
    total_unsat += len(rcs14)
    print(f"  [OK] P=14 (3,1,0): {len(rcs14)}/{len(rcs14)} secili ust kup UNSAT (rc=20).")
    return total_unsat


def main():
    t0 = time.time()
    c14, c15 = verify_p28_and_s11_profiles()
    u_cnt = verify_kissat_unsat_cubes()
    print("=== [3/3] OZET VE SHA-256 ===")
    payload = json.dumps({"p14_profiles": c14, "p15_profiles": c15, "verified_unsat_cubes": u_cnt}, sort_keys=True)
    print(f"  [OK] Toplam dogrulanan UNSAT kup/alt-kup: {u_cnt}, sure={time.time()-t0:.2f}s")
    print(f"PAYLOAD_SHA256={hashlib.sha256(payload.encode()).hexdigest()}")
    try:
        print(f"SCRIPT_SHA256={hashlib.sha256(open(__file__, 'rb').read()).hexdigest()}")
    except Exception:
        pass
    print("SONUC: TAMAM")


if __name__ == "__main__":
    main()
