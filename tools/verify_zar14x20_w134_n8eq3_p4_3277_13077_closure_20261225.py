'''Zero-dependency Farkas + Pure-RUP LRAT verifier for P4 ORB3[3] + 3277 + 13077 (12 masks, 8/8 6-cliques).'''

from __future__ import annotations

import base64
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE.parent) not in sys.path:
    sys.path.insert(0, str(HERE.parent))

from tools import verify_zar14x20_w134_n8eq3_p3_closure_20261221 as p3v

P4_AP_TIGHT77: dict[str, set[int]] = {
    '6_6': {0, 1, 2, 3, 4},
    '6_7': {0, 1, 2, 3, 4},
    '6_8': {1, 2, 3, 4, 5},
    '7_7': {2, 3, 4},
    '7_8': {2, 3, 4, 5},
    '8_8': {3, 4},
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def load_xz_or_b64(path: Path) -> bytes:
    raw = path.read_bytes()
    if path.name.endswith('.b64'):
        return base64.b64decode(raw)
    return raw


def cov_triples_mask(m: int) -> int:
    bits = 0
    for ti, t in enumerate(p3v.TRIPLES):
        if (m & t) == t:
            bits |= 1 << ti
    return bits


COV6: dict[int, int] = {m: cov_triples_mask(m) for m in p3v.ALL_MASKS[6]}
COV7: dict[int, int] = {m: cov_triples_mask(m) for m in p3v.ALL_MASKS[7]}


def verify_farkas_exact(
    fixed: list[int],
    rem_counts: dict[int, int],
    cert: dict[str, Any],
    allowed_c7: list[int] | None,
    stats: Counter,
) -> None:
    require(isinstance(cert, dict) and cert.get('kind') == 'FARKAS', 'Expected FARKAS cert')
    y_ub = cert.get('y_ub')
    y_eq = cert.get('y_eq')
    require(isinstance(y_ub, list) and isinstance(y_eq, dict), 'Malformed FARKAS cert')
    g1 = 0
    g2 = 0
    freq = [0] * len(p3v.TRIPLES)
    for c in fixed:
        ct = cov_triples_mask(c)
        g2 |= g1 & ct
        g1 |= ct
        for ti, t in enumerate(p3v.TRIPLES):
            if (c & t) == t:
                freq[ti] += 1
    y_map: list[tuple[int, int]] = []
    rhs = 0
    for pair in y_ub:
        require(isinstance(pair, list) and len(pair) == 2, 'Bad y_ub entry')
        ti, val = pair
        require(isinstance(ti, int) and isinstance(val, int) and not isinstance(val, bool), 'Non-int y_ub')
        require(0 <= ti < len(p3v.TRIPLES) and val >= 0, 'Out-of-range y_ub')
        cap = 2 - freq[ti]
        require(cap >= 0, 'Fixed columns already contain K3,3')
        rhs += val * cap
        y_map.append((ti, val))
    eq_int: dict[int, int] = {}
    for w, cnt in rem_counts.items():
        v = y_eq.get(str(w))
        require(isinstance(v, int) and not isinstance(v, bool), 'Missing/non-int y_eq')
        eq_int[w] = v
        rhs += v * cnt
    val_masks: dict[int, int] = {}
    for ti, val in y_map:
        if val > 0:
            val_masks[val] = val_masks.get(val, 0) | (1 << ti)
    grouped_y = list(val_masks.items())
    fset = set(fixed)
    for w in rem_counts:
        eq_w = eq_int[w]
        if eq_w >= 0:
            continue
        cands = p3v.ALL_MASKS[6] if w == 6 else (allowed_c7 if allowed_c7 is not None else p3v.ALL_MASKS[7])
        cov_tbl = COV6 if w == 6 else COV7
        for m in cands:
            if m in fset or (cov_tbl[m] & g2) != 0:
                continue
            ok = True
            for c in fixed:
                cw = c.bit_count()
                key = str(min(w, cw)) + '_' + str(max(w, cw))
                if (m & c).bit_count() not in P4_AP_TIGHT77[key]:
                    ok = False
                    break
            if not ok:
                continue
            rc = eq_w
            cm = cov_tbl[m]
            for val, umask in grouped_y:
                rc += val * (cm & umask).bit_count()
                if rc >= 0:
                    break
            if rc < 0:
                rhs += -rc
    require(rhs < 0, 'Farkas RHS not negative')
    stats['farkas_certs'] += 1


def add_at_least(vars_list: list[int], k_min: int, nv: int, clauses: list[tuple[int, ...]]) -> int:
    n = len(vars_list)
    if k_min <= 0:
        return nv
    if n < k_min:
        clauses.append(())
        return nv
    s = [[0] * (k_min + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, min(i, k_min) + 1):
            nv += 1
            s[i][j] = nv
    for i in range(1, n + 1):
        xi = vars_list[i - 1]
        if i == 1:
            clauses.append((-s[1][1], xi))
        else:
            clauses.append((-s[i][1], xi, s[i - 1][1]))
        for j in range(2, min(i, k_min) + 1):
            if i == j:
                clauses.append((-s[i][j], xi))
                clauses.append((-s[i][j], s[i - 1][j - 1]))
            else:
                clauses.append((-s[i][j], s[i - 1][j], xi))
                clauses.append((-s[i][j], s[i - 1][j], s[i - 1][j - 1]))
    clauses.append((s[n][k_min],))
    return nv


def add_at_most_2(vars_list: list[int], nv: int, clauses: list[tuple[int, ...]]) -> int:
    n = len(vars_list)
    if n <= 2:
        return nv
    if n <= 5:
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    clauses.append((-vars_list[i], -vars_list[j], -vars_list[k]))
        return nv
    r1 = [0] * (n + 1)
    r2 = [0] * (n + 1)
    for i in range(1, n):
        nv += 1
        r1[i] = nv
        nv += 1
        r2[i] = nv
    clauses.append((-vars_list[0], r1[1]))
    for i in range(2, n):
        xi = vars_list[i - 1]
        clauses.append((-xi, r1[i]))
        clauses.append((-r1[i - 1], r1[i]))
        clauses.append((-xi, -r1[i - 1], r2[i]))
        clauses.append((-r2[i - 1], r2[i]))
        if i >= 3:
            clauses.append((-xi, -r2[i - 1]))
    clauses.append((-vars_list[n - 1], -r2[n - 1]))
    return nv


def build_13077_leaf_cnf(fixed5: list[int], clq: list[int]) -> tuple[list[tuple[int, ...]], int, int]:
    base = fixed5 + clq
    bg1 = 0
    bg2 = 0
    for c in base:
        ct = cov_triples_mask(c)
        bg2 |= bg1 & ct
        bg1 |= ct
    c6 = [
        m
        for m in p3v.ALL_MASKS[6]
        if (COV6[m] & bg2) == 0
        and all((m & c).bit_count() in (P4_AP_TIGHT77['6_8'] if c.bit_count() == 8 else P4_AP_TIGHT77['6_7']) for c in base)
    ]
    m6 = len(c6)
    clauses: list[tuple[int, ...]] = []
    for i in range(m6):
        for j in range(i + 1, m6):
            if (c6[i] & c6[j]).bit_count() > 4 or (COV6[c6[i]] & COV6[c6[j]] & bg1) != 0:
                clauses.append((-(i + 1), -(j + 1)))
    nv = m6
    for ti, t in enumerate(p3v.TRIPLES):
        if (bg1 >> ti) & 1:
            continue
        hit = [i + 1 for i, m in enumerate(c6) if (m & t) == t]
        if len(hit) >= 3:
            nv = add_at_most_2(hit, nv, clauses)
    nv = add_at_least(list(range(1, m6 + 1)), 9, nv, clauses)
    return clauses, nv, m6


def replay_pure_rup_lrat(clauses: list[tuple[int, ...]], nv: int, lrat_txt: str, expected_add_steps: int, stats: Counter) -> None:
    db: dict[int, tuple[int, ...]] = {i + 1: cl for i, cl in enumerate(clauses)}
    add_steps = 0
    derived_empty = False
    for raw_line in lrat_txt.splitlines():
        toks = raw_line.split()
        if not toks:
            continue
        if toks[1] == 'd':
            for tok in toks[2:]:
                cid = int(tok)
                if cid == 0:
                    break
                db.pop(cid, None)
            continue
        cid = int(toks[0])
        require(cid not in db, 'Duplicate LRAT clause id')
        z1 = toks.index('0', 1)
        new_cl = tuple(int(x) for x in toks[1:z1])
        hints: list[int] = []
        for tok in toks[z1 + 1 :]:
            h = int(tok)
            if h == 0:
                break
            require(h > 0, 'Non-RUP (RAT) hint rejected')
            hints.append(h)
        val: dict[int, bool] = {}
        taut = False
        for lit in new_cl:
            v = abs(lit)
            require(1 <= v <= nv, 'Literal out of range')
            want = lit < 0
            if v in val and val[v] != want:
                taut = True
                break
            val[v] = want
        if not taut:
            conflict = False
            for hid in hints:
                hcl = db.get(hid)
                require(hcl is not None, 'Missing hint clause')
                unassigned = 0
                sat = False
                for lit in hcl:
                    v = abs(lit)
                    if v in val:
                        if (lit > 0) == val[v]:
                            sat = True
                            break
                    else:
                        if unassigned != 0:
                            raise ValueError('Hint not unit')
                        unassigned = lit
                if sat:
                    continue
                if unassigned == 0:
                    conflict = True
                    break
                val[abs(unassigned)] = unassigned > 0
            require(conflict, 'Step failed to reach RUP conflict')
        db[cid] = new_cl
        add_steps += 1
        if len(new_cl) == 0:
            derived_empty = True
            break
    require(derived_empty, 'LRAT proof did not derive empty clause')
    require(add_steps == expected_add_steps, 'Add steps mismatch')
    stats['pure_rup_lrat_proofs'] += 1
    stats['pure_rup_lrat_steps'] += add_steps


def kcore_vertices_and_edges(pool: list[int], fixed: list[int], k_min: int) -> tuple[list[int], list[tuple[int, int]]]:
    g1 = 0
    for c in fixed:
        g1 |= cov_triples_mask(c)
    n = len(pool)
    adj = [0] * n
    for i in range(n):
        mi = pool[i]
        ci = COV7[mi]
        for j in range(i + 1, n):
            mj = pool[j]
            if (mi & mj).bit_count() in P4_AP_TIGHT77['7_7'] and (ci & COV7[mj] & g1) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    alive = (1 << n) - 1
    chg = True
    while chg:
        chg = False
        bb = alive
        while bb:
            lsb = bb & -bb
            u = lsb.bit_length() - 1
            bb ^= lsb
            if (adj[u] & alive).bit_count() < k_min:
                alive ^= 1 << u
                chg = True
    kpool = [pool[i] for i in range(n) if (alive >> i) & 1]
    kidx = [i for i in range(n) if (alive >> i) & 1]
    edges: list[tuple[int, int]] = []
    for a in range(len(kidx)):
        ia = kidx[a]
        for b in range(a + 1, len(kidx)):
            ib = kidx[b]
            if (adj[ia] >> ib) & 1:
                edges.append((pool[ia], pool[ib]))
    return kpool, edges


def verify_bundle_dict(d: dict[str, Any]) -> dict[str, Any]:
    t0 = time.monotonic_ns()
    require(d.get('schema_version') == 'zar14x20_w134_n8eq3_p4_3277_13077_closure_v1', 'Bad schema_version')
    require(d.get('profile') == '8:3,7:8,6:9' and d.get('orb3_idx') == 3, 'Bad profile/orb3_idx')
    require(d.get('r4') == 3277 and d.get('r5') == 13077, 'Bad r4/r5')

    cols3 = p3v.cols_from_3col(p3v.enum_3col_orbits(8, 8, 8)[3])
    require(d.get('cols3') == cols3, 'cols3 mismatch')
    fixed4 = cols3 + [3277]
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in p3v.TRIPLES]
    bt3 = [p3v.TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [
        m
        for m in p3v.ALL_MASKS[7]
        if all((m & c).bit_count() in P4_AP_TIGHT77['7_8'] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in p3v.TRIPLES]
    bt4 = [p3v.TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m
        for m in c7_3
        if (m & 3277).bit_count() in P4_AP_TIGHT77['7_7']
        and not any((m & t) == t for t in bt4)
    ]
    o5: dict[tuple[int, ...], list[int]] = {}
    for m in cand5:
        o5.setdefault(p3v.canon5_s3(fixed4 + [m]), []).append(m)
    for r in (4887, 12375, 12630, 12629):
        del o5[p3v.canon5_s3(fixed4 + [r])]
    pool356 = sorted(m for ms in o5.values() for m in ms)
    require(len(pool356) == 356, 'Expected pool356 == 356')
    orb13077 = sorted(o5[p3v.canon5_s3(fixed4 + [13077])])
    require(len(orb13077) == 12 and d.get('orbit_13077_masks') == orb13077, '13077 orbit 12-mask mismatch')

    fixed5 = fixed4 + [13077]
    g1 = 0
    g2 = 0
    for c in fixed5:
        ct = cov_triples_mask(c)
        g2 |= g1 & ct
        g1 |= ct
    fset = set(fixed5)
    cand6 = [
        m
        for m in pool356
        if m not in fset
        and (COV7[m] & g2) == 0
        and all((m & c).bit_count() in (P4_AP_TIGHT77['7_8'] if c.bit_count() == 8 else P4_AP_TIGHT77['7_7']) for c in fixed5)
    ]
    o6: dict[tuple[int, ...], list[int]] = {}
    for m in cand6:
        o6.setdefault(p3v.canon6_32box(fixed5 + [m]), []).append(m)

    stats: Counter = Counter()
    c6_certs = d.get('c6_certs')
    require(isinstance(c6_certs, dict), 'Missing c6_certs')
    pool: list[int] = []
    for ms in o6.values():
        r6 = min(ms)
        if str(r6) in c6_certs:
            verify_farkas_exact(fixed5 + [r6], {7: 5, 6: 9}, c6_certs[str(r6)], pool356, stats)
        else:
            pool.extend(ms)
    pool.sort()

    iters = d.get('iters')
    require(isinstance(iters, list), 'Missing iters')
    for ik in iters:
        require(isinstance(ik, dict), 'Bad iter round')
        for m_str, cert in ik.items():
            m = int(m_str)
            require(m in pool, 'Iter mask not in pool')
            verify_farkas_exact(fixed5 + [m], {7: 5, 6: 9}, cert, pool, stats)
        pool = [m for m in pool if str(m) not in ik]

    kpool, edges = kcore_vertices_and_edges(pool, fixed5, 5)
    pair_certs = d.get('pair_certs')
    require(isinstance(pair_certs, dict), 'Missing pair_certs')
    surv_e: list[tuple[int, int]] = []
    for m1, m2 in edges:
        pk = str(m1) + '_' + str(m2)
        if pk in pair_certs:
            verify_farkas_exact(fixed5 + [m1, m2], {7: 4, 6: 9}, pair_certs[pk], kpool, stats)
        else:
            surv_e.append((m1, m2))

    idx_of = {m: i for i, m in enumerate(kpool)}
    adj = [0] * len(kpool)
    for m1, m2 in surv_e:
        i, j = idx_of[m1], idx_of[m2]
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    alive = (1 << len(kpool)) - 1
    chg = True
    while chg:
        chg = False
        bb = alive
        while bb:
            lsb = bb & -bb
            u = lsb.bit_length() - 1
            bb ^= lsb
            if (adj[u] & alive).bit_count() < 5:
                alive ^= 1 << u
                chg = True
    alive_v = [kpool[i] for i in range(len(kpool)) if (alive >> i) & 1]
    alive_set = set(alive_v)
    alive_e = [(m1, m2) for m1, m2 in surv_e if m1 in alive_set and m2 in alive_set]
    n = len(alive_v)
    idx2 = {m: i for i, m in enumerate(alive_v)}
    adj2 = [0] * n
    for m1, m2 in alive_e:
        i, j = idx2[m1], idx2[m2]
        adj2[i] |= 1 << j
        adj2[j] |= 1 << i
    covs = [COV7[m] for m in alive_v]
    cl6: list[list[int]] = []

    def bt(ch: list[int], ca: int, g1_: int, g2_: int) -> None:
        if len(ch) == 6:
            cl6.append([alive_v[i] for i in ch])
            return
        need = 6 - len(ch)
        if ca.bit_count() < need:
            return
        rem = ca
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            ca ^= lsb
            cv = covs[v]
            if cv & g2_:
                continue
            nc = ca & adj2[v]
            if nc.bit_count() >= need - 1:
                bt(ch + [v], nc, g1_ | cv, g2_ | (g1_ & cv))

    bt([], (1 << n) - 1, g1, g2)
    require(len(cl6) == 8, 'Expected exactly 8 6-cliques')

    lrat_proofs = d.get('lrat_proofs')
    require(isinstance(lrat_proofs, list) and len(lrat_proofs) == 8, 'Expected 8 LRAT proofs')
    for idx, (cl, entry) in enumerate(zip(cl6, lrat_proofs)):
        require(entry.get('clique_masks') == cl, 'Clique mismatch')
        clauses, nv, m6 = build_13077_leaf_cnf(fixed5, cl)
        require(entry.get('m6') == m6, 'm6 mismatch')
        replay_pure_rup_lrat(clauses, nv, entry['lrat'], entry['expected_add_steps'], stats)

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        'status': 'ZAR14X20_W134_N8EQ3_P4_3277_13077_CLOSURE_VERIFIED_OK',
        'elapsed_ms': elapsed_ms,
        'orbit_13077_masks_closed': len(orb13077),
        'pool356_to_pool344': '356 -> 344',
        'closed_6cliques': 8,
        'stats': dict(sorted(stats.items())),
    }


def verify_bundle_bytes(xz_bytes: bytes) -> dict[str, Any]:
    raw = lzma.decompress(xz_bytes)
    d = json.loads(raw.decode('utf-8'))
    res = verify_bundle_dict(d)
    res['xz_sha256'] = hashlib.sha256(xz_bytes).hexdigest()
    res['json_sha256'] = hashlib.sha256(raw).hexdigest()
    return res


def main() -> int:
    default_path = HERE.parent / 'data' / 'zar14x20_w134_n8eq3_p4_3277_13077_closure_20261225.json.xz.b64'
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    res = verify_bundle_bytes(load_xz_or_b64(path))
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
