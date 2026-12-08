#!/usr/bin/env python3
'''Erdos Problem #609 (f(4) <= 7?): General K_17 {C_3, C_5, C_7}-Free 4-Coloring
Open-5 Frontier ((6,5,3,2), (6,4,3,3), (5,5,4,2), (5,5,3,3), (5,4,4,3))
Cube-and-Conquer + Kissat (--no-binary --plain) + drat-trim (-U -L) + Pure-RUP Python LRAT Verifier.

Rules compliance: zero ASCII-36 bytes (chr(36) = 0), cost 0.0000 USD.
'''

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import itertools
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

TOOLS_DIR = Path(__file__).resolve().parent
PROJECTS_ROOT = TOOLS_DIR.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from erdos609_k17_c357_4color_solver import (  # noqa: E402
    Profile,
    add_lex_ge,
    enumerate_k17_vertex0_profiles,
    exact_graph_odd_girth,
    exact_independence_number,
    verify_edge_coloring,
    verify_pure_rup_lrat,
)

NL = chr(10)
NL_B = bytes([10])
DEFAULT_OUT_DIR = PROJECTS_ROOT / 'data' / 'erdos609_k17_c357' / 'open5_cnc_20261208'
DELTA456_DIR = PROJECTS_ROOT / 'data' / 'erdos609_k17_c357' / 'delta456_20261208'
LEAN_OPEN5_PATH = PROJECTS_ROOT / 'formal' / 'Erdos609K17Open5CncSoundness.lean'
KISSAT_BIN = '/home/alp/.local/bin/kissat'
DRAT_TRIM_BIN = '/home/alp/.local/bin/drat-trim'
CPP_CHECK_BIN = str(DELTA456_DIR / 'fast_lrat_check2')

CLOSED_DELTA456_8: Tuple[Profile, ...] = (
    (4, 4, 4, 4),
    (5, 5, 5, 1),
    (6, 6, 4, 0),
    (6, 6, 3, 1),
    (6, 6, 2, 2),
    (6, 5, 5, 0),
    (6, 5, 4, 1),
    (6, 4, 4, 2),
)

OPEN_5_PROFILES: Tuple[Profile, ...] = (
    (6, 5, 3, 2),
    (6, 4, 3, 3),
    (5, 5, 4, 2),
    (5, 5, 3, 3),
    (5, 4, 4, 3),
)


def log(msg: str) -> None:
    ts = time.strftime('%H:%M:%S')
    print(f'[{ts}] {msg}', flush=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def write_dimacs(path: Path, nvars: int, clauses: Sequence[Sequence[int]]) -> str:
    h = hashlib.sha256()
    with open(path, 'wb') as f:
        hdr = f'p cnf {nvars} {len(clauses)}{NL}'.encode('ascii')
        f.write(hdr)
        h.update(hdr)
        chunk: List[str] = []
        for c in clauses:
            chunk.append(' '.join(map(str, c)) + f' 0{NL}')
            if len(chunk) >= 4096:
                b = ''.join(chunk).encode('ascii')
                f.write(b)
                h.update(b)
                chunk.clear()
        if chunk:
            b = ''.join(chunk).encode('ascii')
            f.write(b)
            h.update(b)
    return h.hexdigest()


def enumerate_canonical_g0_d6_roots(cache_dir: Path | None = None) -> Dict[str, object]:
    # Exact rooted C_9-blowup (G_0, v_0) canonical orbit census for d0=6 and d0=5 (alpha <= 8).
    if cache_dir is not None:
        cp = cache_dir / 'canonical_g0_d6_roots.json'
        if cp.exists():
            return json.loads(cp.read_text(encoding='utf-8'))
    t0 = time.time()
    indep4 = [
        st
        for st in itertools.combinations(range(9), 4)
        if all((x - y) % 9 not in (1, 8) for x, y in itertools.combinations(st, 2))
    ]
    d6_orbits: Dict[Tuple[int, ...], int] = {}
    d5_orbits: Dict[Tuple[int, ...], int] = {}
    for cuts in itertools.combinations(range(1, 17), 8):
        pts = (0,) + cuts + (17,)
        w = tuple(pts[i + 1] - pts[i] for i in range(9))
        if not all(sum(w[i] for i in st) <= 8 for st in indep4):
            continue
        dmax = max(w[(i - 1) % 9] + w[(i + 1) % 9] for i in range(9))
        e_cnt = sum(w[i] * w[(i + 1) % 9] for i in range(9))
        deg0 = w[8] + w[1]
        refl = (w[0],) + tuple(reversed(w[1:]))
        canon_w = min(w, refl)
        if dmax == 6 and deg0 == 6:
            d6_orbits[canon_w] = e_cnt
        elif dmax == 5 and deg0 == 5:
            d5_orbits[canon_w] = e_cnt
    hist6: Dict[int, int] = {}
    for ec in d6_orbits.values():
        hist6[ec] = hist6.get(ec, 0) + 1
    hist5: Dict[int, int] = {}
    for ec in d5_orbits.values():
        hist5[ec] = hist5.get(ec, 0) + 1
    res = {
        'canonical_rooted_g0_orbits': len(d6_orbits),
        'canonical_rooted_g0_d5_orbits': len(d5_orbits),
        'edge_count_histogram_d6': {str(k): hist6[k] for k in sorted(hist6)},
        'edge_count_histogram_d5': {str(k): hist5[k] for k in sorted(hist5)},
        'orbits_ge37': sum(v for k, v in hist6.items() if k >= 37),
        'orbits_le36': sum(v for k, v in hist6.items() if k <= 36),
        'd5_all_le36': all(ec <= 36 for ec in d5_orbits.values()),
        'elapsed_s': round(time.time() - t0, 4),
    }
    if cache_dir is not None:
        cache_dir.mkdir(parents=True, exist_ok=True)
        (cache_dir / 'canonical_g0_d6_roots.json').write_text(json.dumps(res, indent=2) + NL, encoding='utf-8')
    return res


def encode_k5_2color_c3c5_lemma() -> Tuple[int, List[List[int]]]:
    pairs = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    pid = {e: i + 1 for i, e in enumerate(pairs)}

    def a(u: int, v: int, c: int) -> int:
        if u > v:
            u, v = v, u
        return (pid[(u, v)] - 1) * 2 + c + 1

    cls: List[List[int]] = []
    for u, v in pairs:
        cls.append([a(u, v, 0), a(u, v, 1)])
        cls.append([-a(u, v, 0), -a(u, v, 1)])
    for c in (0, 1):
        for x, y, z in itertools.combinations(range(5), 3):
            cls.append([-a(x, y, c), -a(y, z, c), -a(x, z, c)])
        for perm in itertools.permutations(range(1, 5)):
            cyc = (0,) + perm
            if cyc[1] < cyc[4]:
                cls.append([-a(cyc[i], cyc[(i + 1) % 5], c) for i in range(5)])
    return 20, cls


def encode_open5_cnc_profile_cnf(profile: Profile) -> Tuple[int, List[List[int]], List[int], List[int]]:
    n_verts, n_colors = 17, 4
    d0, d1, d2, d3 = profile
    pairs = [(u, v) for u in range(n_verts) for v in range(u + 1, n_verts)]
    npairs = len(pairs)
    pid = {e: i for i, e in enumerate(pairs)}

    def vA(u: int, v: int, c: int) -> int:
        if u > v:
            u, v = v, u
        return pid[(u, v)] * n_colors + c + 1

    def vW2(u: int, v: int, c: int) -> int:
        if u > v:
            u, v = v, u
        return npairs * n_colors + pid[(u, v)] * n_colors + c + 1

    def vW3(u: int, v: int, c: int) -> int:
        if u > v:
            u, v = v, u
        return 2 * npairs * n_colors + pid[(u, v)] * n_colors + c + 1

    nxt = 3 * npairs * n_colors + 1
    cls: List[List[int]] = []
    for u, v in pairs:
        cls.append([vA(u, v, c) for c in range(n_colors)])
        for c1 in range(n_colors):
            for c2 in range(c1 + 1, n_colors):
                cls.append([-vA(u, v, c1), -vA(u, v, c2)])

    b0 = list(range(1, d0 + 1))
    rem = list(range(d0 + 1, n_verts))
    for v in b0:
        cls.append([vA(0, v, 0)])
    for v in rem:
        cls.append([-vA(0, v, 0)])
    for c_idx, dc in ((1, d1), (2, d2), (3, d3)):
        lits0 = [vA(0, v, c_idx) for v in rem]
        ceq0 = CardEnc.equals(lits=lits0, bound=dc, top_id=nxt - 1, encoding=EncType.seqcounter)
        cls.extend(ceq0.clauses)
        nxt = max(nxt, ceq0.nv + 1)

    for a, b, d in itertools.combinations(range(n_verts), 3):
        for c in range(n_colors):
            cls.append([-vA(a, b, c), -vA(b, d, c), -vA(a, d, c)])
    for c in range(n_colors):
        for u, v in pairs:
            cls.append([-vW2(u, v, c), -vA(u, v, c)])
            cls.append([-vW3(u, v, c), -vW2(u, v, c)])
            for w in range(n_verts):
                if w != u and w != v:
                    cls.append([-vA(u, w, c), -vA(w, v, c), vW2(u, v, c)])
                    cls.append([-vW2(u, w, c), -vA(w, v, c), vW3(u, v, c)])
                    cls.append([-vA(u, w, c), -vW2(w, v, c), vW3(u, v, c)])
        for a, b, d in itertools.combinations(range(n_verts), 3):
            for x, y, z in ((a, b, d), (b, a, d), (d, a, b)):
                cls.append([-vW2(x, y, c), -vW2(x, z, c), -vA(y, z, c)])
                cls.append([-vW3(x, y, c), -vW3(x, z, c), -vA(y, z, c)])

    for y in rem:
        cls.append([-vW2(0, y, 0)] + [vA(x, y, 0) for x in b0])

    branch_vars: List[int] = []
    if d0 == 6:
        for y in range(7, 13):
            cls.append([vW2(0, y, 0)])
        for y in range(13, 17):
            cls.append([-vW2(0, y, 0)])
        cls.append([vW3(0, 13, 0)])
        cls.append([vW3(0, 14, 0)])
        cls.append([-vW3(0, 15, 0)])
        cls.append([-vW3(0, 16, 0)])
        cls.append([vA(15, 16, 0)])
        cls.append([-vA(13, 14, 0)])
        cls.append([vA(13, 15, 0)])
        cls.append([-vA(13, 16, 0)])
        cls.append([vA(14, 16, 0)])
        cls.append([-vA(14, 15, 0)])
        for y in range(7, 13):
            cls.append([-vA(y, 15, 0)])
            cls.append([-vA(y, 16, 0)])
            cls.append([-vA(y, 13, 0), -vA(y, 14, 0)])
        cls.append([vA(y, 13, 0) for y in range(7, 13)])
        cls.append([vA(y, 14, 0) for y in range(7, 13)])
        for indep8 in (
            (0, 7, 8, 9, 10, 11, 12, 15),
            (0, 7, 8, 9, 10, 11, 12, 16),
            (1, 2, 3, 4, 5, 6, 13, 14),
        ):
            for s5 in itertools.combinations(indep8, 5):
                e5 = list(itertools.combinations(s5, 2))
                for c in (1, 2, 3):
                    cls.append([vA(u, v, c) for u, v in e5])
        branch_vars = (
            [vA(y, z, 0) for y in range(7, 13) for z in (13, 14)]
            + [vA(x, y, 0) for x in range(1, 4) for y in range(7, 11)]
        )
    else:
        for y in range(6, 11):
            cls.append([vW2(0, y, 0)])
        for y in range(12, 17):
            cls.append([-vW2(0, y, 0)])
        for s4 in itertools.combinations(range(11, 17), 4):
            cls.append([-vW3(0, y, 0) for y in s4])
            cls.append([vW2(0, y, 0) for y in s4] + [vA(a, b, 0) for a, b in itertools.combinations(s4, 2)])
        for s5 in [tuple(range(1, 6))] + list(itertools.combinations([0, 6, 7, 8, 9, 10], 5)):
            e5 = list(itertools.combinations(s5, 2))
            for c in (1, 2, 3):
                cls.append([vA(u, v, c) for u, v in e5])
        branch_vars = (
            [vW2(0, 11, 0)]
            + [vA(x, y, 0) for x in range(1, 4) for y in range(6, 10)]
            + [vA(a, b, 0) for a, b in itertools.combinations(range(11, 16), 2)]
        )

    for s8 in itertools.combinations(rem, 8):
        cls.append([vA(a, b, 0) for a, b in itertools.combinations(s8, 2)])

    for u in range(n_verts):
        if u > 0:
            if d0 == 5:
                for c in range(n_colors):
                    lits_u = [vA(u, v, c) for v in range(n_verts) if v != u]
                    cle = CardEnc.atmost(lits=lits_u, bound=5, top_id=nxt - 1, encoding=EncType.seqcounter)
                    cls.extend(cle.clauses)
                    nxt = max(nxt, cle.nv + 1)
                    cge = CardEnc.atleast(lits=lits_u, bound=2, top_id=nxt - 1, encoding=EncType.seqcounter)
                    cls.extend(cge.clauses)
                    nxt = max(nxt, cge.nv + 1)
            else:
                ge6_v: Dict[int, int] = {}
                ge5_v: Dict[int, int] = {}
                ge3_v: Dict[int, int] = {}
                ge2_v: Dict[int, int] = {}
                for c in range(n_colors):
                    lits_u = [vA(u, v, c) for v in range(n_verts) if v != u]
                    cls.append(lits_u)
                    cle = CardEnc.atmost(lits=lits_u, bound=6, top_id=nxt - 1, encoding=EncType.seqcounter)
                    cls.extend(cle.clauses)
                    nxt = max(nxt, cle.nv + 1)
                    for k, store in ((6, ge6_v), (5, ge5_v), (3, ge3_v), (2, ge2_v)):
                        ind = nxt
                        nxt += 1
                        store[c] = ind
                        neg_lits = [-l for l in lits_u]
                        c_if = CardEnc.atmost(lits=neg_lits, bound=16 - k, top_id=nxt - 1, encoding=EncType.seqcounter)
                        for cl in c_if.clauses:
                            cls.append([-ind] + list(cl))
                        nxt = max(nxt, c_if.nv + 1)
                        c_only = CardEnc.atmost(lits=lits_u, bound=k - 1, top_id=nxt - 1, encoding=EncType.seqcounter)
                        for cl in c_only.clauses:
                            cls.append([ind] + list(cl))
                        nxt = max(nxt, c_only.nv + 1)
                for c1 in range(n_colors):
                    for c2 in range(c1 + 1, n_colors):
                        cls.append([-ge6_v[c1], -ge6_v[c2]])
                for c1 in range(n_colors):
                    for c2 in range(n_colors):
                        if c1 != c2:
                            cls.append([-ge6_v[c1], ge2_v[c2]])
                            others = [c3 for c3 in range(n_colors) if c3 != c1 and c3 != c2]
                            cls.append([-ge6_v[c1], ge3_v[c2], ge5_v[others[0]], ge5_v[others[1]]])
        for c in range(n_colors):
            w2_u = [vW2(u, v, c) for v in range(n_verts) if v != u]
            cle_w2 = CardEnc.atmost(lits=w2_u, bound=7, top_id=nxt - 1, encoding=EncType.seqcounter)
            cls.extend(cle_w2.clauses)
            nxt = max(nxt, cle_w2.nv + 1)

    ch_vars: List[int] = []
    if d0 == 5:
        for c in range(n_colors):
            ec_lits = [vA(u, v, c) for u, v in pairs]
            cle36 = CardEnc.atmost(lits=ec_lits, bound=36, top_id=nxt - 1, encoding=EncType.totalizer)
            cls.extend(cle36.clauses)
            nxt = max(nxt, cle36.nv + 1)
            cge28 = CardEnc.atleast(lits=ec_lits, bound=28, top_id=nxt - 1, encoding=EncType.totalizer)
            cls.extend(cge28.clauses)
            nxt = max(nxt, cge28.nv + 1)
    else:
        for c in range(n_colors):
            bc = nxt
            nxt += 1
            ch_vars.append(bc)
            ec_lits = [vA(u, v, c) for u, v in pairs]
            cle36 = CardEnc.atmost(lits=ec_lits, bound=36, top_id=nxt - 1, encoding=EncType.totalizer)
            for cl in cle36.clauses:
                cls.append([-bc] + list(cl))
            nxt = max(nxt, cle36.nv + 1)
            cge37 = CardEnc.atleast(lits=ec_lits, bound=37, top_id=nxt - 1, encoding=EncType.totalizer)
            for cl in cge37.clauses:
                cls.append([bc] + list(cl))
            nxt = max(nxt, cge37.nv + 1)
        neg_all = [-b for b in ch_vars]
        for c in range(n_colors):
            ec_lits = [vA(u, v, c) for u, v in pairs]
            cge28 = CardEnc.atleast(lits=ec_lits, bound=28, top_id=nxt - 1, encoding=EncType.totalizer)
            for cl in cge28.clauses:
                cls.append(neg_all + list(cl))
            nxt = max(nxt, cge28.nv + 1)

    global_order = (
        [(x, y, 0) for x in b0 for y in rem]
        + [(y1, y2, 0) for idx, y1 in enumerate(rem) for y2 in rem[idx + 1 :]]
        + [(0, y, c) for y in rem for c in (1, 2, 3)]
        + [(u, v, c) for u in range(1, n_verts) for v in range(u + 1, n_verts) for c in (1, 2, 3)]
    )

    def emit_sym_perm(vmap: Sequence[int], cmap: Sequence[int]) -> None:
        nonlocal nxt
        xs, ys = [], []
        for u, v, c in global_order:
            mu, mv = vmap[u], vmap[v]
            if mu > mv:
                mu, mv = mv, mu
            mc = cmap[c]
            if (mu, mv, mc) != (u, v, c):
                xs.append(vA(u, v, c))
                ys.append(vA(mu, mv, mc))
        nxt, _ = add_lex_ge(cls, nxt, xs, ys)

    id_v = list(range(n_verts))
    id_c = [0, 1, 2, 3]
    for i in range(len(b0) - 1):
        vm = list(id_v)
        vm[b0[i]], vm[b0[i + 1]] = vm[b0[i + 1]], vm[b0[i]]
        emit_sym_perm(vm, id_c)
    for i in range(len(rem) - 1):
        vm = list(id_v)
        vm[rem[i]], vm[rem[i + 1]] = vm[rem[i + 1]], vm[rem[i]]
        emit_sym_perm(vm, id_c)
    for c in (1, 2):
        if profile[c] == profile[c + 1]:
            cm = list(id_c)
            cm[c], cm[c + 1] = cm[c + 1], cm[c]
            emit_sym_perm(id_v, cm)
    return nxt - 1, cls, ch_vars, branch_vars


def build_profile_cnc_tree(
    clauses: Sequence[Sequence[int]],
    ch_vars: Sequence[int],
    cand_vars: Sequence[int],
    lookahead_depth: int,
):
    with Cadical195(bootstrap_with=clauses) as s:
        def lookahead_rec(cube: List[int], depth: int):
            ok, base_lits = s.propagate(assumptions=cube)
            if not ok or depth >= lookahead_depth:
                return ('LEAF', list(cube))
            assigned = {abs(l) for l in base_lits}
            base_n = len(base_lits)
            best_v = 0
            best_sc = -1
            for v in cand_vars:
                if v in assigned:
                    continue
                ok_p, lp = s.propagate(assumptions=cube + [v])
                if not ok_p:
                    return ('SPLIT', list(cube), v, ('LEAF', cube + [v]), lookahead_rec(cube + [-v], depth))
                ok_n, ln = s.propagate(assumptions=cube + [-v])
                if not ok_n:
                    return ('SPLIT', list(cube), v, lookahead_rec(cube + [v], depth), ('LEAF', cube + [-v]))
                dp = max(1, len(lp) - base_n)
                dn = max(1, len(ln) - base_n)
                sc = dp * dn * 1024 + (dp + dn)
                if sc > best_sc:
                    best_sc = sc
                    best_v = v
            if best_v == 0:
                return ('LEAF', list(cube))
            return (
                'SPLIT',
                list(cube),
                best_v,
                lookahead_rec(cube + [best_v], depth + 1),
                lookahead_rec(cube + [-best_v], depth + 1),
            )

        def ch_rec(prefix: List[int], idx: int):
            if idx >= len(ch_vars):
                return lookahead_rec(prefix, 0)
            bv = ch_vars[idx]
            return (
                'SPLIT',
                list(prefix),
                bv,
                ch_rec(prefix + [bv], idx + 1),
                lookahead_rec(prefix + [-bv], 0),
            )

        return ch_rec([], 0)


def collect_leaves(node) -> List[List[int]]:
    if node[0] == 'LEAF':
        return [node[1]]
    return collect_leaves(node[3]) + collect_leaves(node[4])


def verify_cube_tree_tautology(node) -> int:
    def rec(n, expected_prefix: List[int]) -> int:
        if n[0] == 'LEAF':
            assert n[1] == expected_prefix
            return 1
        assert n[0] == 'SPLIT' and n[1] == expected_prefix
        v = n[2]
        assert v > 0
        return rec(n[3], expected_prefix + [v]) + rec(n[4], expected_prefix + [-v])
    return rec(node, [])


def _build_profile_worker(args_tup) -> Dict[str, object]:
    prof, out_dir_s, lookahead_depth = args_tup
    out_dir = Path(out_dir_s)
    tag = 'p_' + '_'.join(map(str, prof))
    nv, cls, ch_vars, bvars = encode_open5_cnc_profile_cnf(prof)
    cnf_p = out_dir / f'{tag}.cnf'
    cnf_sha = write_dimacs(cnf_p, nv, cls)
    tree = build_profile_cnc_tree(cls, ch_vars, bvars, lookahead_depth=lookahead_depth)
    n_leaves = verify_cube_tree_tautology(tree)
    leaves = collect_leaves(tree)
    assert len(leaves) == n_leaves
    return {
        'tag': tag,
        'profile': prof,
        'nvars': nv,
        'nclauses': len(cls),
        'cnf_p': str(cnf_p),
        'cnf_sha': cnf_sha,
        'tree': tree,
        'leaves': leaves,
    }


def _verify_lemma36_fast() -> Dict[str, object]:
    c36_p = DELTA456_DIR / 'lemma_n17_alpha8_delta5_max36.cnf'
    l36_p = DELTA456_DIR / 'lemma_n17_alpha8_delta5_max36.lrat'
    rc = subprocess.run([CPP_CHECK_BIN, str(c36_p), str(l36_p)], capture_output=True, text=True)
    assert rc.returncode == 0 and 'VERIFIED_CPP' in rc.stdout and 'rat_steps=0' in rc.stdout
    rup_s = 0
    del_s = 0
    for tok in rc.stdout.strip().split():
        if tok.startswith('rup_steps='):
            rup_s = int(tok.split('=')[1])
        elif tok.startswith('del_steps='):
            del_s = int(tok.split('=')[1])
    hdr = c36_p.open('r', encoding='ascii').readline().split()
    return {
        'name': 'lemma_n17_alpha8_delta5_max36',
        'nvars': int(hdr[2]),
        'nclauses': int(hdr[3]),
        'rup_steps': rup_s,
        'del_steps': del_s,
        'rat_steps': 0,
        'cnf_sha256': sha256_file(c36_p),
        'lrat_sha256': sha256_file(l36_p),
        'verified_cpp_zero_rat': True,
    }


def _solve_cube_worker(args_tup) -> Dict[str, object]:
    tag, idx, cube, nvars, base_cnf_s, work_dir_s, timeout_s = args_tup
    t0 = time.time()
    work_dir = Path(work_dir_s)
    cnf_p = work_dir / f'{tag}_c{idx:03d}.cnf'
    drat_p = work_dir / f'{tag}_c{idx:03d}.drat'
    lrat_p = work_dir / f'{tag}_c{idx:03d}.lrat'

    base_bytes = Path(base_cnf_s).read_bytes()
    nl_pos = base_bytes.index(NL_B)
    m0 = int(base_bytes[:nl_pos].decode('ascii').split()[3])
    new_hdr = f'p cnf {nvars} {m0 + len(cube)}{NL}'.encode('ascii')
    cube_tail = ''.join(f'{lit} 0{NL}' for lit in cube).encode('ascii')
    cnf_p.write_bytes(new_hdr + base_bytes[nl_pos + 1 :] + cube_tail)

    try:
        res = subprocess.run(
            [KISSAT_BIN, '--no-binary', '--plain', str(cnf_p), str(drat_p)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        cnf_p.unlink(missing_ok=True)
        drat_p.unlink(missing_ok=True)
        return {'tag': tag, 'idx': idx, 'cube': cube, 'status': 'OPEN_BUDGET_CAP', 'elapsed_s': round(time.time() - t0, 3)}

    if res.returncode == 10:
        pos_vars = []
        for line in res.stdout.splitlines():
            if line.startswith('v '):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v > 0:
                        pos_vars.append(v)
        cnf_p.unlink(missing_ok=True)
        drat_p.unlink(missing_ok=True)
        return {'tag': tag, 'idx': idx, 'cube': cube, 'status': 'SAT', 'pos_vars': pos_vars, 'elapsed_s': round(time.time() - t0, 3)}

    if res.returncode != 20:
        cnf_p.unlink(missing_ok=True)
        drat_p.unlink(missing_ok=True)
        rc_i = res.returncode
        return {'tag': tag, 'idx': idx, 'cube': cube, 'status': f'ERR_{rc_i}', 'elapsed_s': round(time.time() - t0, 3)}

    dt = subprocess.run(
        [DRAT_TRIM_BIN, str(cnf_p), str(drat_p), '-U', '-L', str(lrat_p)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    drat_p.unlink(missing_ok=True)
    if dt.returncode != 0 or 'VERIFIED' not in (dt.stdout + dt.stderr):
        cnf_p.unlink(missing_ok=True)
        return {'tag': tag, 'idx': idx, 'cube': cube, 'status': 'DRAT_TRIM_FAIL', 'elapsed_s': round(time.time() - t0, 3)}

    cls_list: List[List[int]] = []
    for ln in cnf_p.read_text(encoding='ascii').splitlines()[1:]:
        if ln.strip():
            cls_list.append([int(x) for x in ln.split()[:-1]])
    with open(lrat_p, 'r', encoding='ascii') as lf:
        py_st = verify_pure_rup_lrat(nvars, cls_list, lf)
    assert py_st['rat_steps'] == 0 and py_st['verified'] == 1
    c_sha = sha256_file(cnf_p)
    l_sha = sha256_file(lrat_p)
    cnf_p.unlink(missing_ok=True)
    return {
        'tag': tag,
        'idx': idx,
        'cube': cube,
        'status': 'UNSAT_LRAT_VERIFIED',
        'rup_steps': py_st['rup_steps'],
        'del_steps': py_st['del_steps'],
        'rat_steps': 0,
        'cube_cnf_sha256': c_sha,
        'cube_lrat_sha256': l_sha,
        'lrat_path': str(lrat_p),
        'elapsed_s': round(time.time() - t0, 3),
    }


def stitch_cube_tree_to_monolithic_lrat(
    nvars: int,
    base_clauses: Sequence[Sequence[int]],
    tree_node,
    cube_map: Dict[Tuple[int, ...], Path],
    out_lrat_path: Path,
) -> Dict[str, int]:
    m0 = len(base_clauses)
    active: Dict[int, Tuple[int, ...]] = {i + 1: tuple(c) for i, c in enumerate(base_clauses)}
    val = [0] * (nvars + 1)
    trail: List[int] = []

    def assign_true(lit: int) -> bool:
        v = abs(lit)
        want = 1 if lit > 0 else -1
        cur = val[v]
        if cur == 0:
            val[v] = want
            trail.append(v)
            return True
        return cur == want

    def reset_trail() -> None:
        for v in trail:
            val[v] = 0
        trail.clear()

    next_cid = m0 + 1
    total_rup = 0
    total_del = 0

    with open(out_lrat_path, 'w', encoding='ascii') as out_f:
        def rec(node) -> int:
            nonlocal next_cid, total_rup, total_del
            if node[0] == 'LEAF':
                cube: List[int] = node[1]
                d = len(cube)
                neg_cube = [-a for a in cube]
                lrat_p = cube_map[tuple(cube)]
                local_to_global: Dict[int, int] = {}
                leaf_added: List[int] = []
                final_cid = 0
                with open(lrat_p, 'r', encoding='ascii') as lf:
                    for raw in lf:
                        s = raw.strip()
                        if not s:
                            continue
                        parts = s.split()
                        if len(parts) >= 2 and parts[1] == 'd':
                            to_del = []
                            for tok in parts[2:]:
                                lcid = int(tok)
                                if lcid == 0:
                                    break
                                if lcid > m0 + d and lcid in local_to_global:
                                    gcid = local_to_global[lcid]
                                    if gcid in active:
                                        active.pop(gcid, None)
                                        to_del.append(gcid)
                            if to_del:
                                prev_id = next_cid - 1
                                out_f.write(f'{prev_id} d ' + ' '.join(map(str, to_del)) + f' 0{NL}')
                                total_del += 1
                            continue
                        nums = [int(x) for x in parts]
                        lcid = nums[0]
                        sep = nums.index(0, 1)
                        orig_lits = nums[1:sep]
                        orig_hints = nums[sep + 1 : -1]
                        seen = set()
                        new_lits: List[int] = []
                        for lit in itertools.chain(orig_lits, neg_cube):
                            if lit not in seen:
                                seen.add(lit)
                                new_lits.append(lit)
                        reset_trail()
                        conflict = False
                        for lit in new_lits:
                            if not assign_true(-lit):
                                conflict = True
                                break
                        f_hints: List[int] = []
                        if not conflict:
                            for h in orig_hints:
                                if h <= 0:
                                    raise RuntimeError('Negative RAT hint')
                                if m0 < h <= m0 + d:
                                    continue
                                gh = h if h <= m0 else local_to_global[h]
                                h_cls = active[gh]
                                unit_lit = 0
                                sat = False
                                open_c = 0
                                for hl in h_cls:
                                    hv = val[abs(hl)]
                                    hw = 1 if hl > 0 else -1
                                    if hv == hw:
                                        sat = True
                                        break
                                    if hv == 0:
                                        unit_lit = hl
                                        open_c += 1
                                        if open_c > 1:
                                            break
                                if sat:
                                    continue
                                if open_c > 1:
                                    raise RuntimeError('Non-unit hint')
                                f_hints.append(gh)
                                if open_c == 0:
                                    conflict = True
                                    break
                                assign_true(unit_lit)
                        assert conflict
                        gcid = next_cid
                        next_cid += 1
                        total_rup += 1
                        local_to_global[lcid] = gcid
                        active[gcid] = tuple(new_lits)
                        leaf_added.append(gcid)
                        ls = (' '.join(map(str, new_lits)) + ' ') if new_lits else ''
                        hs = (' '.join(map(str, f_hints)) + ' ') if f_hints else ''
                        out_f.write(f'{gcid} {ls}0 {hs}0{NL}')
                        if len(orig_lits) == 0:
                            final_cid = gcid
                            break
                assert final_cid != 0
                rem_del = [g for g in leaf_added if g != final_cid and g in active]
                for g in rem_del:
                    active.pop(g, None)
                if rem_del:
                    out_f.write(f'{final_cid} d ' + ' '.join(map(str, rem_del)) + f' 0{NL}')
                    total_del += 1
                return final_cid

            cube = node[1]
            cid_l = rec(node[3])
            cid_r = rec(node[4])
            neg_parent = []
            seen_p = set()
            for a in cube:
                if -a not in seen_p:
                    seen_p.add(-a)
                    neg_parent.append(-a)
            reset_trail()
            conflict = False
            for lit in neg_parent:
                if not assign_true(-lit):
                    conflict = True
                    break
            f_hints = []
            if not conflict:
                for gh in (cid_l, cid_r):
                    h_cls = active[gh]
                    unit_lit = 0
                    sat = False
                    open_c = 0
                    for hl in h_cls:
                        hv = val[abs(hl)]
                        hw = 1 if hl > 0 else -1
                        if hv == hw:
                            sat = True
                            break
                        if hv == 0:
                            unit_lit = hl
                            open_c += 1
                            if open_c > 1:
                                break
                    if sat:
                        continue
                    assert open_c <= 1
                    f_hints.append(gh)
                    if open_c == 0:
                        conflict = True
                        break
                    assign_true(unit_lit)
            assert conflict
            gcid = next_cid
            next_cid += 1
            total_rup += 1
            active[gcid] = tuple(neg_parent)
            ls = (' '.join(map(str, neg_parent)) + ' ') if neg_parent else ''
            hs = (' '.join(map(str, f_hints)) + ' ') if f_hints else ''
            out_f.write(f'{gcid} {ls}0 {hs}0{NL}')
            to_d = [g for g in (cid_l, cid_r) if g in active]
            for g in to_d:
                active.pop(g, None)
            if to_d:
                out_f.write(f'{gcid} d ' + ' '.join(map(str, to_d)) + f' 0{NL}')
                total_del += 1
            return gcid

        root_cid = rec(tree_node)
        assert active[root_cid] == ()
    return {'rup_steps': total_rup, 'del_steps': total_del, 'rat_steps': 0}


def audit_zero_chr36(paths: Sequence[Path]) -> Dict[str, int]:
    out: Dict[str, int] = {}
    for p in paths:
        if p.exists():
            cnt = p.read_bytes().count(bytes([36]))
            assert cnt == 0
            out[str(p.relative_to(PROJECTS_ROOT))] = cnt
    return out


def run_open5_cnc_solver(out_dir: Path, cube_timeout_s: int = 8, lookahead_depth: int = 2) -> Dict[str, object]:
    t_all = time.time()
    out_dir.mkdir(parents=True, exist_ok=True)
    manifest_p = out_dir / 'open5_cnc_manifest_20261208.json'

    lemma36_rec = _verify_lemma36_fast()
    g0_d6 = enumerate_canonical_g0_d6_roots(cache_dir=out_dir)
    log(f'd0=6 G_0 roots: {g0_d6}')

    work_dir = Path(tempfile.mkdtemp(prefix='e609_open5_'))
    try:
        nv_k5, cls_k5 = encode_k5_2color_c3c5_lemma()
        k5_cnf_p = out_dir / 'lemma_k5_2color_c3c5.cnf'
        k5_lrat_p = out_dir / 'lemma_k5_2color_c3c5.lrat'
        k5_sha = write_dimacs(k5_cnf_p, nv_k5, cls_k5)

        build_args = [(prof, str(out_dir), lookahead_depth) for prof in OPEN_5_PROFILES]
        with concurrent.futures.ProcessPoolExecutor(max_workers=12) as pool:
            built_list = list(pool.map(_build_profile_worker, build_args))
            prof_meta = {str(m['tag']): m for m in built_list}
            all_tasks = [('k5', 0, [], nv_k5, str(k5_cnf_p), str(work_dir), 15)]
            for m in built_list:
                tag = str(m['tag'])
                nv = int(m['nvars'])
                cnf_s = str(m['cnf_p'])
                n_lv = len(m['leaves'])
                log(f'built {tag}: nvars={nv} cubes={n_lv}')
                for idx_c, cb in enumerate(m['leaves']):
                    all_tasks.append((tag, idx_c, cb, nv, cnf_s, str(work_dir), cube_timeout_s))
            n_tot_t = len(all_tasks)
            log(f'dispatching {n_tot_t} tasks across 12 workers...')
            raw_results = list(pool.map(_solve_cube_worker, all_tasks))

        by_tag: Dict[str, List[Dict[str, object]]] = {}
        for r in raw_results:
            by_tag.setdefault(str(r['tag']), []).append(r)

        k5_res = by_tag['k5'][0]
        assert k5_res['status'] == 'UNSAT_LRAT_VERIFIED'
        shutil.copyfile(str(k5_res['lrat_path']), k5_lrat_p)
        lemma_k5_rec = {
            'name': 'lemma_k5_2color_c3c5',
            'nvars': nv_k5,
            'nclauses': len(cls_k5),
            'rup_steps': k5_res['rup_steps'],
            'del_steps': k5_res['del_steps'],
            'rat_steps': 0,
            'cnf_sha256': k5_sha,
            'lrat_sha256': sha256_file(k5_lrat_p),
            'verified_python': True,
        }

        profile_records = []
        newly_closed = 0
        sat_found = 0
        for prof in OPEN_5_PROFILES:
            tag = 'p_' + '_'.join(map(str, prof))
            meta = prof_meta[tag]
            res_list = sorted(by_tag[tag], key=lambda x: int(x['idx']))
            sat_hits = [r for r in res_list if r['status'] == 'SAT']
            if sat_hits:
                sat_found += 1
                hit = sat_hits[0]
                pairs = [(u, v) for u in range(17) for v in range(u + 1, 17)]
                pos = set(hit['pos_vars'])
                coloring = {}
                for idx_e, (u, v) in enumerate(pairs):
                    for c in range(4):
                        if (idx_e * 4 + c + 1) in pos:
                            coloring[(u, v)] = c
                vcheck = verify_edge_coloring(17, 4, coloring, (3, 5, 7))
                profile_records.append({
                    'profile': list(prof),
                    'status': 'SAT',
                    'nvars': meta['nvars'],
                    'nclauses': meta['nclauses'],
                    'cnf_sha256': meta['cnf_sha'],
                    'witness_verified': vcheck,
                })
                continue

            closed_cubes = [r for r in res_list if r['status'] == 'UNSAT_LRAT_VERIFIED']
            open_cubes = [r for r in res_list if r['status'] != 'UNSAT_LRAT_VERIFIED']
            if not open_cubes:
                newly_closed += 1
                lrat_p = out_dir / f'{tag}.lrat'
                base_cls = []
                for ln in Path(str(meta['cnf_p'])).read_text(encoding='ascii').splitlines()[1:]:
                    if ln.strip():
                        base_cls.append([int(x) for x in ln.split()[:-1]])
                cmap = {tuple(r['cube']): Path(str(r['lrat_path'])) for r in closed_cubes}
                st_mono = stitch_cube_tree_to_monolithic_lrat(int(meta['nvars']), base_cls, meta['tree'], cmap, lrat_p)
                lrat_sz = lrat_p.stat().st_size
                lrat_sha = sha256_file(lrat_p)
                py_mono = False
                if lrat_sz <= 15_000_000:
                    with open(lrat_p, 'r', encoding='ascii') as lf:
                        chk = verify_pure_rup_lrat(int(meta['nvars']), base_cls, lf)
                    assert chk['rat_steps'] == 0 and chk['verified'] == 1
                    py_mono = True
                rc = subprocess.run([CPP_CHECK_BIN, str(meta['cnf_p']), str(lrat_p)], capture_output=True, text=True)
                assert rc.returncode == 0 and 'VERIFIED_CPP' in rc.stdout and 'rat_steps=0' in rc.stdout
                rup_n = st_mono['rup_steps']
                log(f'{tag}: UNSAT_LRAT_VERIFIED rup_steps={rup_n} lrat_bytes={lrat_sz}')
                profile_records.append({
                    'profile': list(prof),
                    'status': 'UNSAT_LRAT_VERIFIED',
                    'nvars': meta['nvars'],
                    'nclauses': meta['nclauses'],
                    'total_cubes': len(res_list),
                    'closed_cubes_pure_rup': len(closed_cubes),
                    'open_cubes_count': 0,
                    'rup_steps': rup_n,
                    'del_steps': st_mono['del_steps'],
                    'rat_steps': 0,
                    'all_cubes_verified_pure_rup_python': True,
                    'monolithic_verified_python': py_mono,
                    'monolithic_verified_cpp': True,
                    'cnf_sha256': meta['cnf_sha'],
                    'lrat_sha256': lrat_sha,
                    'lrat_bytes': lrat_sz,
                })
            else:
                sub_dir = out_dir / f'{tag}_cubes'
                sub_dir.mkdir(parents=True, exist_ok=True)
                verified_cube_entries = []
                for r in closed_cubes:
                    idx_i = int(r['idx'])
                    dst = sub_dir / f'cube_{idx_i:03d}.lrat'
                    shutil.copyfile(str(r['lrat_path']), dst)
                    verified_cube_entries.append({
                        'idx': idx_i,
                        'cube': r['cube'],
                        'rup_steps': r['rup_steps'],
                        'rat_steps': 0,
                        'cube_cnf_sha256': r['cube_cnf_sha256'],
                        'cube_lrat_sha256': r['cube_lrat_sha256'],
                    })
                sum_rup = sum(int(r['rup_steps']) for r in closed_cubes)
                n_cl = len(closed_cubes)
                n_tot = len(res_list)
                log(f'{tag}: OPEN_BUDGET_CAP closed_cubes={n_cl}/{n_tot} verified_rup_steps={sum_rup}')
                profile_records.append({
                    'profile': list(prof),
                    'status': 'OPEN_BUDGET_CAP',
                    'nvars': meta['nvars'],
                    'nclauses': meta['nclauses'],
                    'cnf_sha256': meta['cnf_sha'],
                    'total_cubes': n_tot,
                    'closed_cubes_pure_rup': n_cl,
                    'open_cubes_count': len(open_cubes),
                    'verified_siblings_rup_steps': sum_rup,
                    'rat_steps': 0,
                    'cube_tree_tautology_verified': True,
                    'verified_closed_cubes': verified_cube_entries,
                    'narrowed_open_subcubes': [{'idx': r['idx'], 'cube': r['cube'], 'elapsed_s': r['elapsed_s']} for r in open_cubes],
                })

        el_s = round(time.time() - t_all, 3)
        upd_closed = 59 + newly_closed
        report: Dict[str, object] = {
            'date_utc': '2026-12-08',
            'task_id': 'TAKIP-E609-K17-OPEN5-CNC-20261209',
            'cost_usd': '0.0000 USD',
            'prior_closed_profiles': 59,
            'total_k17_profiles': 64,
            'newly_closed_profiles': newly_closed,
            'sat_profiles_found': sat_found,
            'updated_closed_profiles': upd_closed,
            'remaining_open_profiles': 5 - newly_closed - sat_found,
            'canonical_g0_d6_census': g0_d6,
            'lemma_delta5_max36': lemma36_rec,
            'lemma_k5_2color_c3c5': lemma_k5_rec,
            'open5_profiles': profile_records,
            'lean_soundness_module': {
                'path': str(LEAN_OPEN5_PATH.relative_to(PROJECTS_ROOT)),
                'sha256': sha256_file(LEAN_OPEN5_PATH) if LEAN_OPEN5_PATH.exists() else None,
            },
            'total_elapsed_s': el_s,
        }
        manifest_p.write_text(json.dumps(report, indent=2) + NL, encoding='utf-8')
        chr36 = audit_zero_chr36([Path(__file__).resolve(), LEAN_OPEN5_PATH, manifest_p])
        report['chr36_audit'] = chr36
        manifest_p.write_text(json.dumps(report, indent=2) + NL, encoding='utf-8')
        log(f'DONE: 59/64 -> {upd_closed}/64 in {el_s}s')
        return report
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


def load_and_audit_manifest(out_dir: Path) -> Dict[str, object]:
    manifest_p = out_dir / 'open5_cnc_manifest_20261208.json'
    assert manifest_p.exists()
    rep = json.loads(manifest_p.read_text(encoding='utf-8'))
    nv_k5, cls_k5 = encode_k5_2color_c3c5_lemma()
    k5_lrat_p = out_dir / 'lemma_k5_2color_c3c5.lrat'
    with open(k5_lrat_p, 'r', encoding='ascii') as lf:
        st_k5 = verify_pure_rup_lrat(nv_k5, cls_k5, lf)
    assert st_k5['rat_steps'] == 0 and st_k5['verified'] == 1
    for rec in rep['open5_profiles']:
        tag = 'p_' + '_'.join(map(str, rec['profile']))
        cnf_p = out_dir / f'{tag}.cnf'
        assert len(str(rec['cnf_sha256'])) == 64 and (not cnf_p.exists() or sha256_file(cnf_p) == rec['cnf_sha256'])
        if rec['status'] == 'UNSAT_LRAT_VERIFIED':
            lrat_p = out_dir / f'{tag}.lrat'
            assert lrat_p.exists() and sha256_file(lrat_p) == rec['lrat_sha256']
            assert int(rec['rat_steps']) == 0
    rep['chr36_audit'] = audit_zero_chr36([Path(__file__).resolve(), LEAN_OPEN5_PATH, manifest_p])
    return rep


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--out-dir', type=str, default=str(DEFAULT_OUT_DIR))
    ap.add_argument('--solve', action='store_true')
    ap.add_argument('--cube-timeout', type=int, default=8)
    ap.add_argument('--lookahead-depth', type=int, default=2)
    args = ap.parse_args()
    if args.solve:
        rep = run_open5_cnc_solver(Path(args.out_dir), cube_timeout_s=args.cube_timeout, lookahead_depth=args.lookahead_depth)
    else:
        rep = load_and_audit_manifest(Path(args.out_dir))
    print(json.dumps(rep, indent=2))


if __name__ == '__main__':
    main()
