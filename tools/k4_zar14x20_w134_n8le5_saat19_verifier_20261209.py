#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zarankiewicz 14x20 w = 134 Unconditional n_8 <= 5 & Hamming-Coset Verifier (2026-12-09 Saat 19).

Task: SAAT-fsporkulubu9-202612091450 | KONU-4-ONCU-ARGE-VITRIN | Builds on BLG-38D1743D.
Independently verifies:
  1. Universal 14x6 {3, 4}-Overlap Elimination Lemma: rebuilds the exact 14x6
     SAT instance (2,779 vars, 17,332 clauses) fixing canonical overlap-3 pair
     (255, 7943), verifies its 19,763-step Pure-RUP LRAT proof (RAT = 0), and
     cross-verifies by exhaustive row-canonical backtracking (4 -> 10 -> 36 -> 0)
     that NO 6 weight-8 columns on 14 rows with pairwise overlap in {3, 4} and
     no K_{3,3} contain any overlap-3 pair.
  2. Unconditional 12/12 (100.0%) Closure of n_8 = 6 (proving n_8 <= 5 across all
     1,857 KST profiles of 14x20 w = 134): closes the lone remaining n_8 = 6
     profile 8:6,7:2,6:12 via Stage-2 Venn MIR-Farkas + post-lemma [8,8,7]/[8,8,6]
     Venn narrowing + 19/19 exhaustive symmetry branches (nh_orb2..5 MBF +
     4 Aut(orb1) w7-orbits MBF + 11 GL(3,2) ORB0+5461 2nd-w7 orbits [7 MBF +
     4 Pure-RUP LRAT, RAT = 0] + 0 non-5461 extensions on ORB0+7363).
  3. Two Brand-New n_8 = 5 Closures via [7, 4, 3] Hamming-Coset Rigidity on s5_orb0:
     independently proves that every 5461-transversal K_{3,3}-free clique of size
     k >= 5 on s5_orb0 embeds into the unique 8-element Hamming coset
     [5461, 5546, 6746, 6821, 9830, 9881, 10601, 10646] (giving k=9: 0, k=8: 1
     orbit under Aut(s5_orb0)), closing 8:5,7:9,6:1,5:5 (7/7 MBF + 0 9-cliques)
     and 8:5,7:8,6:3,5:4 (7 MBF + 1 Pure-RUP LRAT, 1,011 steps, RAT = 0).
  4. Verifies Stage-2 Venn MIR-Farkas certificates for all 7 remaining n_8 = 5
     profiles plus exact S_14 x S_5 {3, 4}-overlap orbit census (4 ov=4 + 7 has-3),
     raising certified closed profiles on 14x20 w = 134 from 1,782 to 1,785 / 1,857
     (96.12%, leaving 72 open: 0 with n_8 >= 6, 7 with n_8 = 5, 55 with 1 <= n_8 <= 4,
     10 with c_max = 7).

Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477.
Hygiene: zero ast.Assert (python3 -O safe), zero ASCII-36 bytes, 0.0000 USD.
"""
from __future__ import annotations

import ast
import gc
import base64
from collections import Counter, defaultdict
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import zlib
from typing import Any, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve()
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))

import tools.k4_b2_r34_n21_24_and_diag25_verifier_20261209 as b2v  # noqa: E402
import tools.k4_zar14x20_w134_saat17_closer_20261208 as s17  # noqa: E402
import tools.k4_zar14x20_w134_upper133_audit as aud  # noqa: E402
import tools.zar14x20_w134_n8eq6_nonhadamard_lrat_20261208 as nh6  # noqa: E402
import tools.zar14x20_w134_slice_lrat_20261208 as sl7  # noqa: E402
import tools.zar14x20_w134_upper133_frontier_20261208 as fr  # noqa: E402

BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_n8le5_saat19_bundle_20261209.json.xz"
PREV_N85_BUNDLE = ROOT / "data" / "k4_zar14x20_w134_n8eq6_n8eq5_saat17_bundle_20261209.json.xz"
AUDIT_BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_upper133_bundle_20261208.json"

ORB0 = [255, 3855, 4080, 13107, 13260, 15420]
ORB0_SET = set(ORB0)
TRIPLES_14 = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def apply_perm(m: int, rp: Tuple[int, ...]) -> int:
    return sum((1 << nr) for nr, r in enumerate(rp) if (m >> r) & 1)


def is_5461_orbit(m: int) -> bool:
    return m.bit_count() == 7 and all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))


def build_s6_ov3_fixed01_dimacs() -> Tuple[int, List[List[int]], bytes]:
    vars_cnt = 0

    def new_var() -> int:
        nonlocal vars_cnt
        vars_cnt += 1
        return vars_cnt

    clauses: List[List[int]] = []
    x_mat = [[new_var() for _ in range(6)] for _ in range(14)]

    def add_card_bounds(lits: List[int], lo: int, hi: int) -> None:
        n = len(lits)
        s = [[0] * (n + 2) for _ in range(n)]
        for i in range(n):
            x = lits[i]
            for k in range(1, i + 2):
                v = new_var()
                s[i][k] = v
                if i == 0:
                    clauses.append([-x, v])
                    clauses.append([x, -v])
                else:
                    prev_k = s[i - 1][k] if k <= i else 0
                    prev_km1 = s[i - 1][k - 1] if k > 1 else 0
                    if prev_k:
                        clauses.append([-prev_k, v])
                    if k == 1:
                        clauses.append([-x, v])
                    else:
                        clauses.append([-prev_km1, -x, v])
                    if prev_k == 0:
                        clauses.append([-v, prev_km1])
                        clauses.append([-v, x])
                    elif k == 1:
                        clauses.append([-v, prev_k, x])
                    else:
                        clauses.append([-v, prev_k, prev_km1])
                        clauses.append([-v, prev_k, x])
        if lo >= 1:
            clauses.append([s[n - 1][lo]])
        if hi < n:
            clauses.append([-s[n - 1][hi + 1]])

    for c in range(6):
        add_card_bounds([x_mat[r][c] for r in range(14)], 8, 8)
    for c1, c2 in itertools.combinations(range(6), 2):
        both = []
        for r in range(14):
            z = new_var()
            a, b = x_mat[r][c1], x_mat[r][c2]
            clauses.append([-a, -b, z])
            clauses.append([-z, a])
            clauses.append([-z, b])
            both.append(z)
        if (c1, c2) == (0, 1):
            add_card_bounds(both, 3, 3)
        else:
            add_card_bounds(both, 3, 4)
    for c1, c2, c3 in itertools.combinations(range(6), 3):
        tri = []
        for r in range(14):
            y = new_var()
            clauses.append([-x_mat[r][c1], -x_mat[r][c2], -x_mat[r][c3], y])
            clauses.append([-y, x_mat[r][c1]])
            clauses.append([-y, x_mat[r][c2]])
            clauses.append([-y, x_mat[r][c3]])
            tri.append(y)
        for r1, r2, r3 in itertools.combinations(range(14), 3):
            clauses.append([-tri[r1], -tri[r2], -tri[r3]])
    for r in range(14):
        clauses.append([x_mat[r][0] if r < 8 else -x_mat[r][0]])
        c1_one = (r < 3) or (8 <= r < 13)
        clauses.append([x_mat[r][1] if c1_one else -x_mat[r][1]])
    txt = f"p cnf {vars_cnt} {len(clauses)}\n" + "\n".join(" ".join(map(str, cl)) + " 0" for cl in clauses) + "\n"
    return vars_cnt, clauses, txt.encode("utf-8")


def verify_backtracking_s6_ov3_zero_and_s5_census() -> Tuple[List[List[int]], List[List[int]], Tuple[int, int, int, int]]:
    m8 = [m for m in range(1 << 14) if m.bit_count() == 8]

    def row_canon(cols: List[int]) -> Tuple[int, ...]:
        k = len(cols)
        return tuple(sorted(sum(((cols[j] >> r) & 1) << j for j in range(k)) for r in range(14)))

    def full_canon(cols: List[int]) -> Tuple[int, ...]:
        k = len(cols)
        sigs = [sum(((cols[j] >> r) & 1) << j for j in range(k)) for r in range(14)]
        return min(
            tuple(sorted(sum((((s >> j) & 1) << perm[j]) for j in range(k)) for s in sigs))
            for perm in itertools.permutations(range(k))
        )

    def step_ext(bases: List[List[int]], ov_set: set[int]) -> List[List[int]]:
        seen: Dict[Tuple[int, ...], List[int]] = {}
        for cols in bases:
            pairs = [cols[a] & cols[b] for a, b in itertools.combinations(range(len(cols)), 2)]
            for m in m8:
                if any((m & c).bit_count() not in ov_set for c in cols):
                    continue
                if any((m & fp).bit_count() > 2 for fp in pairs):
                    continue
                rc = row_canon(cols + [m])
                if rc not in seen:
                    seen[rc] = cols + [m]
        return [seen[k] for k in sorted(seen.keys())]

    # 1) Overlap-3 root (255, 7943) under {3, 4}:
    k3 = step_ext([[255, 7943]], {3, 4})
    k4 = step_ext(k3, {3, 4})
    k5 = step_ext(k4, {3, 4})
    k6 = step_ext(k5, {3, 4})
    require((len(k3), len(k4), len(k5), len(k6)) == (4, 10, 36, 0), f"Unexpected ov3 extension counts: {(len(k3), len(k4), len(k5), len(k6))}")
    s5_has3_map: Dict[Tuple[int, ...], List[int]] = {}
    for cols in k5:
        fc = full_canon(cols)
        if fc not in s5_has3_map:
            s5_has3_map[fc] = cols
    s5_has3 = [s5_has3_map[k] for k in sorted(s5_has3_map.keys())]

    # 2) Pure overlap-4 root (255, 3855):
    q3 = step_ext([[255, 3855]], {4})
    q4 = step_ext(q3, {4})
    q5 = step_ext(q4, {4})
    s5_ov4_map: Dict[Tuple[int, ...], List[int]] = {}
    for cols in q5:
        fc = full_canon(cols)
        if fc not in s5_ov4_map:
            s5_ov4_map[fc] = cols
    s5_ov4 = [s5_ov4_map[k] for k in sorted(s5_ov4_map.keys())]
    return s5_ov4, s5_has3, (len(k3), len(k4), len(k5), len(k6))


def find_aut_s6(orb: List[int]) -> List[Tuple[int, ...]]:
    rcodes = [sum(((orb[j] >> r) & 1) << j for j in range(6)) for r in range(14)]
    by_code: Dict[int, List[int]] = defaultdict(list)
    for r, c in enumerate(rcodes):
        by_code[c].append(r)
    auts = set()
    oset = set(orb)
    for cp in itertools.permutations(range(6)):
        ok = True
        trg: Dict[int, List[int]] = defaultdict(list)
        for nr in range(14):
            req = sum((((orb[cp[j]] >> nr) & 1) << j) for j in range(6))
            if req not in by_code:
                ok = False
                break
            trg[req].append(nr)
        if not ok or any(len(trg[c]) != len(by_code[c]) for c in by_code):
            continue
        codes = sorted(by_code.keys())
        for prod in itertools.product(*(itertools.permutations(by_code[c]) for c in codes)):
            rp = [0] * 14
            for c, old_rows in zip(codes, prod):
                for nr, r_old in zip(trg[c], old_rows):
                    rp[nr] = r_old
            rp_t = tuple(rp)
            require({apply_perm(m, rp_t) for m in orb} == oset, "Aut(orb) check failed")
            auts.add(rp_t)
    return sorted(auts)


def check_lrat_bytes_fast(cpp_bin: Optional[Path], cnf_bytes: bytes, lrat_bytes: bytes) -> Dict[str, Any]:
    if cpp_bin is not None:
        with tempfile.TemporaryDirectory() as td:
            cp = Path(td) / "in.cnf"
            lp = Path(td) / "in.lrat"
            cp.write_bytes(cnf_bytes)
            lp.write_bytes(lrat_bytes)
            r = subprocess.run([str(cpp_bin), str(cp), str(lp)], capture_output=True, text=True, check=True)
            return json.loads(r.stdout)
    return aud.verify_pure_rup_lrat(cnf_bytes, lrat_bytes)


def verify_branch_node(cpp_bin: Optional[Path], pk: str, p: Dict[int, int], ap_f: Dict[Tuple[int, int], set[int]], br: Dict[str, Any]) -> Tuple[int, int, int]:
    if br["kind"] == "mbf":
        s17.verify_general_mbf_node(p, ap_f, br["fixed_cols"], br["mbf"])
        return 1, 0, 0
    require(br["kind"] == "pure_rup_lrat", f"Unknown branch kind {br['kind']}")
    fcols = br["fixed_cols"]
    fdegs = [fc.bit_count() for fc in fcols]
    tail = dict(p)
    for dg in fdegs:
        tail[dg] -= 1
        if tail[dg] == 0:
            del tail[dg]
    f_pairs = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
    f_tri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
    sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
    keep, ubs = [], []
    for m in range(1 << 14):
        d = m.bit_count()
        if d not in tail:
            continue
        if any((m & fc).bit_count() not in ap_f[(min(d, dq), max(d, dq))] for fc, dq in zip(fcols, fdegs)):
            continue
        if any((m & fp).bit_count() > 2 for fp in f_pairs):
            continue
        if any((m & tr) == tr for tr in sat_tris):
            continue
        ub = 1 if (tail[d] == 1 or d not in ap_f[(d, d)]) else 2
        keep.append(m)
        ubs.append(ub)
    require(len(keep) == int(br["n_keep"]), f"n_keep mismatch on {pk} {br['label']}")
    cnf, _ = s17.cl.build_residual_mask_cnf(tail, fcols, ap_f, keep, ubs, f_tri)
    cb = cnf.to_dimacs().encode("utf-8")
    require(hashlib.sha256(cb).hexdigest() == br["dimacs_sha256"], f"CNF SHA mismatch on {pk} {br['label']}")
    lb = br.pop("lrat_txt").encode("utf-8")
    require(hashlib.sha256(lb).hexdigest() == br["lrat_sha256"], f"LRAT SHA mismatch on {pk} {br['label']}")
    rep = check_lrat_bytes_fast(cpp_bin, cb, lb)
    require(rep["rat_steps"] == 0 and rep["derived_empty"] and int(rep["add_steps"]) == int(br["add_steps"]), f"LRAT replay failed on {pk} {br['label']}")
    return 0, 1, int(rep["add_steps"])


def verify_all() -> Dict[str, Any]:
    t0 = time.time()
    raw_self = HERE.read_bytes()
    require(36 not in raw_self, "Forbidden ASCII-36 byte in verifier")
    tree = ast.parse(raw_self.decode("utf-8"))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "Forbidden ast.Assert in verifier")

    xz_bytes = BUNDLE_PATH.read_bytes()
    xz_len = len(xz_bytes)
    xz_sha = hashlib.sha256(xz_bytes).hexdigest()
    raw_bundle = lzma.decompress(xz_bytes)
    del xz_bytes
    require(36 not in raw_bundle, "Forbidden ASCII-36 byte in bundle")
    raw_len = len(raw_bundle)
    raw_sha = hashlib.sha256(raw_bundle).hexdigest()
    bundle = json.loads(raw_bundle.decode("utf-8"))
    del raw_bundle
    gc.collect()
    cpp_bin = b2v.get_cpp_checker()

    tot_venn = 0
    tot_mbf = 0
    tot_lrat = 0
    tot_rup_steps = 0

    # 1. Verify Universal 14x6 {3, 4}-Overlap Elimination Lemma (Pure-RUP LRAT + Backtracking)
    lem = bundle["s6_ov3_elimination_lemma"]
    nv6, _, cb6 = build_s6_ov3_fixed01_dimacs()
    require(nv6 == 2779 and hashlib.sha256(cb6).hexdigest() == lem["cnf_sha256"], "14x6 lemma CNF mismatch")
    lb6 = lem.pop("lrat_txt").encode("utf-8")
    require(hashlib.sha256(lb6).hexdigest() == lem["lrat_sha256"], "14x6 lemma LRAT SHA mismatch")
    rep6 = check_lrat_bytes_fast(cpp_bin, cb6, lb6)
    require(rep6["rat_steps"] == 0 and rep6["derived_empty"] and int(rep6["add_steps"]) == 19763, "14x6 lemma LRAT replay failed")
    tot_lrat += 1
    tot_rup_steps += int(rep6["add_steps"])

    s5_ov4, s5_has3, ov3_steps = verify_backtracking_s6_ov3_zero_and_s5_census()
    def fcanon5(cols):
        sigs = [sum(((cols[j] >> r) & 1) << j for j in range(5)) for r in range(14)]
        return min(tuple(sorted(sum((((s >> j) & 1) << pm[j]) for j in range(5)) for s in sigs)) for pm in itertools.permutations(range(5)))
    require(len(s5_ov4) == 4 and [fcanon5(c) for c in s5_ov4] == [fcanon5(c) for c in bundle["s5_ov4_orbits"]], "s5_ov4 mismatch")
    require(len(s5_has3) == 7 and [fcanon5(c) for c in s5_has3] == [fcanon5(c) for c in bundle["s5_has3_orbits"]], "s5_has3 mismatch")
    s5_ov4 = bundle["s5_ov4_orbits"]
    s5_has3 = bundle["s5_has3_orbits"]

    # 2. Verify [7, 4, 3] Hamming-Coset Rigidity on s5_orb0
    s5_orb0 = s5_ov4[0]
    require(s5_orb0 == [255, 3855, 4080, 13107, 13260], "Unexpected s5_orb0")
    s5_p7_perms = [
        tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))
        for p7 in itertools.permutations(range(7))
        if {apply_perm(m, tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))) for m in s5_orb0} == set(s5_orb0)
    ]
    require(len(s5_p7_perms) == 8, "Expected 8 twin-pair perms in Aut(s5_orb0)")
    aut_s5_1024 = []
    for p7_rp in s5_p7_perms:
        for fl in range(128):
            rp_l = list(p7_rp)
            for t in range(7):
                if (fl >> t) & 1:
                    rp_l[2 * t], rp_l[2 * t + 1] = rp_l[2 * t + 1], rp_l[2 * t]
            aut_s5_1024.append(tuple(rp_l))
    require(len(aut_s5_1024) == 1024, "Expected |Aut(s5_orb0)| = 1024")

    def z_to_mask(z: int) -> int:
        return sum((1 << (2 * t + ((z >> t) & 1))) for t in range(7))

    valid5461 = [z_to_mask(z) for z in range(1, 128) if all((z_to_mask(z) & 5461 & fc).bit_count() <= 2 for fc in s5_orb0)]
    nv5 = len(valid5461)
    adj5 = [0] * nv5
    for i in range(nv5):
        for j in range(i + 1, nv5):
            if all((valid5461[i] & valid5461[j] & fc).bit_count() <= 2 for fc in s5_orb0) and (valid5461[i] & valid5461[j] & 5461).bit_count() <= 2:
                adj5[i] |= 1 << j
                adj5[j] |= 1 << i
    clqs_ge8: List[List[int]] = []

    def bk5(cur: List[int], cand_p: int) -> None:
        if not all((valid5461[cur[a]] & valid5461[cur[b]] & valid5461[cur[c]]).bit_count() <= 2 for a, b, c in itertools.combinations(range(len(cur)), 3)):
            return
        if 1 + len(cur) >= 8:
            clqs_ge8.append([5461] + [valid5461[i] for i in cur])
        if 1 + len(cur) + cand_p.bit_count() < 8:
            return
        while cand_p:
            lsb = cand_p & -cand_p
            v = lsb.bit_length() - 1
            cand_p ^= lsb
            bk5(cur + [v], cand_p & adj5[v])

    bk5([], (1 << nv5) - 1)
    require(clqs_ge8 == [[5461, 5546, 6746, 6821, 9830, 9881, 10601, 10646]], f"Expected unique 8-clique and 0 9-cliques, got {clqs_ge8}")

    # 3. Verify 8:6,7:2,6:12 (completing 12/12 = 100% of n_8 = 6!)
    with lzma.open(ROOT / "tools" / "zar14x20_w134_n8eq6_nonhadamard_lrat_20261208_bundle.json.xz", "rb") as _fh6:
        s6_orbits = json.loads(_fh6.read().decode("utf-8"))["s6_orbits"]
    def _fcanon6(cols):
        sigs = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(14)]
        return min(tuple(sorted(sum((((s >> j) & 1) << pm[j]) for j in range(6)) for s in sigs)) for pm in itertools.permutations(range(6)))
    _m8_all = [m for m in range(1 << 14) if m.bit_count() == 8]
    _s6_seen = set()
    for _b5 in s5_ov4:
        _p5 = [_b5[a] & _b5[b] for a, b in itertools.combinations(range(5), 2)]
        for _m in _m8_all:
            if all((_m & c).bit_count() == 4 for c in _b5) and all((_m & fp).bit_count() <= 2 for fp in _p5):
                _s6_seen.add(_fcanon6(list(_b5) + [_m]))
    require(len(_s6_seen) == 6 and {_fcanon6(c) for c in s6_orbits} == _s6_seen, "Pure-Python s6_orbits census mismatch")
    require(len(s6_orbits) == 6 and s6_orbits[0] == ORB0, "s6_orbits mismatch")
    pk6 = "8:6,7:2,6:12"
    rec6 = bundle["n8eq6_last1_closed"][pk6]
    vc6, ap6 = s17.verify_venn_record_stdlib(pk6, rec6["venn"])
    tot_venn += vc6
    require(ap6 is not None and ap6[(8, 8)] == {3, 4}, "Expected Stage-2 ap[(8,8)] = {3, 4} on 8:6,7:2,6:12")
    # Apply verified 14x6 {3,4}-elimination lemma -> ap[(8,8)] = {4}, then verify post-lemma [8,8,d3] Venn certificates!
    p6 = fr.parse_pk(pk6)
    ap6 = dict(ap6)
    ap6[(8, 8)] = {4}
    for ts in rec6["post_lemma_tri_steps"]:
        d1, d2, d3 = [int(x) for x in ts["triple"]]
        require(d1 == 8 and d2 == 8 and d3 in (6, 7), "Invalid post-lemma triple")
        k13 = (d3, 8)
        cmap = {tuple(int(z) for z in it["params"]): it["cert"] for it in ts["certs"]}
        surv_d3: set[int] = set()
        for p13 in sorted(ap6[k13]):
            for p23 in sorted(ap6[k13]):
                if p13 < p23:
                    continue
                for n111 in (0, 1, 2):
                    raw = [
                        (7, n111), (3, 4 - n111), (5, p13 - n111), (1, 4 - p13 + n111),
                        (6, p23 - n111), (2, 4 - p23 + n111), (4, d3 - p13 - p23 + n111),
                        (0, 2 - d3 + p13 + p23 - n111),
                    ]
                    if any(s < 0 for _, s in raw):
                        continue
                    pt = (4, p13, p23, n111)
                    if pt in cmap:
                        fr.verify_venn_farkas_cert_stdlib(p6, [8, 8, d3], [(m, s) for m, s in raw if s > 0], cmap[pt], ap6)
                        tot_venn += 1
                    else:
                        surv_d3.update((p13, p23))
        require(sorted(surv_d3) == [int(x) for x in ts["new_allowed"]], "Post-lemma narrowing mismatch")
        ap6[k13] = surv_d3
    require(ap6[(7, 8)] == {3, 4} and ap6[(6, 8)] == {2, 3, 4}, "Unexpected narrowed ap6")

    # Recompute exhaustive 19 branches of 8:6,7:2,6:12
    aut_orb1 = find_aut_s6(s6_orbits[1])
    require(len(aut_orb1) == 64, f"Expected |Aut(orb1)| = 64, got {len(aut_orb1)}")
    orb1 = s6_orbits[1]
    fp1 = [orb1[a] & orb1[b] for a, b in itertools.combinations(range(6), 2)]
    ft1 = [sum(1 for fc in orb1 if (fc & tr) == tr) for tr in TRIPLES_14]
    st1 = tuple(TRIPLES_14[ti] for ti in range(364) if ft1[ti] == 2)
    keep7_1 = [m for m in range(1 << 14) if m.bit_count() == 7 and all((m & fc).bit_count() in ap6[(7, 8)] for fc in orb1) and all((m & fp).bit_count() <= 2 for fp in fp1) and not any((m & tr) == tr for tr in st1)]
    orb1_w7_reps = sorted({min(apply_perm(a, rp) for rp in aut_orb1) for a in keep7_1})
    require(len(orb1_w7_reps) == 4, "Expected 4 orb1 w7 orbits")

    gl32_perms = [
        tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))
        for p7 in itertools.permutations(range(7))
        if {apply_perm(m, tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))) for m in ORB0} == ORB0_SET
    ]
    require(len(gl32_perms) == 24, "Expected 24 GL(3,2) perms")
    fcols0 = list(ORB0) + [5461]
    fp0 = [fcols0[a] & fcols0[b] for a, b in itertools.combinations(range(7), 2)]
    ft0 = [sum(1 for fc in fcols0 if (fc & tr) == tr) for tr in TRIPLES_14]
    st0 = tuple(TRIPLES_14[ti] for ti in range(364) if ft0[ti] == 2)
    keep7_0 = [m for m in range(1 << 14) if m.bit_count() == 7 and m != 5461 and all((m & fc).bit_count() in ap6[(7, 8)] for fc in ORB0) and (m & 5461).bit_count() in ap6[(7, 7)] and all((m & fp).bit_count() <= 2 for fp in fp0) and not any((m & tr) == tr for tr in st0)]
    had5461_2nd = sorted({min(apply_perm(m, rp) for rp in gl32_perms) for m in keep7_0})
    require(len(had5461_2nd) == 11, "Expected 11 ORB0+5461 2nd-w7 orbits")

    # Also verify 0 non-5461 2nd-w7 extensions on ORB0+7363!
    fcols7 = list(ORB0) + [7363]
    fp7 = [fcols7[a] & fcols7[b] for a, b in itertools.combinations(range(7), 2)]
    ft7 = [sum(1 for fc in fcols7 if (fc & tr) == tr) for tr in TRIPLES_14]
    st7 = tuple(TRIPLES_14[ti] for ti in range(364) if ft7[ti] == 2)
    keep7_7_non5461 = [m for m in range(1 << 14) if m.bit_count() == 7 and m != 7363 and (not is_5461_orbit(m)) and all((m & fc).bit_count() in ap6[(7, 8)] for fc in ORB0) and (m & 7363).bit_count() in ap6[(7, 7)] and all((m & fp).bit_count() <= 2 for fp in fp7) and not any((m & tr) == tr for tr in st7)]
    require(len(keep7_7_non5461) == 0, "Expected 0 non-5461 extensions on ORB0+7363")

    exp_86_branches = [(f"nh_orb{oi}", list(s6_orbits[oi])) for oi in (2, 3, 4, 5)] + [
        (f"nh_orb1_w7_{i}", list(orb1) + [m7]) for i, m7 in enumerate(orb1_w7_reps)
    ] + [(f"had5461_2nd_{i}", fcols0 + [m7]) for i, m7 in enumerate(had5461_2nd)]
    require([(b["label"], b["fixed_cols"]) for b in rec6["branches"]] == exp_86_branches, "8:6,7:2,6:12 branch coverage mismatch")
    for br in rec6["branches"]:
        dm, dl, drs = verify_branch_node(cpp_bin, pk6, p6, ap6, br)
        tot_mbf += dm
        tot_lrat += dl
        tot_rup_steps += drs

    # 4. Verify 2 brand-new n_8 = 5 closures (8:5,7:9,6:1,5:5 and 8:5,7:8,6:3,5:4)
    def canon_non5461_s5(m: int) -> int:
        return min(apply_perm(m, rp) for rp in aut_s5_1024)

    n85_new2 = sorted(bundle["n8eq5_new2_closed"].keys())
    require(n85_new2 == ["8:5,7:8,6:3,5:4", "8:5,7:9,6:1,5:5"], "Unexpected n8eq5_new2_closed keys")
    for pk in n85_new2:
        rec = bundle["n8eq5_new2_closed"][pk]
        vc, ap = s17.verify_venn_record_stdlib(pk, rec["venn"])
        tot_venn += vc
        require(ap is not None and ap[(8, 8)] == {4}, f"Expected ap[(8,8)]={{4}} on {pk}")
        p = fr.parse_pk(pk)
        ap_f = dict(ap)
        for d in p:
            if (d, d) not in ap_f:
                ap_f[(d, d)] = set(range(d + 1))
        fp_s5 = [s5_orb0[a] & s5_orb0[b] for a, b in itertools.combinations(range(5), 2)]
        ft_s5 = [sum(1 for fc in s5_orb0 if (fc & tr) == tr) for tr in TRIPLES_14]
        st_s5 = tuple(TRIPLES_14[ti] for ti in range(364) if ft_s5[ti] == 2)
        keep7_non = [m for m in range(1 << 14) if m.bit_count() == 7 and (not is_5461_orbit(m)) and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in s5_orb0) and all((m & fp).bit_count() <= 2 for fp in fp_s5) and not any((m & tr) == tr for tr in st_s5)]
        exp_non_reps = sorted({canon_non5461_s5(m) for m in keep7_non})
        got_non_reps = sorted({canon_non5461_s5(int(b["fixed_cols"][5])) for b in rec["branches"] if b["label"].startswith("s5orb0_non5461_")})
        require(got_non_reps == exp_non_reps, f"Non-5461 orbit coverage mismatch on {pk}")
        got_123 = {b["label"]: b["fixed_cols"] for b in rec["branches"] if b["label"].startswith("s5_ov4_orb")}
        require(got_123 == {f"s5_ov4_orb{oi}": list(s5_ov4[oi]) for oi in (1, 2, 3)}, f"s5_ov4_orb1..3 mismatch on {pk}")
        if p[7] == 9:
            require(len(rec["branches"]) == 3 + len(exp_non_reps), "Unexpected extra branches on n7=9")
        elif p[7] == 8:
            clq_brs = [b for b in rec["branches"] if b["label"] == "s5orb0_5461clq_0"]
            require(len(clq_brs) == 1 and clq_brs[0]["fixed_cols"] == list(s5_orb0) + clqs_ge8[0], "8-clique branch mismatch")
        for br in rec["branches"]:
            dm, dl, drs = verify_branch_node(cpp_bin, pk, p, ap_f, br)
            tot_mbf += dm
            tot_lrat += dl
            tot_rup_steps += drs

    # 5. Verify Stage-2 Venn certificates for all 7 remaining open n_8 = 5 profiles
    rem7_keys = sorted(bundle["n8eq5_remaining7_stage2_venn"].keys())
    require(len(rem7_keys) == 7, "Expected 7 remaining n_8=5 profiles")
    for pk in rem7_keys:
        vc, ap = s17.verify_venn_record_stdlib(pk, bundle["n8eq5_remaining7_stage2_venn"][pk]["venn"])
        require(ap is not None and ap[(8, 8)].issubset({3, 4}), f"Unexpected ap[(8,8)] on {pk}")
        tot_venn += vc

    # 6. Global 1,857 KST profile reconciliation
    del bundle
    gc.collect()
    ab = json.loads(AUDIT_BUNDLE_PATH.read_text(encoding="utf-8"))
    raw_aud = json.loads(zlib.decompress(base64.b64decode(ab["zlib_b64"])).decode("utf-8"))
    open_aud_lp = {aud.fmt_profile(tuple(prof)) for prof in raw_aud["farkas_14x20_w134"]["open"]}
    lrat_aud_closed3 = {
        aud.fmt_profile((9,) + (7,) * 13 + (6,) * 5 + (4,)),
        aud.fmt_profile((9, 8, 8) + (7,) * 7 + (6,) * 10),
        aud.fmt_profile((9, 8) + (7,) * 10 + (6,) * 7 + (5,)),
    }
    open_81 = (open_aud_lp - lrat_aud_closed3 - set(sl7.N8_EQ7_PROFILES)) - (set(s17.CMAX9_NEW5) | set(s17.CMAX8_N8EQ6_NEW10) | set(s17.CMAX8_AUDIT_GAP6))
    require(len(open_81) == 81, "Expected 81 open after 2026-12-08")
    prev_b = json.loads(lzma.decompress(PREV_N85_BUNDLE.read_bytes()).decode("utf-8"))
    prev_6 = set(prev_b["n8eq6_closed"].keys()) | set(prev_b["n8eq5_mbf_closed"].keys())
    open_75 = open_81 - prev_6
    require(len(open_75) == 75, "Expected 75 open before Saat 19")
    newly_closed_3 = {pk6} | set(n85_new2)
    require(newly_closed_3.issubset(open_75), "Newly closed profiles not in open_75")
    final_open_72 = sorted(open_75 - newly_closed_3)
    cmax_cnt = Counter(max(fr.parse_pk(pk).keys()) for pk in final_open_72)
    c8_by_n8 = Counter(fr.parse_pk(pk)[8] for pk in final_open_72 if 8 in fr.parse_pk(pk))
    require(c8_by_n8[6] == 0 and c8_by_n8[5] == 7 and sorted(pk for pk in final_open_72 if fr.parse_pk(pk).get(8) == 5) == rem7_keys, "n8 accounting mismatch")

    report = {
        "task_id": "SAAT-fsporkulubu9-202612091450",
        "date": "2026-12-09",
        "status": "PASS_UNCONDITIONAL_N8_LE_5_AND_HAMMING_N8EQ5",
        "parent_bulgu_id": "BLG-38D1743D",
        "verifier": {"path": str(HERE), "bytes": len(raw_self), "sha256": hashlib.sha256(raw_self).hexdigest()},
        "bundle": {
            "path": str(BUNDLE_PATH),
            "xz_bytes": xz_len,
            "xz_sha256": xz_sha,
            "uncompressed_bytes": raw_len,
            "uncompressed_sha256": raw_sha,
        },
        "s6_ov3_elimination_lemma": {
            "vars": 2779, "clauses": 17332, "pure_rup_steps": 19763, "rat_steps": 0,
            "backtracking_row_canonical_counts_k3_to_k6": list(ov3_steps),
        },
        "hamming_coset_rigidity_on_s5_orb0": {
            "aut_s5_orb0_order": 1024,
            "unique_8_clique": clqs_ge8[0],
            "max_5461_clique_size": 8,
            "s5_ov4_orbits": len(s5_ov4),
            "s5_has3_orbits": len(s5_has3),
        },
        "kst_14x20_w134_accounting": {
            "total_kst_profiles": 1857,
            "certified_closed_before_turn": 1782,
            "newly_closed_this_turn": ["8:6,7:2,6:12", "8:5,7:9,6:1,5:5", "8:5,7:8,6:3,5:4"],
            "total_certified_closed": 1785,
            "certified_closed_pct": round(100.0 * 1785 / 1857, 2),
            "unconditional_cmax_le_8_proved": True,
            "unconditional_n8_le_5_proved": True,
            "n8_eq_6_closed_ratio": "12/12",
            "n8_eq_5_closed_ratio": "7/14",
            "remaining_open_total": len(final_open_72),
            "remaining_open_by_cmax": {"9": 0, "8": cmax_cnt[8], "7": cmax_cnt[7]},
            "remaining_cmax8_by_n8": {str(k): c8_by_n8[k] for k in sorted(c8_by_n8.keys(), reverse=True)},
            "remaining_n8_eq_5_profiles": rem7_keys,
        },
        "certificate_metrics": {
            "venn_mir_farkas_certs_verified": tot_venn,
            "mask_box_farkas_certs_verified": tot_mbf,
            "pure_rup_lrat_proofs_verified": tot_lrat,
            "pure_rup_add_steps_verified": tot_rup_steps,
            "rat_steps": 0,
        },
        "cost_usd": "0.0000 USD",
        "chr36_count": 0,
        "elapsed_s": round(time.time() - t0, 3),
    }
    txt = json.dumps(report, indent=2)
    require(chr(36) not in txt, "ASCII-36 forbidden in JSON report")
    return report


def main() -> int:
    print(json.dumps(verify_all(), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
