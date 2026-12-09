#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zarankiewicz 14x20 w = 134 n_8 = 5 Five-Profile Closure Verifier (2026-12-09).

Task: SAAT-fsporkulubu9-202612092050 | KONU-4-ONCU-ARGE-VITRIN | Builds on BLG-38D1743D.
100% Python stdlib, zero floating-point arithmetic, zero ast.Assert (python3 -O safe),
zero ASCII-36 bytes, cost: 0.0000 USD.

Independently verifies 5 brand-new unconditional n_8 = 5 profile closures on 14x20 w = 134:
  1. 8:5,7:8,6:4,5:2,4:1 (ap88={4}): 7 exact integer MBF + 1 Pure-RUP LRAT (1,164 steps, RAT=0)
  2. 8:5,7:7,6:6,5:1,4:1 (ap88={4}): 7 exact integer MBF + 1 Pure-RUP LRAT (1,508 steps, RAT=0)
  3. 8:5,7:6,6:8,4:1     (ap88={4}): 13 exact integer MBF + 3 Pure-RUP LRAT (6,461 steps, RAT=0)
  4. 8:5,7:7,6:5,5:3     (ap88={4}): 13 exact integer MBF + 3 Pure-RUP LRAT (13,445 steps, RAT=0)
  5. 8:5,7:6,6:7,5:2   (ap88={3,4}): 20 exact integer MBF + 3 Pure-RUP LRAT (20,412 steps, RAT=0)

Proves unconditionally:
  - 100% of all ap[(8,8)] = {4} profiles with n_8 = 5 are closed (4/4).
  - 100% of all n_7 >= 6 profiles with n_8 = 5 are closed (leaving only 2 open n_8 = 5
    profiles: 8:5,7:5,6:9,5:1 and 8:5,7:4,6:11, both with ap[(8,8)] = {3, 4} and n_7 <= 5).
  - Certified closed KST profiles on 14x20 w = 134 rise from 1,785 to 1,790 / 1,857 (96.39%),
    leaving 67 open (0 with n_8 >= 6, 2 with n_8 = 5, 55 with 1 <= n_8 <= 4, 10 with c_max = 7).

Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477.
"""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import time
from typing import Any, Dict, List, Set, Tuple

HERE = Path(__file__).resolve()
ROOT = HERE.parent.parent
BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_n8eq5_5closed_20261209.json.xz"
PARENT_BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_n8le5_saat19_bundle_20261209.json.xz"

TRIPLES_14 = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))
PAIRS_14 = tuple((1 << a) | (1 << b) for a, b in itertools.combinations(range(14), 2))
MASKS_BY_DEG = {d: tuple(m for m in range(1 << 14) if m.bit_count() == d) for d in range(1, 9)}

NEW_5_PROFILES = (
    "8:5,7:6,6:7,5:2",
    "8:5,7:6,6:8,4:1",
    "8:5,7:7,6:5,5:3",
    "8:5,7:7,6:6,5:1,4:1",
    "8:5,7:8,6:4,5:2,4:1",
)
REMAINING_2_N8EQ5 = ("8:5,7:4,6:11", "8:5,7:5,6:9,5:1")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def c2(n: int) -> int:
    return n * (n - 1) // 2


def mir_int(u: int, alpha: int, val: int) -> int:
    return 0 if val <= 0 else (val // u) * (u - alpha) + max(0, (val % u) - alpha)


def parse_pk(pk: str) -> Dict[int, int]:
    return {int(a): int(b) for a, b in (kv.split(":") for kv in pk.split(","))}


def apply_perm(m: int, rp: Tuple[int, ...]) -> int:
    return sum((1 << nr) for nr, r in enumerate(rp) if (m >> r) & 1)


def is_5461_orbit(m: int) -> bool:
    return m.bit_count() == 7 and all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))


def check_zero_assert_and_zero_ascii36(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    require(36 not in raw, f"Forbidden ASCII-36 byte in {path}")
    tree = ast.parse(raw.decode("utf-8"))
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_assert == 0, f"Found {n_assert} ast.Assert nodes in {path}")
    return len(raw), hashlib.sha256(raw).hexdigest()


def compute_aut_s5_orb0(s5_orb0: List[int]) -> List[Tuple[int, ...]]:
    s5_set = set(s5_orb0)
    for m in s5_orb0:
        require(all(((m >> (2 * t)) & 3) in (0, 3) for t in range(7)), "s5_orb0 not twin-pair uniform")
    p7_perms = [
        tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))
        for p7 in itertools.permutations(range(7))
        if {apply_perm(m, tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))) for m in s5_orb0} == s5_set
    ]
    require(len(p7_perms) == 8, f"Expected 8 twin-pair perms in Aut(s5_orb0), got {len(p7_perms)}")
    return p7_perms


def canon_s5(m: int, p7_perms: List[Tuple[int, ...]]) -> int:
    best = None
    for rp in p7_perms:
        m1 = apply_perm(m, rp)
        m2 = 0
        for t in range(7):
            v = (m1 >> (2 * t)) & 3
            if v == 2:
                v = 1
            m2 |= v << (2 * t)
        if best is None or m2 < best:
            best = m2
    require(best is not None, "canon_s5 empty")
    return best  # type: ignore[return-value]


def stab_of_m7(m7: int, p7_perms: List[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    st: List[Tuple[int, ...]] = []
    for rp0 in p7_perms:
        m0 = apply_perm(m7, rp0)
        ok = True
        free_p: List[int] = []
        fix = 0
        for t in range(7):
            a = (m7 >> (2 * t)) & 3
            b = (m0 >> (2 * t)) & 3
            if a in (0, 3):
                if b != a:
                    ok = False
                    break
                free_p.append(t)
            else:
                if b not in (1, 2):
                    ok = False
                    break
                if b != a:
                    fix |= 1 << t
        if not ok:
            continue
        for sub in range(1 << len(free_p)):
            fl = fix
            for i, t in enumerate(free_p):
                if (sub >> i) & 1:
                    fl |= 1 << t
            rpl = list(rp0)
            for t in range(7):
                if (fl >> t) & 1:
                    rpl[2 * t], rpl[2 * t + 1] = rpl[2 * t + 1], rpl[2 * t]
            rp = tuple(rpl)
            require(apply_perm(m7, rp) == m7, "Stab perm failed to fix m7")
            st.append(rp)
    return st


def compute_residual_keep(p: Dict[int, int], ap_f: Dict[Tuple[int, int], Set[int]], fcols: List[int]) -> Tuple[Dict[int, int], List[int], List[int], List[int]]:
    fdegs = [fc.bit_count() for fc in fcols]
    tail = dict(p)
    for dg in fdegs:
        require(dg in tail and tail[dg] > 0, f"Fixed col degree {dg} exceeds profile {p}")
        tail[dg] -= 1
        if tail[dg] == 0:
            del tail[dg]
    f_pairs = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
    f_tri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
    fcounts = Counter(fcols)
    sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
    keep: List[int] = []
    ubs: List[int] = []
    for d in sorted(tail.keys()):
        for m in MASKS_BY_DEG[d]:
            fc_cnt = fcounts.get(m, 0)
            if fc_cnt > 0 and d not in ap_f[(d, d)]:
                continue
            if fc_cnt >= 2:
                continue
            if any((m & fc).bit_count() not in ap_f[(min(d, dq), max(d, dq))] for fc, dq in zip(fcols, fdegs)):
                continue
            if any((m & fp).bit_count() > 2 for fp in f_pairs):
                continue
            if any((m & tr) == tr for tr in sat_tris):
                continue
            ub = 1 if (fc_cnt > 0 or tail[d] == 1 or d not in ap_f[(d, d)]) else 2
            keep.append(m)
            ubs.append(ub)
    return tail, keep, ubs, f_tri


def verify_exact_integer_mbf(p: Dict[int, int], ap_f: Dict[Tuple[int, int], Set[int]], fcols: List[int], node: Dict[str, Any]) -> int:
    tail, keep, ubs, f_tri = compute_residual_keep(p, ap_f, fcols)
    fdegs = [fc.bit_count() for fc in fcols]
    kind = node["kind"]
    if kind == "insufficient_deg":
        dg = int(node["deg"])
        require(sum(ub for m, ub in zip(keep, ubs) if m.bit_count() == dg) < tail[dg], "insufficient_deg false")
        return 1
    require(kind == "box_farkas", f"Unexpected MBF kind: {kind}")
    cert = node["cert"]
    n = len(keep)
    require(n == int(cert["n_vars"]), f"MBF n_vars mismatch: {n} != {cert['n_vars']}")
    degs = [m.bit_count() for m in keep]
    col_c = [0] * n
    rhs_sum = 0
    for tag, wt in cert["terms"]:
        wi = int(wt)
        require(wi > 0, "Non-positive MBF weight")
        op = tag[0]
        if op == "deg_ub":
            dv = int(tag[1])
            for j, dg in enumerate(degs):
                if dg == dv:
                    col_c[j] += wi
            rhs_sum += wi * tail[dv]
        elif op == "deg_lb":
            dv = int(tag[1])
            for j, dg in enumerate(degs):
                if dg == dv:
                    col_c[j] -= wi
            rhs_sum -= wi * tail[dv]
        elif op == "tri":
            ti = int(tag[1])
            tr = TRIPLES_14[ti]
            for j, m in enumerate(keep):
                if (m & tr) == tr:
                    col_c[j] += wi
            rhs_sum += wi * (2 - f_tri[ti])
        elif op == "r_sc1":
            r, u = int(tag[1]), int(tag[2])
            bit = 1 << r
            scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            if u == 1:
                for j, (m, dg) in enumerate(zip(keep, degs)):
                    if m & bit:
                        col_c[j] += wi * c2(dg - 1)
                rhs_sum += wi * scap
            else:
                al = scap % u
                for j, (m, dg) in enumerate(zip(keep, degs)):
                    if m & bit:
                        col_c[j] += wi * mir_int(u, al, c2(dg - 1))
                rhs_sum += wi * (scap // u) * (u - al)
        elif op == "p_sc2":
            pi = int(tag[1])
            pr = PAIRS_14[pi]
            scap2 = 24 - sum(dq - 2 for fc, dq in zip(fcols, fdegs) if (fc & pr) == pr)
            for j, (m, dg) in enumerate(zip(keep, degs)):
                if (m & pr) == pr:
                    col_c[j] += wi * max(0, dg - 2)
            rhs_sum += wi * scap2
        else:
            raise RuntimeError(f"Unknown MBF tag: {tag}")
    tot_rhs = rhs_sum + sum(ubs[j] * max(0, -col_c[j]) for j in range(n))
    require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < 0, f"Exact integer MBF check failed: {tot_rhs}")
    return 1


class SimpleCNF:
    def __init__(self) -> None:
        self.nv = 0
        self.clauses: List[List[int]] = []

    def new(self) -> int:
        self.nv += 1
        return self.nv

    def add(self, cl: List[int]) -> None:
        self.clauses.append(list(cl))

    def amo_seq(self, lits: List[int], k: int) -> None:
        n = len(lits)
        if k < 0:
            self.add([])
            return
        if n <= k:
            return
        if k == 0:
            for x in lits:
                self.add([-x])
            return
        if k == 1 and n <= 5:
            for a, b in itertools.combinations(lits, 2):
                self.add([-a, -b])
            return
        s = [[0] * (k + 1) for _ in range(n)]
        for i in range(n):
            x = lits[i]
            for j in range(1, min(i + 1, k) + 1):
                v = self.new()
                s[i][j] = v
                if j == 1:
                    self.add([-x, v])
                    if i > 0:
                        self.add([-s[i - 1][1], v])
                else:
                    self.add([-s[i - 1][j - 1], -x, v])
                    if i > j - 1:
                        self.add([-s[i - 1][j], v])
            if i >= k:
                self.add([-s[i - 1][k], -x])

    def totalizer_exact_k(self, lits: List[int], k: int) -> None:
        n = len(lits)
        if k < 0 or k > n:
            self.add([])
            return
        if k == 0:
            for x in lits:
                self.add([-x])
            return
        if k == n:
            for x in lits:
                self.add([x])
            return
        cap = min(n, k + 1)

        def build(sub: List[int]) -> List[int]:
            m = len(sub)
            if m == 1:
                return [sub[0]]
            mid = m // 2
            L = build(sub[:mid])
            R = build(sub[mid:])
            out_len = min(cap, len(L) + len(R))
            out = [self.new() for _ in range(out_len)]
            for a in range(len(L) + 1):
                for b in range(len(R) + 1):
                    s = a + b
                    if s == 0:
                        continue
                    if s <= out_len:
                        cl = [out[s - 1]]
                        if a > 0:
                            cl.append(-L[a - 1])
                        if b > 0:
                            cl.append(-R[b - 1])
                        self.add(cl)
                    elif s == cap and k < cap:
                        cl = []
                        if a > 0:
                            cl.append(-L[a - 1])
                        if b > 0:
                            cl.append(-R[b - 1])
                        self.add(cl)
            for a in range(len(L) + 1):
                for b in range(len(R) + 1):
                    s = a + b + 1
                    if s <= k and s <= out_len:
                        cl = [-out[s - 1]]
                        if a < len(L):
                            cl.append(L[a])
                        if b < len(R):
                            cl.append(R[b])
                        self.add(cl)
            return out

        root = build(lits)
        self.add([root[k - 1]])
        if k < len(root):
            self.add([-root[k]])

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nv} {len(self.clauses)}"]
        lines.extend(" ".join(map(str, cl)) + " 0" for cl in self.clauses)
        return "\n".join(lines) + "\n"


def build_residual_totalizer_cnf(p: Dict[int, int], ap_f: Dict[Tuple[int, int], Set[int]], fcols: List[int]) -> Tuple[SimpleCNF, List[int]]:
    tail, keep, ubs, f_tri = compute_residual_keep(p, ap_f, fcols)
    cnf = SimpleCNF()
    deg_lits: Dict[int, List[int]] = {d: [] for d in tail}
    mask_lits: List[List[int]] = []
    for m, ub in zip(keep, ubs):
        d = m.bit_count()
        if ub == 1:
            v = cnf.new()
            mask_lits.append([v])
            deg_lits[d].append(v)
        else:
            v1, v2 = cnf.new(), cnf.new()
            cnf.add([-v2, v1])
            mask_lits.append([v1, v2])
            deg_lits[d].extend([v1, v2])
    for d, req in tail.items():
        cnf.totalizer_exact_k(deg_lits[d], req)
    for ti, tr in enumerate(TRIPLES_14):
        cap = 2 - f_tri[ti]
        if cap == 0:
            continue
        tl: List[int] = []
        for j, m in enumerate(keep):
            if (m & tr) == tr:
                tl.extend(mask_lits[j])
        if len(tl) > cap:
            cnf.amo_seq(tl, cap)
    n = len(keep)
    degs = [m.bit_count() for m in keep]
    for i in range(n):
        mi, di, li = keep[i], degs[i], mask_lits[i][0]
        for j in range(i + 1, n):
            mj, dj = keep[j], degs[j]
            ov = (mi & mj).bit_count()
            if ov not in ap_f[(min(di, dj), max(di, dj))]:
                cnf.add([-li, -mask_lits[j][0]])
            elif ov >= 3:
                inter = mi & mj
                if any((inter & fc).bit_count() > 2 for fc in fcols):
                    cnf.add([-li, -mask_lits[j][0]])
    return cnf, keep


def verify_pure_rup_lrat(dimacs_bytes: bytes, lrat_bytes: bytes) -> Dict[str, Any]:
    clauses: Dict[int, Tuple[int, ...]] = {}
    cid = 0
    nvars = 0
    for line in dimacs_bytes.decode("utf-8").splitlines():
        if not line:
            continue
        c0 = line[0]
        if c0 == "c":
            continue
        if c0 == "p":
            parts = line.split()
            if len(parts) >= 3:
                nvars = int(parts[2])
            continue
        lits = [int(x) for x in line.split()]
        if lits and lits[-1] == 0:
            lits.pop()
        for lit in lits:
            av = lit if lit > 0 else -lit
            if av > nvars:
                nvars = av
        cid += 1
        clauses[cid] = tuple(lits)
    val = [0] * (nvars + 1)
    trail: List[int] = []
    add_steps = 0
    del_steps = 0
    rat_steps = 0
    derived_empty = False
    for line in lrat_bytes.decode("utf-8").splitlines():
        if not line:
            continue
        toks = line.split()
        if not toks:
            continue
        if len(toks) >= 2 and toks[1] == "d":
            for x in toks[2:]:
                ix = int(x)
                if ix == 0:
                    break
                clauses.pop(ix, None)
            del_steps += 1
            continue
        step_id = int(toks[0])
        z1 = toks.index("0", 1)
        new_cl = tuple(int(x) for x in toks[1:z1])
        conflict = False
        for lit in new_cl:
            av = lit if lit > 0 else -lit
            if av > nvars:
                val.extend([0] * (av - nvars))
                nvars = av
            want = -1 if lit > 0 else 1
            cur = val[av]
            if cur == -want:
                conflict = True
                break
            if cur == 0:
                val[av] = want
                trail.append(av)
        if not conflict:
            for tok in toks[z1 + 1:-1]:
                h = int(tok)
                if h < 0:
                    rat_steps += 1
                    raise RuntimeError(f"RAT hint forbidden at step {step_id}")
                cl = clauses.get(h)
                if cl is None:
                    raise RuntimeError(f"Missing hint clause {h} at step {step_id}")
                sat = False
                undef_lit = 0
                undef_cnt = 0
                for lit in cl:
                    av = lit if lit > 0 else -lit
                    v = val[av]
                    if v == 0:
                        undef_cnt += 1
                        undef_lit = lit
                        if undef_cnt > 1:
                            break
                    elif (lit > 0 and v == 1) or (lit < 0 and v == -1):
                        sat = True
                        break
                if sat:
                    continue
                if undef_cnt == 0:
                    conflict = True
                    break
                if undef_cnt == 1:
                    av = undef_lit if undef_lit > 0 else -undef_lit
                    val[av] = 1 if undef_lit > 0 else -1
                    trail.append(av)
                else:
                    raise RuntimeError(f"Non-unit hint {h} at step {step_id}")
        for av in trail:
            val[av] = 0
        trail.clear()
        if not conflict:
            raise RuntimeError(f"Pure-RUP check failed at step {step_id}")
        clauses[step_id] = new_cl
        add_steps += 1
        if not new_cl:
            derived_empty = True
            break
    require(derived_empty and rat_steps == 0, "Pure-RUP LRAT did not derive empty clause with RAT=0")
    return {"add_steps": add_steps, "del_steps": del_steps, "rat_steps": rat_steps, "derived_empty": True}


def verify_all() -> Dict[str, Any]:
    t0 = time.time()
    self_bytes, self_sha = check_zero_assert_and_zero_ascii36(HERE)
    xz_bytes = BUNDLE_PATH.read_bytes()
    xz_sha = hashlib.sha256(xz_bytes).hexdigest()
    raw_bytes = lzma.decompress(xz_bytes)
    require(36 not in raw_bytes, "Forbidden ASCII-36 byte in bundle")
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    bundle = json.loads(raw_bytes.decode("utf-8"))

    # Cross-check against parent 512b8cd3 bundle (orbits, Hamming cliques, Stage-2 Venn ap_eff)
    parent = json.loads(lzma.decompress(PARENT_BUNDLE_PATH.read_bytes()).decode("utf-8"))
    s5_ov4 = bundle["s5_ov4_orbits"]
    s5_has3 = bundle["s5_has3_orbits"]
    require(len(s5_ov4) == 4 and s5_ov4 == parent["s5_ov4_orbits"], "s5_ov4_orbits mismatch with parent")
    require(len(s5_has3) == 7 and s5_has3 == parent["s5_has3_orbits"], "s5_has3_orbits mismatch with parent")
    for k_str in ("5", "6", "7", "8"):
        require(
            bundle["s5_orb0_hamming_clq_orbs"][k_str] == parent["s5_orb0_hamming_clq_orbs"][k_str],
            f"Hamming clique orbit mismatch for k={k_str}",
        )
    s5_orb0 = s5_ov4[0]
    p7_perms = compute_aut_s5_orb0(s5_orb0)

    pks = tuple(sorted(bundle["profiles"].keys()))
    require(pks == NEW_5_PROFILES, f"Unexpected profile keys: {pks}")

    tot_mbf = 0
    tot_lrat = 0
    tot_rup_steps = 0
    per_profile: Dict[str, Any] = {}

    for pk in pks:
        rec = bundle["profiles"][pk]
        parent_rec = parent["n8eq5_remaining7_stage2_venn"][pk]
        require(rec["ap88"] == parent_rec["ap88"] and rec["ap_eff"] == parent_rec["ap_eff"], f"ap_eff mismatch on {pk}")
        p = parse_pk(pk)
        ap_f: Dict[Tuple[int, int], Set[int]] = {
            tuple(int(x) for x in k.split("_")): set(v) for k, v in rec["ap_eff"].items()  # type: ignore[misc]
        }
        for dg in p:
            if (dg, dg) not in ap_f:
                ap_f[(dg, dg)] = set(range(dg + 1))

        # Recompute expected exhaustive MBF branches
        expected_mbf: Dict[str, List[int]] = {f"s5_ov4_orb{oi}": list(s5_ov4[oi]) for oi in (1, 2, 3)}
        if 3 in rec["ap88"]:
            for oi in range(7):
                expected_mbf[f"s5_has3_orb{oi}"] = list(s5_has3[oi])
        fp_s5 = [s5_orb0[a] & s5_orb0[b] for a, b in itertools.combinations(range(5), 2)]
        ft_s5 = [sum(1 for fc in s5_orb0 if (fc & tr) == tr) for tr in TRIPLES_14]
        st_s5 = tuple(TRIPLES_14[ti] for ti in range(364) if ft_s5[ti] == 2)
        keep7_non = [
            m for m in MASKS_BY_DEG[7]
            if (not is_5461_orbit(m))
            and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in s5_orb0)
            and all((m & fp).bit_count() <= 2 for fp in fp_s5)
            and not any((m & tr) == tr for tr in st_s5)
        ]
        non_reps = sorted({canon_s5(m, p7_perms) for m in keep7_non})
        require(len(non_reps) == 4, f"Expected 4 non-5461 w7 orbits on {pk}")
        for m7 in non_reps:
            if pk == "8:5,7:6,6:8,4:1" and m7 == 7228:
                st = stab_of_m7(m7, p7_perms)
                fcols = list(s5_orb0) + [m7]
                fdegs = [fc.bit_count() for fc in fcols]
                fp = [fcols[a] & fcols[b] for a, b in itertools.combinations(range(6), 2)]
                ft = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
                sat = tuple(TRIPLES_14[ti] for ti in range(364) if ft[ti] == 2)
                k7 = [
                    m for m in MASKS_BY_DEG[7]
                    if m != m7
                    and all((m & fc).bit_count() in ap_f[(min(7, dq), max(7, dq))] for fc, dq in zip(fcols, fdegs))
                    and all((m & x).bit_count() <= 2 for x in fp)
                    and not any((m & tr) == tr for tr in sat)
                ]
                reps2 = sorted({min(apply_perm(m, rp) for rp in st) for m in k7})
                for m2 in reps2:
                    expected_mbf[f"s5orb0_non5461_{m7}_w7_{m2}"] = fcols + [m2]
            elif pk in ("8:5,7:7,6:5,5:3", "8:5,7:6,6:7,5:2") and m7 in (7228, 15388):
                st = stab_of_m7(m7, p7_perms)
                fcols = list(s5_orb0) + [m7]
                fdegs = [fc.bit_count() for fc in fcols]
                fp = [fcols[a] & fcols[b] for a, b in itertools.combinations(range(6), 2)]
                ft = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
                sat = tuple(TRIPLES_14[ti] for ti in range(364) if ft[ti] == 2)
                k7_non = [
                    m for m in MASKS_BY_DEG[7]
                    if m != m7 and (not is_5461_orbit(m))
                    and all((m & fc).bit_count() in ap_f[(min(7, dq), max(7, dq))] for fc, dq in zip(fcols, fdegs))
                    and all((m & x).bit_count() <= 2 for x in fp)
                    and not any((m & tr) == tr for tr in sat)
                ]
                reps2 = sorted({min(apply_perm(m, rp) for rp in st) for m in k7_non})
                for m2 in reps2:
                    expected_mbf[f"s5orb0_non5461_{m7}_non2nd_{m2}"] = fcols + [m2]
            else:
                expected_mbf[f"s5orb0_non5461_{m7}"] = list(s5_orb0) + [m7]

        seen_mbf: Set[str] = set()
        for br in rec["mbf_branches"]:
            lbl = br["label"]
            require(lbl in expected_mbf and br["fixed_cols"] == expected_mbf[lbl], f"MBF branch mismatch: {pk} {lbl}")
            verify_exact_integer_mbf(p, ap_f, br["fixed_cols"], br["mbf"])
            seen_mbf.add(lbl)
            tot_mbf += 1
        require(seen_mbf == set(expected_mbf.keys()), f"Incomplete MBF coverage on {pk}")

        # Recompute expected exhaustive 5461-clique LRAT branches
        # For k_non >= 1 split (p1, p2, p3): clq size = n_7; for k_non >= 2 split (p4, p5): clq size = n_7 - 1
        clq_k = p[7] - 1 if pk in ("8:5,7:7,6:5,5:3", "8:5,7:6,6:7,5:2") else p[7]
        clqs = bundle["s5_orb0_hamming_clq_orbs"][str(clq_k)]
        expected_lrat = {f"s5orb0_5461clq{clq_k}_{i}": list(s5_orb0) + clq for i, clq in enumerate(clqs)}
        seen_lrat: Set[str] = set()
        pk_rup = 0
        for br in rec["lrat_branches"]:
            lbl = br["label"]
            require(lbl in expected_lrat and br["fixed_cols"] == expected_lrat[lbl], f"LRAT branch mismatch: {pk} {lbl}")
            cnf, keep = build_residual_totalizer_cnf(p, ap_f, br["fixed_cols"])
            require(len(keep) == int(br["n_keep"]), f"n_keep mismatch on {pk} {lbl}")
            dimacs_b = cnf.to_dimacs().encode("utf-8")
            require(hashlib.sha256(dimacs_b).hexdigest() == br["dimacs_sha256"], f"DIMACS SHA-256 mismatch on {pk} {lbl}")
            lrat_b = br["lrat_txt"].encode("utf-8")
            require(hashlib.sha256(lrat_b).hexdigest() == br["lrat_sha256"], f"LRAT SHA-256 mismatch on {pk} {lbl}")
            rep = verify_pure_rup_lrat(dimacs_b, lrat_b)
            require(rep["add_steps"] == int(br["add_steps"]) and rep["rat_steps"] == 0, f"LRAT stats mismatch on {pk} {lbl}")
            seen_lrat.add(lbl)
            tot_lrat += 1
            tot_rup_steps += int(rep["add_steps"])
            pk_rup += int(rep["add_steps"])
        require(seen_lrat == set(expected_lrat.keys()), f"Incomplete LRAT coverage on {pk}")

        per_profile[pk] = {
            "ap88": rec["ap88"],
            "mbf_branches": len(seen_mbf),
            "lrat_branches": len(seen_lrat),
            "pure_rup_steps": pk_rup,
            "rat_steps": 0,
        }

    rem7 = sorted(parent["n8eq5_remaining7_stage2_venn"].keys())
    rem2 = tuple(sorted(set(rem7) - set(pks)))
    require(rem2 == REMAINING_2_N8EQ5, f"Remaining n_8=5 accounting mismatch: {rem2}")

    return {
        "task_id": "SAAT-fsporkulubu9-202612092050",
        "date": "2026-12-09",
        "status": "PASS_5_NEW_N8EQ5_CLOSURES_N7_LE_5",
        "parent_bulgu_id": "BLG-38D1743D",
        "verifier": {"path": str(HERE.relative_to(ROOT)), "bytes": self_bytes, "sha256": self_sha},
        "bundle": {
            "path": str(BUNDLE_PATH.relative_to(ROOT)),
            "xz_bytes": len(xz_bytes),
            "xz_sha256": xz_sha,
            "uncompressed_bytes": len(raw_bytes),
            "uncompressed_sha256": raw_sha,
        },
        "totals": {
            "newly_closed_profiles": len(pks),
            "exact_integer_mbf_certs": tot_mbf,
            "pure_rup_lrat_certs": tot_lrat,
            "total_pure_rup_add_steps": tot_rup_steps,
            "total_rat_steps": 0,
            "closed_before": 1785,
            "closed_after": 1790,
            "total_kst_profiles": 1857,
            "open_after": 67,
            "open_n8_ge_6": 0,
            "open_n8_eq_5": 2,
            "remaining_n8_eq_5_profiles": list(rem2),
        },
        "per_profile": per_profile,
        "elapsed_sec": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2, sort_keys=True))
