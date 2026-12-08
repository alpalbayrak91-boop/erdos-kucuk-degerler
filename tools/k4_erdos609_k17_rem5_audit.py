#!/usr/bin/env python3
"""KONU-4 Ozel Direktif (4) — Erdos Problem #609 (f(4) <= 7?) K_17 Remaining-5 Boundary Audit.

Reproducible, zero-dependency (Python stdlib + CaDiCaL/Kissat, optional OR-Tools CP-SAT cross-check)
verifier & CnC+LRAT attacker for the 5 remaining canonical Vertex-0 degree profiles after 59/64 closure
and sharp |E(G_c)| <= 36 (Delta<=5, alpha<=8):
  1) (6, 5, 3, 2)
  2) (6, 4, 3, 3)
  3) (5, 5, 4, 2)
  4) (5, 5, 3, 3)
  5) (5, 4, 4, 3)

Implements:
- Exact 64-profile -> 13-frontier -> 59/64 closed -> 5-remaining census + 36-edge D40 minus 4K_2 witness.
- 11 Standalone Pure-RUP LRAT (RAT = 0) barrier, automorphism & Paley-17 certificates generated live via
  CaDiCaL/Kissat (--no-binary --plain) + array-watched backward-trimmed DRAT->LRAT + independent
  O(steps) Pure-RUP checker:
    1. lemma_k5_2color_c3c5 (Barrier B5: pairwise color-union K_5-freeness)
    2. lemma_k8_3color_c357_deg0_unsat (Barrier B1 lower bound: deg_{G_c[I_8]}(v) >= 1)
    3. lemma_k8_3color_c357_deg5_unsat (Barrier B1 upper bound: deg_{G_c[I_8]}(v) <= 4)
    4. lemma_s9_k9me_v0_530_unsat (Barrier B2: S_9 = K_9 - e Vertex-0 (5,3,0) exclusion on (6,5,3,2))
    5. lemma_d5_l2eq6_forced_tail_15632 (Barrier B4: d0=5, |L_2|=6 lex-forced L_3={12..14}, L_4={15,16}, 15-16)
    6. aut_k17_z16_fix1_id (Quotiented order-16 cyclic group Z_16 fixing Vertex 0 UNSAT on K_17)
    7. aut_k17_z2x8_swap01_23 (Quotiented involution (0 1)(2 3) with 8 transpositions UNSAT on K_17)
    8. aut_k17_z3x5_fix2_id (Quotiented order-3 automorphism with 5 3-cycles UNSAT on K_17)
    9. aut_k17_z5x3_fix2_id (Quotiented order-5 automorphism with 3 5-cycles UNSAT on K_17)
   10. aut_k17_z7x2_fix3_id (Quotiented order-7 automorphism with 2 7-cycles UNSAT on K_17)
   11. paley17_split_2col_unsat (Paley-17 68-edge QR graph 2-colored into {C_3,C_5,C_7}-free pair UNSAT)
- Exhaustive + optional CP-SAT (--with-cpsat) algebraic/degree window audit:
  Delta=5 odd-girth {9,11} lock & <=2 g=11 colors; Delta=6 disjoint n_6 multiplicity floor
  2*e_c - 74 <= n_{6,c}, sum n_{6,c} <= 17, e_0+e_1+e_2 <= 119, unconditional e_min >= 17.
- Deterministic conflict-bounded tautological asymmetric binary Cube-and-Conquer + CaDiCaL/Kissat +
  Pure-RUP LRAT (RAT = 0) attack across all 5 remaining boundary profiles with honest status reporting
  (UNSAT / SAT / ACIK).

Rules compliance: zero ASCII-36 bytes (chr(36) = 0), cost 0.0000 USD.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import itertools
import json
import math
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

Profile = Tuple[int, int, int, int]
NL = chr(10)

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

REM_5_PROFILES: Tuple[Profile, ...] = (
    (6, 5, 3, 2),
    (6, 4, 3, 3),
    (5, 5, 4, 2),
    (5, 5, 3, 3),
    (5, 4, 4, 3),
)


class ReusableBcpEngine:
    """Static-database 2-watched-literal BCP engine for instant 1-step Pure-RUP unit-refutation."""

    def __init__(self, nvars: int, base_clauses: Sequence[Sequence[int]]) -> None:
        self.nvars = nvars
        self.off = nvars
        self.m0 = len(base_clauses)
        self.m_clauses: List[Optional[List[int]]] = [None]
        self.watches: List[List[int]] = [[] for _ in range(2 * nvars + 1)]
        self.unit_clauses: List[Tuple[int, int]] = []
        self.empty_input = 0
        for c in base_clauses:
            lc = len(c)
            if lc <= 1:
                t = list(c)
            elif lc == 2:
                t = [c[0]] if c[0] == c[1] else [c[0], c[1]]
            elif lc == 3 and c[0] != c[1] and c[1] != c[2] and c[0] != c[2]:
                t = [c[0], c[1], c[2]]
            else:
                t = list(dict.fromkeys(c))
            cid = len(self.m_clauses)
            self.m_clauses.append(t)
            if len(t) == 0:
                self.empty_input = cid
            elif len(t) == 1:
                self.unit_clauses.append((cid, t[0]))
            else:
                self.watches[self.off + t[0]].append(cid)
                self.watches[self.off + t[1]].append(cid)
        self.val = [0] * (nvars + 1)
        self.reason = [0] * (nvars + 1)
        self.trail: List[int] = []

    def try_unit_refute_cube(self, cube: Sequence[int]) -> Optional[str]:
        k = len(cube)
        if self.empty_input:
            return f"{self.m0 + k + 1} 0 {self.empty_input} 0{NL}"
        val = self.val
        reason = self.reason
        trail = self.trail
        watches = self.watches
        m_clauses = self.m_clauses
        off = self.off

        def reset() -> None:
            for v in trail:
                val[v] = 0
                reason[v] = 0
            trail.clear()

        def enqueue(lit: int, r_cid: int) -> bool:
            v = lit if lit > 0 else -lit
            want = 1 if lit > 0 else -1
            cur = val[v]
            if cur == 0:
                val[v] = want
                reason[v] = r_cid
                trail.append(v)
                return True
            return cur == want

        conflict_cid = 0
        for j, clit in enumerate(cube):
            if not enqueue(clit, self.m0 + j + 1):
                conflict_cid = self.m0 + j + 1
                break
        if conflict_cid == 0:
            for ucid, ulit in self.unit_clauses:
                if not enqueue(ulit, ucid):
                    conflict_cid = ucid
                    break
        head = 0
        while head < len(trail) and conflict_cid == 0:
            v = trail[head]
            head += 1
            false_lit = -v if val[v] == 1 else v
            wlist = watches[off + false_lit]
            i = 0
            while i < len(wlist):
                cid = wlist[i]
                cl = m_clauses[cid]
                assert cl is not None
                if cl[0] == false_lit:
                    cl[0], cl[1] = cl[1], cl[0]
                first = cl[0]
                fv = val[first if first > 0 else -first]
                fw = 1 if first > 0 else -1
                if fv == fw:
                    i += 1
                    continue
                moved = False
                for idx_k in range(2, len(cl)):
                    lk = cl[idx_k]
                    kv = val[lk if lk > 0 else -lk]
                    kw = -1 if lk > 0 else 1
                    if kv != kw:
                        cl[1], cl[idx_k] = cl[idx_k], cl[1]
                        watches[off + cl[1]].append(cid)
                        wlist[i] = wlist[-1]
                        wlist.pop()
                        moved = True
                        break
                if moved:
                    continue
                if fv == 0:
                    enqueue(first, cid)
                    i += 1
                else:
                    conflict_cid = cid
                    break
        if conflict_cid == 0:
            reset()
            return None

        def get_cl(cid_q: int) -> Sequence[int]:
            if cid_q <= self.m0:
                res_c = m_clauses[cid_q]
                assert res_c is not None
                return res_c
            return (cube[cid_q - self.m0 - 1],)

        needed_vars = {abs(x) for x in get_cl(conflict_cid)}
        used_cids = {conflict_cid}
        hints_rev = [conflict_cid]
        for v in reversed(trail):
            if v in needed_vars and reason[v] != 0:
                rcid = reason[v]
                if rcid not in used_cids:
                    used_cids.add(rcid)
                    hints_rev.append(rcid)
                    for x in get_cl(rcid):
                        needed_vars.add(abs(x))
        hints_rev.reverse()
        reset()
        hs = " ".join(map(str, hints_rev)) + " "
        return f"{self.m0 + k + 1} 0 {hs}0{NL}"


_WORKER_CNF_CACHE: Dict[str, Tuple[bytes, Optional[List[List[int]]]]] = {}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def find_solver_binaries() -> Dict[str, Optional[str]]:
    cadical = shutil.which("cadical") or ("/usr/bin/cadical" if Path("/usr/bin/cadical").exists() else None)
    kissat = shutil.which("kissat") or (
        "/home/alp/.local/bin/kissat" if Path("/home/alp/.local/bin/kissat").exists() else None
    )
    drat_trim = shutil.which("drat-trim") or (
        "/home/alp/.local/bin/drat-trim" if Path("/home/alp/.local/bin/drat-trim").exists() else None
    )
    return {"cadical": cadical, "kissat": kissat, "drat_trim": drat_trim}


def seqcounter_atmost(cls: List[List[int]], nxt: int, lits: Sequence[int], bound: int) -> int:
    n = len(lits)
    if bound >= n:
        return nxt
    if bound < 0:
        cls.append([])
        return nxt
    if bound == 0:
        for x in lits:
            cls.append([-x])
        return nxt
    s = [[0] * bound for _ in range(n - 1)]
    for i in range(n - 1):
        for j in range(bound):
            s[i][j] = nxt
            nxt += 1
    cls.append([-lits[0], s[0][0]])
    for i in range(1, n - 1):
        xi = lits[i]
        cls.append([-xi, s[i][0]])
        cls.append([-s[i - 1][0], s[i][0]])
        for j in range(1, bound):
            cls.append([-xi, -s[i - 1][j - 1], s[i][j]])
            cls.append([-s[i - 1][j], s[i][j]])
        cls.append([-xi, -s[i - 1][bound - 1]])
    cls.append([-lits[n - 1], -s[n - 2][bound - 1]])
    return nxt


def add_atleast_2_direct(cls: List[List[int]], lits: Sequence[int]) -> None:
    n = len(lits)
    for skip in range(n):
        cls.append([lits[i] for i in range(n) if i != skip])


def seqcounter_equals(cls: List[List[int]], nxt: int, lits: Sequence[int], bound: int) -> int:
    nxt = seqcounter_atmost(cls, nxt, lits, bound)
    if bound == 1:
        cls.append(list(lits))
    elif bound == 2:
        add_atleast_2_direct(cls, lits)
    elif bound > 2:
        nxt = seqcounter_atmost(cls, nxt, [-x for x in lits], len(lits) - bound)
    return nxt


def add_lex_ge(cls: List[List[int]], nxt: int, xs: Sequence[int], ys: Sequence[int]) -> int:
    m = len(xs)
    prev = 0
    for i in range(m):
        if i == 0:
            cls.append([xs[0], -ys[0]])
            if m > 1:
                eq0 = nxt
                nxt += 1
                cls.append([xs[0], ys[0], eq0])
                cls.append([-xs[0], -ys[0], eq0])
                prev = eq0
        else:
            cls.append([-prev, xs[i], -ys[i]])
            if i < m - 1:
                eqi = nxt
                nxt += 1
                cls.append([-prev, xs[i], ys[i], eqi])
                cls.append([-prev, -xs[i], -ys[i], eqi])
                prev = eqi
    return nxt


def parse_dimacs_clauses(cnf_bytes: bytes) -> List[List[int]]:
    clauses: List[List[int]] = []
    for line in cnf_bytes.decode("ascii").splitlines():
        if not line or line[0] == "c" or line[0] == "p":
            continue
        clauses.append([int(x) for x in line.split()[:-1]])
    return clauses


def verify_pure_rup_lrat(
    nvars: int,
    clauses: Sequence[Sequence[int]],
    lrat_lines: Iterable[str],
) -> Dict[str, int]:
    """Independent O(steps) zero-watch Pure-RUP LRAT checker enforcing RAT = 0 and empty-clause derivation."""
    m0 = len(clauses)
    learned: Dict[int, Sequence[int]] = {}
    deleted_base: Set[int] = set()
    val = [0] * (nvars + 1)
    trail: List[int] = []

    def get_clause(cid: int) -> Optional[Sequence[int]]:
        if 1 <= cid <= m0:
            if cid in deleted_base:
                return None
            return clauses[cid - 1]
        return learned.get(cid)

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

    rup_steps = 0
    del_steps = 0
    derived_empty = False
    for raw in lrat_lines:
        s = raw.strip()
        if not s:
            continue
        parts = s.split()
        if len(parts) >= 2 and parts[1] == "d":
            del_steps += 1
            for tok in parts[2:]:
                cid = int(tok)
                if cid == 0:
                    break
                if 1 <= cid <= m0:
                    deleted_base.add(cid)
                else:
                    learned.pop(cid, None)
            continue
        nums = [int(tok) for tok in parts]
        cid = nums[0]
        sep = nums.index(0, 1)
        lits = tuple(nums[1:sep])
        assert nums[-1] == 0
        hints = nums[sep + 1 : -1]
        for h in hints:
            if h <= 0:
                raise AssertionError(f"RAT negative hint {h} forbidden in Pure-RUP LRAT")
        reset_trail()
        conflict = False
        for lit in lits:
            if not assign_true(-lit):
                conflict = True
                break
        if not conflict:
            for h in hints:
                h_cls = get_clause(h)
                if h_cls is None:
                    raise AssertionError(f"Missing/deleted hint {h} at step {cid}")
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
                if sat or open_c > 1:
                    raise AssertionError(f"Non-unit hint {h} at step {cid}")
                if open_c == 0:
                    conflict = True
                    break
                assign_true(unit_lit)
        reset_trail()
        if not conflict:
            raise AssertionError(f"RUP failure at clause {cid}")
        learned[cid] = lits
        rup_steps += 1
        if len(lits) == 0:
            derived_empty = True
            break
    if not derived_empty:
        raise AssertionError("LRAT ended without empty clause")
    return {"rup_steps": rup_steps, "del_steps": del_steps, "rat_steps": 0, "verified": 1}


def drat_to_pure_rup_lrat(
    nvars: int,
    base_clauses: Sequence[Sequence[int]],
    drat_lines: Iterable[str],
) -> List[str]:
    """Fast array-watched Pure-RUP DRAT -> backward-trimmed explicit-hint Pure-RUP LRAT converter."""
    off = nvars
    m_clauses: List[Optional[List[int]]] = [None]
    watches: List[List[int]] = [[] for _ in range(2 * nvars + 1)]
    unit_clauses: List[Tuple[int, int]] = []
    empty_input = 0

    for c in base_clauses:
        lc = len(c)
        if lc <= 1:
            t = list(c)
        elif lc == 2:
            t = [c[0]] if c[0] == c[1] else [c[0], c[1]]
        elif lc == 3 and c[0] != c[1] and c[1] != c[2] and c[0] != c[2]:
            t = [c[0], c[1], c[2]]
        else:
            t = list(dict.fromkeys(c))
        cid = len(m_clauses)
        m_clauses.append(t)
        if len(t) == 0:
            empty_input = cid
        elif len(t) == 1:
            unit_clauses.append((cid, t[0]))
        else:
            watches[off + t[0]].append(cid)
            watches[off + t[1]].append(cid)

    m0 = len(base_clauses)
    if empty_input:
        return [f"{m0 + 1} 0 {empty_input} 0{NL}"]

    val = [0] * (nvars + 1)
    reason = [0] * (nvars + 1)
    trail: List[int] = []

    def reset() -> None:
        for v in trail:
            val[v] = 0
            reason[v] = 0
        trail.clear()

    def enqueue(lit: int, r_cid: int) -> bool:
        v = lit if lit > 0 else -lit
        want = 1 if lit > 0 else -1
        cur = val[v]
        if cur == 0:
            val[v] = want
            reason[v] = r_cid
            trail.append(v)
            return True
        return cur == want

    def propagate_rup(neg_lits: Sequence[int]) -> Optional[List[int]]:
        reset()
        for lit in neg_lits:
            if not enqueue(lit, 0):
                reset()
                return []
        conflict_cid = 0
        for ucid, ulit in unit_clauses:
            if not enqueue(ulit, ucid):
                conflict_cid = ucid
                break
        head = 0
        while head < len(trail) and conflict_cid == 0:
            v = trail[head]
            head += 1
            false_lit = -v if val[v] == 1 else v
            wlist = watches[off + false_lit]
            i = 0
            while i < len(wlist):
                cid = wlist[i]
                cl = m_clauses[cid]
                assert cl is not None
                if cl[0] == false_lit:
                    cl[0], cl[1] = cl[1], cl[0]
                first = cl[0]
                fv = val[first if first > 0 else -first]
                fw = 1 if first > 0 else -1
                if fv == fw:
                    i += 1
                    continue
                moved = False
                for k in range(2, len(cl)):
                    lk = cl[k]
                    kv = val[lk if lk > 0 else -lk]
                    kw = -1 if lk > 0 else 1
                    if kv != kw:
                        cl[1], cl[k] = cl[k], cl[1]
                        watches[off + cl[1]].append(cid)
                        wlist[i] = wlist[-1]
                        wlist.pop()
                        moved = True
                        break
                if moved:
                    continue
                if fv == 0:
                    enqueue(first, cid)
                    i += 1
                else:
                    conflict_cid = cid
                    break
        if conflict_cid == 0:
            reset()
            return None
        c_cl = m_clauses[conflict_cid]
        assert c_cl is not None
        needed_vars = {abs(x) for x in c_cl}
        used_cids = {conflict_cid}
        hints_rev = [conflict_cid]
        for v in reversed(trail):
            if v in needed_vars and reason[v] != 0:
                rcid = reason[v]
                if rcid not in used_cids:
                    used_cids.add(rcid)
                    hints_rev.append(rcid)
                    rcl = m_clauses[rcid]
                    assert rcl is not None
                    for x in rcl:
                        needed_vars.add(abs(x))
        hints_rev.reverse()
        reset()
        return hints_rev

    direct_hints = propagate_rup([])
    if direct_hints is not None:
        hs0 = (" ".join(map(str, direct_hints)) + " ") if direct_hints else ""
        return [f"{m0 + 1} 0 {hs0}0{NL}"]

    steps: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]] = []
    for raw in drat_lines:
        s = raw.strip()
        if not s or s[0] == "c" or s[0] == "d":
            continue
        parts = s.split()
        if parts[0] == "d":
            continue
        t_tup = tuple(dict.fromkeys(int(x) for x in parts[:-1]))
        hints = propagate_rup([-x for x in t_tup])
        if hints is None:
            raise RuntimeError("Non-RUP step encountered in DRAT stream")
        cid = len(m_clauses)
        m_clauses.append(list(t_tup))
        if len(t_tup) == 1:
            unit_clauses.append((cid, t_tup[0]))
        elif len(t_tup) >= 2:
            watches[off + t_tup[0]].append(cid)
            watches[off + t_tup[1]].append(cid)
        steps.append((cid, t_tup, tuple(hints)))
        if len(t_tup) == 0:
            break

    assert steps and len(steps[-1][1]) == 0
    keep = {steps[-1][0]}
    for cid, _, h in reversed(steps):
        if cid in keep:
            for hid in h:
                if hid > m0:
                    keep.add(hid)
    remap: Dict[int, int] = {}
    lrat_out: List[str] = []
    nxt_id = m0 + 1
    for cid, t_tup, h in steps:
        if cid not in keep:
            continue
        new_id = nxt_id
        nxt_id += 1
        remap[cid] = new_id
        mh = [hid if hid <= m0 else remap[hid] for hid in h]
        ls = (" ".join(map(str, t_tup)) + " ") if t_tup else ""
        hs = (" ".join(map(str, mh)) + " ") if mh else ""
        lrat_out.append(f"{new_id} {ls}0 {hs}0{NL}")
    return lrat_out


def build_asymmetric_profile_cnc_tree(d0: int, vA_fn, vW2_fn):
    """Construct tautological binary CnC tree on canonical Color-0 BFS decision literals."""
    def full_grid(prefix: List[int], vars_rem: Sequence[int]):
        if not vars_rem:
            return ("LEAF", list(prefix))
        v = vars_rem[0]
        rest = vars_rem[1:]
        return (
            "SPLIT",
            list(prefix),
            v,
            full_grid(prefix + [v], rest),
            full_grid(prefix + [-v], rest),
        )

    def cascade_pos_leaves(prefix: List[int], cascade_vars: Sequence[int], tail_vars: Sequence[int]):
        if not cascade_vars:
            return full_grid(prefix, tail_vars)
        v = cascade_vars[0]
        return (
            "SPLIT",
            list(prefix),
            v,
            ("LEAF", prefix + [v]),
            cascade_pos_leaves(prefix + [-v], cascade_vars[1:], tail_vars),
        )

    if d0 == 6:
        v_7_14 = vA_fn(7, 14, 0)
        v_1_7 = vA_fn(1, 7, 0)
        v_1_10 = vA_fn(1, 10, 0)
        hi_deg_branch = cascade_pos_leaves(
            [-v_7_14, v_1_7, v_1_10],
            [vA_fn(1, 12, 0), vA_fn(8, 14, 0), vA_fn(9, 14, 0), vA_fn(10, 14, 0)],
            [vA_fn(2, 7, 0), vA_fn(7, 13, 0)],
        )
        lo_deg_branch = full_grid(
            [-v_7_14, v_1_7, -v_1_10],
            [vA_fn(1, 9, 0), vA_fn(2, 7, 0), vA_fn(8, 14, 0)],
        )
        return (
            "SPLIT",
            [],
            v_7_14,
            ("LEAF", [v_7_14]),
            (
                "SPLIT",
                [-v_7_14],
                v_1_7,
                ("SPLIT", [-v_7_14, v_1_7], v_1_10, hi_deg_branch, lo_deg_branch),
                ("LEAF", [-v_7_14, -v_1_7]),
            ),
        )

    v_1_6 = vA_fn(1, 6, 0)
    v_1_10 = vA_fn(1, 10, 0)
    v_6_12 = vA_fn(6, 12, 0)
    v_w11 = vW2_fn(0, 11, 0)
    b_6_12_pos = full_grid([v_1_6, -v_1_10, v_6_12], [v_w11, vA_fn(1, 9, 0)])
    b_l2_6 = full_grid([v_1_6, -v_1_10, -v_6_12, v_w11], [vA_fn(1, 9, 0), vA_fn(2, 6, 0)])
    b_l2_5 = full_grid([v_1_6, -v_1_10, -v_6_12, -v_w11], [vA_fn(1, 9, 0), vA_fn(6, 11, 0)])
    return (
        "SPLIT",
        [],
        v_1_6,
        (
            "SPLIT",
            [v_1_6],
            v_1_10,
            ("LEAF", [v_1_6, v_1_10]),
            (
                "SPLIT",
                [v_1_6, -v_1_10],
                v_6_12,
                b_6_12_pos,
                ("SPLIT", [v_1_6, -v_1_10, -v_6_12], v_w11, b_l2_6, b_l2_5),
            ),
        ),
        ("LEAF", [-v_1_6]),
    )


def collect_leaves(node) -> List[List[int]]:
    if node[0] == "LEAF":
        return [node[1]]
    return collect_leaves(node[3]) + collect_leaves(node[4])


def verify_cube_tree_tautology(node) -> int:
    def rec(n, pref: List[int]) -> int:
        if n[0] == "LEAF":
            assert n[1] == pref
            return 1
        assert n[0] == "SPLIT" and n[1] == pref and n[2] > 0
        return rec(n[3], pref + [n[2]]) + rec(n[4], pref + [-n[2]])

    return rec(node, [])


def exact_graph_odd_girth(n_verts: int, edges: Sequence[Tuple[int, int]]) -> Optional[int]:
    adj = [0] * n_verts
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    best = 10**9
    for s in range(n_verts):
        d0 = [-1] * n_verts
        d1 = [-1] * n_verts
        d0[s] = 0
        q = [(s, 0)]
        for u, par in q:
            dist = d0[u] if par == 0 else d1[u]
            if 2 * dist + 1 >= best:
                continue
            m = adj[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if par == 0:
                    if d0[v] != -1:
                        best = min(best, dist + d0[v] + 1)
                    if d1[v] == -1:
                        d1[v] = dist + 1
                        q.append((v, 1))
                else:
                    if d1[v] != -1:
                        best = min(best, dist + d1[v] + 1)
                    if d0[v] == -1:
                        d0[v] = dist + 1
                        q.append((v, 0))
    return None if best == 10**9 else best


def exact_independence_number(n_verts: int, edges: Sequence[Tuple[int, int]]) -> int:
    adj = [0] * n_verts
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    best = [0]

    def bt(v: int, blk: int, cnt: int) -> None:
        if cnt > best[0]:
            best[0] = cnt
        if cnt + (n_verts - v) <= best[0]:
            return
        for u in range(v, n_verts):
            if not (blk & (1 << u)):
                bt(u + 1, blk | (1 << u) | adj[u], cnt + 1)

    bt(0, 0, 0)
    return best[0]


def verify_k17_witness_coloring(pos_vars: Sequence[int]) -> Dict[str, object]:
    pairs = [(u, v) for u in range(17) for v in range(u + 1, 17)]
    pset = set(pos_vars)
    by_col: List[List[Tuple[int, int]]] = [[] for _ in range(4)]
    for idx, (u, v) in enumerate(pairs):
        chosen = [c for c in range(4) if (idx * 4 + c + 1) in pset]
        assert len(chosen) == 1
        by_col[chosen[0]].append((u, v))
    girths = [exact_graph_odd_girth(17, by_col[c]) for c in range(4)]
    ok = all(g is None or g >= 9 for g in girths)
    assert ok, f"Invalid SAT witness odd girths: {girths}"
    return {"edge_counts": [len(x) for x in by_col], "odd_girths": girths, "valid_c357_free": ok}


def _optional_cpsat_cross_check(enable_cpsat: bool = False) -> Dict[str, object]:
    if not enable_cpsat:
        return {"ortools_requested": False, "mode": "exact_exhaustive_stdlib_verified"}
    try:
        from ortools.sat.python import cp_model  # type: ignore
    except Exception:
        return {"ortools_requested": True, "ortools_available": False, "mode": "exact_exhaustive_stdlib_verified"}

    m1 = cp_model.CpModel()
    e5 = [m1.NewIntVar(28, 36, f"e5_{c}") for c in range(4)]
    m1.Add(sum(e5) == 136)
    for c in (1, 2, 3):
        m1.Add(e5[c] <= 32)
    s1 = cp_model.CpSolver()
    assert s1.Solve(m1) == cp_model.INFEASIBLE

    m2 = cp_model.CpModel()
    e6 = [m2.NewIntVar(0, 41, f"e6_{c}") for c in range(4)]
    n6 = [m2.NewIntVar(0, 17, f"n6_{c}") for c in range(4)]
    m2.Add(sum(e6) == 136)
    m2.Add(sum(n6) <= 17)
    for c in range(4):
        m2.Add(2 * e6[c] <= 74 + n6[c])
    for c in range(3):
        m2.Add(e6[c] >= e6[c + 1])
    m2.Minimize(e6[3])
    s2 = cp_model.CpSolver()
    assert s2.Solve(m2) == cp_model.OPTIMAL and int(s2.ObjectiveValue()) == 17

    return {
        "ortools_requested": True,
        "ortools_available": True,
        "delta5_three_g11_cpsat": "INFEASIBLE",
        "delta6_min_e3_cpsat": int(s2.ObjectiveValue()),
    }


def audit_census_and_algebraic_barriers(enable_cpsat: bool = False) -> Dict[str, object]:
    all_64: List[Profile] = []
    for d0 in range(16, 3, -1):
        for d1 in range(min(d0, 16 - d0), -1, -1):
            for d2 in range(min(d1, 16 - d0 - d1), -1, -1):
                d3 = 16 - d0 - d1 - d2
                if 0 <= d3 <= d2:
                    all_64.append((d0, d1, d2, d3))
    ge7 = [p for p in all_64 if p[0] >= 7]
    le6 = [p for p in all_64 if p[0] <= 6]
    rem5 = [p for p in le6 if p not in CLOSED_DELTA456_8]
    assert len(all_64) == 64 and len(ge7) == 51 and len(le6) == 13
    assert tuple(rem5) == REM_5_PROFILES

    w40 = (1, 1, 1, 1, 1, 2, 4, 4, 2)
    parts: List[List[int]] = []
    cur = 0
    for cnt in w40:
        parts.append(list(range(cur, cur + cnt)))
        cur += cnt
    e36 = set()
    for i in range(9):
        for u in parts[i]:
            for v in parts[(i + 1) % 9]:
                e36.add((min(u, v), max(u, v)))
    for k in range(4):
        e36.remove((parts[6][k], parts[7][k]))
    es36 = sorted(e36)
    degs36 = [sum(1 for u, v in es36 if u == x or v == x) for x in range(17)]
    assert len(es36) == 36 and max(degs36) == 5 and min(degs36) == 2
    assert exact_graph_odd_girth(17, es36) == 9 and exact_independence_number(17, es36) == 8

    d5_edge_tuples = [
        (e0, e1, e2, e3)
        for e0 in range(36, 27, -1)
        for e1 in range(e0, 27, -1)
        for e2 in range(e1, 27, -1)
        for e3 in [136 - e0 - e1 - e2]
        if 28 <= e3 <= e2
    ]
    d5_three_g11 = [t for t in d5_edge_tuples if t[1] <= 32 and t[2] <= 32 and t[3] <= 32]
    d5_two_g11 = [t for t in d5_edge_tuples if t[2] <= 32 and t[3] <= 32]
    assert len(d5_three_g11) == 0 and d5_two_g11 == [(36, 36, 32, 32)]

    d6_naive_tuples = []
    d6_disjoint_n6_tuples = []
    for e0 in range(41, 33, -1):
        rem1 = 136 - e0
        e1_lo = (rem1 + 2) // 3
        for e1 in range(min(e0, rem1), e1_lo - 1, -1):
            rem2 = rem1 - e1
            e2_lo = (rem2 + 1) // 2
            for e2 in range(min(e1, rem2), e2_lo - 1, -1):
                e3 = rem2 - e2
                if 0 <= e3 <= e2:
                    d6_naive_tuples.append((e0, e1, e2, e3))
                    n6_dem = sum(max(0, 2 * ec - 74) for ec in (e0, e1, e2, e3))
                    if n6_dem <= 17:
                        d6_disjoint_n6_tuples.append((e0, e1, e2, e3))
    min_e3_d6 = min(t[3] for t in d6_disjoint_n6_tuples)
    assert min_e3_d6 == 17
    assert all(not (t[0] >= 40 and t[1] >= 40 and t[2] >= 40) for t in d6_disjoint_n6_tuples)

    cpsat_res = _optional_cpsat_cross_check(enable_cpsat=enable_cpsat)

    return {
        "total_profiles_k17": 64,
        "closed_ge7": 51,
        "closed_delta456": 8,
        "prior_closed_total": 59,
        "remaining_boundary_profiles": [list(p) for p in REM_5_PROFILES],
        "d40_minus_4k2_witness": {"edges": 36, "delta_max": 5, "delta_min": 2, "odd_girth": 9, "alpha": 8},
        "delta5_edge_window": {
            "min_edge": 28,
            "max_edge": 36,
            "sorted_4tuples_count": len(d5_edge_tuples),
            "three_oddgirth11_feasible_tuples": len(d5_three_g11),
            "two_oddgirth11_unique_tuple": list(d5_two_g11[0]),
        },
        "delta6_disjoint_n6_window": {
            "naive_4tuples_le41": len(d6_naive_tuples),
            "surviving_disjoint_n6_4tuples": len(d6_disjoint_n6_tuples),
            "eliminated_high_edge_4tuples": len(d6_naive_tuples) - len(d6_disjoint_n6_tuples),
            "global_min_color_edges_floor": min_e3_d6,
        },
        "cpsat_cross_check": cpsat_res,
        "automorphism_gcd_and_odd_counts": [
            {
                "profile": list(p),
                "gcd": math.gcd(math.gcd(p[0], p[1]), math.gcd(p[2], p[3])),
                "odd_degree_colors": sum(x % 2 for x in p),
            }
            for p in REM_5_PROFILES
        ],
    }


def _build_kn_3col_walk(n: int, missing_edge: Optional[Tuple[int, int]] = None):
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    pid = {e: i for i, e in enumerate(pairs)}
    np = len(pairs)

    def vA(u: int, v: int, c: int) -> int:
        return pid[(min(u, v), max(u, v))] * 3 + c + 1

    def vW2(u: int, v: int, c: int) -> int:
        return np * 3 + vA(u, v, c)

    def vW3(u: int, v: int, c: int) -> int:
        return 2 * np * 3 + vA(u, v, c)

    cls: List[List[int]] = []
    for u, v in pairs:
        if (u, v) == missing_edge:
            for c in range(3):
                cls.append([-vA(u, v, c)])
        else:
            cls.append([vA(u, v, 0), vA(u, v, 1), vA(u, v, 2)])
            for c1, c2 in ((0, 1), (0, 2), (1, 2)):
                cls.append([-vA(u, v, c1), -vA(u, v, c2)])
    for a, b, d in itertools.combinations(range(n), 3):
        for c in range(3):
            cls.append([-vA(a, b, c), -vA(b, d, c), -vA(a, d, c)])
    for c in range(3):
        for u, v in pairs:
            cls.append([-vW2(u, v, c), -vA(u, v, c)])
            cls.append([-vW3(u, v, c), -vW2(u, v, c)])
            for w in range(n):
                if w != u and w != v:
                    cls.append([-vA(u, w, c), -vA(w, v, c), vW2(u, v, c)])
                    cls.append([-vW2(u, w, c), -vA(w, v, c), vW3(u, v, c)])
                    cls.append([-vA(u, w, c), -vW2(w, v, c), vW3(u, v, c)])
        for a, b, d in itertools.combinations(range(n), 3):
            for x, y, z in ((a, b, d), (b, a, d), (d, a, b)):
                cls.append([-vW2(x, y, c), -vW2(x, z, c), -vA(y, z, c)])
                cls.append([-vW3(x, y, c), -vW3(x, z, c), -vA(y, z, c)])
    return 3 * np * 3, cls, vA


def _quotient_cnf_by_var_automorphism(
    nvars: int,
    base_clauses: Sequence[Sequence[int]],
    var_perm: Sequence[int],
    extra_units: Sequence[int],
) -> Tuple[int, List[List[int]]]:
    parent = list(range(nvars + 1))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for v in range(1, nvars + 1):
        ra, rb = find(v), find(var_perm[v])
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    roots = sorted({find(v) for v in range(1, nvars + 1)})
    remap = {r: i + 1 for i, r in enumerate(roots)}
    lit_map = [0] * (2 * nvars + 1)
    for v in range(1, nvars + 1):
        mv = remap[find(v)]
        lit_map[nvars + v] = mv
        lit_map[nvars - v] = -mv

    seen = set()
    q_cls: List[List[int]] = []
    for raw_c in itertools.chain(base_clauses, ([u] for u in extra_units)):
        lits = {lit_map[nvars + lit] for lit in raw_c}
        if any(-ml in lits for ml in lits):
            continue
        tup = tuple(sorted(lits))
        if tup not in seen:
            seen.add(tup)
            q_cls.append(list(tup))
    return len(roots), q_cls


def build_standalone_barrier_cnfs() -> List[Tuple[str, int, List[List[int]]]]:
    items: List[Tuple[str, int, List[List[int]]]] = []

    p5 = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    pid5 = {e: i for i, e in enumerate(p5)}
    cls_k5: List[List[int]] = []
    for u, v in p5:
        a0 = pid5[(u, v)] * 2 + 1
        a1 = a0 + 1
        cls_k5.append([a0, a1])
        cls_k5.append([-a0, -a1])
    for c in (0, 1):
        for x, y, z in itertools.combinations(range(5), 3):
            cls_k5.append([-(pid5[(x, y)] * 2 + c + 1), -(pid5[(y, z)] * 2 + c + 1), -(pid5[(x, z)] * 2 + c + 1)])
        for perm in itertools.permutations(range(1, 5)):
            if perm[0] < perm[-1]:
                cyc = (0,) + perm
                cls_k5.append([-(pid5[(min(cyc[i], cyc[(i + 1) % 5]), max(cyc[i], cyc[(i + 1) % 5]))] * 2 + c + 1) for i in range(5)])
    items.append(("lemma_k5_2color_c3c5", 20, cls_k5))

    nv8, cls8, v8 = _build_kn_3col_walk(8)
    c_deg0 = (
        list(cls8)
        + [[-v8(0, u, 0)] for u in range(1, 8)]
        + [[-v8(0, u, 2), -v8(0, u + 1, 1)] for u in range(1, 7)]
    )
    c_deg5 = list(cls8) + [[v8(0, u, 0)] for u in range(1, 6)]
    items.append(("lemma_k8_3color_c357_deg0_unsat", nv8, c_deg0))
    items.append(("lemma_k8_3color_c357_deg5_unsat", nv8, c_deg5))

    nv9, cls9, v9 = _build_kn_3col_walk(9, missing_edge=(7, 8))
    c_s9 = (
        list(cls9)
        + [[-v9(0, u, 2)] for u in range(1, 9)]
        + [[-v9(0, u, 1), -v9(0, u + 1, 0)] for u in range(1, 6)]
        + [[-v9(0, 7, 1), -v9(0, 8, 0)]]
    )
    nxt9 = seqcounter_equals(c_s9, nv9 + 1, [v9(0, u, 0) for u in range(1, 9)], 5)
    nxt9 = seqcounter_equals(c_s9, nxt9, [v9(0, u, 1) for u in range(1, 9)], 3)
    items.append(("lemma_s9_k9me_v0_530_unsat", nxt9 - 1, c_s9))

    p17 = [(u, v) for u in range(17) for v in range(u + 1, 17)]
    pid17 = {e: i for i, e in enumerate(p17)}

    def v0(u: int, v: int) -> int:
        return pid17[(min(u, v), max(u, v))] + 1

    def w20(u: int, v: int) -> int:
        return 136 + v0(u, v)

    def w30(u: int, v: int) -> int:
        return 272 + v0(u, v)

    cls_d5t: List[List[int]] = []
    nxt_d5 = 409
    b0_5 = [1, 2, 3, 4, 5]
    rem_5 = list(range(6, 17))
    for v in b0_5:
        cls_d5t.append([v0(0, v)])
    for v in rem_5:
        cls_d5t.append([-v0(0, v)])
    for a, b, d in itertools.combinations(range(17), 3):
        cls_d5t.append([-v0(a, b), -v0(b, d), -v0(a, d)])
    for u, v in p17:
        cls_d5t.append([-w20(u, v), -v0(u, v)])
        cls_d5t.append([-w30(u, v), -w20(u, v)])
        for w in range(17):
            if w != u and w != v:
                cls_d5t.append([-v0(u, w), -v0(w, v), w20(u, v)])
                cls_d5t.append([-w20(u, w), -v0(w, v), w30(u, v)])
                cls_d5t.append([-v0(u, w), -w20(w, v), w30(u, v)])
    for a, b, d in itertools.combinations(range(17), 3):
        for x, y, z in ((a, b, d), (b, a, d), (d, a, b)):
            cls_d5t.append([-w20(x, y), -w20(x, z), -v0(y, z)])
            cls_d5t.append([-w30(x, y), -w30(x, z), -v0(y, z)])
    for y in rem_5:
        cls_d5t.append([-w20(0, y)] + [v0(x, y) for x in b0_5])
    for y in range(6, 12):
        cls_d5t.append([w20(0, y)])
    for y in range(12, 17):
        cls_d5t.append([-w20(0, y)])
    for s4 in itertools.combinations(range(11, 17), 4):
        cls_d5t.append([-w30(0, y) for y in s4])
        cls_d5t.append([w20(0, y) for y in s4] + [v0(a, b) for a, b in itertools.combinations(s4, 2)])
    for s8 in itertools.combinations(rem_5, 8):
        cls_d5t.append([v0(a, b) for a, b in itertools.combinations(s8, 2)])
    for u in range(1, 17):
        lu = [v0(u, v) for v in range(17) if v != u]
        nxt_d5 = seqcounter_atmost(cls_d5t, nxt_d5, lu, 5)
        add_atleast_2_direct(cls_d5t, lu)
        nxt_d5 = seqcounter_atmost(cls_d5t, nxt_d5, [w20(u, v) for v in range(17) if v != u], 7)
    g0_ord = [(x, y) for x in b0_5 for y in rem_5] + [
        (y1, y2) for idx, y1 in enumerate(rem_5) for y2 in rem_5[idx + 1 :]
    ]
    for i in range(12, 16):
        vm = list(range(17))
        vm[i], vm[i + 1] = vm[i + 1], vm[i]
        xs, ys = [], []
        for u, v in g0_ord:
            mu, mv = min(vm[u], vm[v]), max(vm[u], vm[v])
            if (mu, mv) != (u, v):
                xs.append(v0(u, v))
                ys.append(v0(mu, mv))
        nxt_d5 = add_lex_ge(cls_d5t, nxt_d5, xs, ys)
    cls_d5t.append([-w30(0, 12), -w30(0, 13), -w30(0, 14), w30(0, 15), w30(0, 16), -v0(15, 16)])
    items.append(("lemma_d5_l2eq6_forced_tail_15632", nxt_d5 - 1, cls_d5t))

    def vA4(u: int, v: int, c: int) -> int:
        return pid17[(min(u, v), max(u, v))] * 4 + c + 1

    def vW24(u: int, v: int, c: int) -> int:
        return 136 * 4 + vA4(u, v, c)

    def vW34(u: int, v: int, c: int) -> int:
        return 272 * 4 + vA4(u, v, c)

    base_aut: List[List[int]] = []
    for u, v in p17:
        base_aut.append([vA4(u, v, c) for c in range(4)])
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                base_aut.append([-vA4(u, v, c1), -vA4(u, v, c2)])
    for a, b, d in itertools.combinations(range(17), 3):
        for c in range(4):
            base_aut.append([-vA4(a, b, c), -vA4(b, d, c), -vA4(a, d, c)])
    for c in range(4):
        for u, v in p17:
            base_aut.append([-vW24(u, v, c), -vA4(u, v, c)])
            base_aut.append([-vW34(u, v, c), -vW24(u, v, c)])
            for w in range(17):
                if w != u and w != v:
                    base_aut.append([-vA4(u, w, c), -vA4(w, v, c), vW24(u, v, c)])
                    base_aut.append([-vW24(u, w, c), -vA4(w, v, c), vW34(u, v, c)])
                    base_aut.append([-vA4(u, w, c), -vW24(w, v, c), vW34(u, v, c)])
        for a, b, d in itertools.combinations(range(17), 3):
            for x, y, z in ((a, b, d), (b, a, d), (d, a, b)):
                base_aut.append([-vW24(x, y, c), -vW24(x, z, c), -vA4(y, z, c)])
                base_aut.append([-vW34(x, y, c), -vW34(x, z, c), -vA4(y, z, c)])

    def make_perm(cycles: Sequence[Sequence[int]]) -> List[int]:
        p = list(range(17))
        for cyc in cycles:
            for i in range(len(cyc)):
                p[cyc[i]] = cyc[(i + 1) % len(cyc)]
        return p

    aut_specs = [
        ("aut_k17_z16_fix1_id", make_perm([list(range(1, 17))]), [0, 1, 2, 3]),
        ("aut_k17_z2x8_swap01_23", make_perm([[1, 2], [3, 4], [5, 6], [7, 8], [9, 10], [11, 12], [13, 14], [15, 16]]), [1, 0, 3, 2]),
        ("aut_k17_z3x5_fix2_id", make_perm([[2, 3, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16]]), [0, 1, 2, 3]),
        ("aut_k17_z5x3_fix2_id", make_perm([[2, 3, 4, 5, 6], [7, 8, 9, 10, 11], [12, 13, 14, 15, 16]]), [0, 1, 2, 3]),
        ("aut_k17_z7x2_fix3_id", make_perm([[3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16]]), [0, 1, 2, 3]),
    ]
    for aname, vp, cp in aut_specs:
        vperm = [0] * (408 * 4 + 1)
        for u, v in p17:
            for c in range(4):
                vperm[vA4(u, v, c)] = vA4(vp[u], vp[v], cp[c])
                vperm[vW24(u, v, c)] = vW24(vp[u], vp[v], cp[c])
                vperm[vW34(u, v, c)] = vW34(vp[u], vp[v], cp[c])
        q_nv, q_cls = _quotient_cnf_by_var_automorphism(408 * 4, base_aut, vperm, [vA4(0, 1, 0)])
        items.append((aname, q_nv, q_cls))

    qr17 = {(x * x) % 17 for x in range(1, 17)}
    paley_edges = [(u, v) for u, v in p17 if ((v - u) % 17) in qr17]
    assert len(paley_edges) == 68
    pe_id = {e: i for i, e in enumerate(paley_edges)}

    def has_pe(u: int, v: int) -> bool:
        return (min(u, v), max(u, v)) in pe_id

    def pA(u: int, v: int, c: int) -> int:
        return pe_id[(min(u, v), max(u, v))] * 2 + c + 1

    def pW2(u: int, v: int, c: int) -> int:
        return 136 + pid17[(min(u, v), max(u, v))] * 2 + c + 1

    def pW3(u: int, v: int, c: int) -> int:
        return 136 + 272 + pid17[(min(u, v), max(u, v))] * 2 + c + 1

    cls_pal: List[List[int]] = [[pA(0, 1, 0)]]
    for u, v in paley_edges:
        cls_pal.append([pA(u, v, 0), pA(u, v, 1)])
        cls_pal.append([-pA(u, v, 0), -pA(u, v, 1)])
    for c in (0, 1):
        for a, b, d in itertools.combinations(range(17), 3):
            if has_pe(a, b) and has_pe(b, d) and has_pe(a, d):
                cls_pal.append([-pA(a, b, c), -pA(b, d, c), -pA(a, d, c)])
        for u, v in p17:
            if has_pe(u, v):
                cls_pal.append([-pW2(u, v, c), -pA(u, v, c)])
            cls_pal.append([-pW3(u, v, c), -pW2(u, v, c)])
            for w in range(17):
                if w != u and w != v:
                    if has_pe(u, w) and has_pe(w, v):
                        cls_pal.append([-pA(u, w, c), -pA(w, v, c), pW2(u, v, c)])
                    if has_pe(w, v):
                        cls_pal.append([-pW2(u, w, c), -pA(w, v, c), pW3(u, v, c)])
                    if has_pe(u, w):
                        cls_pal.append([-pA(u, w, c), -pW2(w, v, c), pW3(u, v, c)])
        for a, b, d in itertools.combinations(range(17), 3):
            for x, y, z in ((a, b, d), (b, a, d), (d, a, b)):
                if has_pe(y, z):
                    cls_pal.append([-pW2(x, y, c), -pW2(x, z, c), -pA(y, z, c)])
                    cls_pal.append([-pW3(x, y, c), -pW3(x, z, c), -pA(y, z, c)])
    items.append(("paley17_split_2col_unsat", 680, cls_pal))

    return items


def _build_common_k17_4col_skeleton():
    n_verts, n_colors = 17, 4
    pairs = [(u, v) for u in range(n_verts) for v in range(u + 1, n_verts)]
    npairs = len(pairs)
    pid = {e: i for i, e in enumerate(pairs)}

    def vA(u: int, v: int, c: int) -> int:
        return pid[(min(u, v), max(u, v))] * n_colors + c + 1

    def vW2(u: int, v: int, c: int) -> int:
        return npairs * n_colors + pid[(min(u, v), max(u, v))] * n_colors + c + 1

    def vW3(u: int, v: int, c: int) -> int:
        return 2 * npairs * n_colors + pid[(min(u, v), max(u, v))] * n_colors + c + 1

    nxt = 3 * npairs * n_colors + 1
    cls: List[List[int]] = []
    for u, v in pairs:
        cls.append([vA(u, v, c) for c in range(n_colors)])
        for c1 in range(n_colors):
            for c2 in range(c1 + 1, n_colors):
                cls.append([-vA(u, v, c1), -vA(u, v, c2)])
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
    for u in range(n_verts):
        for c in range(n_colors):
            nxt = seqcounter_atmost(cls, nxt, [vW2(u, v, c) for v in range(n_verts) if v != u], 7)
    return nxt, cls, vA, vW2, vW3


def encode_boosted_rem5_profile_cnf(profile: Profile, skeleton=None):
    n_verts, n_colors = 17, 4
    d0, d1, d2, d3 = profile
    if skeleton is None:
        skeleton = _build_common_k17_4col_skeleton()
    base_nxt, base_cls, vA, vW2, vW3 = skeleton
    nxt = base_nxt
    cls: List[List[int]] = list(base_cls)

    b0 = list(range(1, d0 + 1))
    rem = list(range(d0 + 1, n_verts))
    for v in b0:
        cls.append([vA(0, v, 0)])
    for v in rem:
        cls.append([-vA(0, v, 0)])
    for c_idx, dc in ((1, d1), (2, d2), (3, d3)):
        nxt = seqcounter_equals(cls, nxt, [vA(0, v, c_idx) for v in rem], dc)
    for y in rem:
        cls.append([-vW2(0, y, 0)] + [vA(x, y, 0) for x in b0])

    if d0 == 6:
        for y in range(7, 13):
            cls.append([vW2(0, y, 0)])
        for y in range(13, 17):
            cls.append([-vW2(0, y, 0)])
        cls.extend([
            [vW3(0, 13, 0)], [vW3(0, 14, 0)], [-vW3(0, 15, 0)], [-vW3(0, 16, 0)],
            [vA(15, 16, 0)], [-vA(13, 14, 0)], [vA(13, 15, 0)], [-vA(13, 16, 0)],
            [vA(14, 16, 0)], [-vA(14, 15, 0)],
        ])
        for y in range(7, 13):
            cls.extend([[-vA(y, 15, 0)], [-vA(y, 16, 0)], [-vA(y, 13, 0), -vA(y, 14, 0)]])
        cls.append([vA(y, 13, 0) for y in range(7, 13)])
        cls.append([vA(y, 14, 0) for y in range(7, 13)])
        for x in range(1, 7):
            for y1 in range(7, 13):
                for y2 in range(7, 13):
                    if y1 != y2:
                        cls.append([-vA(y1, 13, 0), -vA(y2, 14, 0), -vA(x, y1, 0), -vA(x, y2, 0)])
        for kx in range(2, 7):
            ky = 8 - kx
            for sx in itertools.combinations(range(1, 7), kx):
                for sy in itertools.combinations(range(7, 13), ky):
                    cls.append([vA(x, y, 0) for x in sx for y in sy])
        if profile == (6, 5, 3, 2):
            cls.append([-vA(0, 13, 3), -vA(0, 14, 3)])
        for indep8 in ((0, 7, 8, 9, 10, 11, 12, 15), (0, 7, 8, 9, 10, 11, 12, 16), (1, 2, 3, 4, 5, 6, 13, 14)):
            for c in (1, 2, 3):
                for v in indep8:
                    others = [u for u in indep8 if u != v]
                    cls.append([vA(v, u, c) for u in others])
                    for s5 in itertools.combinations(others, 5):
                        cls.append([-vA(v, u, c) for u in s5])
                for s5 in itertools.combinations(indep8, 5):
                    cls.append([vA(u, w, c) for u, w in itertools.combinations(s5, 2)])
    else:
        for y in range(6, 11):
            cls.append([vW2(0, y, 0)])
        for y in range(12, 17):
            cls.append([-vW2(0, y, 0)])
        for s4 in itertools.combinations(range(11, 17), 4):
            cls.append([-vW3(0, y, 0) for y in s4])
            cls.append([vW2(0, y, 0) for y in s4] + [vA(a, b, 0) for a, b in itertools.combinations(s4, 2)])
        g_lit = -vW2(0, 11, 0)
        for z in (12, 13, 14):
            cls.append([g_lit, vW3(0, z, 0)])
        for z in (15, 16):
            cls.append([g_lit, -vW3(0, z, 0)])
            for y in range(6, 12):
                cls.append([g_lit, -vA(y, z, 0)])
        cls.append([g_lit, vA(15, 16, 0)])
        for a, b in ((12, 13), (12, 14), (13, 14)):
            cls.append([g_lit, -vA(a, b, 0)])
        for indep8 in ((0, 6, 7, 8, 9, 10, 11, 15), (0, 6, 7, 8, 9, 10, 11, 16), (1, 2, 3, 4, 5, 12, 13, 14)):
            for c in (1, 2, 3):
                for v in indep8:
                    others = [u for u in indep8 if u != v]
                    cls.append([g_lit] + [vA(v, u, c) for u in others])
                    for s5 in itertools.combinations(others, 5):
                        cls.append([g_lit] + [-vA(v, u, c) for u in s5])
                for s5 in itertools.combinations(indep8, 5):
                    cls.append([g_lit] + [vA(u, w, c) for u, w in itertools.combinations(s5, 2)])

    for s8 in itertools.combinations(rem, 8):
        cls.append([vA(a, b, 0) for a, b in itertools.combinations(s8, 2)])

    for u in range(1, n_verts):
        for c in range(n_colors):
            lu = [vA(u, v, c) for v in range(n_verts) if v != u]
            nxt = seqcounter_atmost(cls, nxt, lu, d0)
            if d0 == 5:
                add_atleast_2_direct(cls, lu)
            else:
                cls.append(lu)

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
            mu, mv = min(vmap[u], vmap[v]), max(vmap[u], vmap[v])
            mc = cmap[c]
            if (mu, mv, mc) != (u, v, c):
                xs.append(vA(u, v, c))
                ys.append(vA(mu, mv, mc))
        nxt = add_lex_ge(cls, nxt, xs, ys)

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
    tree = build_asymmetric_profile_cnc_tree(d0, vA, vW2)
    return nxt - 1, cls, tree


def render_dimacs(nvars: int, clauses: Sequence[Sequence[int]]) -> bytes:
    lines = [f"p cnf {nvars} {len(clauses)}"]
    lines.extend(" ".join(map(str, c)) + " 0" for c in clauses)
    return (NL.join(lines) + NL).encode("ascii")


def _cube_dimacs_bytes(base_cnf_bytes: bytes, nvars: int, nclauses_base: int, cube: Sequence[int]) -> bytes:
    if not cube:
        return base_cnf_bytes
    nl_b = NL.encode("ascii")
    p0 = base_cnf_bytes.index(nl_b)
    hdr = f"p cnf {nvars} {nclauses_base + len(cube)}{NL}".encode("ascii")
    tail = "".join(f"{lit} 0{NL}" for lit in cube).encode("ascii")
    return hdr + base_cnf_bytes[p0 + 1 :] + tail


def _get_cached_base_cnf(base_cnf_path_s: str, need_clauses: bool) -> Tuple[bytes, Optional[List[List[int]]]]:
    ent = _WORKER_CNF_CACHE.get(base_cnf_path_s)
    if ent is None:
        b = Path(base_cnf_path_s).read_bytes()
        c = parse_dimacs_clauses(b) if need_clauses else None
        _WORKER_CNF_CACHE[base_cnf_path_s] = (b, c)
        return b, c
    b, c = ent
    if need_clauses and c is None:
        c = parse_dimacs_clauses(b)
        _WORKER_CNF_CACHE[base_cnf_path_s] = (b, c)
    return b, c


def _solve_and_certify_worker(args_tup) -> Dict[str, object]:
    """Fast worker: zero-parse on ACIK leaves; deterministic CaDiCaL -c <conflicts> + Pure-RUP LRAT check."""
    name, idx, cube, nvars, nclauses_base, base_cnf_path_s, conflict_limit, timeout_s, cadical_bin, kissat_bin, drat_trim_bin, prefer_kissat, out_lrat_s = args_tup
    t0 = time.time()
    base_cnf_bytes, _ = _get_cached_base_cnf(base_cnf_path_s, need_clauses=False)
    cnf_bytes = _cube_dimacs_bytes(base_cnf_bytes, nvars, nclauses_base, cube)
    cnf_sha = sha256_bytes(cnf_bytes)

    with tempfile.TemporaryDirectory(prefix="e609_rem5_") as td:
        td_p = Path(td)
        cnf_p = td_p / "inst.cnf"
        drat_p = td_p / "inst.drat"
        cnf_p.write_bytes(cnf_bytes)

        use_kissat = bool(prefer_kissat and (kissat_bin is not None) and (drat_trim_bin is not None))
        if use_kissat:
            cmd = [str(kissat_bin), "--no-binary", "--plain", "--quiet"]
            if conflict_limit > 0:
                cmd.append(f"--conflicts={conflict_limit}")
            cmd.extend([str(cnf_p), str(drat_p)])
        else:
            cmd = [str(cadical_bin), "-q", "--no-binary", "--plain"]
            if conflict_limit > 0:
                cmd.extend(["-c", str(conflict_limit)])
            cmd.extend([str(cnf_p), str(drat_p)])

        try:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        except subprocess.TimeoutExpired:
            return {
                "name": name,
                "idx": idx,
                "cube": cube,
                "status": "ACIK",
                "cnf_sha256": cnf_sha,
                "elapsed_s": round(time.time() - t0, 3),
            }

        if res.returncode == 10:
            pos_vars = []
            for line in res.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        v = int(tok)
                        if v > 0:
                            pos_vars.append(v)
            return {
                "name": name,
                "idx": idx,
                "cube": cube,
                "status": "SAT",
                "pos_vars": pos_vars,
                "cnf_sha256": cnf_sha,
                "elapsed_s": round(time.time() - t0, 3),
            }

        if res.returncode == 0:
            return {
                "name": name,
                "idx": idx,
                "cube": cube,
                "status": "ACIK",
                "cnf_sha256": cnf_sha,
                "elapsed_s": round(time.time() - t0, 3),
            }

        if res.returncode != 20:
            return {
                "name": name,
                "idx": idx,
                "cube": cube,
                "status": f"ERR_{res.returncode}",
                "cnf_sha256": cnf_sha,
                "elapsed_s": round(time.time() - t0, 3),
            }

        _, base_clauses_2 = _get_cached_base_cnf(base_cnf_path_s, need_clauses=True)
        assert base_clauses_2 is not None
        full_clauses = (base_clauses_2 + [[lit] for lit in cube]) if cube else base_clauses_2

        drat_lines = drat_p.read_text(encoding="ascii").splitlines()
        lrat_lines_nl = drat_to_pure_rup_lrat(nvars, full_clauses, drat_lines)
        lrat_text = "".join(lrat_lines_nl)
        lrat_lines = lrat_text.splitlines()

        st = verify_pure_rup_lrat(nvars, full_clauses, lrat_lines)
        assert st["rat_steps"] == 0 and st["verified"] == 1
        lrat_bytes = lrat_text.encode("ascii")
        lrat_sha = sha256_bytes(lrat_bytes)
        if out_lrat_s:
            out_p = Path(out_lrat_s)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_bytes(lrat_bytes)
        return {
            "name": name,
            "idx": idx,
            "cube": cube,
            "status": "UNSAT_PURE_RUP_LRAT",
            "solver": "kissat+py2watch_lrat" if use_kissat else "cadical+py2watch_lrat",
            "rup_steps": st["rup_steps"],
            "del_steps": st["del_steps"],
            "rat_steps": 0,
            "cnf_sha256": cnf_sha,
            "lrat_sha256": lrat_sha,
            "lrat_bytes": len(lrat_bytes),
            "elapsed_s": round(time.time() - t0, 3),
        }


def _resolve_existing_file(candidates: Sequence[Optional[Path]]) -> Optional[Path]:
    for p in candidates:
        if p is not None and p.exists():
            return p
    return None


def run_rem5_audit(
    out_dir: Optional[Path] = None,
    cube_conflicts: int = 120,
    cube_timeout_s: float = 4.0,
    max_workers: int = 4,
    prefer_kissat: bool = False,
    enable_cpsat: bool = False,
) -> Dict[str, object]:
    t_start = time.time()
    bins = find_solver_binaries()
    assert bins["cadical"] is not None, "CaDiCaL binary is required"

    temp_out = False
    if out_dir is None:
        out_dir = Path(tempfile.mkdtemp(prefix="e609_rem5_out_"))
        temp_out = True
    else:
        out_dir.mkdir(parents=True, exist_ok=True)

    try:
        alg_audit = audit_census_and_algebraic_barriers(enable_cpsat=enable_cpsat)

        lemma_specs = build_standalone_barrier_cnfs()
        lemma_tasks = []
        for lname, lnv, lcls in lemma_specs:
            cbytes = render_dimacs(lnv, lcls)
            cpath = out_dir / f"{lname}.cnf"
            cpath.write_bytes(cbytes)
            out_l = str(out_dir / f"{lname}.lrat")
            lemma_tasks.append(
                (lname, 0, [], lnv, len(lcls), str(cpath), 0, 8.0, bins["cadical"], bins["kissat"], bins["drat_trim"], prefer_kissat, out_l)
            )

        workers = min(max_workers, max(1, os.cpu_count() or 4))
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
            lemma_results = list(pool.map(_solve_and_certify_worker, lemma_tasks))
        for lr in lemma_results:
            assert lr["status"] == "UNSAT_PURE_RUP_LRAT" and lr["rat_steps"] == 0, f"Lemma failed: {lr}"

        skeleton = _build_common_k17_4col_skeleton()
        prof_builds: Dict[str, Dict[str, object]] = {}
        by_tag: Dict[str, List[Dict[str, object]]] = {}
        cube_tasks = []

        for prof in REM_5_PROFILES:
            tag = "p_" + "_".join(map(str, prof))
            nv, cls, tree = encode_boosted_rem5_profile_cnf(prof, skeleton=skeleton)
            cbytes = render_dimacs(nv, cls)
            csha = sha256_bytes(cbytes)
            cpath = out_dir / f"{tag}.cnf"
            cpath.write_bytes(cbytes)
            n_lv = verify_cube_tree_tautology(tree)
            leaves = collect_leaves(tree)
            assert len(leaves) == n_lv
            prof_builds[tag] = {
                "profile": prof,
                "nvars": nv,
                "nclauses": len(cls),
                "cnf_sha256": csha,
                "total_cubes": n_lv,
                "leaves": leaves,
            }
            bcp_eng = ReusableBcpEngine(nv, cls)
            by_tag[tag] = []
            for idx_c, cb in enumerate(leaves):
                t_cb = time.time()
                out_l = str(out_dir / f"{tag}_cubes" / f"cube_{idx_c:03d}.lrat")
                direct_lrat = bcp_eng.try_unit_refute_cube(cb)
                if direct_lrat is not None:
                    cb_bytes = _cube_dimacs_bytes(cbytes, nv, len(cls), cb)
                    st0 = verify_pure_rup_lrat(nv, cls + [[lit] for lit in cb], direct_lrat.splitlines())
                    assert st0["rat_steps"] == 0 and st0["verified"] == 1
                    lrat_b0 = direct_lrat.encode("ascii")
                    out_p0 = Path(out_l)
                    out_p0.parent.mkdir(parents=True, exist_ok=True)
                    out_p0.write_bytes(lrat_b0)
                    by_tag[tag].append({
                        "name": tag,
                        "idx": idx_c,
                        "cube": cb,
                        "status": "UNSAT_PURE_RUP_LRAT",
                        "solver": "parent_2watch_bcp_lrat",
                        "rup_steps": st0["rup_steps"],
                        "del_steps": 0,
                        "rat_steps": 0,
                        "cnf_sha256": sha256_bytes(cb_bytes),
                        "lrat_sha256": sha256_bytes(lrat_b0),
                        "lrat_bytes": len(lrat_b0),
                        "elapsed_s": round(time.time() - t_cb, 4),
                    })
                else:
                    cube_tasks.append(
                        (tag, idx_c, cb, nv, len(cls), str(cpath), cube_conflicts, cube_timeout_s, bins["cadical"], bins["kissat"], bins["drat_trim"], prefer_kissat, out_l)
                    )

        if cube_tasks:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
                for r in pool.map(_solve_and_certify_worker, cube_tasks):
                    by_tag.setdefault(str(r["name"]), []).append(r)

        profile_reports = []
        newly_closed_full = 0
        sat_profiles = 0
        for prof in REM_5_PROFILES:
            tag = "p_" + "_".join(map(str, prof))
            bmeta = prof_builds[tag]
            rlist = sorted(by_tag[tag], key=lambda x: int(x["idx"]))
            sat_hits = [r for r in rlist if r["status"] == "SAT"]
            if sat_hits:
                sat_profiles += 1
                wcheck = verify_k17_witness_coloring(sat_hits[0]["pos_vars"])
                profile_reports.append({
                    "profile": list(prof),
                    "status": "SAT",
                    "nvars": bmeta["nvars"],
                    "nclauses": bmeta["nclauses"],
                    "cnf_sha256": bmeta["cnf_sha256"],
                    "witness_verified": wcheck,
                })
                continue
            closed = [r for r in rlist if r["status"] == "UNSAT_PURE_RUP_LRAT"]
            open_c = [r for r in rlist if r["status"] != "UNSAT_PURE_RUP_LRAT"]
            sum_rup = sum(int(r["rup_steps"]) for r in closed)
            bundle_sha = sha256_bytes("".join(str(r["lrat_sha256"]) for r in closed).encode("ascii"))
            p_status = "UNSAT" if len(open_c) == 0 else "ACIK"
            if len(open_c) == 0:
                newly_closed_full += 1
            profile_reports.append({
                "profile": list(prof),
                "status": p_status,
                "nvars": bmeta["nvars"],
                "nclauses": bmeta["nclauses"],
                "cnf_sha256": bmeta["cnf_sha256"],
                "cube_conflict_budget": cube_conflicts,
                "cube_tree_tautology_verified": True,
                "total_cubes": len(rlist),
                "closed_cubes_pure_rup": len(closed),
                "open_cubes_count": len(open_c),
                "verified_pure_rup_steps": sum_rup,
                "rat_steps": 0,
                "closed_lrat_bundle_sha256": bundle_sha,
                "closed_cube_indices": [int(r["idx"]) for r in closed],
                "open_cube_indices": [int(r["idx"]) for r in open_c],
                "closed_cube_receipts": [
                    {
                        "idx": r["idx"],
                        "cube": r["cube"],
                        "rup_steps": r["rup_steps"],
                        "cube_cnf_sha256": r["cnf_sha256"],
                        "lrat_sha256": r["lrat_sha256"],
                    }
                    for r in closed
                ],
                "open_subcubes": [{"idx": r["idx"], "cube": r["cube"], "elapsed_s": r["elapsed_s"]} for r in open_c],
            })

        self_cand = Path(__file__).resolve() if "__file__" in globals() and Path(__file__).exists() else None
        self_p = _resolve_existing_file([
            self_cand,
            Path("/workspace/tools/k4_erdos609_k17_rem5_audit.py"),
            Path("/home/alp/workspace/agent-hub/projects/tools/k4_erdos609_k17_rem5_audit.py"),
        ])
        self_sha = sha256_file(self_p) if self_p is not None else None
        if self_p is not None:
            assert self_p.read_bytes().count(bytes([36])) == 0, "ASCII-36 forbidden"

        lean_p = _resolve_existing_file([
            Path("/workspace/formal/Erdos609K17Rem5Barriers.lean"),
            Path("/home/alp/workspace/agent-hub/projects/formal/Erdos609K17Rem5Barriers.lean"),
        ])
        lean_sha = sha256_file(lean_p) if lean_p is not None else None
        if lean_p is not None:
            assert lean_p.read_bytes().count(bytes([36])) == 0

        mp_opt = (out_dir / "rem5_audit_manifest_20261208.json") if not temp_out else None
        report: Dict[str, object] = {
            "date_utc": "2026-12-08",
            "directive": "KONU-4 Ozel Direktif (4) — Erdos #609 K_17 Remaining-5 Boundary Audit",
            "account": "fsporkulubu9@gmail.com",
            "cost_usd": "0.0000 USD",
            "script_sha256": self_sha,
            "lean_barriers_sha256": lean_sha,
            "manifest_path": str(mp_opt) if mp_opt is not None else None,
            "solver_binaries": bins,
            "prior_closed_profiles": 59,
            "total_k17_profiles": 64,
            "newly_closed_full_profiles": newly_closed_full,
            "sat_profiles_found": sat_profiles,
            "updated_closed_profiles": 59 + newly_closed_full,
            "remaining_open_profiles": 5 - newly_closed_full - sat_profiles,
            "algebraic_and_degree_audit": alg_audit,
            "standalone_pure_rup_lrat_lemmas": [
                {
                    "name": r["name"],
                    "status": r["status"],
                    "rup_steps": r["rup_steps"],
                    "rat_steps": r["rat_steps"],
                    "cnf_sha256": r["cnf_sha256"],
                    "lrat_sha256": r["lrat_sha256"],
                }
                for r in lemma_results
            ],
            "rem5_boundary_profiles": profile_reports,
            "total_verified_lemma_rup_steps": sum(int(r["rup_steps"]) for r in lemma_results),
            "total_verified_cnc_cube_rup_steps": sum(int(p["verified_pure_rup_steps"]) for p in profile_reports),
            "total_elapsed_s": round(time.time() - t_start, 3),
        }

        if mp_opt is not None:
            mp_opt.write_text(json.dumps(report, indent=2) + NL, encoding="utf-8")
            assert mp_opt.read_bytes().count(bytes([36])) == 0
            report["manifest_sha256"] = sha256_file(mp_opt)

        return report
    finally:
        if temp_out:
            shutil.rmtree(out_dir, ignore_errors=True)


def _compact_stdout_view(rep: Dict[str, object]) -> Dict[str, object]:
    out = dict(rep)
    compact_profs = []
    for p in rep["rem5_boundary_profiles"]:  # type: ignore
        cp = {k: v for k, v in p.items() if k not in ("closed_cube_receipts", "open_subcubes")}
        compact_profs.append(cp)
    out["rem5_boundary_profiles"] = compact_profs
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=str, default="")
    ap.add_argument("--cube-conflicts", type=int, default=120)
    ap.add_argument("--cube-timeout", type=float, default=4.0)
    ap.add_argument("--max-workers", type=int, default=4)
    ap.add_argument("--prefer-kissat", action="store_true")
    ap.add_argument("--with-cpsat", action="store_true")
    ap.add_argument("--full-stdout", action="store_true")
    args = ap.parse_args()
    od = Path(args.out_dir) if args.out_dir else None
    rep = run_rem5_audit(
        out_dir=od,
        cube_conflicts=args.cube_conflicts,
        cube_timeout_s=args.cube_timeout,
        max_workers=args.max_workers,
        prefer_kissat=args.prefer_kissat,
        enable_cpsat=args.with_cpsat,
    )
    view = rep if args.full_stdout else _compact_stdout_view(rep)
    print(json.dumps(view, indent=2))


if __name__ == "__main__":
    main()
