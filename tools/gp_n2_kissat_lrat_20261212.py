#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Exact 2-neighbor bootstrap burning number b_2(GP(n, 2)) = floor(n/2) + 3
for n = 12..20 with Kissat 4.0.2-1 / CaDiCaL UNSAT + Pure-RUP LRAT generation
and independent Pure-RUP LRAT verification.
"""
from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import time
from collections import deque
from pathlib import Path


def build_gp(n: int, k: int = 2) -> tuple[int, list[list[int]]]:
    N = 2 * n
    adj = [[] for _ in range(N)]
    for i in range(n):
        adj[i] = sorted([(i + 1) % n, (i - 1) % n, n + i])
        adj[n + i] = sorted([i, n + (i + k) % n, n + (i - k) % n])
    return N, adj


def verify_witness_cleanroom(n: int, k: int, seeds: list[int]) -> tuple[bool, list[int]]:
    N, adj = build_gp(n, k)
    burned = set()
    sizes = []
    for s in seeds:
        if not (0 <= s < N):
            return False, sizes
        nxt = set(burned)
        for v in range(N):
            if v not in burned and sum(1 for u in adj[v] if u in burned) >= 2:
                nxt.add(v)
        nxt.add(s)
        burned = nxt
        sizes.append(len(burned))
    return len(burned) == N, sizes


def compute_exact_loss(n: int, k: int, seeds: list[int]) -> tuple[int, int]:
    N, adj = build_gp(n, k)
    burned = set()
    total_loss = 0
    for s in seeds:
        P = set()
        for v in range(N):
            if v not in burned:
                deg_b = sum(1 for u in adj[v] if u in burned)
                if deg_b >= 2:
                    P.add(v)
                    total_loss += (deg_b - 2)
        for u in P:
            for w in adj[u]:
                if w in P and u < w:
                    total_loss += 1
        A = burned | P
        total_loss += 2 if s in A else sum(1 for u in adj[s] if u in A)
        burned = A | {s}
    return total_loss, len(burned)


def add_sinz_atmost(lits: list[int], k: int, top: int, clauses: list[list[int]]) -> int:
    n = len(lits)
    if k < 0:
        clauses.append([])
        return top
    if k >= n:
        return top
    if k == 0:
        for x in lits:
            clauses.append([-x])
        return top
    s = [[0] * k for _ in range(n - 1)]
    for i in range(n - 1):
        for j in range(k):
            top += 1
            s[i][j] = top
    clauses.append([-lits[0], s[0][0]])
    for j in range(1, k):
        clauses.append([-s[0][j]])
    for i in range(1, n - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][k - 1]])
    clauses.append([-lits[n - 1], -s[n - 2][k - 1]])
    return top


def add_sinz_eo1(lits: list[int], top: int, clauses: list[list[int]]) -> int:
    clauses.append(list(lits))
    return add_sinz_atmost(lits, 1, top, clauses)


def build_gp_cnf(
    n: int, k: int, T: int, use_loss_bound: bool = True, sym_break: bool = True
) -> tuple[int, list[list[int]], list[list[int]]]:
    N, adj = build_gp(n, k)
    clauses: list[list[int]] = []
    top = 0

    def alloc() -> int:
        nonlocal top
        top += 1
        return top

    b = [[0] * N] + [[alloc() for _ in range(N)] for _ in range(T)]
    s = [[0] * N] + [[alloc() for _ in range(N)] for _ in range(T)]

    if sym_break:
        for v in range(N):
            if v not in (0, n):
                clauses.append([-s[1][v]])

    loss_lits: list[int] = []
    for t in range(1, T + 1):
        top = add_sinz_eo1(s[t], top, clauses)
        if t == 1:
            for v in range(N):
                clauses.append([-b[1][v], s[1][v]])
                clauses.append([-s[1][v], b[1][v]])
        elif t == 2:
            for v in range(N):
                clauses.append([-b[1][v], b[2][v]])
                clauses.append([-s[2][v], b[2][v]])
                clauses.append([-b[2][v], b[1][v], s[2][v]])
            if use_loss_bound:
                l_a1, l_a2 = alloc(), alloc()
                clauses.append([-l_a2, l_a1])
                loss_lits.extend([l_a1, l_a2])
                for v in range(N):
                    clauses.append([-s[2][v], -b[1][v], l_a2])
                    for u in adj[v]:
                        clauses.append([-s[2][v], -b[1][u], l_a1])
        else:
            p = [alloc() for _ in range(N)]
            a = [alloc() for _ in range(N)]
            if use_loss_bound:
                act = [alloc(), alloc(), alloc()]
                clauses.append([-act[1], act[0]])
                clauses.append([-act[2], act[1]])
                loss_lits.extend(act)
            for v in range(N):
                nb = adj[v]
                clauses.append([-p[v], -b[t - 1][v]])
                for i in range(3):
                    for j in range(i + 1, 3):
                        clauses.append([b[t - 1][v], -b[t - 1][nb[i]], -b[t - 1][nb[j]], p[v]])
                        clauses.append([-p[v], b[t - 1][nb[i]], b[t - 1][nb[j]]])
                clauses.append([-b[t - 1][v], a[v]])
                clauses.append([-p[v], a[v]])
                clauses.append([-a[v], b[t - 1][v], p[v]])
                clauses.append([-a[v], b[t][v]])
                clauses.append([-s[t][v], b[t][v]])
                clauses.append([-b[t][v], a[v], s[t][v]])
                if use_loss_bound:
                    l_p3 = alloc()
                    clauses.append([-p[v], -b[t - 1][nb[0]], -b[t - 1][nb[1]], -b[t - 1][nb[2]], l_p3])
                    loss_lits.append(l_p3)
                    clauses.append([-s[t][v], -a[v], act[1]])
                    for i in range(3):
                        clauses.append([-s[t][v], a[v], -a[nb[i]], act[0]])
                    for i in range(3):
                        for j in range(i + 1, 3):
                            clauses.append([-s[t][v], a[v], -a[nb[i]], -a[nb[j]], act[1]])
                    clauses.append([-s[t][v], a[v], -a[nb[0]], -a[nb[1]], -a[nb[2]], act[2]])
            if use_loss_bound:
                for u in range(N):
                    for w in adj[u]:
                        if u < w:
                            l_pp = alloc()
                            clauses.append([-p[u], -p[w], l_pp])
                            loss_lits.append(l_pp)

    for v in range(N):
        clauses.append([b[T][v]])
    if use_loss_bound:
        top = add_sinz_atmost(loss_lits, 2 * T - n, top, clauses)
    return top, clauses, s


def drat_to_pure_rup_lrat(
    num_vars: int, orig_clauses: list[list[int]], drat_lines: list[str]
) -> list[str]:
    off = num_vars
    clauses: list[list[int] | None] = [None]
    sig_to_cids: dict[frozenset[int], deque[int]] = {}
    watches: list[list[int]] = [[] for _ in range(2 * num_vars + 1)]
    unit_cids: set[int] = set()
    empty_cid: int | None = None

    def add_clause(lits: list[int]) -> int:
        nonlocal empty_cid
        cid = len(clauses)
        clauses.append(lits)
        sig = frozenset(lits)
        dq = sig_to_cids.get(sig)
        if dq is None:
            sig_to_cids[sig] = deque([cid])
        else:
            dq.append(cid)
        ln = len(lits)
        if ln == 0:
            empty_cid = cid
        elif ln == 1:
            unit_cids.add(cid)
        else:
            watches[lits[0] + off].append(cid)
            watches[lits[1] + off].append(cid)
        return cid

    for c in orig_clauses:
        add_clause(list(dict.fromkeys(c)) if len(c) > 1 else list(c))

    val = [0] * (num_vars + 1)
    reason = [0] * (num_vars + 1)
    lrat_lines: list[str] = []
    last_id = len(orig_clauses)
    pending_dels: list[int] = []
    derived_empty = False

    for raw in drat_lines:
        raw = raw.strip()
        if not raw or raw[0] == "c":
            continue
        toks = raw.split()
        if toks[0] == "d":
            sig = frozenset(int(x) for x in toks[1:-1])
            dq = sig_to_cids.get(sig)
            if dq:
                dcid = dq.popleft()
                clauses[dcid] = None
                unit_cids.discard(dcid)
                pending_dels.append(dcid)
            continue
        if pending_dels:
            lrat_lines.append(f"{last_id} d " + " ".join(map(str, pending_dels)) + " 0")
            pending_dels = []
        lits = list(dict.fromkeys(int(x) for x in toks[:-1]))
        if empty_cid is not None:
            hints = [empty_cid]
        else:
            trail: list[int] = []
            conflict_cid = 0
            for lit in lits:
                v = lit if lit > 0 else -lit
                sign = -1 if lit > 0 else 1
                cur = val[v]
                if cur == 0:
                    val[v] = sign
                    reason[v] = 0
                    trail.append(-lit)
                elif cur == -sign:
                    raise ValueError(f"Tautology: {lits}")
            for ucid in unit_cids:
                ul = clauses[ucid][0]
                v = ul if ul > 0 else -ul
                sign = 1 if ul > 0 else -1
                cur = val[v]
                if cur == -sign:
                    conflict_cid = ucid
                    break
                elif cur == 0:
                    val[v] = sign
                    reason[v] = ucid
                    trail.append(ul)
            qhead = 0
            while conflict_cid == 0 and qhead < len(trail):
                lit = trail[qhead]
                qhead += 1
                falsified = -lit
                wlist = watches[falsified + off]
                i = 0
                wlen = len(wlist)
                while i < wlen:
                    cid = wlist[i]
                    cl = clauses[cid]
                    if cl is None:
                        wlen -= 1
                        wlist[i] = wlist[wlen]
                        wlist.pop()
                        continue
                    if cl[0] == falsified:
                        cl[0], cl[1] = cl[1], cl[0]
                    other = cl[0]
                    ov = other if other > 0 else -other
                    osign = 1 if other > 0 else -1
                    if val[ov] == osign:
                        i += 1
                        continue
                    found_new = False
                    for j in range(2, len(cl)):
                        cand = cl[j]
                        cv = cand if cand > 0 else -cand
                        csign = 1 if cand > 0 else -1
                        if val[cv] != -csign:
                            cl[1], cl[j] = cl[j], cl[1]
                            watches[cand + off].append(cid)
                            wlen -= 1
                            wlist[i] = wlist[wlen]
                            wlist.pop()
                            found_new = True
                            break
                    if found_new:
                        continue
                    if val[ov] == -osign:
                        conflict_cid = cid
                        break
                    val[ov] = osign
                    reason[ov] = cid
                    trail.append(other)
                    i += 1
            if conflict_cid == 0:
                raise ValueError(f"Non-RUP clause: {lits}")
            needed = {x if x > 0 else -x for x in clauses[conflict_cid]}
            rev_hints = [conflict_cid]
            for idx in range(len(trail) - 1, -1, -1):
                tl = trail[idx]
                tv = tl if tl > 0 else -tl
                rc = reason[tv]
                if rc != 0 and tv in needed:
                    rev_hints.append(rc)
                    for x in clauses[rc]:
                        needed.add(x if x > 0 else -x)
            for tl in trail:
                v = tl if tl > 0 else -tl
                val[v] = 0
                reason[v] = 0
            rev_hints.reverse()
            hints = rev_hints
        new_cid = add_clause(lits)
        last_id = new_cid
        if lits:
            lrat_lines.append(
                f"{new_cid} " + " ".join(map(str, lits)) + " 0 " + " ".join(map(str, hints)) + " 0"
            )
        else:
            lrat_lines.append(f"{new_cid} 0 " + " ".join(map(str, hints)) + " 0")
            derived_empty = True
            break
    if not derived_empty:
        raise ValueError("DRAT proof did not derive empty clause")
    return lrat_lines


def verify_pure_rup_lrat_independent(cnf_text: str, lrat_text: str) -> dict:
    db: dict[int, tuple[int, ...]] = {}
    cid = 0
    for line in cnf_text.splitlines():
        line = line.strip()
        if not line or line.startswith(("c", "p")):
            continue
        toks = [int(x) for x in line.split()]
        assert toks[-1] == 0
        cid += 1
        db[cid] = tuple(toks[:-1])
    orig_clauses = cid
    add_steps = 0
    del_steps = 0
    derived_empty = False
    for line in lrat_text.splitlines():
        line = line.strip()
        if not line or line.startswith("c"):
            continue
        toks = line.split()
        step_id = int(toks[0])
        if toks[1] == "d":
            for t in toks[2:]:
                v = int(t)
                if v == 0:
                    break
                if v in db:
                    del db[v]
                    del_steps += 1
            continue
        z1 = toks.index("0", 1)
        lits = tuple(int(x) for x in toks[1:z1])
        z2 = toks.index("0", z1 + 1)
        hints = [int(x) for x in toks[z1 + 1 : z2]]
        if not hints or any(h <= 0 for h in hints):
            raise ValueError(f"Non-positive (RAT) hint at step {step_id}: {hints}")
        falsified: set[int] = set(lits)
        conflict = False
        for h in hints:
            cl = db.get(h)
            if cl is None:
                raise ValueError(f"Step {step_id}: missing hint clause {h}")
            unassigned = []
            for x in cl:
                if -x in falsified:
                    raise ValueError(f"Step {step_id}: hint clause {h} already satisfied by {x}")
                if x not in falsified:
                    unassigned.append(x)
            if len(unassigned) == 0:
                conflict = True
                break
            elif len(unassigned) == 1:
                falsified.add(-unassigned[0])
            else:
                raise ValueError(f"Step {step_id}: hint clause {h} not unit ({len(unassigned)} open)")
        if not conflict:
            raise ValueError(f"Step {step_id}: hints did not reach conflict")
        db[step_id] = lits
        add_steps += 1
        if len(lits) == 0:
            derived_empty = True
            break
    if not derived_empty:
        raise ValueError("LRAT proof did not derive empty clause")
    return {
        "verified": True,
        "orig_clauses": orig_clauses,
        "add_steps": add_steps,
        "del_steps": del_steps,
        "rat_steps": 0,
    }


def certify_one_n(n: int, solver_bin: str, solver_kind: str) -> dict:
    T_lb = n // 2 + 2
    T_ub = n // 2 + 3
    t0 = time.time()
    nv, cls, _ = build_gp_cnf(n, 2, T_lb, True, True)
    cnf_text = f"p cnf {nv} {len(cls)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls) + "\n"
    with tempfile.TemporaryDirectory(prefix=f"gp_{n}_T{T_lb}_") as td:
        cnf_p = Path(td) / "inst.cnf"
        drat_p = Path(td) / "inst.drat"
        cnf_p.write_text(cnf_text)
        if solver_kind == "kissat":
            cmd = [solver_bin, "-q", "--no-binary", "--no-factor", "--no-congruence", "--no-eliminate", str(cnf_p), str(drat_p)]
        else:
            cmd = [solver_bin, "-q", "--no-binary", "--elim=false", str(cnf_p), str(drat_p)]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
        t_solve = time.time() - t0
        assert r.returncode == 20
        drat_lines = drat_p.read_text().splitlines()
    t1 = time.time()
    lrat_lines = drat_to_pure_rup_lrat(nv, cls, drat_lines)
    t_lrat = time.time() - t1
    lrat_text = "\n".join(lrat_lines) + "\n"
    t2 = time.time()
    chk = verify_pure_rup_lrat_independent(cnf_text, lrat_text)
    t_chk = time.time() - t2
    t3 = time.time()
    nv_s, cls_s, s_vars = build_gp_cnf(n, 2, T_ub, True, True)
    cnf_s = f"p cnf {nv_s} {len(cls_s)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls_s) + "\n"
    with tempfile.TemporaryDirectory(prefix=f"gp_sat_{n}_") as td:
        cnf_p = Path(td) / "inst.cnf"
        cnf_p.write_text(cnf_s)
        rs = subprocess.run([solver_bin, "-q", str(cnf_p)], capture_output=True, text=True, timeout=60)
    t_sat = time.time() - t3
    assert rs.returncode == 10
    pos = {int(tok) for ln in rs.stdout.splitlines() if ln.startswith("v ") for tok in ln[2:].split() if int(tok) > 0}
    seeds = [[v for v in range(2 * n) if s_vars[t][v] in pos][0] for t in range(1, T_ub + 1)]
    ok, sizes = verify_witness_cleanroom(n, 2, seeds)
    loss, bcnt = compute_exact_loss(n, 2, seeds)
    assert ok and bcnt == 2 * n and loss == 2 * T_ub - n
    return {
        "n": n, "N": 2 * n, "b2_exact": T_ub, "T_unsat": T_lb, "solver": solver_kind,
        "vars": nv, "clauses": len(cls),
        "t_solve_s": round(t_solve, 3), "t_lrat_emit_s": round(t_lrat, 3), "t_lrat_check_s": round(t_chk, 3),
        "add_steps": chk["add_steps"], "del_steps": chk["del_steps"], "rat_steps": chk["rat_steps"],
        "lrat_verified": chk["verified"],
        "cnf_sha256": hashlib.sha256(cnf_text.encode("ascii")).hexdigest(),
        "lrat_sha256": hashlib.sha256(lrat_text.encode("ascii")).hexdigest(),
        "T_sat": T_ub, "t_sat_s": round(t_sat, 3), "seeds": seeds,
        "burned_trajectory": sizes, "exact_loss": loss, "cleanroom_ok": ok,
    }


if __name__ == "__main__":
    kissat = shutil.which("kissat")
    cadical = shutil.which("cadical")
    solver_bin, solver_kind = (kissat, "kissat") if kissat else (cadical, "cadical")
    ns = [int(x) for x in sys.argv[1:]] if len(sys.argv) > 1 else [14, 15, 16, 17, 18]
    print(json.dumps([certify_one_n(n, solver_bin, solver_kind) for n in ns], indent=2))
