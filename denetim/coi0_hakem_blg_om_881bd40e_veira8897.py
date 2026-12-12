#!/usr/bin/env python3
"""COI=0 Independent Cross-Audit and t_2 Discovery Script for BLG-OM-881BD40E.

Package: KOMUTAN-HAKEM-BLG-OM-881BD40E | Account: veira8897 | Date: 2026-12-12
Zero ast.Assert, zero chr(36) bytes, python3 -O safe.
"""

import ast
import hashlib
import itertools
import json
import shutil
import subprocess
import time
from pathlib import Path

EXACT_B2 = [
    ("p3xc9_t7", 3, 9, 7, 8),
    ("p4xc3_t4", 4, 3, 4, 5),
    ("p4xc4_t5", 4, 4, 5, 6),
    ("p4xc5_t6", 4, 5, 6, 7),
    ("p4xc6_t6", 4, 6, 6, 7),
    ("p4xc7_t7", 4, 7, 7, 8),
    ("p4xc8_t7", 4, 8, 7, 8),
]

T2_WITNESSES = [
    ("P_3xC_9", 3, 9, 8, 7, [(0, 0), (1, 3), (1, 8), (2, 1), (0, 6), (1, 5), (2, 5)]),
    ("P_4xC_3", 4, 3, 5, 4, [(1, 0), (2, 1), (3, 2), (0, 2)]),
    ("P_4xC_4", 4, 4, 6, 4, [(1, 0), (2, 1), (3, 2), (0, 3)]),
    ("P_4xC_5", 4, 5, 7, 5, [(1, 0), (1, 2), (3, 4), (2, 3), (0, 2)]),
    ("P_4xC_6", 4, 6, 7, 6, [(1, 0), (0, 3), (1, 2), (2, 4), (3, 5), (3, 1)]),
    ("P_4xC_7", 4, 7, 8, 6, [(1, 0), (1, 2), (3, 1), (0, 6), (2, 4), (0, 4)]),
    ("P_4xC_8", 4, 8, 8, 7, [(1, 0), (2, 1), (1, 6), (3, 2), (0, 5), (0, 3), (3, 4)]),
]


def find_workspace_root() -> Path:
    for cand in [Path.cwd(), Path("/workspace"), Path("/home/alp/agent-hub/projects")]:
        if (cand / "data/certs_b2_cyl_p3_p4_20261209").exists():
            return cand
    return Path.cwd()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def cyl_adj(m: int, n: int):
    g = []
    for r in range(m):
        for c in range(n):
            nb = set()
            if r > 0:
                nb.add((r - 1) * n + c)
            if r + 1 < m:
                nb.add((r + 1) * n + c)
            nb.add(r * n + (c - 1) % n)
            nb.add(r * n + (c + 1) % n)
            g.append(sorted(nb))
    return g


def simulate_pass_allowed(m: int, n: int, T: int, sources):
    V = m * n
    g = cyl_adj(m, n)
    b = [False] * V
    hist = [0]
    for t in range(1, T + 1):
        nxt = list(b)
        for v in range(V):
            if not b[v] and sum(1 for u in g[v] if b[u]) >= 2:
                nxt[v] = True
        if t - 1 < len(sources) and sources[t - 1] is not None:
            r, c = sources[t - 1]
            if not (0 <= r < m and 0 <= c < n):
                raise ValueError(f"Invalid coord {(r, c)} for {m}x{n}")
            nxt[r * n + c] = True
        b = nxt
        hist.append(sum(b))
    return hist


def parse_cnf(path: Path):
    nv, nc, cls = 0, 0, []
    with path.open("r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p cnf"):
                parts = s.split()
                nv, nc = int(parts[2]), int(parts[3])
                continue
            lits = [int(x) for x in s.split()]
            if lits and lits[-1] == 0:
                lits.pop()
            cls.append(tuple(lits))
    if len(cls) != nc:
        raise ValueError(f"Clause count mismatch in {path}")
    return nv, nc, cls


def verify_lrat_pure_rup(cnf_path: Path, lrat_path: Path):
    t0 = time.monotonic()
    nv, nc, cls = parse_cnf(cnf_path)
    db = {i + 1: cls[i] for i in range(nc)}
    derived = 0
    rat_hints = 0
    empty_derived = False
    with lrat_path.open("r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            toks = s.split()
            if len(toks) >= 2 and toks[1] == "d":
                for tok in toks[2:]:
                    cid = int(tok)
                    if cid == 0:
                        break
                    db.pop(cid, None)
                continue
            cid = int(toks[0])
            idx = 1
            lits = []
            while toks[idx] != "0":
                lits.append(int(toks[idx]))
                idx += 1
            idx += 1
            hints = []
            while idx < len(toks) and toks[idx] != "0":
                h = int(toks[idx])
                if h < 0:
                    rat_hints += 1
                hints.append(h)
                idx += 1
            if rat_hints != 0:
                raise ValueError(f"Non-zero RAT hint at {cid}")
            assigned = {-lit: True for lit in lits}
            conflict = False
            for h in hints:
                cl = db.get(h)
                if cl is None:
                    raise ValueError(f"Missing hint {h} at {cid}")
                sat = False
                undef = []
                for lit in cl:
                    if assigned.get(lit, False):
                        sat = True
                        break
                    if not assigned.get(-lit, False):
                        undef.append(lit)
                if sat:
                    continue
                if len(undef) == 0:
                    conflict = True
                    break
                if len(undef) == 1:
                    assigned[undef[0]] = True
                else:
                    raise ValueError(f"Non-unit hint {h} at {cid}")
            if not conflict:
                raise ValueError(f"RUP failed at {cid}")
            db[cid] = tuple(lits)
            derived += 1
            if len(lits) == 0:
                empty_derived = True
                break
    if not empty_derived:
        raise ValueError(f"Empty clause not derived in {lrat_path}")
    return {"nv": nv, "nc": nc, "derived": derived, "rat_hints": rat_hints, "dt_sec": round(time.monotonic() - t0, 3)}


def build_pass_allowed_cnf(m: int, n: int, T: int, k_sources: int, symbreak: bool):
    V = m * n
    def B(v, t): return t * V + v + 1
    def S(v, t): return (T + 1) * V + (t - 1) * V + v + 1
    nxt = (T + 1) * V + k_sources * V + 1
    cls = []
    for v in range(V):
        cls.append((-B(v, 0),))
        cls.append((B(v, T),))
    for t in range(1, k_sources + 1):
        sv = [S(v, t) for v in range(V)]
        aux = [nxt + i for i in range(V - 1)]
        nxt += V - 1
        cls.append((-sv[0], aux[0]))
        for i in range(1, V - 1):
            cls.append((-aux[i - 1], aux[i]))
            cls.append((-sv[i], -aux[i - 1]))
            cls.append((-sv[i], aux[i]))
        cls.append((-sv[V - 1], -aux[V - 2]))
    g = cyl_adj(m, n)
    for t in range(1, T + 1):
        for v in range(V):
            bt, bp = B(v, t), B(v, t - 1)
            cls.append((-bp, bt))
            nb = g[v]
            for u1, u2 in itertools.combinations(nb, 2):
                cls.append((-B(u1, t - 1), -B(u2, t - 1), bt))
            if t <= k_sources:
                sv = S(v, t)
                cls.append((-sv, bt))
                for skip in nb:
                    cls.append((-bt, bp, sv, *[B(u, t - 1) for u in nb if u != skip]))
            else:
                for skip in nb:
                    cls.append((-bt, bp, *[B(u, t - 1) for u in nb if u != skip]))
    if symbreak and k_sources >= 1:
        for r in range(m):
            for c in range(n):
                if c != 0 or 2 * r >= m:
                    cls.append((-S(r * n + c, 1),))
        if k_sources >= 2:
            for r in range(m):
                for c in range(n):
                    if 2 * c > n:
                        cls.append((-S(r * n + c, 2),))
    return nxt - 1, cls


def run_sat(solver_bin: str, nv: int, cls, tag: str, timeout: int = 30):
    p = Path(f"/tmp/coi0_881bd40e_{tag}.cnf")
    with p.open("w", encoding="utf-8") as f:
        f.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.monotonic()
    res = subprocess.run([solver_bin, "-q", str(p)], capture_output=True, text=True, timeout=timeout)
    return res.returncode, round(time.monotonic() - t0, 3)


def check_hygiene(path: Path):
    src = path.read_text(encoding="utf-8")
    raw = path.read_bytes()
    tree = ast.parse(src)
    asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    dollars = raw.count(36)
    if asserts != 0 or dollars != 0:
        raise ValueError(f"Hygiene failed on {path}: asserts={asserts}, chr36={dollars}")
    return {"sha256": sha256_file(path), "bytes": len(raw), "ast_assert": asserts, "chr36": dollars}


def main():
    root = find_workspace_root()
    cert_dir = root / "data/certs_b2_cyl_p3_p4_20261209"
    kissat = shutil.which("kissat") or "/usr/local/bin/kissat"
    cadical = shutil.which("cadical") or "/usr/bin/cadical"
    report = {
        "self_hygiene": check_hygiene(Path(__file__)),
        "lean_symbreak_sha256": sha256_file(root / "formal/CylinderB2SymmetrySoundness20261212.lean"),
        "b2_lrat_and_kissat": [],
        "t2_exact_dual_solver": [],
    }
    for tag, m, n, T_un, b2 in EXACT_B2:
        lrat_res = verify_lrat_pure_rup(cert_dir / f"{tag}.cnf", cert_dir / f"{tag}.lrat")
        use_sb = tag in ("p3xc9_t7", "p4xc7_t7", "p4xc8_t7")
        nv, cls = build_pass_allowed_cnf(m, n, T_un, T_un, symbreak=use_sb)
        rc, dt = run_sat(kissat, nv, cls, f"b2_{tag}")
        if rc != 20:
            raise RuntimeError(f"Expected UNSAT (20) for {tag}, got {rc}")
        report["b2_lrat_and_kissat"].append({
            "tag": tag, "graph": f"P_{m}xC_{n}", "b2": b2,
            "lrat_derived": lrat_res["derived"], "lrat_rat": lrat_res["rat_hints"],
            "kissat_pass_allowed_rc": rc, "kissat_dt": dt, "symbreak": use_sb,
        })
    for name, m, n, b2, t2, seq in T2_WITNESSES:
        hist = simulate_pass_allowed(m, n, b2, seq)
        if hist[-1] != m * n:
            raise RuntimeError(f"t_2 witness failed for {name}: {hist}")
        use_sb = name in ("P_3xC_9", "P_4xC_7", "P_4xC_8")
        nv, cls = build_pass_allowed_cnf(m, n, b2, t2 - 1, symbreak=use_sb)
        rc_k, dt_k = run_sat(kissat, nv, cls, f"t2k_{name}")
        rc_c, dt_c = run_sat(cadical, nv, cls, f"t2c_{name}")
        if rc_k != 20 or rc_c != 20:
            raise RuntimeError(f"t_2 LB failed for {name}: kissat={rc_k}, cadical={rc_c}")
        report["t2_exact_dual_solver"].append({
            "graph": name, "b2": b2, "t2": t2, "gap_b2_minus_t2": b2 - t2,
            "witness_burned_final": hist[-1], "witness_burned_prev": hist[-2],
            "kissat_lb_rc": rc_k, "kissat_dt": dt_k,
            "cadical_lb_rc": rc_c, "cadical_dt": dt_c,
            "symbreak": use_sb,
        })
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
