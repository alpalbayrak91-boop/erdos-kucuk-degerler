#!/usr/bin/env python3
"""AlpLab KONU-4-ONCU-ARGE-VITRIN | Date: 2026-12-12 | Account: fsporkulubu9@gmail.com
S_9-symmetry-broken DIMACS CNF generator and CaDiCaL + drat-trim Pure-RUP LRAT (RAT=0) builder
extending 2-neighbor bootstrap burning UNSAT certification on O_4 = KG(9, 4) to T = 7 (b_2(O_4) >= 8).
Hygiene: stdlib-only, zero ast.Assert (python3 -O safe), zero ASCII-36 bytes.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict

BASE_DIR = Path("/home/alp/agent-hub/projects/b2_o4_20261211")
CERT_DIR = BASE_DIR / "certs"
sys.path.insert(0, str(BASE_DIR))
import o4_s9_lrat_generator as base_gen


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def build_o4_t7_s9_cnf() -> tuple[int, list[list[int]]]:
    return base_gen.build_o4_s9_cnf(7)


def generate_t7_lrat() -> Dict[str, object]:
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    tag = "o4_t7_s9_monolithic_20261212"
    cnf_path = CERT_DIR / f"{tag}.cnf"
    lrat_path = CERT_DIR / f"{tag}.lrat"
    drat_path = Path(f"/tmp/{tag}_gen.drat")
    nvars, clauses = build_o4_t7_s9_cnf()
    txt = "".join([f"p cnf {nvars} {len(clauses)}\n"] + [" ".join(map(str, cl)) + " 0\n" for cl in clauses])
    cnf_path.write_text(txt, encoding="utf-8")
    t0 = time.time()
    if not lrat_path.exists():
        r1 = subprocess.run(["cadical", "--plain", "--no-binary", str(cnf_path), str(drat_path)], capture_output=True, text=True)
        _require(r1.returncode == 20, f"{tag}: expected UNSAT rc=20, got {r1.returncode}")
        r2 = subprocess.run(["/home/alp/.local/bin/drat-trim", str(cnf_path), str(drat_path), "-L", str(lrat_path)], capture_output=True, text=True)
        drat_path.unlink(missing_ok=True)
        _require(r2.returncode == 0, f"{tag}: drat-trim failed rc={r2.returncode}")
    dt = round(time.time() - t0, 4)
    return {
        "tag": tag,
        "T_unsat": 7,
        "vars": nvars,
        "clauses": len(clauses),
        "solve_or_check_sec": dt,
        "cnf_bytes": cnf_path.stat().st_size,
        "lrat_bytes": lrat_path.stat().st_size,
        "cnf_sha256": hashlib.sha256(cnf_path.read_bytes()).hexdigest(),
        "lrat_sha256": hashlib.sha256(lrat_path.read_bytes()).hexdigest(),
    }


if __name__ == "__main__":
    print(json.dumps(generate_t7_lrat(), indent=2))
