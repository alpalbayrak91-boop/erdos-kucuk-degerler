#!/usr/bin/env python3
"""SAT solver probe for alp-bulut and hub_sandbox_python (Kissat primary, CaDiCaL fallback)."""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any

SAT_CNF = """c Small SAT smoke test (3 vars, 4 clauses)
p cnf 3 4
1 2 0
-1 3 0
-2 3 0
-3 1 0
"""

UNSAT_CNF = """c Small UNSAT smoke test (PHP(3,2): 3 pigeons, 2 holes)
p cnf 6 9
1 2 0
3 4 0
5 6 0
-1 -3 0
-1 -5 0
-3 -5 0
-2 -4 0
-2 -6 0
-4 -6 0
"""


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def locate_solver(preferred: str = "kissat") -> tuple[str | None, str | None]:
    """Return (solver_name, binary_path), falling back from kissat to cadical if needed."""
    order = ("kissat", "cadical") if preferred == "kissat" else ("cadical", "kissat")
    extra_candidates = {
        "kissat": ["/usr/local/bin/kissat", "/usr/bin/kissat", str(Path.home() / ".local/bin/kissat")],
        "cadical": ["/usr/bin/cadical", "/usr/local/bin/cadical"],
    }
    for name in order:
        found = shutil.which(name)
        if found and os.access(found, os.X_OK):
            return name, found
        for cand in extra_candidates[name]:
            if os.path.isfile(cand) and os.access(cand, os.X_OK):
                return name, cand
    return None, None


def probe_binary(name: str, binary_path: str) -> dict[str, Any]:
    ver_proc = subprocess.run([binary_path, "--version"], capture_output=True, text=True, check=False)
    with tempfile.TemporaryDirectory() as tmpdir:
        sat_file = os.path.join(tmpdir, "smoke_sat.cnf")
        unsat_file = os.path.join(tmpdir, "smoke_unsat.cnf")
        with open(sat_file, "w", encoding="utf-8") as f:
            f.write(SAT_CNF)
        with open(unsat_file, "w", encoding="utf-8") as f:
            f.write(UNSAT_CNF)
        sat_proc = subprocess.run([binary_path, "-q", sat_file], capture_output=True, text=True, check=False)
        unsat_proc = subprocess.run([binary_path, "-q", unsat_file], capture_output=True, text=True, check=False)
    return {
        "solver": name,
        "binary_path": binary_path,
        "size_bytes": os.path.getsize(binary_path),
        "sha256": sha256_file(binary_path),
        "version": ver_proc.stdout.strip(),
        "version_rc": ver_proc.returncode,
        "sat_rc": sat_proc.returncode,
        "sat_stdout": sat_proc.stdout.strip(),
        "unsat_rc": unsat_proc.returncode,
        "unsat_stdout": unsat_proc.stdout.strip(),
        "ok": (
            ver_proc.returncode == 0
            and sat_proc.returncode == 10
            and "s SATISFIABLE" in sat_proc.stdout
            and unsat_proc.returncode == 20
            and "s UNSATISFIABLE" in unsat_proc.stdout
        ),
    }


def main() -> int:
    selected_name, selected_path = locate_solver("kissat")
    report: dict[str, Any] = {
        "selected_solver": selected_name,
        "selected_path": selected_path,
        "fallback_used": selected_name != "kissat",
        "solvers": {},
    }
    for name in ("kissat", "cadical"):
        _, bpath = locate_solver(name)
        if bpath and os.path.basename(bpath).startswith(name):
            report["solvers"][name] = probe_binary(name, bpath)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if (selected_name and report["solvers"].get(selected_name, {}).get("ok")) else 1


if __name__ == "__main__":
    raise SystemExit(main())
