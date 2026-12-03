#!/usr/bin/env python3
"""Reproducible verifier for IS-GUNDEM-02 (SAAT-mahokardas1-202612030250): 5 upstream formal-conjectures proofs."""
from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

BASE = pathlib.Path("/home/alp/agent-hub/projects/formal/fc_gundem02_20261203")
KAPI = pathlib.Path("/home/alp/dunyalab/tools/alplab_lean_kapisi.py")

TARGETS = [
    ("ErdosProblems/311.lean:delta_ge_inv_lcm", "Erdos311DeltaGeInvLcm.lean"),
    ("ErdosProblems/780.lean:erdos_780.variants.sharp", "Erdos780VariantsSharp.lean"),
    ("ErdosProblems/929.lean:erdos_929.variants.trivial_upper", "Erdos929TrivialUpper.lean"),
    ("ErdosProblems/945.lean:erdos_945.variants.equivalence", "Erdos945Equivalence.lean"),
    ("ErdosProblems/1182.lean:erdos_1182.variants.ramsey_ge", "Erdos1182RamseyGe.lean"),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    results = []
    all_ok = True
    for upstream, fname in TARGETS:
        fpath = BASE / fname
        data = fpath.read_bytes()
        sha = hashlib.sha256(data).hexdigest()
        if b"\x24" in data:
            results.append({"file": fname, "upstream": upstream, "ok": False, "error": "chr36_found"})
            all_ok = False
            continue
        proc = subprocess.run(
            [sys.executable, str(KAPI), "denetle", "--upstream", upstream, "--aday", str(fpath), "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        parsed = json.loads(proc.stdout) if proc.stdout.strip().startswith("{") else {"raw": proc.stdout}
        axioms = parsed.get("aksiyomlar", {})
        axioms_ok = bool(axioms) and all(set(v).issubset(ALLOWED_AXIOMS) for v in axioms.values())
        ok = proc.returncode == 0 and parsed.get("hukum") == "GECTI" and axioms_ok
        if not ok:
            all_ok = False
        results.append({
            "file": str(fpath),
            "upstream": upstream,
            "bytes": len(data),
            "sha256": sha,
            "exit_code": proc.returncode,
            "hukum": parsed.get("hukum"),
            "durum": parsed.get("durum"),
            "ortam": parsed.get("ortam"),
            "sure_sn": parsed.get("sure_sn"),
            "aksiyomlar": axioms,
            "notlar": parsed.get("notlar"),
            "ok": ok,
        })
    summary = {"passed": sum(1 for r in results if r["ok"]), "total": len(results), "results": results}
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
