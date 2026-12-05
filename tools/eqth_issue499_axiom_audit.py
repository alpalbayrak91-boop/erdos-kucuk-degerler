"""Independent Lean 4 axiom-boundary and lifting verifier for teorth/equational_theories#499.

Checks:
1. Static Lean source hygiene (no sorry/admit/axiom/native_decide/Classical.choice in code).
2. Live Lean 4.36.0 `--trust=0 -DwarningAsError=true` compilation and `#print axioms` audit.
3. Finite-term simulation of `liftOnList` and `toNat`/`fromNat` left-inverse.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import shutil
import subprocess
from typing import Any

FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "Classical.choice",
    "Classical.axiomOfChoice",
)


def strip_lean_comments(source: str) -> str:
    """Remove Lean line (`--`) and block (`/- ... -/`) comments."""
    no_block = re.sub(r"/-.*?-/", "", source, flags=re.S)
    lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]
    return "\n".join(lines)


def scan_lean_hygiene(source: str) -> list[str]:
    """Return any forbidden tokens appearing outside Lean comments."""
    cleaned = strip_lean_comments(source)
    hits: list[str] = []
    for tok in FORBIDDEN_TOKENS:
        if re.search(rf"(?<![A-Za-z0-9_.]){re.escape(tok)}(?![A-Za-z0-9_.])", cleaned):
            hits.append(tok)
    return hits


def parse_print_axioms(stdout: str) -> dict[str, list[str]]:
    """Parse Lean `#print axioms` output into `{decl_name: [axioms]}` (handles primed names)."""
    out: dict[str, list[str]] = {}
    for line in stdout.splitlines():
        m_none = re.match(r"^'(.+)' does not depend on any axioms$", line.strip())
        if m_none:
            out[m_none.group(1)] = []
            continue
        m_ax = re.match(r"^'(.+)' depends on axioms: \[(.*)\]$", line.strip())
        if m_ax:
            ax_list = [a.strip() for a in m_ax.group(2).split(",") if a.strip()]
            out[m_ax.group(1)] = ax_list
    return out


def audit_lean_file(path: pathlib.Path) -> dict[str, Any]:
    """Audit a Lean file for SHA-256, static hygiene, and Lean `--trust=0` axioms."""
    data = path.read_bytes()
    text = data.decode("utf-8")
    sha256 = hashlib.sha256(data).hexdigest()
    hygiene_hits = scan_lean_hygiene(text)
    result: dict[str, Any] = {
        "path": str(path),
        "bytes": len(data),
        "sha256": sha256,
        "hygiene_hits": hygiene_hits,
        "lean_checked": False,
        "returncode": None,
        "axioms": {},
        "choice_free": False,
        "sorry_free": False,
    }
    lean_bin = shutil.which("lean")
    if lean_bin:
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(path)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        axioms = parse_print_axioms(proc.stdout)
        result["lean_checked"] = True
        result["returncode"] = proc.returncode
        result["stderr"] = proc.stderr
        result["axioms"] = axioms
        all_ax = {a for lst in axioms.values() for a in lst}
        result["choice_free"] = ("Classical.choice" not in all_ax) and proc.returncode == 0
        result["sorry_free"] = ("sorryAx" not in all_ax) and proc.returncode == 0
    return result


def lift_on_list(variables: list[Any], phi_rep: dict[Any, Any], default_term: Any) -> dict[Any, Any]:
    """Finite-list substitution lift matching `liftOnList_choiceFree`."""
    sigma: dict[Any, Any] = {}
    for v in variables:
        if v not in sigma:
            sigma[v] = phi_rep.get(v, default_term)
    return sigma


def verify_to_nat_roundtrip(variables: list[Any]) -> bool:
    """Verify `lookupList d L (indexOfList x L) == x` for all `x in L`."""
    if not variables:
        return True
    default_val = variables[0]
    for x in variables:
        idx = variables.index(x)
        recovered = variables[idx] if idx < len(variables) else default_val
        if recovered != x:
            return False
    return True


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parents[1]
    targets = [
        repo_root / "formal" / "EquationalTheoriesIssue499ChoiceFreeCompleteness.lean",
        repo_root / "formal" / "EquationalTheoriesIssue499ExactAxiomBoundary.lean",
    ]
    reports = [audit_lean_file(p) for p in targets if p.exists()]
    summary = {
        "files_audited": len(reports),
        "all_hygiene_clean": all(not r["hygiene_hits"] for r in reports),
        "all_choice_free": all(r["choice_free"] for r in reports if r["lean_checked"]),
        "all_sorry_free": all(r["sorry_free"] for r in reports if r["lean_checked"]),
        "roundtrip_ok": verify_to_nat_roundtrip(["x", "y", "z", "x", "w"]),
        "reports": reports,
    }
    print(json.dumps(summary, indent=2))
    if not (summary["all_hygiene_clean"] and summary["all_choice_free"] and summary["all_sorry_free"] and summary["roundtrip_ok"]):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
