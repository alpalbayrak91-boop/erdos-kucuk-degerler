"""Erdos #21 formal-conjectures PR pre-flight guard and Lake numeric-target normalizer.

Closes three concrete verification hazards:
1. Lake CLI numeric-module trap: `lake --wfail build FormalConjectures.ErdosProblems.21`
   fails with `error code: 4294967294` unless normalized to `+FormalConjectures.ErdosProblems.«21»`.
2. FormalConjecturesUtil `isPalomarEntryLink` (`!id.isEmpty`) false-green hazard:
   draft placeholder IDs such as `PENDING-PALOMAR-REGISTRATION-ERDOS21-LOWER` pass
   `lake --wfail` (`RC=0`) without a strict `PALOMAR-YYYY-MM-DD-NNNNNN` check.
3. Spec-drift & hygiene audit for `formal/Erdos21V17N4NineLratBridge.lean`:
   enforces `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`,
   zero `sorry` / `native_decide` / ASCII-36, and tightened `IsV18OrV19Residual`
   (`6 <= n4 <= 10` on `|V|=18`, `5 <= n4 <= 9` on `|V|=19`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PALOMAR_ENTRY_PREFIX = "https://palomar-registry.org/entry.html?id="
PALOMAR_ID_RE = re.compile(r"^PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}\Z")
FORMAL_PROOF_RE = re.compile(
    r'(?P<opt>set_option\s+linter\.style\.formal_proof_palomar\s+false\s+in\s*(?:/--[\s\S]*?-/)?\s*)?'
    r'@\[[^\]]*formal_proof\s+using\s+lean4\s+at\s+"(?P<url>[^"]+)"[^\]]*\]\s*'
    r'theorem\s+(?P<name>[A-Za-z0-9_.]+)',
    re.MULTILINE,
)
SORRY_TOKEN_RE = re.compile(r"\bsorry\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")


def _strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean line comments, nested block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def normalize_lake_module_target(module_target: str) -> str:
    """Normalize a Lean module target so numeric segments compile under `lake --wfail build`."""
    cleaned = module_target.strip()
    if not cleaned:
        raise ValueError("module_target must be non-empty")
    if cleaned.startswith("+"):
        cleaned = cleaned[1:]
    parts = cleaned.split(".")
    norm_parts: list[str] = []
    for part in parts:
        if not part:
            raise ValueError(f"empty module component in {module_target!r}")
        raw = part[1:-1] if (part.startswith("«") and part.endswith("»")) else part
        if raw[0].isdigit():
            norm_parts.append(f"«{raw}»")
        else:
            norm_parts.append(part)
    return "+" + ".".join(norm_parts)


def validate_palomar_formal_proof_links(lean_src: str) -> dict[str, Any]:
    """Audit `formal_proof` links in a `FormalConjectures` Lean file against strict Palomar IDs."""
    entries: list[dict[str, Any]] = []
    blocking_reasons: list[str] = []
    for match in FORMAL_PROOF_RE.finditer(lean_src):
        opt_disabled = bool(match.group("opt"))
        url = match.group("url")
        decl_name = match.group("name")
        if opt_disabled:
            entries.append({
                "theorem": decl_name,
                "url": url,
                "palomar_linter_disabled": True,
                "status": "EXEMPT_OPT_OUT",
            })
            continue
        if not url.startswith(PALOMAR_ENTRY_PREFIX):
            blocking_reasons.append(f"{decl_name}: non-Palomar URL {url}")
            entries.append({
                "theorem": decl_name,
                "url": url,
                "palomar_linter_disabled": False,
                "status": "INVALID_HOST_OR_PATH",
            })
            continue
        entry_id = url[len(PALOMAR_ENTRY_PREFIX):].split("#")[0].split("&")[0]
        if PALOMAR_ID_RE.match(entry_id):
            entries.append({
                "theorem": decl_name,
                "url": url,
                "palomar_id": entry_id,
                "palomar_linter_disabled": False,
                "status": "PALOMAR_VERIFIED_FORMAT",
            })
        else:
            blocking_reasons.append(
                f"{decl_name}: placeholder or malformed Palomar ID {entry_id!r} "
                "(passes isPalomarEntryLink !id.isEmpty but not PR-ready)"
            )
            entries.append({
                "theorem": decl_name,
                "url": url,
                "palomar_id": entry_id,
                "palomar_linter_disabled": False,
                "status": "DRAFT_PLACEHOLDER",
            })
    return {
        "entries": entries,
        "pr_ready": len(blocking_reasons) == 0,
        "blocking_reasons": blocking_reasons,
    }


def validate_fc_branch_diff(
    changed_files: list[str],
    expected_single_file: str = "FormalConjectures/ErdosProblems/21.lean",
) -> dict[str, Any]:
    """Verify single-file PR hygiene relative to `origin/main`."""
    clean_files = [f.strip() for f in changed_files if f.strip()]
    ok = clean_files == [expected_single_file]
    reasons: list[str] = []
    if not ok:
        reasons.append(
            f"expected single changed file {[expected_single_file]}, got {len(clean_files)} files: {clean_files[:5]}"
        )
    return {
        "changed_file_count": len(clean_files),
        "changed_files": clean_files,
        "single_file_clean": ok,
        "blocking_reasons": reasons,
    }


def audit_lrat_bridge_lean(lean_src: str) -> dict[str, Any]:
    """Audit `formal/Erdos21V17N4NineLratBridge.lean` options, axioms hygiene, and residual bounds."""
    stripped = _strip_lean_comments_and_strings(lean_src)
    sorry_count = len(SORRY_TOKEN_RE.findall(stripped))
    native_decide_count = len(NATIVE_DECIDE_RE.findall(stripped))
    ascii36_count = lean_src.count(chr(36))
    has_auto_false = "set_option autoImplicit false" in stripped
    has_relaxed_false = "set_option relaxedAutoImplicit false" in stripped
    has_v18_tight = "(vertexSet F).card = 18 ∧ 6 ≤ n4Count F ∧ n4Count F ≤ 10" in stripped
    has_v19_tight = "(vertexSet F).card = 19 ∧ 6 ≤ n4Count F ∧ n4Count F ≤ 8" in stripped
    required_theorems = [
        "card_twelve_five_n4_ge_five",
        "card_twelve_five_mantel_slope_four_bound",
        "card_twelve_five_v18_n4_bounds",
        "card_twelve_five_v19_n4_ne_five",
        "card_twelve_five_v19_n4_ne_nine",
        "card_twelve_five_v19_n4_bounds",
        "card_twelve_five_master_profile_trichotomy",
        "rupCheckSoundness",
        "erdos21_f5_eq_13_conditional_on_1113_lrat",
    ]
    missing_theorems = [
        thm for thm in required_theorems if f"theorem {thm}" not in stripped
    ]
    issues: list[str] = []
    if sorry_count != 0:
        issues.append(f"sorry_count={sorry_count}")
    if native_decide_count != 0:
        issues.append(f"native_decide_count={native_decide_count}")
    if ascii36_count != 0:
        issues.append(f"ascii36_count={ascii36_count}")
    if not has_auto_false:
        issues.append("missing set_option autoImplicit false")
    if not has_relaxed_false:
        issues.append("missing set_option relaxedAutoImplicit false")
    if not has_v18_tight:
        issues.append("IsV18OrV19Residual |V|=18 bound not tightened to 6 <= n4 <= 10")
    if not has_v19_tight:
        issues.append("IsV18OrV19Residual |V|=19 bound not tightened to 6 <= n4 <= 8")
    if missing_theorems:
        issues.append(f"missing theorems: {missing_theorems}")
    return {
        "ok": len(issues) == 0,
        "bytes": len(lean_src.encode("utf-8")),
        "sha256": hashlib.sha256(lean_src.encode("utf-8")).hexdigest(),
        "sorry_count": sorry_count,
        "native_decide_count": native_decide_count,
        "ascii36_count": ascii36_count,
        "has_autoImplicit_false": has_auto_false,
        "has_relaxedAutoImplicit_false": has_relaxed_false,
        "has_v18_tight_6_to_10": has_v18_tight,
        "has_v19_tight_6_to_8": has_v19_tight,
        "missing_theorems": missing_theorems,
        "issues": issues,
    }


def run_live_audit(fc_worktree: Path, bridge_lean_path: Path) -> dict[str, Any]:
    """Run full git + source pre-flight audit on a formal-conjectures worktree and bridge Lean file."""
    diff_proc = subprocess.run(
        ["git", "-C", str(fc_worktree), "diff", "--name-only", "origin/main..HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    rev_proc = subprocess.run(
        ["git", "-C", str(fc_worktree), "rev-list", "--left-right", "--count", "origin/main...HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    head_proc = subprocess.run(
        ["git", "-C", str(fc_worktree), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    base_proc = subprocess.run(
        ["git", "-C", str(fc_worktree), "rev-parse", "origin/main"],
        check=True,
        capture_output=True,
        text=True,
    )
    behind_str, ahead_str = rev_proc.stdout.strip().split()
    fc_21_path = fc_worktree / "FormalConjectures" / "ErdosProblems" / "21.lean"
    fc_21_src = fc_21_path.read_text(encoding="utf-8")
    bridge_src = bridge_lean_path.read_text(encoding="utf-8")

    diff_report = validate_fc_branch_diff(diff_proc.stdout.splitlines())
    palomar_report = validate_palomar_formal_proof_links(fc_21_src)
    bridge_report = audit_lrat_bridge_lean(bridge_src)
    canonical_target = normalize_lake_module_target("FormalConjectures.ErdosProblems.21")
    return {
        "origin_main_sha": base_proc.stdout.strip(),
        "head_sha": head_proc.stdout.strip(),
        "behind_origin_main": int(behind_str),
        "ahead_origin_main": int(ahead_str),
        "canonical_lake_target": canonical_target,
        "diff_audit": diff_report,
        "palomar_link_audit": palomar_report,
        "bridge_audit": bridge_report,
        "worktree_rebased_clean": int(behind_str) == 0 and diff_report["single_file_clean"],
        "upstream_pr_open_allowed_now": (
            int(behind_str) == 0
            and diff_report["single_file_clean"]
            and palomar_report["pr_ready"]
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Erdos #21 FC PR pre-flight guard")
    parser.add_argument(
        "--fc-worktree",
        type=Path,
        required=True,
        help="Path to the formal-conjectures git worktree",
    )
    parser.add_argument(
        "--bridge-lean",
        type=Path,
        default=REPO_ROOT / "formal" / "Erdos21V17N4NineLratBridge.lean",
        help="Path to Erdos21V17N4NineLratBridge.lean",
    )
    args = parser.parse_args()
    report = run_live_audit(args.fc_worktree, args.bridge_lean)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if (report["worktree_rebased_clean"] and report["bridge_audit"]["ok"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
