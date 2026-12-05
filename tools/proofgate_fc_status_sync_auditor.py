#!/usr/bin/env python3
"""ProofGate Status-Sync Meta-Auditor for google-deepmind/formal-conjectures.

Implements the Python counterpart of `formal/ProofGateFCStatusSyncSoundness.lean`
and diagnoses upstream status-sync discrepancies such as Issue #9288
(Erdos Problem 1042: repo=formally solved vs erdosproblems.com=solved).

Key capabilities:
  1. Per-theorem parsing of multi-line `@[category research ...]` blocks and
     `formal_proof using ... at "..."` links (fixing both the missing multi-line
     matching and the file-level `has_formal_proof` tainting bug in upstream
     `scripts/check_erdos_status.py`).
  2. Per-theorem `sorry` vs inline-proof detection on each theorem body.
  3. Deterministic `audit_status_sync` verdict function matching Lean 4
     `ProofGateFCStatusSync.auditStatusSync`.
  4. Side-by-side reproduction of legacy upstream `check_erdos_status.py`
     behavior to prove false-positive vs true-mismatch root causes.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import List, Optional


# Multiline-aware attribute block immediately preceding a theorem declaration.
ATTR_AND_THEOREM_RE = re.compile(
    r"@\[(?P<attrs>[^\]]*)\]\s*\n"
    r"theorem\s+(?P<full_name>erdos_(?P<number>\d+)(?P<suffix>[\w.]*))",
    re.MULTILINE,
)

# Extract `category research (open|solved)` from inside an attribute block.
CATEGORY_IN_ATTR_RE = re.compile(r"category\s+research\s+(open|solved)\b")

# Extract `formal_proof using <sys> at "<url>"` from inside an attribute block.
FORMAL_PROOF_IN_ATTR_RE = re.compile(
    r'formal_proof\s+using\s+(?P<system>formal_conjectures|lean4|other_system)\s+at\s+"(?P<url>[^"]+)"',
    re.DOTALL,
)

# Legacy upstream regex from google-deepmind/formal-conjectures/scripts/check_erdos_status.py
# (blob 500303cb00faf75faa7bc9c6158b362053fc8e9d): single-line `.*` without DOTALL.
LEGACY_CATEGORY_THEN_THEOREM_RE = re.compile(
    r"@\[category research (open|solved).*\]\s*\n"
    r"theorem erdos_(\d+)([\w.]*)\s",
    re.MULTILINE,
)

LEGACY_FORMAL_PROOF_RE = re.compile(
    r"formal_proof using (formal_conjectures|lean4|other_system) at",
    re.MULTILINE,
)

SORRY_TOKEN_RE = re.compile(r"\bsorry\b")


@dataclass(frozen=True)
class TheoremAudit:
    name: str
    problem_number: str
    suffix: str
    is_variant: bool
    base_status: str  # "open" | "solved"
    has_formal_proof_attr: bool
    formal_proof_system: Optional[str]
    formal_proof_url: Optional[str]
    has_palomar_link: bool
    has_sorry: bool
    has_inline_proof: bool
    effective_status: str  # "open" | "solved" | "formally_solved"


@dataclass(frozen=True)
class FileAuditReport:
    problem_number: str
    theorem_count: int
    main_theorem_count: int
    variant_theorem_count: int
    theorems: List[TheoremAudit]
    per_theorem_repo_status: str
    legacy_upstream_repo_status: Optional[str]
    legacy_matched_main_theorems: List[str]
    site_status: str
    per_theorem_verdict: str
    legacy_upstream_verdict: str
    false_positive_issue_9288_pattern: bool


def is_variant_suffix(suffix: str) -> bool:
    return ".variants." in suffix


def effective_theorem_status(
    base_status: str,
    has_inline_proof: bool,
    has_palomar_link: bool,
    has_sorry: bool,
) -> str:
    """Mirror of Lean `ProofGateFCStatusSync.effectiveTheoremStatus`."""
    if base_status == "open":
        return "open"
    if base_status in ("solved", "formally_solved"):
        if has_palomar_link or (has_inline_proof and not has_sorry):
            return "formally_solved"
        return "solved"
    raise ValueError(f"Unsupported base_status: {base_status!r}")


def combine_main_status(a: str, b: str) -> str:
    """Mirror of Lean `ProofGateFCStatusSync.combineMainStatus`."""
    if a == "open" or b == "open":
        return "open"
    if a == "formally_solved" and b == "formally_solved":
        return "formally_solved"
    return "solved"


def aggregate_statuses(statuses: List[str]) -> str:
    """Mirror of Lean `ProofGateFCStatusSync.aggregateStatuses`."""
    if not statuses:
        return "open"
    acc = statuses[0]
    for s in statuses[1:]:
        acc = combine_main_status(acc, s)
    return acc


def audit_status_sync(
    repo_status: str,
    has_inline_proof: bool,
    has_palomar_link: bool,
    has_sorry: bool,
    site_status: str,
) -> str:
    """Mirror of Lean `ProofGateFCStatusSync.auditStatusSync`."""
    if has_inline_proof and has_sorry:
        return "rejectInlineProofWithSorry"
    if repo_status == "formally_solved" and not has_inline_proof and not has_palomar_link:
        return "rejectFormallySolvedWithoutEvidence"
    if repo_status == "formally_solved" and has_sorry and not has_palomar_link:
        return "rejectFormallySolvedSorryNoPalomar"
    if repo_status == site_status:
        return "ok"
    if repo_status == "formally_solved" and site_status == "solved":
        return "mismatchRepoAheadOfSite"
    if repo_status == "solved" and site_status == "formally_solved":
        return "mismatchSiteAheadOfRepo"
    return "mismatchOpenVsResolved"


def _strip_lean_comments(text: str) -> str:
    """Remove Lean line comments (`-- ...`) and block comments (`/- ... -/`) for body inspection."""
    out: List[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def parse_lean_theorems(content: str, problem_number: str) -> List[TheoremAudit]:
    """Parse all `erdos_<problem_number>*` theorems with per-theorem proof backing."""
    matches = list(ATTR_AND_THEOREM_RE.finditer(content))
    audits: List[TheoremAudit] = []
    for idx, m in enumerate(matches):
        if m.group("number") != problem_number:
            continue
        attrs = m.group("attrs")
        cat_match = CATEGORY_IN_ATTR_RE.search(attrs)
        if not cat_match:
            continue
        base_status = cat_match.group(1)
        full_name = m.group("full_name")
        suffix = m.group("suffix")
        is_variant = is_variant_suffix(suffix)

        fp_match = FORMAL_PROOF_IN_ATTR_RE.search(attrs)
        has_fp_attr = fp_match is not None
        fp_system = fp_match.group("system") if fp_match else None
        fp_url = fp_match.group("url") if fp_match else None
        has_palomar = bool(fp_url and "palomar-registry.org" in fp_url)

        body_start = m.end()
        body_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(content)
        raw_body = content[body_start:body_end]
        clean_body = _strip_lean_comments(raw_body)
        has_sorry = bool(SORRY_TOKEN_RE.search(clean_body))
        has_inline_proof = (":=" in clean_body) and (not has_sorry)

        eff = effective_theorem_status(
            base_status=base_status,
            has_inline_proof=has_inline_proof,
            has_palomar_link=has_palomar,
            has_sorry=has_sorry,
        )
        audits.append(
            TheoremAudit(
                name=full_name,
                problem_number=problem_number,
                suffix=suffix,
                is_variant=is_variant,
                base_status=base_status,
                has_formal_proof_attr=has_fp_attr,
                formal_proof_system=fp_system,
                formal_proof_url=fp_url,
                has_palomar_link=has_palomar,
                has_sorry=has_sorry,
                has_inline_proof=has_inline_proof,
                effective_status=eff,
            )
        )
    return audits


def simulate_legacy_upstream(content: str, problem_number: str) -> tuple[Optional[str], List[str]]:
    """Reproduce upstream `scripts/check_erdos_status.py` scan logic faithfully."""
    has_formal_proof = bool(LEGACY_FORMAL_PROOF_RE.search(content))
    main_categories: List[str] = []
    matched_names: List[str] = []
    has_exact_main = False
    exact_main_cat: Optional[str] = None

    for m in LEGACY_CATEGORY_THEN_THEOREM_RE.finditer(content):
        if m.group(2) != problem_number:
            continue
        suffix = m.group(3)
        cat = "open" if m.group(1) == "open" else "solved"
        if cat == "solved" and has_formal_proof:
            cat = "formally_solved"
        if suffix in ("", ":"):
            has_exact_main = True
            exact_main_cat = cat
            matched_names.append(f"erdos_{problem_number}{suffix}")
        elif not is_variant_suffix(suffix):
            main_categories.append(cat)
            matched_names.append(f"erdos_{problem_number}{suffix}")

    if has_exact_main:
        return exact_main_cat, matched_names
    if not main_categories:
        return None, matched_names
    if "open" in main_categories:
        return "open", matched_names
    if all(c == "formally_solved" for c in main_categories):
        return "formally_solved", matched_names
    return "solved", matched_names


def audit_lean_file(content: str, problem_number: str, site_status: str) -> FileAuditReport:
    theorems = parse_lean_theorems(content, problem_number)
    main_theorems = [t for t in theorems if not t.is_variant]
    variant_theorems = [t for t in theorems if t.is_variant]

    per_theorem_status = aggregate_statuses([t.effective_status for t in main_theorems])
    all_main_palomar = bool(main_theorems) and all(t.has_palomar_link for t in main_theorems)
    all_main_inline = bool(main_theorems) and all(t.has_inline_proof for t in main_theorems)
    any_main_sorry = any(t.has_sorry for t in main_theorems)

    per_theorem_verdict = audit_status_sync(
        repo_status=per_theorem_status,
        has_inline_proof=all_main_inline,
        has_palomar_link=all_main_palomar,
        has_sorry=any_main_sorry,
        site_status=site_status,
    )

    legacy_status, legacy_matched = simulate_legacy_upstream(content, problem_number)
    legacy_verdict = (
        audit_status_sync(
            repo_status=legacy_status,
            has_inline_proof=all_main_inline,
            has_palomar_link=all_main_palomar,
            has_sorry=any_main_sorry,
            site_status=site_status,
        )
        if legacy_status is not None
        else "unmatched"
    )

    false_positive = (
        legacy_status == "formally_solved"
        and per_theorem_status == "solved"
        and site_status == "solved"
        and per_theorem_verdict == "ok"
    )

    return FileAuditReport(
        problem_number=problem_number,
        theorem_count=len(theorems),
        main_theorem_count=len(main_theorems),
        variant_theorem_count=len(variant_theorems),
        theorems=theorems,
        per_theorem_repo_status=per_theorem_status,
        legacy_upstream_repo_status=legacy_status,
        legacy_matched_main_theorems=legacy_matched,
        site_status=site_status,
        per_theorem_verdict=per_theorem_verdict,
        legacy_upstream_verdict=legacy_verdict,
        false_positive_issue_9288_pattern=false_positive,
    )


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="ProofGate Status-Sync Meta-Auditor for formal-conjectures."
    )
    parser.add_argument("lean_file", type=Path, help="Path to ErdosProblems/<N>.lean")
    parser.add_argument("--problem", required=True, help="Problem number (e.g. 1042)")
    parser.add_argument(
        "--site-status",
        required=True,
        choices=["open", "solved", "formally_solved"],
        help="Canonical status on erdosproblems.com",
    )
    args = parser.parse_args(argv)
    content = args.lean_file.read_text(encoding="utf-8")
    report = audit_lean_file(content, args.problem, args.site_status)
    print(json.dumps(asdict(report), indent=2, ensure_ascii=False))
    return 0 if report.per_theorem_verdict == "ok" else 1


if __name__ == "__main__":
    sys.exit(main())
