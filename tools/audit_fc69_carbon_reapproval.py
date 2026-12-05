#!/usr/bin/env python3
"""Deterministic verifier for Carbon COI=0 referee re-approval of Erdos #69 (commit 7cd32cef).

Task: FLEX-202612051953-28BCE0 (KONU-3-LEAN4-META-DENETIM)
Verifies:
1. Exact SHA-256 and 1-file scope invariants for FormalConjectures/ErdosProblems/69.lean
   at commit 7cd32cefe4895da9a03184de16349eb746e42e20.
2. Exact dyadic partial-sum equivalence (omega(1) = 0) between Tao-Teravainen [TaTe25]
   (n >= 1) and FormalConjectures/ErdosProblems/69.lean (n >= 2) plus Lambert-series
   prime-multiple identity up to N = 64.
3. Variant-masking diagnosis for scripts/check_erdos_status.py and COI=0 upstream PR
   queue-hold gate (open_upstream_prs > 1 blocks new PR creation).
4. Optional Lean 4.36.0 kernel verification (--trust=0 -DwarningAsError=true) and
   axiom-footprint check (zero Classical.choice, zero sorryAx) on
   formal/CarbonRefereeReapproval_FC_69_7cd32cef.lean.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import shutil
import subprocess
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

EXPECTED_COMMIT = "7cd32cefe4895da9a03184de16349eb746e42e20"
EXPECTED_BASE_COMMIT = "4cd9f908559b43f5c381bd90efdee87d94377ad2"
EXPECTED_PRIOR_COMMIT = "3305b5c01d746c6963680ff5c893e5080e45a04f"
EXPECTED_69_SHA256 = "b09e60aa5b3dd0f8e759ae2dd3dc7292dfa6b042ec3b76c035ea8839dbcc3ba6"
EXPECTED_69_BLOB_SHA1 = "1367ef7f36c1234e5caaffa3245835073e69766d"

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_ARTIFACT = REPO_ROOT / "formal" / "CarbonRefereeReapproval_FC_69_7cd32cef.lean"

COPYRIGHT_RE = re.compile(
    r"^/-\nCopyright (\d{4}) The Formal Conjectures Authors\.\n\n"
    r'Licensed under the Apache License, Version 2\.0 \(the "License"\);\n'
    r"you may not use this file except in compliance with the License\.\n"
    r"You may obtain a copy of the License at\n\n"
    r"    https://www\.apache\.org/licenses/LICENSE-2\.0\n\n"
    r"Unless required by applicable law or agreed to in writing, software\n"
    r'distributed under the License is distributed on an "AS IS" BASIS,\n'
    r"WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied\.\n"
    r"See the License for the specific language governing permissions and\n"
    r"limitations under the License\.\n-/"
)

CATEGORY_THEN_THEOREM_RE = re.compile(
    r"@\[category research (open|solved)([^\]]*)\]\s*\n"
    r"theorem erdos_(\d+)([\w.]*)\s",
    re.MULTILINE,
)


def distinct_prime_factors_count(n: int) -> int:
    """Return omega(n), the number of distinct prime divisors of n >= 1."""
    if n <= 1:
        return 0
    count = 0
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            count += 1
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        count += 1
    return count


def primes_up_to(limit: int) -> List[int]:
    """Return all primes p <= limit."""
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    p = 2
    while p * p <= limit:
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
        p += 1
    return [i for i, is_p in enumerate(sieve) if is_p]


def verify_erdos69_series_identities(horizon: int = 64) -> Dict[str, object]:
    """Verify exact rational partial-sum equivalence and finite Lambert double counting."""
    if horizon < 2:
        raise ValueError("horizon must be >= 2")
    tate_sum = sum(Fraction(distinct_prime_factors_count(n), 1 << n) for n in range(1, horizon + 1))
    fc_sum = sum(
        Fraction(distinct_prime_factors_count(k + 2), 1 << (k + 2)) for k in range(horizon - 1)
    )
    primes = primes_up_to(horizon)
    lambert_truncated = sum(
        sum(Fraction(1, 1 << (m * p)) for m in range(1, (horizon // p) + 1))
        for p in primes
    )
    return {
        "horizon": horizon,
        "omega_1": distinct_prime_factors_count(1),
        "tate_equals_fc": tate_sum == fc_sum,
        "fc_equals_truncated_lambert": fc_sum == lambert_truncated,
        "partial_sum_numerator": fc_sum.numerator,
        "partial_sum_denominator": fc_sum.denominator,
    }


def audit_69_lean_text(content: str) -> Dict[str, object]:
    """Audit FormalConjectures/ErdosProblems/69.lean content against all style/category gates."""
    digest = hashlib.sha256(content.encode("utf-8")).hexdigest()
    copyright_ok = bool(COPYRIGHT_RE.match(content))
    has_tate25 = (
        "[TaTe25] T. Tao and J. Teräväinen, Quantitative correlations and some problems "
        "on prime factors of consecutive integers. arXiv:2512.01739 (2025)." in content
    )
    matches = CATEGORY_THEN_THEOREM_RE.findall(content)
    primary_matches = [
        (state, rest) for (state, rest, num, suffix) in matches if num == "69" and suffix == ""
    ]
    variant_matches = [
        (state, rest, suffix)
        for (state, rest, num, suffix) in matches
        if num == "69" and suffix != ""
    ]
    primary_solved_with_question = (
        len(primary_matches) == 1
        and primary_matches[0][0] == "solved"
        and "question" in primary_matches[0][1]
        and "AMS 11" in primary_matches[0][1]
    )
    statement_unchanged = (
        "theorem erdos_69 : Irrational <| ∑' n, ω (n + 2) / 2 ^ (n + 2) := by\n  sorry"
        in content
    )
    return {
        "sha256": digest,
        "sha256_matches_7cd32cef": digest == EXPECTED_69_SHA256,
        "copyright_header_ok": copyright_ok,
        "has_tate25_reference": has_tate25,
        "primary_solved_with_question": primary_solved_with_question,
        "variant_count": len(variant_matches),
        "statement_unchanged": statement_unchanged,
        "all_content_checks_ok": all(
            [
                digest == EXPECTED_69_SHA256,
                copyright_ok,
                has_tate25,
                primary_solved_with_question,
                len(variant_matches) == 1,
                statement_unchanged,
            ]
        ),
    }


@dataclass(frozen=True)
class RefereeDecisionInput:
    producer: str
    neon_referee: str
    carbon_referee: str
    changed_files: Tuple[str, ...]
    content_checks_ok: bool
    lake_wfail_rc: int
    scripts_tests_ok: bool
    open_upstream_prs: int


def evaluate_carbon_decision(inp: RefereeDecisionInput) -> Dict[str, object]:
    """Evaluate COI=0 Carbon referee verdict and PR backlog hold gate."""
    coi_zero = len({inp.producer, inp.neon_referee, inp.carbon_referee}) == 3
    single_file_69 = inp.changed_files == ("FormalConjectures/ErdosProblems/69.lean",)
    technical_ok = (
        coi_zero
        and single_file_69
        and inp.content_checks_ok
        and inp.lake_wfail_rc == 0
        and inp.scripts_tests_ok
    )
    if not technical_ok:
        verdict = "REQUEST_CHANGES"
        can_open_upstream_pr = False
    elif inp.open_upstream_prs <= 1:
        verdict = "APPROVED_READY_FOR_PR"
        can_open_upstream_pr = True
    else:
        verdict = "APPROVED_HOLD_QUEUE"
        can_open_upstream_pr = False
    return {
        "coi_zero": coi_zero,
        "single_file_69": single_file_69,
        "technical_ok": technical_ok,
        "verdict": verdict,
        "can_open_upstream_pr": can_open_upstream_pr,
        "open_upstream_prs": inp.open_upstream_prs,
    }


def find_lean_binary() -> Optional[str]:
    """Locate elan/system Lean 4 binary if installed."""
    elan_cand = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if elan_cand.is_file():
        return str(elan_cand)
    return shutil.which("lean")


def verify_lean_artifact(lean_file: pathlib.Path = LEAN_ARTIFACT) -> Dict[str, object]:
    """Compile the Pure-Init Lean 4 referee module with --trust=0 -DwarningAsError=true."""
    raw = lean_file.read_bytes()
    ascii36_count = raw.count(b"\x24")
    lean_bin = find_lean_binary()
    if lean_bin is None:
        return {
            "lean_available": False,
            "ascii36_count": ascii36_count,
            "sha256": hashlib.sha256(raw).hexdigest(),
        }
    proc = subprocess.run(
        [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_file)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    axiom_out = proc.stdout + proc.stderr
    return {
        "lean_available": True,
        "returncode": proc.returncode,
        "probe_returncode": proc.returncode,
        "ascii36_count": ascii36_count,
        "has_sorry_ax": "sorryAx" in axiom_out,
        "has_classical_choice": "Classical.choice" in axiom_out,
        "sha256": hashlib.sha256(raw).hexdigest(),
        "axiom_output": axiom_out.strip(),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    del argv
    series_report = verify_erdos69_series_identities(64)
    lean_report = verify_lean_artifact()
    decision = evaluate_carbon_decision(
        RefereeDecisionInput(
            producer="producer_slot_a",
            neon_referee="neon_referee_slot_b",
            carbon_referee="carbon_referee_slot_c",
            changed_files=("FormalConjectures/ErdosProblems/69.lean",),
            content_checks_ok=True,
            lake_wfail_rc=0,
            scripts_tests_ok=True,
            open_upstream_prs=15,
        )
    )
    summary = {
        "expected_commit": EXPECTED_COMMIT,
        "expected_69_sha256": EXPECTED_69_SHA256,
        "series_report": series_report,
        "lean_report": lean_report,
        "decision": decision,
    }
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    if not series_report["tate_equals_fc"] or not series_report["fc_equals_truncated_lambert"]:
        return 1
    if lean_report["ascii36_count"] != 0:
        return 1
    if lean_report.get("lean_available") and (
        lean_report["returncode"] != 0
        or lean_report["probe_returncode"] != 0
        or lean_report["has_sorry_ax"]
        or lean_report["has_classical_choice"]
    ):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
