#!/usr/bin/env python3
"""KONU-3 Meta-Auditor: OEIS Dual-Referee COI=0 & Metadata Integrity Gate.

Fail-closed verifier (0 ast.Assert, 0 chr(36)) enforcing the 4 invariants
formalized in formal/Konu3OeisDualRefereeCoiGateSoundness.lean:
  - INV-COI-01: Producer account != Carbon referee account and != Neon referee account.
  - INV-COI-02: Carbon referee account != Neon referee account; families strictly carbon/neon.
  - INV-MODEL-01: Model name non-empty and != 'bilinmiyor'; justification non-empty;
                  exit_code == 0, oeis_matches == 0, karar == 'ONAY'.
  - INV-OFFSET-01: Stored candidate offset == declared domain offset.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from typing import Any, Dict, List


class IntegrityGateError(ValueError):
    """Raised when a fail-closed precondition fails."""


def _require(cond: bool, message: str) -> None:
    if not cond:
        raise IntegrityGateError(message)


@dataclass(frozen=True)
class CandidateRecord:
    candidate_id: str
    producer_account: str
    stored_offset: int
    declared_offset: int


@dataclass(frozen=True)
class RefereeRecord:
    referee_id: int
    family: str
    model_name: str
    account: str
    exit_code: int
    oeis_matches: int
    decision: str
    reason: str


def _norm(s: str) -> str:
    return s.strip().lower()


def audit_dual_approval(
    candidate: CandidateRecord,
    carbon_ref: RefereeRecord,
    neon_ref: RefereeRecord,
) -> Dict[str, Any]:
    """Audit a candidate + (Carbon, Neon) referee pair against INV-COI/MODEL/OFFSET."""
    _require(isinstance(candidate, CandidateRecord), "candidate must be CandidateRecord")
    _require(isinstance(carbon_ref, RefereeRecord), "carbon_ref must be RefereeRecord")
    _require(isinstance(neon_ref, RefereeRecord), "neon_ref must be RefereeRecord")

    violations: List[str] = []

    prod = _norm(candidate.producer_account)
    c_acc = _norm(carbon_ref.account)
    n_acc = _norm(neon_ref.account)

    if not prod:
        violations.append("EMPTY_PRODUCER_ACCOUNT")

    if candidate.stored_offset != candidate.declared_offset:
        violations.append(
            f"OFFSET_MISMATCH:stored={candidate.stored_offset}:declared={candidate.declared_offset}"
        )

    if _norm(carbon_ref.family) != "carbon":
        violations.append(f"CARBON_WRONG_FAMILY:{carbon_ref.family}")
    if _norm(neon_ref.family) != "neon":
        violations.append(f"NEON_WRONG_FAMILY:{neon_ref.family}")

    if not c_acc:
        violations.append("CARBON_EMPTY_ACCOUNT")
    if not n_acc:
        violations.append("NEON_EMPTY_ACCOUNT")

    if prod and c_acc and prod == c_acc:
        violations.append(f"SELF_REVIEW_COI1_CARBON:{prod}")
    if prod and n_acc and prod == n_acc:
        violations.append(f"SELF_REVIEW_COI1_NEON:{prod}")
    if c_acc and n_acc and c_acc == n_acc:
        violations.append(f"SAME_ACCOUNT_DUAL_FAMILY:{c_acc}")

    for label, ref in (("CARBON", carbon_ref), ("NEON", neon_ref)):
        model_norm = _norm(ref.model_name)
        if not model_norm or model_norm == "bilinmiyor":
            violations.append(f"{label}_UNKNOWN_MODEL:{ref.model_name}")
        if not ref.reason.strip():
            violations.append(f"{label}_EMPTY_REASON")
        if ref.exit_code != 0:
            violations.append(f"{label}_NONZERO_EXIT:{ref.exit_code}")
        if ref.oeis_matches != 0:
            violations.append(f"{label}_OEIS_COLLISION:{ref.oeis_matches}")
        if ref.decision.strip().upper() != "ONAY":
            violations.append(f"{label}_NOT_APPROVED:{ref.decision}")

    return {
        "candidate_id": candidate.candidate_id,
        "verdict": "ACCEPT" if not violations else "REJECT",
        "violation_count": len(violations),
        "violations": violations,
        "gate_bps": 10000 if not violations else 0,
    }


def live_pg17_snapshot_oeis_81757_b326f6() -> List[Dict[str, Any]]:
    """Audits the exact live PG17 rows for OEIS-81757-B326F6-1..4 (2026-12-05)."""
    rows = [
        ("OEIS-81757-B326F6-1", 329, 339),
        ("OEIS-81757-B326F6-2", 330, 340),
        ("OEIS-81757-B326F6-3", 331, 341),
        ("OEIS-81757-B326F6-4", 332, 342),
    ]
    results: List[Dict[str, Any]] = []
    for cid, c_id, n_id in rows:
        cand = CandidateRecord(
            candidate_id=cid,
            producer_account="mahokardas1@gmail.com",
            stored_offset=1,
            declared_offset=3,
        )
        c_ref = RefereeRecord(
            referee_id=c_id,
            family="carbon",
            model_name="bilinmiyor",
            account="alpess758@gmail.com",
            exit_code=0,
            oeis_matches=0,
            decision="ONAY",
            reason="",
        )
        n_ref = RefereeRecord(
            referee_id=n_id,
            family="neon",
            model_name="Gemini",
            account="alpess758@gmail.com",
            exit_code=0,
            oeis_matches=0,
            decision="ONAY",
            reason="COI=0 Neon (Gemini, alpess758@gmail.com) temiz-oda stdlib dogrulamasi",
        )
        results.append(audit_dual_approval(cand, c_ref, n_ref))
    return results


def main() -> int:
    audit_rows = live_pg17_snapshot_oeis_81757_b326f6()
    report = {
        "paket_kodu": "FLEX-202612051817-476C33",
        "konu": "KONU-3-LEAN4-META-DENETIM",
        "audited_candidates": len(audit_rows),
        "rejected_count": sum(1 for r in audit_rows if r["verdict"] == "REJECT"),
        "results": audit_rows,
    }
    print(json.dumps(report, indent=2, ensure_ascii=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
