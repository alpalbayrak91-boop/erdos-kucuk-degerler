#!/usr/bin/env python3
"""KONU-3 Hardened OEIS Dual-Referee Canonical-Identity & SHA-256 Gate.

Independent COI=0 adversarial hardening of BLG-64D5FA0D
(tools/k3_oeis_referee_coi_integrity_auditor.py).

Fail-closed verifier (0 ast.Assert, 0 chr(36)) enforcing the 6 invariants
formalized in formal/Konu3OeisHardenedCoiGateSoundness.lean:
  - INV-COI-01-CANON: Canonical producer actor != Carbon actor and != Neon actor.
  - INV-COI-02-CANON: Canonical Carbon actor != Neon actor; strict family tags.
  - INV-MODEL-01-STRICT: Non-placeholder model name (rejects empty, bilinmiyor,
                         unknown, n/a, none, null, tbd).
  - INV-REASON-01-STRICT: Non-whitespace justification.
  - INV-OFFSET-01: stored_offset == declared_offset (strict int, rejects bool).
  - INV-SHA256-01: Valid 64-hex terms_sha256 matching both referees.
"""

from __future__ import annotations

import json
import re
import sys
from dataclasses import dataclass
from typing import Any, Dict, List

PLACEHOLDER_MODELS = frozenset({
    "",
    "bilinmiyor",
    "unknown",
    "n/a",
    "none",
    "null",
    "tbd",
})

KNOWN_FLEET_HANDLES = frozenset({
    "alchengtang7",
    "alpeinstein2018",
    "alpeinstein2",
    "alpess075",
    "alpess758",
    "ekremesad42",
    "fsporkulubu9",
    "gugilokan7",
    "hortazork",
    "keremp309",
    "mahmutmaho3169",
    "mahokardas1",
    "mulayimabi98",
    "parska97",
    "selmanbey72",
    "taylanyaylan78",
    "veira8897",
})

_HEX_CHARS = frozenset("0123456789abcdef")
_EMAIL_RE = re.compile(r"([A-Za-z0-9._%+-]+)@([A-Za-z0-9.-]+\.[A-Za-z]{2,})")


class HardenedGateError(ValueError):
    """Raised when a fail-closed type or schema precondition fails."""


def _require(cond: bool, message: str) -> None:
    if not cond:
        raise HardenedGateError(message)


def _require_str(val: Any, field_name: str) -> str:
    if not isinstance(val, str):
        raise HardenedGateError(f"{field_name} must be str, got {type(val).__name__}")
    return val


def _require_strict_int(val: Any, field_name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise HardenedGateError(f"{field_name} must be strict int (not bool), got {type(val).__name__}")
    return val


def canonicalize_email_handle(raw_email: str) -> str:
    """Canonicalize email to lowercase local handle, collapsing Gmail dot/plus aliases."""
    cleaned = raw_email.strip().lower()
    local, _, domain = cleaned.partition("@")
    if not local or not domain:
        return ""
    if domain in ("gmail.com", "googlemail.com"):
        local = local.split("+", 1)[0].replace(".", "")
    else:
        local = local.split("+", 1)[0]
    return local


def extract_canonical_actor(account_field: str, model_field: str = "") -> str:
    """Extract canonical actor handle from email, package code, or parenthesized model tag."""
    acc = _require_str(account_field, "account_field").strip()
    mod = _require_str(model_field, "model_field").strip()

    m_email = _EMAIL_RE.search(acc)
    if m_email:
        return canonicalize_email_handle(m_email.group(0))

    acc_low = acc.lower()
    for handle in sorted(KNOWN_FLEET_HANDLES, key=len, reverse=True):
        if re.search(rf"(?<![a-z0-9]){re.escape(handle)}(?![a-z0-9])", acc_low):
            return "alpeinstein2018" if handle == "alpeinstein2" else handle

    mod_low = mod.lower()
    mod_head = re.split(r"\b(?:vs|uretici)\b", mod_low, maxsplit=1)[0]
    m_mod_email = _EMAIL_RE.search(mod_head)
    if m_mod_email:
        return canonicalize_email_handle(m_mod_email.group(0))
    for handle in sorted(KNOWN_FLEET_HANDLES, key=len, reverse=True):
        if re.search(rf"(?<![a-z0-9]){re.escape(handle)}(?![a-z0-9])", mod_head):
            return "alpeinstein2018" if handle == "alpeinstein2" else handle

    return ""


def is_valid_sha256(val: str) -> bool:
    cleaned = val.strip().lower()
    return len(cleaned) == 64 and all(ch in _HEX_CHARS for ch in cleaned)


@dataclass(frozen=True)
class HardenedCandidateRecord:
    candidate_id: str
    producer_account: str
    stored_offset: int
    declared_offset: int
    terms_sha256: str


@dataclass(frozen=True)
class HardenedRefereeRecord:
    referee_id: int
    family: str
    model_name: str
    account: str
    exit_code: int
    oeis_matches: int
    decision: str
    reason: str
    verified_terms_sha256: str


def audit_hardened_dual_approval(
    candidate: HardenedCandidateRecord,
    carbon_ref: HardenedRefereeRecord,
    neon_ref: HardenedRefereeRecord,
) -> Dict[str, Any]:
    """Audit a candidate + (Carbon, Neon) pair with strict canonical-identity & SHA-256 checks."""
    _require(isinstance(candidate, HardenedCandidateRecord), "candidate must be HardenedCandidateRecord")
    _require(isinstance(carbon_ref, HardenedRefereeRecord), "carbon_ref must be HardenedRefereeRecord")
    _require(isinstance(neon_ref, HardenedRefereeRecord), "neon_ref must be HardenedRefereeRecord")

    cid = _require_str(candidate.candidate_id, "candidate.candidate_id").strip()
    prod_raw = _require_str(candidate.producer_account, "candidate.producer_account")
    stored_off = _require_strict_int(candidate.stored_offset, "candidate.stored_offset")
    declared_off = _require_strict_int(candidate.declared_offset, "candidate.declared_offset")
    cand_sha = _require_str(candidate.terms_sha256, "candidate.terms_sha256").strip().lower()

    for lbl, ref in (("carbon", carbon_ref), ("neon", neon_ref)):
        _require_strict_int(ref.referee_id, f"{lbl}.referee_id")
        _require_str(ref.family, f"{lbl}.family")
        _require_str(ref.model_name, f"{lbl}.model_name")
        _require_str(ref.account, f"{lbl}.account")
        _require_strict_int(ref.exit_code, f"{lbl}.exit_code")
        _require_strict_int(ref.oeis_matches, f"{lbl}.oeis_matches")
        _require_str(ref.decision, f"{lbl}.decision")
        _require_str(ref.reason, f"{lbl}.reason")
        _require_str(ref.verified_terms_sha256, f"{lbl}.verified_terms_sha256")

    violations: List[str] = []

    prod_actor = extract_canonical_actor(prod_raw)
    c_actor = extract_canonical_actor(carbon_ref.account, carbon_ref.model_name)
    n_actor = extract_canonical_actor(neon_ref.account, neon_ref.model_name)

    if not prod_actor:
        violations.append("UNRESOLVABLE_PRODUCER_ACTOR")
    if not c_actor:
        violations.append("UNRESOLVABLE_CARBON_ACTOR")
    if not n_actor:
        violations.append("UNRESOLVABLE_NEON_ACTOR")

    if stored_off != declared_off:
        violations.append(f"OFFSET_MISMATCH:stored={stored_off}:declared={declared_off}")

    if not is_valid_sha256(cand_sha):
        violations.append("INVALID_CANDIDATE_SHA256")

    if carbon_ref.family.strip().lower() != "carbon":
        violations.append(f"CARBON_WRONG_FAMILY:{carbon_ref.family}")
    if neon_ref.family.strip().lower() != "neon":
        violations.append(f"NEON_WRONG_FAMILY:{neon_ref.family}")

    if prod_actor and c_actor and prod_actor == c_actor:
        violations.append(f"SELF_REVIEW_COI1_CARBON:{prod_actor}")
    if prod_actor and n_actor and prod_actor == n_actor:
        violations.append(f"SELF_REVIEW_COI1_NEON:{prod_actor}")
    if c_actor and n_actor and c_actor == n_actor:
        violations.append(f"SAME_CANONICAL_ACTOR_DUAL_FAMILY:{c_actor}")

    for label, ref in (("CARBON", carbon_ref), ("NEON", neon_ref)):
        model_norm = ref.model_name.strip().lower()
        if model_norm in PLACEHOLDER_MODELS:
            violations.append(f"{label}_PLACEHOLDER_MODEL:{ref.model_name}")
        if not ref.reason.strip():
            violations.append(f"{label}_EMPTY_REASON")
        if ref.exit_code != 0:
            violations.append(f"{label}_NONZERO_EXIT:{ref.exit_code}")
        if ref.oeis_matches != 0:
            violations.append(f"{label}_OEIS_COLLISION:{ref.oeis_matches}")
        if ref.decision.strip().upper() != "ONAY":
            violations.append(f"{label}_NOT_APPROVED:{ref.decision}")
        ref_sha = ref.verified_terms_sha256.strip().lower()
        if not is_valid_sha256(ref_sha) or (is_valid_sha256(cand_sha) and ref_sha != cand_sha):
            violations.append(f"{label}_SHA256_MISMATCH")

    return {
        "candidate_id": cid,
        "verdict": "ACCEPT" if not violations else "REJECT",
        "violation_count": len(violations),
        "violations": violations,
        "canonical_actors": {
            "producer": prod_actor,
            "carbon": c_actor,
            "neon": n_actor,
        },
        "gate_bps": 10000 if not violations else 0,
    }


def live_pg17_escape_audit_20261205() -> List[Dict[str, Any]]:
    """Audit the 3 live PG17 escape classes discovered on 2026-12-05."""
    sha_ok = "a" * 64
    sha_bad = "b" * 64
    cases = [
        (
            HardenedCandidateRecord("OEIS-81757-B326F6-1", "mahokardas1@gmail.com", 1, 3, sha_ok),
            HardenedRefereeRecord(329, "carbon", "bilinmiyor", "alpess758@gmail.com", 0, 0, "ONAY", "", sha_ok),
            HardenedRefereeRecord(339, "neon", "Gemini", "KOTA-K3-alpess758-202612051950", 0, 0, "ONAY", "COI=0 Neon", sha_ok),
        ),
        (
            HardenedCandidateRecord("OEIS-91710-AC9EEB-1", "veira8897@gmail.com", 1, 1, sha_ok),
            HardenedRefereeRecord(344, "carbon", "Karbon Yuksek (fsporkulubu9, COI=0)", "HAKEM-CARBON-MOBIUS-KEMENY-20261207", 0, 0, "ONAY", "Verified", sha_ok),
            HardenedRefereeRecord(327, "neon", "Gemini (veira8897, COI=0 vs uretici hortazork@gmail.com)", "FLEX-202612051720-DBC767", 0, 0, "ONAY", "Verified", sha_ok),
        ),
        (
            HardenedCandidateRecord("OEIS-S5-09-E73-REEDK1", "alpeinstein2018@gmail.com", 1, 1, sha_ok),
            HardenedRefereeRecord(25, "carbon", "Claude (fsporkulubu9)", "CARBON-E73-fsporkulubu9", 0, 0, "ONAY", "Verified", sha_bad),
            HardenedRefereeRecord(26, "neon", "Gemini (gugilokan7)", "NEON-E73-gugilokan7", 0, 0, "ONAY", "Verified", sha_ok),
        ),
    ]
    return [audit_hardened_dual_approval(c, rC, rN) for c, rC, rN in cases]


def main() -> int:
    results = live_pg17_escape_audit_20261205()
    report = {
        "paket_kodu": "SAAT-gugilokan7-202612052035",
        "konu": "KONU-3-LEAN4-META-DENETIM",
        "audited_escape_classes": len(results),
        "rejected_count": sum(1 for r in results if r["verdict"] == "REJECT"),
        "results": results,
    }
    print(json.dumps(report, indent=2, ensure_ascii=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
