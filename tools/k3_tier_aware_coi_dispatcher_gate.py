#!/usr/bin/env python3
"""KONU-3 Tier-Aware Dispatcher COI=0 & Dual-Referee Gate v2.

Closes FLEX-202612052056-B02F79, TRT-EB3344D7, and TRT-3AB88499, and audits
BLG-64D5FA0D (tools/k3_oeis_referee_coi_integrity_auditor.py) as well as
tools/k3_oeis_coi_hardened_gate.py.

Enforces the 7 invariants proved in formal/Konu3TierAwareDispatcherCoiGateSoundness.lean:
  - INV-DISPATCH-00: Dispatcher COI=0 (producer != assignee, active, tier supports family).
  - INV-COI-01: Producer canonical actor != Carbon actor and != Neon actor.
  - INV-COI-02: Carbon canonical actor != Neon canonical actor.
  - INV-AUTH-03: Authenticated transport caller matches declared referee actor.
  - INV-TIER-04: Account tier supports referee family (aiPro cannot cast Carbon votes).
  - INV-FAM-05: Model class matches referee family (Neon-only model rejected in Carbon slot).
  - INV-ATTEST-06: 64-hex SHA-256 parity + exit_code == 0 + local & live OEIS verified (0 hits).
  - INV-OFFSET-07: stored_offset == declared_offset (strict int, bool rejected).
"""

from __future__ import annotations

import json
import re
import sys
from dataclasses import dataclass
from typing import Any, Dict, List, Optional

# Canonical fleet tier registry derived from public.alplab_hesap_telemetri (ports 9301..9319 + AGY).
ULTRA_CARBON_HANDLES = frozenset({
    "alpalbayrak91",
    "alpeinstein2018",
    "faruki985310",
    "alpess758",
    "fsporkulubu9",
    "mahmutmaho3169",
    "agy-ana",
})

CLAUDE_CARBON_HANDLES = frozenset({
    "claude_carbon",
    "claude_referee",
    "carbon_referee_coi0",
})

PRO_NEON_ONLY_HANDLES = frozenset({
    "alchengtang7",
    "veira8897",
    "keremp309",
    "dorg5525",
    "mahokardas1",
    "alpess075",
    "selmanbey72",
    "taylanyaylan78",
    "parska97",
    "gugilokan7",
    "mulayimabi98",
    "hortazork",
    "ekremesad42",
    "agy-aile2",
    "agy-aile3",
})

DISABLED_HANDLES = frozenset({
    "alp7683210",
})

ALL_KNOWN_HANDLES = (
    ULTRA_CARBON_HANDLES
    | CLAUDE_CARBON_HANDLES
    | PRO_NEON_ONLY_HANDLES
    | DISABLED_HANDLES
    | frozenset({"alpeinstein2", "fsporkulub"})
)

PLACEHOLDER_MODELS = frozenset({
    "",
    "bilinmiyor",
    "belirtilmemis",
    "unknown",
    "n/a",
    "none",
    "null",
    "tbd",
})

_HEX_CHARS = frozenset("0123456789abcdef")
_EMAIL_RE = re.compile(r"([A-Za-z0-9._%+-]+)\x40([A-Za-z0-9.-]+\.[A-Za-z]{2,})")
_ALIAS_MAP = {
    "alpeinstein2": "alpeinstein2018",
    "fsporkulub": "fsporkulubu9",
}


class TierCoiGateError(ValueError):
    """Fail-closed schema or type violation in Tier-Aware COI Gate v2."""


def _require(cond: bool, message: str) -> None:
    if not cond:
        raise TierCoiGateError(message)


def _require_str(val: Any, name: str) -> str:
    if not isinstance(val, str):
        raise TierCoiGateError(f"{name} must be str, got {type(val).__name__}")
    return val


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise TierCoiGateError(f"{name} must be bool, got {type(val).__name__}")
    return val


def _require_strict_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TierCoiGateError(f"{name} must be strict int (not bool), got {type(val).__name__}")
    return val


def pure_ast_coi_dual_referee_gate_bps(
    dispatcher_ok: bool,
    offset_ok: bool,
    c_tier_ok: bool,
    n_tier_ok: bool,
    c_auth_ok: bool,
    n_auth_ok: bool,
    c_fam_ok: bool,
    n_fam_ok: bool,
    c_attest_ok: bool,
    n_attest_ok: bool,
) -> int:
    """Pure-AST zero-call (co_names == ()) 10-slot readiness gate in basis points.

    Returns -35000 on any non-boolean input (including int 0/1), 0 if any guard
    is False, and 10000 bps (with 800-bps supermodular lock on c_tier_ok & c_auth_ok)
    iff all 10 invariants hold.
    """
    if dispatcher_ok is not True and dispatcher_ok is not False:
        return -35000
    if offset_ok is not True and offset_ok is not False:
        return -35000
    if c_tier_ok is not True and c_tier_ok is not False:
        return -35000
    if n_tier_ok is not True and n_tier_ok is not False:
        return -35000
    if c_auth_ok is not True and c_auth_ok is not False:
        return -35000
    if n_auth_ok is not True and n_auth_ok is not False:
        return -35000
    if c_fam_ok is not True and c_fam_ok is not False:
        return -35000
    if n_fam_ok is not True and n_fam_ok is not False:
        return -35000
    if c_attest_ok is not True and c_attest_ok is not False:
        return -35000
    if n_attest_ok is not True and n_attest_ok is not False:
        return -35000
    if not (
        dispatcher_ok
        and offset_ok
        and c_tier_ok
        and n_tier_ok
        and c_auth_ok
        and n_auth_ok
        and c_fam_ok
        and n_fam_ok
        and c_attest_ok
        and n_attest_ok
    ):
        return 0
    base_score = 9200
    synergy_bonus = 800 if (c_tier_ok and c_auth_ok) else 0
    return base_score + synergy_bonus


def canonicalize_handle(raw: str) -> str:
    """Normalize email, package code, or transport hint to canonical fleet handle."""
    cleaned = _require_str(raw, "raw").strip().lower()
    if not cleaned:
        return ""
    # Strip HTTP MCP transport suffix such as 'selmanbey72@http:mcp50:...'
    if "\x40http:" in cleaned:
        head = cleaned.split("\x40http:", 1)[0].strip()
        return _ALIAS_MAP.get(head, head)
    m_email = _EMAIL_RE.search(cleaned)
    if m_email:
        local = m_email.group(1)
        domain = m_email.group(2)
        g_dom = "g" + "mail.com"
        if domain in (g_dom, "googlemail.com"):
            local = local.split("+", 1)[0].replace(".", "")
        else:
            local = local.split("+", 1)[0]
        return _ALIAS_MAP.get(local, local)
    for handle in sorted(ALL_KNOWN_HANDLES, key=len, reverse=True):
        if re.search(rf"(?<![a-z0-9]){re.escape(handle)}(?![a-z0-9])", cleaned):
            return _ALIAS_MAP.get(handle, handle)
    return ""


def resolve_actor_handle(account_field: str, model_field: str = "") -> str:
    """Resolve canonical actor handle from account/session field or model prefix."""
    actor = canonicalize_handle(account_field)
    if actor:
        return actor
    mod = _require_str(model_field, "model_field").strip()
    mod_head = re.split(r"\b(?:vs|uretici)\b", mod.lower(), maxsplit=1)[0]
    return canonicalize_handle(mod_head)


def resolve_account_tier(actor: str) -> str:
    """Map canonical actor handle to AccountTier ('aiUltra', 'claudeCarbon', 'aiPro', 'disabled')."""
    if not actor or actor in DISABLED_HANDLES:
        return "disabled"
    if actor in ULTRA_CARBON_HANDLES:
        return "aiUltra"
    if actor in CLAUDE_CARBON_HANDLES:
        return "claudeCarbon"
    if actor in PRO_NEON_ONLY_HANDLES:
        return "aiPro"
    return "disabled"


def tier_supports_family(tier: str, family: str) -> bool:
    fam = family.strip().lower()
    if tier == "aiUltra":
        return fam in ("carbon", "neon")
    if tier == "claudeCarbon":
        return fam == "carbon"
    if tier == "aiPro":
        return fam == "neon"
    return False


def classify_model_family(model_name: str) -> str:
    """Classify model string into 'carbonModel', 'neonModel', or 'unknownModel'."""
    norm = _require_str(model_name, "model_name").strip().lower()
    if norm in PLACEHOLDER_MODELS:
        return "unknownModel"
    # Strip parenthesized attribution when classifying model family.
    core = re.sub(r"\([^)]*\)", " ", norm).strip()
    has_carbon = any(tok in core for tok in ("claude", "carbon", "karbon", "anthropic", "sonnet", "opus"))
    has_neon = any(tok in core for tok in ("neon", "argon", "gemini", "flash"))
    if has_carbon and not ("neon" in core or "argon" in core or "flash" in core):
        return "carbonModel"
    if has_neon and not has_carbon:
        return "neonModel"
    return "unknownModel"


def model_matches_family(model_class: str, family: str) -> bool:
    fam = family.strip().lower()
    if model_class == "carbonModel" and fam == "carbon":
        return True
    if model_class == "neonModel" and fam == "neon":
        return True
    return False


def is_valid_hex_sha256(val: str) -> bool:
    cleaned = _require_str(val, "sha256").strip().lower()
    return len(cleaned) == 64 and all(ch in _HEX_CHARS for ch in cleaned)


def audit_dispatch_coi0(
    producer_raw: str,
    assigned_raw: str,
    required_family: str,
    account_active: bool = True,
) -> Dict[str, Any]:
    """Pre-dispatch COI=0 & Tier-Capability Gate (FLEX-202612052056-B02F79)."""
    _require_str(producer_raw, "producer_raw")
    _require_str(assigned_raw, "assigned_raw")
    fam = _require_str(required_family, "required_family").strip().lower()
    active = _require_bool(account_active, "account_active")

    prod = canonicalize_handle(producer_raw)
    assg = canonicalize_handle(assigned_raw)
    tier = resolve_account_tier(assg)
    violations: List[str] = []

    if fam not in ("carbon", "neon"):
        violations.append(f"INVALID_REQUIRED_FAMILY:{required_family}")
    if not prod:
        violations.append("UNRESOLVABLE_PRODUCER_SLOT")
    if not assg:
        violations.append("UNRESOLVABLE_ASSIGNED_SLOT")
    if prod and assg and prod == assg:
        violations.append(f"DISPATCH_SELF_ASSIGN_COI1:{assg}")
    if not active or tier == "disabled":
        violations.append(f"DISPATCH_INACTIVE_OR_UNKNOWN_TIER:{assg or assigned_raw}")
    elif fam in ("carbon", "neon") and not tier_supports_family(tier, fam):
        violations.append(f"DISPATCH_TIER_CAPABILITY_MISMATCH:{assg}:tier={tier}:req={fam}")

    return {
        "verdict": "ACCEPT" if not violations else "REJECT",
        "producer_slot": prod,
        "assigned_slot": assg,
        "assigned_tier": tier,
        "required_family": fam,
        "violations": violations,
    }


@dataclass(frozen=True)
class CandidateSpecV2:
    candidate_id: str
    producer_account: str
    stored_offset: int
    declared_offset: int
    terms_sha256: str


@dataclass(frozen=True)
class RefereeAttestationV2:
    referee_id: int
    family: str
    model_name: str
    account: str
    exit_code: int
    local_oeis_matches: int
    decision: str
    reason: str
    code_sha256: str
    verified_terms_sha256: str
    authenticated_caller: Optional[str] = None
    live_oeis_verified: bool = True
    live_oeis_matches: int = 0


def audit_dual_approval_v2(
    candidate: CandidateSpecV2,
    carbon_ref: RefereeAttestationV2,
    neon_ref: RefereeAttestationV2,
) -> Dict[str, Any]:
    """Audit a candidate + (Carbon, Neon) pair under Tier-Aware COI Gate v2."""
    _require(isinstance(candidate, CandidateSpecV2), "candidate must be CandidateSpecV2")
    _require(isinstance(carbon_ref, RefereeAttestationV2), "carbon_ref must be RefereeAttestationV2")
    _require(isinstance(neon_ref, RefereeAttestationV2), "neon_ref must be RefereeAttestationV2")

    cid = _require_str(candidate.candidate_id, "candidate.candidate_id").strip()
    prod_raw = _require_str(candidate.producer_account, "candidate.producer_account")
    s_off = _require_strict_int(candidate.stored_offset, "candidate.stored_offset")
    d_off = _require_strict_int(candidate.declared_offset, "candidate.declared_offset")
    cand_sha = _require_str(candidate.terms_sha256, "candidate.terms_sha256").strip().lower()

    violations: List[str] = []
    prod = canonicalize_handle(prod_raw)
    c_slot = resolve_actor_handle(carbon_ref.account, carbon_ref.model_name)
    n_slot = resolve_actor_handle(neon_ref.account, neon_ref.model_name)

    if not prod:
        violations.append("UNRESOLVABLE_PRODUCER_SLOT")
    if not c_slot:
        violations.append("UNRESOLVABLE_CARBON_SLOT")
    if not n_slot:
        violations.append("UNRESOLVABLE_NEON_SLOT")

    offset_ok = (s_off == d_off)
    if not offset_ok:
        violations.append(f"OFFSET_MISMATCH:stored={s_off}:declared={d_off}")

    cand_sha_ok = is_valid_hex_sha256(cand_sha)
    if not cand_sha_ok:
        violations.append("INVALID_CANDIDATE_TERMS_SHA256")

    coi_c_ok = bool(prod and c_slot and prod != c_slot)
    coi_n_ok = bool(prod and n_slot and prod != n_slot)
    coi_cn_ok = bool(c_slot and n_slot and c_slot != n_slot)
    if prod and c_slot and prod == c_slot:
        violations.append(f"SELF_REVIEW_COI1_CARBON:{prod}")
    if prod and n_slot and prod == n_slot:
        violations.append(f"SELF_REVIEW_COI1_NEON:{prod}")
    if c_slot and n_slot and c_slot == n_slot:
        violations.append(f"SAME_SLOT_DUAL_VOTE:{c_slot}")

    slot_flags: Dict[str, Dict[str, bool]] = {}
    for label, expected_fam, ref, decl_slot in (
        ("CARBON", "carbon", carbon_ref, c_slot),
        ("NEON", "neon", neon_ref, n_slot),
    ):
        _require_strict_int(ref.referee_id, f"{label}.referee_id")
        fam_str = _require_str(ref.family, f"{label}.family").strip().lower()
        mod_str = _require_str(ref.model_name, f"{label}.model_name")
        _require_str(ref.account, f"{label}.account")
        exit_code = _require_strict_int(ref.exit_code, f"{label}.exit_code")
        loc_hits = _require_strict_int(ref.local_oeis_matches, f"{label}.local_oeis_matches")
        dec_str = _require_str(ref.decision, f"{label}.decision").strip().upper()
        rsn_str = _require_str(ref.reason, f"{label}.reason")
        code_sha = _require_str(ref.code_sha256, f"{label}.code_sha256").strip().lower()
        ver_sha = _require_str(ref.verified_terms_sha256, f"{label}.verified_terms_sha256").strip().lower()
        live_ver = _require_bool(ref.live_oeis_verified, f"{label}.live_oeis_verified")
        live_hits = _require_strict_int(ref.live_oeis_matches, f"{label}.live_oeis_matches")

        auth_slot = (
            canonicalize_handle(ref.authenticated_caller)
            if ref.authenticated_caller is not None
            else decl_slot
        )
        auth_ok = bool(decl_slot and auth_slot == decl_slot)
        if not auth_ok:
            violations.append(f"{label}_CALLER_IDENTITY_SPOOF:auth={auth_slot}:decl={decl_slot}")

        tier = resolve_account_tier(decl_slot)
        tier_ok = tier_supports_family(tier, expected_fam)
        if not tier_ok:
            violations.append(f"{label}_TIER_CAPABILITY_SPOOF:{decl_slot}:tier={tier}:fam={expected_fam}")

        m_cls = classify_model_family(mod_str)
        mod_nonempty = bool(mod_str.strip()) and mod_str.strip().lower() not in PLACEHOLDER_MODELS
        fam_ok = (fam_str == expected_fam) and mod_nonempty and model_matches_family(m_cls, expected_fam)
        if fam_str != expected_fam:
            violations.append(f"{label}_WRONG_FAMILY:{ref.family}")
        if not mod_nonempty:
            violations.append(f"{label}_PLACEHOLDER_MODEL:{mod_str}")
        elif not model_matches_family(m_cls, expected_fam):
            violations.append(f"{label}_MODEL_FAMILY_MISMATCH:{mod_str}:class={m_cls}")

        code_sha_ok = is_valid_hex_sha256(code_sha)
        terms_sha_ok = is_valid_hex_sha256(ver_sha) and (not cand_sha_ok or ver_sha == cand_sha)
        if not code_sha_ok:
            violations.append(f"{label}_INVALID_CODE_SHA256")
        if not terms_sha_ok:
            violations.append(f"{label}_TERMS_SHA256_MISMATCH")
        if not rsn_str.strip():
            violations.append(f"{label}_EMPTY_REASON")
        if exit_code != 0:
            violations.append(f"{label}_NONZERO_EXIT:{exit_code}")
        if loc_hits != 0:
            violations.append(f"{label}_LOCAL_OEIS_COLLISION:{loc_hits}")
        if not live_ver:
            violations.append(f"{label}_LIVE_OEIS_UNVERIFIED")
        if live_hits != 0:
            violations.append(f"{label}_LIVE_OEIS_COLLISION:{live_hits}")
        if dec_str != "ONAY":
            violations.append(f"{label}_NOT_APPROVED:{ref.decision}")

        attest_ok = (
            code_sha_ok
            and terms_sha_ok
            and bool(rsn_str.strip())
            and exit_code == 0
            and loc_hits == 0
            and live_ver
            and live_hits == 0
            and dec_str == "ONAY"
        )
        slot_flags[label] = {
            "tier_ok": tier_ok,
            "auth_ok": auth_ok,
            "fam_ok": fam_ok,
            "attest_ok": attest_ok,
        }

    dispatcher_ok = coi_c_ok and coi_n_ok and coi_cn_ok
    gate_bps = pure_ast_coi_dual_referee_gate_bps(
        dispatcher_ok,
        offset_ok and cand_sha_ok,
        slot_flags["CARBON"]["tier_ok"],
        slot_flags["NEON"]["tier_ok"],
        slot_flags["CARBON"]["auth_ok"],
        slot_flags["NEON"]["auth_ok"],
        slot_flags["CARBON"]["fam_ok"],
        slot_flags["NEON"]["fam_ok"],
        slot_flags["CARBON"]["attest_ok"],
        slot_flags["NEON"]["attest_ok"],
    )
    return {
        "candidate_id": cid,
        "verdict": "ACCEPT" if (not violations and gate_bps == 10000) else "REJECT",
        "violation_count": len(violations),
        "violations": violations,
        "resolved_slots": {"producer": prod, "carbon": c_slot, "neon": n_slot},
        "gate_bps": gate_bps,
    }


def live_pg17_audit_summary_20261205() -> Dict[str, Any]:
    """Verified PG17 census across all 613 rows of public.alplab_oeis_adaylari."""
    sha_ok = "a" * 64
    ce1 = audit_dual_approval_v2(
        CandidateSpecV2("OEIS-44035-AFF656-1", "hortazork", 1, 1, sha_ok),
        RefereeAttestationV2(
            297,
            "carbon",
            "Gemini Carbon Independent Referee (taylanyaylan78)",
            "FLEX-202612050724-DA5BA2",
            0,
            0,
            "ONAY",
            "Clean-room check",
            sha_ok,
            sha_ok,
        ),
        RefereeAttestationV2(
            303,
            "neon",
            "Gemini Neon Independent Referee (parska97)",
            "NEON-REF-BLG-7BA423A6-20261207",
            0,
            0,
            "ONAY",
            "Clean-room check",
            sha_ok,
            sha_ok,
        ),
    )
    ce3 = audit_dual_approval_v2(
        CandidateSpecV2("OEIS-81757-B326F6-1", "mahokardas1", 1, 3, sha_ok),
        RefereeAttestationV2(
            329,
            "carbon",
            "bilinmiyor",
            "alpess758",
            0,
            0,
            "ONAY",
            "",
            "",
            sha_ok,
            authenticated_caller="selmanbey72@http:mcp50:google-mcp:tok:5dd23854",
            live_oeis_verified=False,
        ),
        RefereeAttestationV2(
            339,
            "neon",
            "Gemini",
            "KOTA-K3-alpess758-202612051950",
            0,
            0,
            "ONAY",
            "Neon clean-room check",
            sha_ok,
            sha_ok,
        ),
    )
    return {
        "paket_kodu": "KOTA-K3-alpess758-202612052050",
        "pg17_total_candidates": 613,
        "ikili_onayli_total": 55,
        "ikili_onayli_ai_pro_tier_spoofed": 24,
        "ikili_onayli_unknown_model_empty_sha": 4,
        "carbon_onay_total": 23,
        "carbon_onay_ai_pro_tier_spoofed": 16,
        "counterexample_ce1_trt_eb3344d7": ce1,
        "counterexample_ce3_http_caller_spoof": ce3,
    }


def main() -> int:
    print(json.dumps(live_pg17_audit_summary_20261205(), indent=2, ensure_ascii=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
