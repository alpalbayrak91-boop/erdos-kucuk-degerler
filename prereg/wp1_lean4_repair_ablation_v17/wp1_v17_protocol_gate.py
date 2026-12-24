#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""WP1 v1.7 Protocol Gate: External-Majority (>=50% S3), Real Claude Code CLI Flags, and Sanity-Binding Validator."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

RETIRED_MODEL_SUBSTRINGS = (
    "claude-sonnet-4-5",
    "claude-3-5-sonnet",
    "claude-3-opus",
)

FORBIDDEN_LEGACY_KEYS = (
    "replicate_seed",
    "thinking_budget_tokens",
)


def _assert_no_forbidden_keys(obj: Any, path: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in FORBIDDEN_LEGACY_KEYS:
                raise ValueError(f"Legacy unsupported Messages-API key '{k}' found at {path}.{k}")
            _assert_no_forbidden_keys(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _assert_no_forbidden_keys(item, f"{path}[{idx}]")


def validate_wp1_v17_manifest(manifest: dict[str, Any], require_confirmatory: bool = False) -> dict[str, int]:
    _assert_no_forbidden_keys(manifest)
    if manifest.get("wp1_protocol_version") != "1.7":
        raise ValueError("Expected wp1_protocol_version == '1.7'")
    scope = manifest.get("manifest_scope")
    if require_confirmatory:
        if scope != "CONFIRMATORY_PREREGISTERED_CORPUS_80_100" or manifest.get("confirmatory_corpus_ready") is not True:
            raise ValueError("Stage-0 smoke manifest cannot be used as Stage-1 confirmatory corpus")

    model_slot = str(manifest.get("frozen_model_slot", "")).lower()
    for retired in RETIRED_MODEL_SUBSTRINGS:
        if retired in model_slot:
            raise ValueError(f"Retired model slot forbidden in v1.7 manifest: {retired}")

    rail = manifest.get("execution_rail")
    if not isinstance(rail, dict):
        raise ValueError("Missing execution_rail block")
    if rail.get("credit_rail") != "claude_ai_extra_usage_credits":
        raise ValueError("credit_rail must be claude_ai_extra_usage_credits")
    if rail.get("uses_api_seed_parameter") is not False:
        raise ValueError("uses_api_seed_parameter must be False")
    if rail.get("inline_header_blocking_during_agent_turns") is not False:
        raise ValueError("inline_header_blocking_during_agent_turns must be False so post-run drift incidence is measurable")
    if rail.get("post_run_immutable_spec_verifier") is not True:
        raise ValueError("post_run_immutable_spec_verifier must be True")

    arm_a = rail.get("arm_single_pass_cli", {})
    flags_a = arm_a.get("flags", [])
    if "--tools" not in flags_a or flags_a[flags_a.index("--tools") + 1] != "":
        raise ValueError("Arm A (single_pass) must pass --tools '' so --max-turns 1 never aborts on a Read tool call")
    if "--max-turns" not in flags_a or flags_a[flags_a.index("--max-turns") + 1] != "1":
        raise ValueError("Arm A must set --max-turns 1")

    arm_b = rail.get("arm_compiler_loop_cli", {})
    flags_b = arm_b.get("flags", [])
    if "--tools" not in flags_b or "Edit" not in flags_b[flags_b.index("--tools") + 1]:
        raise ValueError("Arm B (compiler_loop) must enable Read,Edit,Bash via --tools")
    if "--max-turns" not in flags_b or int(flags_b[flags_b.index("--max-turns") + 1]) < 6:
        raise ValueError("Arm B must set --max-turns >= 6 to permit multi-step read-edit-compile repair")

    lemmas = manifest.get("lemmas", [])
    n_total = len(lemmas)
    min_n = 80 if require_confirmatory else 8
    if n_total < min_n or n_total > 100:
        raise ValueError(f"Expected {min_n}..100 lemmas, got {n_total}")

    counts = {
        "S1_ERDOS_SMALL_VALUES": 0,
        "S2_TREE_SPECTRAL_COMBINATORICS": 0,
        "S3_FORMAL_CONJECTURES_EXTERNAL": 0,
    }
    seen_ids: set[str] = set()
    for item in lemmas:
        lid = item["lemma_id"]
        if lid in seen_ids:
            raise ValueError(f"Duplicate lemma_id: {lid}")
        seen_ids.add(lid)
        st = item["stratum"]
        if st not in counts:
            raise ValueError(f"Unknown stratum: {st}")
        tname = item.get("target_theorem_name", "")
        if not tname or tname not in item.get("sanity_witness_code", ""):
            raise ValueError(f"Sanity witness for {lid} must directly invoke target theorem {tname}")
        if st == "S3_FORMAL_CONJECTURES_EXTERNAL":
            if item.get("provenance_tag") not in ("EXTERNAL_FORMAL_CONJECTURES", "PUBLIC_PRE2027_CONTROL"):
                raise ValueError(f"S3 lemma must carry external provenance: {lid}")
            if item.get("s3_source_recipe") in ("UNSOLVED_RESEARCH_OPEN_CONJECTURES", "TRIVIAL_API_OR_TEST_SMOKE_FILES"):
                raise ValueError(f"Forbidden S3 corpus source on {lid}")
        counts[st] += 1

    if 2 * counts["S3_FORMAL_CONJECTURES_EXTERNAL"] < n_total:
        raise ValueError("STRATUM_QUOTA_V17_S3_BELOW_50_PCT")
    if 4 * counts["S1_ERDOS_SMALL_VALUES"] > n_total:
        raise ValueError("STRATUM_QUOTA_V17_S1_EXCEEDS_25_PCT")
    if 4 * counts["S2_TREE_SPECTRAL_COMBINATORICS"] > n_total:
        raise ValueError("STRATUM_QUOTA_V17_S2_EXCEEDS_25_PCT")

    return {"total": n_total, **counts}


def load_and_validate_default_v17_manifest() -> dict[str, int]:
    base = Path(__file__).resolve().parent
    candidates = [
        base / "wp1_synthetic_dryrun_manifest_v17.json",
        base / "kuru_prova_v1" / "kuru_prova_manifest_v17.json",
    ]
    for mpath in candidates:
        if mpath.exists():
            return validate_wp1_v17_manifest(json.loads(mpath.read_text(encoding="utf-8")))
    raise FileNotFoundError("wp1 v1.7 manifest not found")


if __name__ == "__main__":
    print(json.dumps(load_and_validate_default_v17_manifest(), indent=2))
