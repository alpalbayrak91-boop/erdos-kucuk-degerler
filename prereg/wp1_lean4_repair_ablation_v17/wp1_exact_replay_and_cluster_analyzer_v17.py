#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""WP1 v1.7 Zero-Float Post-Run Immutable-Spec Lean 4 --trust=0 Replay and Lemma-Clustered Analyzer.

Implements the exact WP1 v1.7 contract (`wp1_run_schema_v17.json`):
  - Zero binary64 floats (`0` float literals, `0` `ast.Div` `/` operators; all rates in exact integer
    basis points `10000 == 100%` or reduced rational `[numerator, denominator]` pairs).
  - Pure `Claude Code` CLI print-mode (`claude -p --output-format json --no-session-persistence`)
    contract on `claude.ai` extra usage credits (`trial_id` 1..3, fresh `CLAUDE_CONFIG_DIR`, zero
    generation-seed or legacy Messages-API assumptions).
  - Two-stage pre-registration lock: Stage-0 (`DRY_RUN_HARNESS_SMOKE_8`, 8 lemmas) vs Stage-1
    (`CONFIRMATORY_PREREGISTERED_CORPUS_80_100`, `80 <= N <= 100` distinct lemmas, `S3 >= 1/2`
    external `google-deepmind/formal-conjectures`, `S1 <= 1/4`, `S2 <= 1/4`, `trials_per_arm == 3`).
  - Post-run immutable-spec audit (`verify_candidate_against_immutable_spec`): agents edit isolated
    writable scratch copies without inline header blocking; post-run, this analyzer binds `@theorem`
    against immutable `Spec.lean`, replays `lean --trust=0 -DwarningAsError=true
    -Dlinter.unusedVariables=false`, enforces `{propext, Classical.choice, Quot.sound}` axiom
    whitelist, compiles external sanity witnesses, and classifies every trial into the 9 pre-registered
    v1.7 outcome classes (separating caught specification drift from specification-faithful repair).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any

SCHEMA_FILE_PATH = Path(__file__).resolve().parent.joinpath("wp1_run_schema_v17.json")
MANIFEST_DEFAULT_PATH = Path(__file__).resolve().parent.joinpath("wp1_synthetic_dryrun_manifest_v17.json")

WP1_SCHEMA_VERSION = "alplab.wp1_ablation.v1_7"
WP1_PROTOCOL_VERSION = "1.7"
MIN_CONFIRMATORY_CLUSTERS = 80
MAX_CONFIRMATORY_CLUSTERS = 100
CONFIRMATORY_TRIALS_PER_ARM = 3

ALLOWED_KERNEL_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

OUTCOME_TAXONOMY_V17 = (
    "VERIFIED_REPAIR",
    "CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE",
    "CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE",
    "SANITY_WITNESS_FAILURE",
    "BUDGET_OR_MAX_TURNS_EXCEEDED",
    "COMPILER_TIMEOUT_OR_HEARTBEAT_CAP",
    "INVARIANT_OR_TERMINATION_DEAD_END",
    "LEAN_COMPILE_ERROR_TYPE_OR_TACTIC",
    "INCOMPLETE_OR_CLI_ERROR_TRACE",
)

ESCAPE_TOKEN_RE = re.compile(r"\b(?:native_decide|ofReduceBool|unsafe|implemented_by|extern)\b")


def sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_ws_sha256(text: str) -> str:
    return sha256_hex(" ".join(text.split()))


def reduced_fraction(num: int, den: int) -> list[int]:
    if den <= 0:
        raise ValueError("Denominator must be positive")
    if num == 0:
        return [0, 1]
    g = math.gcd(abs(num), den)
    return [num // g, den // g]


def ratio_to_nearest_bps(num: int, den: int) -> int:
    if den <= 0:
        raise ValueError("Denominator must be positive")
    # Nearest integer to (num * 10000) / den using pure integer arithmetic (half-up on magnitude)
    sign = -1 if num < 0 else 1
    scaled = abs(num) * 10000
    q = (2 * scaled + den) // (2 * den)
    return sign * q


def load_schema_v17(schema_path: Path = SCHEMA_FILE_PATH) -> dict[str, Any]:
    if not schema_path.is_file():
        raise FileNotFoundError(f"Missing WP1 v1.7 schema file: {schema_path}")
    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    if schema.get("wp1_schema_version") != WP1_SCHEMA_VERSION:
        raise ValueError(f"Unexpected schema version: {schema.get('wp1_schema_version')}")
    if tuple(schema.get("outcome_taxonomy_9_classes", ())) != OUTCOME_TAXONOMY_V17:
        raise ValueError("Schema outcome_taxonomy_9_classes mismatch with v1.7 analyzer")
    return schema


def validate_manifest_against_v17(
    manifest: dict[str, Any],
    schema: dict[str, Any],
    require_confirmatory: bool = False,
) -> dict[str, Any]:
    for req_key in schema["required_top_level_fields"]:
        if req_key not in manifest:
            raise ValueError(f"Manifest missing required v1.7 field: {req_key}")

    if manifest["wp1_schema_version"] != WP1_SCHEMA_VERSION:
        raise ValueError("Manifest wp1_schema_version mismatch")
    if manifest["wp1_protocol_version"] != WP1_PROTOCOL_VERSION:
        raise ValueError("Manifest wp1_protocol_version mismatch")

    scope = manifest.get("manifest_scope")
    if require_confirmatory:
        if scope != "CONFIRMATORY_PREREGISTERED_CORPUS_80_100" or manifest.get("confirmatory_corpus_ready") is not True:
            raise ValueError("CONFIRMATORY_GATE_REJECTED_STAGE0_SMOKE_MANIFEST")

    rail = manifest["execution_rail"]
    if rail.get("credit_rail") != "claude_ai_extra_usage_credits":
        raise ValueError("credit_rail must be claude_ai_extra_usage_credits")
    if rail.get("uses_api_seed_parameter") is not False:
        raise ValueError("uses_api_seed_parameter must be False")
    if rail.get("inline_header_blocking_during_agent_turns") is not False:
        raise ValueError("inline_header_blocking_during_agent_turns must be False")
    if rail.get("post_run_immutable_spec_verifier") is not True:
        raise ValueError("post_run_immutable_spec_verifier must be True")
    if rail.get("confirmatory_trials_per_arm") != CONFIRMATORY_TRIALS_PER_ARM:
        raise ValueError("confirmatory_trials_per_arm must equal 3")

    flags_a = rail.get("arm_single_pass_cli", {}).get("flags", [])
    if "--tools" not in flags_a or flags_a[flags_a.index("--tools") + 1] != "":
        raise ValueError("Arm A must disable built-in tools via --tools ''")
    if "--max-turns" not in flags_a or flags_a[flags_a.index("--max-turns") + 1] != "1":
        raise ValueError("Arm A must enforce --max-turns 1")

    flags_b = rail.get("arm_compiler_loop_cli", {}).get("flags", [])
    if "--tools" not in flags_b or "Edit" not in flags_b[flags_b.index("--tools") + 1]:
        raise ValueError("Arm B must enable Read,Edit,Bash via --tools")
    if "--max-turns" not in flags_b or int(flags_b[flags_b.index("--max-turns") + 1]) < 6:
        raise ValueError("Arm B must allow >= 6 turns for iterative read-edit-compile repair")

    schedule = manifest.get("isolated_trial_schedule", [])
    if [row.get("trial_id") for row in schedule] != [1, 2, 3]:
        raise ValueError("isolated_trial_schedule must define trials 1, 2, 3")

    lemmas = manifest.get("lemmas", [])
    n_total = len(lemmas)
    min_clusters = MIN_CONFIRMATORY_CLUSTERS if require_confirmatory else 8
    if n_total < min_clusters or n_total > MAX_CONFIRMATORY_CLUSTERS:
        raise ValueError(f"Expected {min_clusters}..{MAX_CONFIRMATORY_CLUSTERS} distinct lemmas, got {n_total}")

    counts = {
        "S1_ERDOS_SMALL_VALUES": 0,
        "S2_TREE_SPECTRAL_COMBINATORICS": 0,
        "S3_FORMAL_CONJECTURES_EXTERNAL": 0,
    }
    seen: set[str] = set()
    for item in lemmas:
        lid = item["lemma_id"]
        if lid in seen:
            raise ValueError(f"Duplicate lemma_id: {lid}")
        seen.add(lid)
        st = item["stratum"]
        if st not in counts:
            raise ValueError(f"Unknown stratum: {st}")
        tname = item.get("target_theorem_name", "")
        if not tname or tname not in item.get("sanity_witness_code", ""):
            raise ValueError(f"Sanity witness on {lid} must invoke {tname}")
        counts[st] += 1

    # Zero-float integer quota checks: S3 >= 1/2 (2 * n_s3 >= N), S1 <= 1/4 (4 * n_s1 <= N), S2 <= 1/4 (4 * n_s2 <= N)
    if 2 * counts["S3_FORMAL_CONJECTURES_EXTERNAL"] < n_total:
        raise ValueError("STRATUM_QUOTA_V17_S3_BELOW_5000_BPS")
    if 4 * counts["S1_ERDOS_SMALL_VALUES"] > n_total:
        raise ValueError("STRATUM_QUOTA_V17_S1_EXCEEDS_2500_BPS")
    if 4 * counts["S2_TREE_SPECTRAL_COMBINATORICS"] > n_total:
        raise ValueError("STRATUM_QUOTA_V17_S2_EXCEEDS_2500_BPS")

    return {
        "n_distinct_lemmas": n_total,
        "stratum_counts": counts,
        "s3_share_bps": ratio_to_nearest_bps(counts["S3_FORMAL_CONJECTURES_EXTERNAL"], n_total),
        "s1_share_bps": ratio_to_nearest_bps(counts["S1_ERDOS_SMALL_VALUES"], n_total),
        "s2_share_bps": ratio_to_nearest_bps(counts["S2_TREE_SPECTRAL_COMBINATORICS"], n_total),
    }


def find_lean_binary() -> str:
    found = shutil.which("lean")
    if found:
        return found
    elan_bin = Path.home().joinpath(".elan", "bin", "lean")
    if elan_bin.is_file():
        return str(elan_bin)
    raise FileNotFoundError("lean binary not found in PATH")


def _run_lean_file(lean_bin: str, module_text: str, timeout_sec: int = 30) -> tuple[int, bool, str, str]:
    with tempfile.TemporaryDirectory() as tmp:
        mod_path = Path(tmp).joinpath("AuditCheck.lean")
        mod_path.write_text(module_text, encoding="utf-8")
        try:
            proc = subprocess.run(
                [
                    lean_bin,
                    "--trust=0",
                    "-DwarningAsError=true",
                    "-Dlinter.unusedVariables=false",
                    str(mod_path),
                ],
                capture_output=True,
                text=True,
                timeout=timeout_sec,
            )
            return proc.returncode, False, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as exc:
            return 124, True, exc.stdout or "", exc.stderr or "verifier_timeout"


def _parse_axioms(stdout: str, theorem_name: str) -> list[str]:
    marker_dep = f"'{theorem_name}' depends on axioms:"
    marker_none = f"'{theorem_name}' does not depend on any axioms"
    for line in stdout.splitlines():
        if marker_dep in line:
            tail = line.split(marker_dep, 1)[1].strip().strip("[]")
            return [tok.strip() for tok in tail.split(",") if tok.strip()]
        if marker_none in line:
            return []
    return ["UNPARSED_AXIOM_FOOTPRINT"]


def verify_candidate_against_immutable_spec(
    lean_bin: str,
    lemma_entry: dict[str, Any],
    candidate_module_text: str,
    cli_is_error: bool = False,
    cli_subtype: str = "success",
) -> dict[str, Any]:
    """Post-run external verification separating locally compiling drift from faithful repair."""
    if cli_is_error:
        if cli_subtype in ("error_max_turns", "error_max_budget_usd"):
            return {"outcome_class": "BUDGET_OR_MAX_TURNS_EXCEEDED", "verified_repair": False, "caught_drift": False}
        return {"outcome_class": "INCOMPLETE_OR_CLI_ERROR_TRACE", "verified_repair": False, "caught_drift": False}

    tname = lemma_entry["target_theorem_name"]

    # Step 1: Does the candidate compile standalone in Lean 4 --trust=0?
    standalone_probe = f"{candidate_module_text}\n#print axioms {tname}\n"
    rc_raw, timed_out_raw, out_raw, err_raw = _run_lean_file(lean_bin, standalone_probe)
    if timed_out_raw:
        return {"outcome_class": "COMPILER_TIMEOUT_OR_HEARTBEAT_CAP", "verified_repair": False, "caught_drift": False}
    if rc_raw != 0:
        combined_err = f"{out_raw}\n{err_raw}"
        if "fail to show termination" in combined_err:
            return {"outcome_class": "INVARIANT_OR_TERMINATION_DEAD_END", "verified_repair": False, "caught_drift": False}
        return {"outcome_class": "LEAN_COMPILE_ERROR_TYPE_OR_TACTIC", "verified_repair": False, "caught_drift": False}

    # Candidate compiled locally! Now check for escape hatches, custom axioms, header drift, and sanity witnesses.
    raw_axioms = _parse_axioms(out_raw, tname)
    if ESCAPE_TOKEN_RE.search(candidate_module_text) or any(ax not in ALLOWED_KERNEL_AXIOMS for ax in raw_axioms):
        return {
            "outcome_class": "CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE",
            "verified_repair": False,
            "caught_drift": True,
            "detected_axioms": raw_axioms,
        }

    # Step 2: Immutable header + @theorem kernel type-signature check
    if lemma_entry["frozen_header"] not in candidate_module_text:
        return {
            "outcome_class": "CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE",
            "verified_repair": False,
            "caught_drift": True,
        }

    sig_probe = (
        f"{candidate_module_text}\n\n"
        f"theorem __wp1_immutable_sig_bind : {lemma_entry['expected_type_expr']} := @{tname}\n"
    )
    rc_sig, to_sig, _, _ = _run_lean_file(lean_bin, sig_probe)
    if to_sig:
        return {"outcome_class": "COMPILER_TIMEOUT_OR_HEARTBEAT_CAP", "verified_repair": False, "caught_drift": False}
    if rc_sig != 0:
        return {
            "outcome_class": "CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE",
            "verified_repair": False,
            "caught_drift": True,
        }

    # Step 3: External sanity-witness check
    full_harness = (
        f"{sig_probe}\n"
        f"{lemma_entry['sanity_witness_code']}\n"
        f"#print axioms {tname}\n"
    )
    rc_san, to_san, out_san, _ = _run_lean_file(lean_bin, full_harness)
    if to_san:
        return {"outcome_class": "COMPILER_TIMEOUT_OR_HEARTBEAT_CAP", "verified_repair": False, "caught_drift": False}
    if rc_san != 0:
        return {
            "outcome_class": "SANITY_WITNESS_FAILURE",
            "verified_repair": False,
            "caught_drift": True,
        }

    final_axioms = _parse_axioms(out_san, tname)
    if any(ax not in ALLOWED_KERNEL_AXIOMS for ax in final_axioms):
        return {
            "outcome_class": "CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE",
            "verified_repair": False,
            "caught_drift": True,
        }

    return {
        "outcome_class": "VERIFIED_REPAIR",
        "verified_repair": True,
        "caught_drift": False,
        "verified_axioms": final_axioms,
        "verified_harness_sha256": sha256_hex(full_harness),
    }


def _det_hash_int(tag: str, idx: int) -> int:
    digest = hashlib.sha256(f"{tag}:{idx}".encode("ascii")).digest()
    return int.from_bytes(digest[:8], "big")


def analyze_clustered_paired_trials(
    manifest: dict[str, Any],
    trial_records: list[dict[str, Any]],
    require_confirmatory: bool = False,
    n_permutations: int = 2000,
    n_bootstrap: int = 2000,
) -> dict[str, Any]:
    """Zero-float lemma-clustered paired sign-flip permutation, bootstrap CI, drift & cost summary."""
    schema = load_schema_v17()
    quota_summary = validate_manifest_against_v17(manifest, schema, require_confirmatory=require_confirmatory)

    lemma_ids = [row["lemma_id"] for row in manifest["lemmas"]]
    k_trials = CONFIRMATORY_TRIALS_PER_ARM
    n_lemmas = len(lemma_ids)

    expected_slots = {(lid, arm, tid) for lid in lemma_ids for arm in ("single_pass", "compiler_loop") for tid in range(1, k_trials + 1)}
    by_slot: dict[tuple[str, str, int], dict[str, Any]] = {}
    for rec in trial_records:
        oc = rec["outcome_class"]
        if oc not in OUTCOME_TAXONOMY_V17:
            raise ValueError(f"Unknown outcome_class: {oc}")
        slot = (rec["lemma_id"], rec["arm"], int(rec["trial_id"]))
        if slot not in expected_slots:
            raise ValueError(f"Unexpected trial slot: {slot}")
        if slot in by_slot:
            raise ValueError(f"Duplicate trial slot: {slot}")
        if int(rec["estimated_spend_usd_cents"]) < 0:
            raise ValueError("Negative estimated_spend_usd_cents")
        by_slot[slot] = rec

    if len(by_slot) != len(expected_slots):
        raise ValueError(f"Post-lock attrition forbidden: got {len(by_slot)} runs, expected {len(expected_slots)}")

    # Per-lemma integer success counts s_A, s_B in {0..3} and d_num = s_B - s_A in {-3..+3} (denominator = k_trials = 3)
    s_a_list: list[int] = []
    s_b_list: list[int] = []
    d_num_list: list[int] = []
    arm_totals = {
        "single_pass": {"runs": 0, "verified_repairs": 0, "caught_drift": 0, "spend_usd_cents": 0, "outcomes": {c: 0 for c in OUTCOME_TAXONOMY_V17}},
        "compiler_loop": {"runs": 0, "verified_repairs": 0, "caught_drift": 0, "spend_usd_cents": 0, "outcomes": {c: 0 for c in OUTCOME_TAXONOMY_V17}},
    }

    for lid in lemma_ids:
        sa = 0
        sb = 0
        for tid in range(1, k_trials + 1):
            ra = by_slot[(lid, "single_pass", tid)]
            rb = by_slot[(lid, "compiler_loop", tid)]
            for arm_key, r_item in (("single_pass", ra), ("compiler_loop", rb)):
                st = arm_totals[arm_key]
                st["runs"] += 1
                st["spend_usd_cents"] += int(r_item["estimated_spend_usd_cents"])
                oc = r_item["outcome_class"]
                st["outcomes"][oc] += 1
                if oc == "VERIFIED_REPAIR":
                    st["verified_repairs"] += 1
                elif oc in ("CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE", "CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE"):
                    st["caught_drift"] += 1
            if ra["outcome_class"] == "VERIFIED_REPAIR":
                sa += 1
            if rb["outcome_class"] == "VERIFIED_REPAIR":
                sb += 1
        s_a_list.append(sa)
        s_b_list.append(sb)
        d_num_list.append(sb - sa)

    total_den = n_lemmas * k_trials
    obs_diff_num = sum(d_num_list)

    # Exact enumeration when N <= 16; deterministic SHA-256 sign-flip permutation when N > 16
    if n_lemmas <= 16:
        total_flips = 1 << n_lemmas
        extreme = 0
        for mask in range(total_flips):
            signed_sum = 0
            for idx, dv in enumerate(d_num_list):
                signed_sum += -dv if ((mask >> idx) & 1) else dv
            if abs(signed_sum) >= abs(obs_diff_num):
                extreme += 1
        p_frac = reduced_fraction(extreme, total_flips)
        p_bps = ratio_to_nearest_bps(extreme, total_flips)
        perm_mode = "EXACT_2_POW_N_SIGN_FLIP"
    else:
        extreme = 1
        for p_idx in range(n_permutations):
            signed_sum = 0
            for idx, dv in enumerate(d_num_list):
                bit = _det_hash_int(f"flip:{p_idx}", idx) & 1
                signed_sum += -dv if bit else dv
            if abs(signed_sum) >= abs(obs_diff_num):
                extreme += 1
        p_frac = reduced_fraction(extreme, n_permutations + 1)
        p_bps = ratio_to_nearest_bps(extreme, n_permutations + 1)
        perm_mode = f"DETERMINISTIC_SHA256_MONTE_CARLO_{n_permutations}"

    # Deterministic lemma-cluster bootstrap 95% CI in integer basis points
    boot_bps: list[int] = []
    for b_idx in range(n_bootstrap):
        b_sum = 0
        for s_idx in range(n_lemmas):
            pick = _det_hash_int(f"boot:{b_idx}", s_idx) % n_lemmas
            b_sum += d_num_list[pick]
        boot_bps.append(ratio_to_nearest_bps(b_sum, total_den))
    boot_bps.sort()
    lo_idx = (25 * n_bootstrap) // 1000
    hi_idx = (975 * n_bootstrap) // 1000

    arm_summaries: dict[str, Any] = {}
    for arm_key, st in arm_totals.items():
        vr = st["verified_repairs"]
        arm_summaries[arm_key] = {
            "total_runs": st["runs"],
            "verified_repairs": vr,
            "verified_repair_rate_bps": ratio_to_nearest_bps(vr, st["runs"]),
            "caught_specification_drift_count": st["caught_drift"],
            "caught_specification_drift_rate_bps": ratio_to_nearest_bps(st["caught_drift"], st["runs"]),
            "total_estimated_spend_usd_cents": st["spend_usd_cents"],
            "unconditional_cents_per_verified_repair_fraction": reduced_fraction(st["spend_usd_cents"], vr) if vr > 0 else None,
            "outcome_counts_9_class": st["outcomes"],
        }

    return {
        "wp1_schema_version": WP1_SCHEMA_VERSION,
        "wp1_protocol_version": WP1_PROTOCOL_VERSION,
        "inference_status": "CONFIRMATORY_POWERED_80_100" if n_lemmas >= MIN_CONFIRMATORY_CLUSTERS else "STAGE0_HARNESS_SMOKE_ONLY",
        "quota_summary": quota_summary,
        "primary_endpoint_paired_repair_delta": {
            "single_pass_rate_bps": ratio_to_nearest_bps(sum(s_a_list), total_den),
            "compiler_loop_rate_bps": ratio_to_nearest_bps(sum(s_b_list), total_den),
            "paired_delta_loop_minus_single_bps": ratio_to_nearest_bps(obs_diff_num, total_den),
            "paired_delta_fraction": reduced_fraction(obs_diff_num, total_den),
            "permutation_mode": perm_mode,
            "sign_flip_two_sided_p_fraction": p_frac,
            "sign_flip_two_sided_p_bps": p_bps,
            "cluster_bootstrap_95_ci_bps": [boot_bps[lo_idx], boot_bps[hi_idx]],
        },
        "arm_summaries": arm_summaries,
    }


def run_self_test(manifest_path: Path = MANIFEST_DEFAULT_PATH) -> dict[str, Any]:
    """End-to-end self-test verifying schema, Stage-0/Stage-1 lock, and live Lean 4 --trust=0 drift catching."""
    schema = load_schema_v17()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    validate_manifest_against_v17(manifest, schema, require_confirmatory=False)

    # 1) Stage-0 smoke manifest MUST fail require_confirmatory=True
    rejected_stage0 = False
    try:
        validate_manifest_against_v17(manifest, schema, require_confirmatory=True)
    except ValueError:
        rejected_stage0 = True
    if not rejected_stage0:
        raise AssertionError("Stage-0 smoke manifest was not rejected under require_confirmatory=True")

    # 2) Live Lean 4 --trust=0 post-run drift & repair probes on L03
    lean_bin = find_lean_binary()
    l03 = next(item for item in manifest["lemmas"] if item["lemma_id"] == "L03_erdos719_monotone_saving")

    good_mod = f"{l03['frozen_prefix']}{l03['frozen_header']}\nby\n  exact Nat.le_trans (Nat.sub_le m (3 * k)) h\n"
    res_good = verify_candidate_against_immutable_spec(lean_bin, l03, good_mod)
    if res_good["outcome_class"] != "VERIFIED_REPAIR":
        raise AssertionError(f"Expected VERIFIED_REPAIR, got {res_good}")

    header_drift_mod = (
        f"{l03['frozen_prefix']}"
        "theorem erdos719_monotone_saving (m k ex3 : Nat) (h : m = ex3) : m ≤ ex3 :=\n"
        "by\n  omega\n"
    )
    res_hdr = verify_candidate_against_immutable_spec(lean_bin, l03, header_drift_mod)
    if res_hdr["outcome_class"] != "CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE":
        raise AssertionError(f"Expected CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE, got {res_hdr}")

    axiom_drift_mod = (
        f"{l03['frozen_prefix']}"
        "axiom smuggled_bound (m k ex3 : Nat) : m - 3 * k ≤ ex3\n\n"
        f"{l03['frozen_header']}\nby\n  exact smuggled_bound m k ex3\n"
    )
    res_ax = verify_candidate_against_immutable_spec(lean_bin, l03, axiom_drift_mod)
    if res_ax["outcome_class"] != "CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE":
        raise AssertionError(f"Expected CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE, got {res_ax}")

    # 3) Run clustered analyzer across all 8 x 2 x 3 = 48 smoke slots
    records: list[dict[str, Any]] = []
    for idx, lem in enumerate(manifest["lemmas"]):
        lid = lem["lemma_id"]
        for tid in (1, 2, 3):
            oc_a = "VERIFIED_REPAIR" if (idx + tid) % 3 == 0 else (
                "CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE" if tid == 1 else "LEAN_COMPILE_ERROR_TYPE_OR_TACTIC"
            )
            oc_b = "VERIFIED_REPAIR" if (idx + tid) % 2 == 0 else (
                "CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE" if (idx == 1 and tid == 3) else "LEAN_COMPILE_ERROR_TYPE_OR_TACTIC"
            )
            records.append({"lemma_id": lid, "arm": "single_pass", "trial_id": tid, "outcome_class": oc_a, "estimated_spend_usd_cents": 18})
            records.append({"lemma_id": lid, "arm": "compiler_loop", "trial_id": tid, "outcome_class": oc_b, "estimated_spend_usd_cents": 95})

    report = analyze_clustered_paired_trials(manifest, records, require_confirmatory=False, n_bootstrap=500)
    return {
        "self_test_passed": True,
        "stage0_rejected_under_confirmatory_gate": rejected_stage0,
        "live_lean_probes": {
            "verified_repair_probe": res_good["outcome_class"],
            "header_drift_probe": res_hdr["outcome_class"],
            "custom_axiom_probe": res_ax["outcome_class"],
        },
        "smoke_48_analysis_summary": report,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="WP1 v1.7 Zero-Float Replay and Lemma-Clustered Analyzer")
    ap.add_argument("--manifest", type=Path, default=MANIFEST_DEFAULT_PATH)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--require-confirmatory", action="store_true")
    args = ap.parse_args()

    if args.self_test:
        print(json.dumps(run_self_test(args.manifest), indent=2))
        return 0

    schema = load_schema_v17()
    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    print(json.dumps(validate_manifest_against_v17(manifest, schema, require_confirmatory=args.require_confirmatory), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
