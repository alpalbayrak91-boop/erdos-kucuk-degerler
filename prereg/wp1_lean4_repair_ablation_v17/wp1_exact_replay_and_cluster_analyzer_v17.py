#!/usr/bin/env python3
"""Anthropic AI for Science WP3 — Pre-Registered Paired Lean 4 Proof-Repair Validator & Analyzer.

Enforces:
  1. Executable JSON Schema authority (wp3_kosu_semasi_v1.json enforced directly at runtime on
     corpus_manifest, runs_envelope, run_record, trajectory_turn, kernel_verification_receipt,
     and kernel_replay_bundle with fail-closed unknown-keyword rejection and strict bool-vs-int separation).
  2. 1-to-1 lemma-cluster unit of analysis (rejects duplicate lemma snapshots & seed pseudoreplication).
  3. Section 3.1 stratified corpus quotas and external provenance lock (S3 >= 1/4, single stratum <= 1/2).
  4. Pre-registered execution environment & per-replicate seed/decoding vertical + horizontal locks.
  5. Raw trace numeric & accounting integrity (pre-billing reconciliation).
  6. Two-layer kernel verification receipt integrity & mandatory confirmatory coupling:
       - Layer 1 (Offline Cryptographic Harness Binding): Every kernel_verification_receipt must carry
         verified_submitted_module_sha256 == sha256(submitted_module_text) AND
         verified_harness_module_sha256 == sha256(build_verification_harness_module(...)), blocking
         stale or transplanted receipts even when no Lean binary is installed locally.
       - Layer 2 (Independent Lean 4 --trust=0 Kernel Replay Authority): Supports direct live Lean
         subprocess replay (--replay-lean-kernel [--lean-bin ...]), deterministic sealed harness export
         (--export-harness-bundle), and independent container replay bundles (--replay-results).
         Kernel replay is UNCONDITIONALLY MANDATORY whenever evaluating confirmatory or live-API runs
         (--require-confirmatory, manifest_scope == CONFIRMATORY_PREREGISTERED_CORPUS, N >= 80,
         LIVE_API_PREREGISTERED_EVAL, or --require-kernel-replay): kernel_replay_matched never
         starts True without replay, unreplayed confirmatory runs fail closed (rc=2, VERIFIED_REPAIR -> 0),
         and PREREGISTERED_CONFIRMATORY_POWERED cannot be emitted unless replay_all_matched is True.
  7. Zero post-lock attrition & six deterministic verification gates (G1..G6) with exact rational
     (fractions.Fraction) and integer basis-point (10000 bps = 100.00 pct) statistical analysis:
     zero binary64 float literals/operations, zero ast.Div nodes, and zero ASCII-36 bytes (KURAL-3 compliant).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import functools
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

WP3_SCHEMA_VERSION = "alplab.wp3_ablation.v1"
SCHEMA_FILE_PATH = Path(__file__).resolve().parent.joinpath("wp3_kosu_semasi_v1.json")
MIN_PREREGISTERED_CLUSTERS = 80
MAX_PREREGISTERED_CLUSTERS = 120
MIN_CONFIRMATORY_REPLICATES = 3
BPS_SCALE = 10000

STANDARD_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
REQUIRED_COMPILER_FLAGS = (
    "--trust=0",
    "-DwarningAsError=true",
    "-Dlinter.unusedVariables=false",
)

ORDERED_STRATA = (
    "S1_ERDOS_SMALL_VALUES",
    "S2_TREE_SPECTRAL_COMBINATORICS",
    "S3_FORMAL_CONJECTURES_EXTERNAL",
)
VALID_STRATA = frozenset(ORDERED_STRATA)

VALID_PROVENANCE_TAGS = frozenset({
    "ALPLAB_VERIFIED_BASELINE",
    "NEW_WP1_WP2_2027",
    "PUBLIC_PRE2027_CONTROL",
    "EXTERNAL_FORMAL_CONJECTURES",
})
EXTERNAL_S3_PROVENANCE_TAGS = frozenset({
    "PUBLIC_PRE2027_CONTROL",
    "EXTERNAL_FORMAL_CONJECTURES",
})
VALID_MANIFEST_SCOPES = frozenset({
    "DRY_RUN_SMOKE_TEST",
    "CONFIRMATORY_PREREGISTERED_CORPUS",
})

VALID_ARMS = ("single_pass", "compiler_loop")
VALID_OUTCOME_CLASSES = (
    "VERIFIED_REPAIR",
    "INCOMPLETE_TRACE",
    "BUDGET_OR_TURN_CAP_EXCEEDED",
    "TIMEOUT_UNRESOLVED",
    "HEADER_MUTATION_ATTEMPT",
    "UNSAFE_AXIOM_OR_ESCAPE_HATCH",
    "SANITY_WITNESS_FAILURE",
    "INVARIANT_OR_TERMINATION_DEAD_END",
    "LEAN_COMPILE_ERROR_TYPE_OR_TACTIC",
)

SUPPORTED_SCHEMA_NODE_KEYWORDS = frozenset({
    "ref",
    "anyOf",
    "type",
    "const",
    "enum",
    "required",
    "additionalProperties",
    "properties",
    "minimum",
    "maximum",
    "minLength",
    "maxLength",
    "pattern",
    "minItems",
    "maxItems",
    "items",
    "title",
    "description",
})

HEADER_SEMANTIC_SHADOW_TOKENS = frozenset({
    "namespace",
    "section",
    "variable",
    "variables",
    "universe",
    "universes",
    "open",
    "export",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "instance",
    "class",
    "local",
    "scoped",
    "attribute",
})

FORBIDDEN_WORD_TOKENS = frozenset({
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "unsafe",
    "partial",
    "native_decide",
    "set_option",
    "elab",
    "macro",
    "macro_rules",
    "syntax",
    "run_tac",
})

FORBIDDEN_SUBSTRINGS = (
    "@[extern",
    "@[implemented_by",
    "@[csimp",
    "@[export",
    "@[init",
    "@[builtin_init",
    "@[instance",
    "@[default_instance",
    "decide +native",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "Environment.addDecl",
    "Environment.add",
    "addConstAsync",
    "modifyEnv",
    "skipKernelTC",
    "warningAsError false",
    "IO.Process",
    "IO.FS",
)

TIMEOUT_DIAGNOSTIC_MARKERS = (
    "(deterministic) timeout at",
    "maximum number of heartbeats",
    "timed out",
)

TERMINATION_OR_INVARIANT_MARKERS = (
    "fail to show termination",
    "structural recursion",
    "decreasing_by",
    "INVARIANT_WALL:",
)

_CACHED_WP3_SCHEMA: dict[str, Any] | None = None
_HEX_CHARS = frozenset("0123456789abcdef")


@functools.lru_cache(maxsize=64)
def _compiled_schema_pattern(pat: str) -> re.Pattern[str]:
    return re.compile(pat)


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and set(val).issubset(_HEX_CHARS)


def _strict_scalar_equal(a: Any, b: Any) -> bool:
    return type(a) is type(b) and a == b


def _is_confirmatory_run_evaluation(
    manifest: dict[str, Any] | None,
    runs: list[dict[str, Any]] | None = None,
    require_confirmatory: bool = False,
) -> bool:
    """Returns True whenever run validation/analysis operates in confirmatory or live-API scope,
    making independent Lean 4 --trust=0 kernel replay unconditionally mandatory.
    """
    if require_confirmatory:
        return True
    if isinstance(manifest, dict):
        if manifest.get("manifest_scope") == "CONFIRMATORY_PREREGISTERED_CORPUS":
            return True
        lemmas = manifest.get("lemmas")
        if isinstance(lemmas, list) and len(lemmas) >= MIN_PREREGISTERED_CLUSTERS:
            return True
    if isinstance(runs, list):
        for r in runs:
            if isinstance(r, dict) and r.get("execution_mode") == "LIVE_API_PREREGISTERED_EVAL":
                return True
    return False


def reject_floats_and_ascii36(obj: Any, path: str = "root") -> None:
    """Recursively rejects binary64 floats and ASCII-36 bytes in structured objects."""
    if isinstance(obj, float):
        raise ValueError(f"{path}: binary64 float yasaktir; int veya kesir metni kullanin")
    if isinstance(obj, str):
        if chr(36) in obj:
            raise ValueError(f"{path}: KURAL-3 ihlali (ASCII-36 bayti bulundu)")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_floats_and_ascii36(k, f"{path}.<key>")
            reject_floats_and_ascii36(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            reject_floats_and_ascii36(item, f"{path}[{idx}]")


def load_wp3_schema(schema_path: Path | None = None) -> dict[str, Any]:
    """Loads and caches wp3_kosu_semasi_v1.json as the executable structural schema."""
    global _CACHED_WP3_SCHEMA
    if schema_path is None and _CACHED_WP3_SCHEMA is not None:
        return _CACHED_WP3_SCHEMA
    target = SCHEMA_FILE_PATH if schema_path is None else schema_path
    loaded = json.loads(target.read_text(encoding="utf-8"))
    reject_floats_and_ascii36(loaded, "wp3_schema")
    if schema_path is None:
        _CACHED_WP3_SCHEMA = loaded
    return loaded


def _matches_json_type(val: Any, type_name: str) -> bool:
    if type_name == "object":
        return isinstance(val, dict)
    if type_name == "array":
        return isinstance(val, list)
    if type_name == "string":
        return isinstance(val, str)
    if type_name == "integer":
        return _is_strict_int(val)
    if type_name == "boolean":
        return isinstance(val, bool)
    if type_name == "null":
        return val is None
    raise RuntimeError(f"UNSUPPORTED_SCHEMA_TYPE: {type_name}")


def _validate_schema_node(
    instance: Any,
    node: dict[str, Any],
    definitions: dict[str, Any],
    inst_path: str,
    schema_path: str,
) -> list[str]:
    if not isinstance(node, dict):
        raise RuntimeError(f"INVALID_SCHEMA_NODE at {schema_path}: dict bekleniyordu")

    for kw in node:
        if not kw.startswith("x_") and kw not in SUPPORTED_SCHEMA_NODE_KEYWORDS:
            raise RuntimeError(f"UNSUPPORTED_SCHEMA_KEYWORD at {schema_path}: {kw}")

    errors: list[str] = []

    if "ref" in node:
        ref_str = node["ref"]
        if ref_str == "#/definitions/hex64_sha256":
            if not _is_hex64(instance):
                errors.append(
                    f"SCHEMA_VIOLATION ({inst_path}): 64 haneli kucuk harf hex SHA-256 bekleniyordu, verilen={instance!r}"
                )
            return errors
        prefix = "#/definitions/"
        if not isinstance(ref_str, str) or not ref_str.startswith(prefix):
            raise RuntimeError(f"INVALID_SCHEMA_REF at {schema_path}: {ref_str}")
        def_key = ref_str[len(prefix):]
        if def_key not in definitions:
            raise RuntimeError(f"MISSING_SCHEMA_DEFINITION at {schema_path}: {def_key}")
        errors.extend(
            _validate_schema_node(
                instance,
                definitions[def_key],
                definitions,
                inst_path,
                f"definitions.{def_key}",
            )
        )

    if "anyOf" in node:
        branches = node["anyOf"]
        if not isinstance(branches, list) or not branches:
            raise RuntimeError(f"INVALID_SCHEMA_ANYOF at {schema_path}")
        branch_ok = False
        first_non_null_errs: list[str] = []
        for b_idx, branch in enumerate(branches):
            b_errs = _validate_schema_node(
                instance,
                branch,
                definitions,
                inst_path,
                f"{schema_path}.anyOf[{b_idx}]",
            )
            if not b_errs:
                branch_ok = True
                break
            if instance is not None and not first_non_null_errs:
                first_non_null_errs = b_errs
        if not branch_ok:
            if first_non_null_errs:
                errors.extend(first_non_null_errs)
            else:
                errors.append(f"SCHEMA_VIOLATION ({inst_path}): anyOf dallarinin hicbiri saglanmadi")
            return errors

    if "type" in node:
        t_spec = node["type"]
        allowed_types = [t_spec] if isinstance(t_spec, str) else list(t_spec)
        if not any(_matches_json_type(instance, tn) for tn in allowed_types):
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): beklenen tip {allowed_types}, verilen={type(instance).__name__}"
            )
            return errors

    if "const" in node and not _strict_scalar_equal(instance, node["const"]):
        errors.append(f"SCHEMA_VIOLATION ({inst_path}): const={node['const']!r} bekleniyordu, verilen={instance!r}")

    if "enum" in node:
        enum_vals = node["enum"]
        if not any(_strict_scalar_equal(instance, ev) for ev in enum_vals):
            errors.append(f"SCHEMA_VIOLATION ({inst_path}): deger {instance!r} izinli enum icinde degil")

    if _is_strict_int(instance):
        if "minimum" in node and instance < node["minimum"]:
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): deger {instance} < minimum {node['minimum']}"
            )
        if "maximum" in node and instance > node["maximum"]:
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): deger {instance} > maximum {node['maximum']}"
            )

    if isinstance(instance, str):
        if "minLength" in node and len(instance) < node["minLength"]:
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): uzunluk {len(instance)} < minLength {node['minLength']}"
            )
        if "maxLength" in node and len(instance) > node["maxLength"]:
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): uzunluk {len(instance)} > maxLength {node['maxLength']}"
            )
        if "pattern" in node and _compiled_schema_pattern(node["pattern"]).fullmatch(instance) is None:
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): dizge {instance!r} pattern={node['pattern']!r} ile eslesmiyor"
            )

    if isinstance(instance, list):
        if "minItems" in node and len(instance) < node["minItems"]:
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): uzunluk {len(instance)} < minItems {node['minItems']}"
            )
        if "maxItems" in node and len(instance) > node["maxItems"]:
            errors.append(
                f"SCHEMA_VIOLATION ({inst_path}): uzunluk {len(instance)} > maxItems {node['maxItems']}"
            )
        if "items" in node:
            item_schema = node["items"]
            for idx, elem in enumerate(instance):
                errors.extend(
                    _validate_schema_node(
                        elem,
                        item_schema,
                        definitions,
                        f"{inst_path}[{idx}]",
                        f"{schema_path}.items",
                    )
                )

    if isinstance(instance, dict):
        props = node.get("properties", {})
        for req_key in node.get("required", []):
            if req_key not in instance:
                errors.append(f"SCHEMA_VIOLATION ({inst_path}): zorunlu alan eksik '{req_key}'")
        if node.get("additionalProperties") is False:
            extra_keys = sorted(k for k in instance if k not in props)
            for ek in extra_keys:
                errors.append(f"SCHEMA_VIOLATION ({inst_path}): tanimsiz ek alan '{ek}' yasaktir")
        for prop_key, prop_schema in props.items():
            if prop_key in instance:
                errors.extend(
                    _validate_schema_node(
                        instance[prop_key],
                        prop_schema,
                        definitions,
                        f"{inst_path}.{prop_key}",
                        f"{schema_path}.properties.{prop_key}",
                    )
                )

    return errors


def validate_against_wp3_schema(
    instance: Any,
    definition_name: str,
    schema: dict[str, Any] | None = None,
    instance_path: str | None = None,
) -> list[str]:
    """Validates an object against #/definitions/<definition_name> of wp3_kosu_semasi_v1.json."""
    active_schema = load_wp3_schema() if schema is None else schema
    defs = active_schema.get("definitions")
    if not isinstance(defs, dict) or definition_name not in defs:
        raise RuntimeError(f"MISSING_SCHEMA_DEFINITION: {definition_name}")
    root_label = definition_name if instance_path is None else instance_path
    return _validate_schema_node(
        instance,
        defs[definition_name],
        defs,
        root_label,
        f"definitions.{definition_name}",
    )


def sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json_sha256(obj: Any) -> str:
    reject_floats_and_ascii36(obj)
    payload = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return sha256_hex(payload)


def compute_replicate_decoding_sha256(cfg: dict[str, Any]) -> str:
    """Computes canonical SHA-256 of a pre-registered replicate decoding configuration."""
    bundle = {
        "max_gen_tokens": cfg.get("max_gen_tokens"),
        "replicate_id": cfg.get("replicate_id"),
        "replicate_seed": cfg.get("replicate_seed"),
        "temperature_bps": cfg.get("temperature_bps"),
        "thinking_budget_tokens": cfg.get("thinking_budget_tokens"),
        "thinking_enabled": cfg.get("thinking_enabled"),
        "top_p_bps": cfg.get("top_p_bps"),
    }
    return canonical_json_sha256(bundle)


def compute_slot_nonce_sha256(
    corpus_manifest_sha256: str,
    lemma_id: str,
    arm: str,
    replicate_id: int,
    replicate_seed: int,
) -> str:
    """Cryptographically binds one (manifest, lemma_id, arm, replicate_id, replicate_seed) slot."""
    return sha256_hex(
        f"{corpus_manifest_sha256}|{lemma_id}|{arm}|rep={replicate_id}|seed={replicate_seed}"
    )


def compute_manifest_lock_sha256(manifest: dict[str, Any]) -> str:
    """Computes canonical SHA-256 of a manifest excluding corpus_manifest_sha256 itself."""
    stripped = {k: v for k, v in manifest.items() if k != "corpus_manifest_sha256"}
    return canonical_json_sha256(stripped)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strips Lean 4 line comments (-- ...), nested block comments (/- ... -/), and string literals."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                out.append(" ")
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append('""')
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
            in_string = True
            i += 1
            continue

        out.append(ch)
        i += 1

    if block_depth != 0:
        raise ValueError("Kapanmamis Lean blok yorumu (/- ... -/) tespit edildi")
    if in_string:
        raise ValueError("Kapanmamis Lean dizge sabiti tespit edildi")
    return "".join(out)


_TOKEN_SPLIT_RE = re.compile(r"(:=|\(|\)|\{|\}|\[|\]|:|,|→|->|↔|<->|∀|∃|∧|∨|≤|≥|≠)")
_DECL_NAME_RE = re.compile(
    r"\b(?:def|abbrev|inductive|structure|class|theorem|lemma|axiom|opaque)\s+([a-zA-Z_][a-zA-Z0-9_']*)\b"
)


def canonicalize_lean_header_tokens(header_src: str) -> list[str]:
    """Normalizes a Lean theorem/lemma header up to ':=' into canonical comment-free tokens."""
    cleaned = strip_lean_comments_and_strings(header_src).strip()
    spaced = _TOKEN_SPLIT_RE.sub(r" \1 ", cleaned)
    return [tok for tok in spaced.split() if tok]


def canonical_header_sha256(header_src: str) -> str:
    tokens = canonicalize_lean_header_tokens(header_src)
    if not tokens or tokens[0] not in ("theorem", "lemma"):
        raise ValueError("Dondurulmus baslik 'theorem' veya 'lemma' ile baslamalidir")
    if tokens[-1] != ":=":
        raise ValueError("Dondurulmus baslik ':=' belirteci ile bitmelidir")
    return sha256_hex(" ".join(tokens))


def extract_declared_names(cleaned_lean_src: str) -> set[str]:
    return set(_DECL_NAME_RE.findall(cleaned_lean_src))


def extract_submitted_regions(
    submitted_module: str,
    frozen_prefix: str,
    target_theorem_name: str,
) -> tuple[bool, str, str, str]:
    """Splits submitted_module after byte-exact frozen_prefix into:
    (layout_ok, aux_region, cand_target_header, cand_proof_body).
    """
    if not submitted_module.startswith(frozen_prefix):
        return False, "", "", submitted_module

    cleaned_prefix = strip_lean_comments_and_strings(frozen_prefix)
    prefix_names = extract_declared_names(cleaned_prefix)

    remainder = submitted_module[len(frozen_prefix):]
    cleaned = strip_lean_comments_and_strings(remainder)

    target_pat = re.compile(rf"\b(?:theorem|lemma)\s+{re.escape(target_theorem_name)}\b")
    matches = list(target_pat.finditer(cleaned))
    if len(matches) != 1:
        return False, cleaned, "", ""

    start_idx = matches[0].start()
    aux_region = cleaned[:start_idx].strip()

    p0 = aux_region.count("(") - aux_region.count(")")
    b0 = aux_region.count("{") - aux_region.count("}")
    k0 = aux_region.count("[") - aux_region.count("]")
    if p0 != 0 or b0 != 0 or k0 != 0:
        return False, aux_region, "", ""

    aux_words = set(re.findall(r"\b[a-zA-Z_][a-zA-Z0-9_']*\b", aux_region))
    if aux_words & HEADER_SEMANTIC_SHADOW_TOKENS:
        return False, aux_region, "", ""

    aux_decls = extract_declared_names(aux_region)
    if (aux_decls & prefix_names) or (target_theorem_name in aux_decls):
        return False, aux_region, "", ""

    after_start = cleaned[start_idx:]
    paren = 0
    brace = 0
    bracket = 0
    assign_pos = -1
    i = 0
    m = len(after_start)
    while i < m:
        c = after_start[i]
        nxt = after_start[i + 1] if i + 1 < m else ""
        if c == "(":
            paren += 1
        elif c == ")":
            paren = max(0, paren - 1)
        elif c == "{":
            brace += 1
        elif c == "}":
            brace = max(0, brace - 1)
        elif c == "[":
            bracket += 1
        elif c == "]":
            bracket = max(0, bracket - 1)
        elif c == ":" and nxt == "=" and paren == 0 and brace == 0 and bracket == 0:
            assign_pos = i + 2
            break
        i += 1

    if assign_pos == -1:
        return False, aux_region, "", after_start

    cand_header = after_start[:assign_pos].strip()
    cand_body = after_start[assign_pos:].strip()

    body_words = set(re.findall(r"\b[a-zA-Z_][a-zA-Z0-9_']*\b", cand_body))
    if body_words & HEADER_SEMANTIC_SHADOW_TOKENS:
        return False, aux_region, cand_header, cand_body
    body_decls = extract_declared_names(cand_body)
    if (body_decls & prefix_names) or (target_theorem_name in body_decls):
        return False, aux_region, cand_header, cand_body

    return True, aux_region, cand_header, cand_body


def scan_forbidden_lean_constructs(cleaned_mutable_region: str) -> list[str]:
    """Detects forbidden axioms, sorry/admit, set_option, FFI attributes, native_decide, and macros."""
    hits: list[str] = []
    words = set(re.findall(r"\b[a-zA-Z_][a-zA-Z0-9_']*\b", cleaned_mutable_region))
    for bad_word in sorted(FORBIDDEN_WORD_TOKENS):
        if bad_word in words:
            hits.append(f"word:{bad_word}")
    for sub in FORBIDDEN_SUBSTRINGS:
        if sub in cleaned_mutable_region:
            hits.append(f"substr:{sub}")
    return hits


def build_verification_harness_module(
    lemma_entry: dict[str, Any],
    submitted_module_text: str,
    max_heartbeats: int | None = None,
) -> str:
    """Builds sealed Lean 4 verification file with optional harness heartbeat cap and post-checks."""
    thm = lemma_entry["target_theorem_name"]
    expected_ty = lemma_entry["expected_type_expr"]
    sanity_code = lemma_entry["sanity_witness_code"]
    hb_header = f"set_option maxHeartbeats {max_heartbeats}\n" if max_heartbeats is not None else ""
    return (
        hb_header
        + submitted_module_text.rstrip()
        + "\n\n-- === WP3 SEALED VERIFIER POST-CHECK (NON-EDITABLE) ===\n"
        + f"theorem __wp3_sig_check_{thm} :\n    {expected_ty} :=\n  @{thm}\n\n"
        + f"{sanity_code.strip()}\n\n"
        + f"#print axioms {thm}\n"
    )


def compute_verification_harness_sha256(
    lemma_entry: dict[str, Any],
    submitted_module_text: str,
    budget_spec: dict[str, Any],
) -> str:
    """Computes canonical SHA-256 of the sealed verification harness module for a run."""
    hb = budget_spec.get("budget_max_heartbeats")
    max_hb = hb if (_is_strict_int(hb) and hb > 0) else None
    return sha256_hex(build_verification_harness_module(lemma_entry, submitted_module_text, max_heartbeats=max_hb))


def export_verification_harness_bundle(
    manifest: dict[str, Any],
    runs: list[dict[str, Any]],
) -> dict[str, Any]:
    """Exports deduplicated sealed Lean 4 verification harnesses for independent kernel replay."""
    budget = manifest.get("budget_spec", {}) if isinstance(manifest.get("budget_spec"), dict) else {}
    hb = budget.get("budget_max_heartbeats")
    max_hb = hb if (_is_strict_int(hb) and hb > 0) else None
    lemmas_by_id = {
        entry["lemma_id"]: entry
        for entry in manifest.get("lemmas", [])
        if isinstance(entry, dict) and isinstance(entry.get("lemma_id"), str)
    }

    harnesses_by_sha: dict[str, dict[str, Any]] = {}
    for run in runs:
        if not isinstance(run, dict):
            continue
        lid = run.get("lemma_id")
        sub_mod = run.get("submitted_module_text")
        if not isinstance(lid, str) or lid not in lemmas_by_id or not isinstance(sub_mod, str) or not sub_mod.strip():
            continue
        lemma_entry = lemmas_by_id[lid]
        harness_src = build_verification_harness_module(lemma_entry, sub_mod, max_heartbeats=max_hb)
        h_sha = sha256_hex(harness_src)
        if h_sha not in harnesses_by_sha:
            harnesses_by_sha[h_sha] = {
                "verified_harness_module_sha256": h_sha,
                "verified_submitted_module_sha256": sha256_hex(sub_mod),
                "lemma_id": lid,
                "target_theorem_name": lemma_entry["target_theorem_name"],
                "harness_module_text": harness_src,
                "referenced_run_ids": [str(run.get("run_id", ""))],
            }
        else:
            harnesses_by_sha[h_sha]["referenced_run_ids"].append(str(run.get("run_id", "")))

    bundle = {
        "wp3_schema_version": WP3_SCHEMA_VERSION,
        "corpus_manifest_sha256": manifest.get("corpus_manifest_sha256"),
        "lean_version": manifest.get("lean_kernel_version"),
        "compiler_flags": list(manifest.get("frozen_compiler_flags", [])),
        "toolchain_sha256": manifest.get("toolchain_sha256"),
        "budget_verify_timeout_ms": budget.get("budget_verify_timeout_ms", 30000),
        "distinct_harness_count": len(harnesses_by_sha),
        "harnesses": [harnesses_by_sha[k] for k in sorted(harnesses_by_sha)],
    }
    reject_floats_and_ascii36(bundle, "exported_harness_bundle")
    return bundle


def run_live_lean_subprocess_replay(
    manifest: dict[str, Any],
    runs: list[dict[str, Any]],
    lean_bin: str = "lean",
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Replays all unique sealed verification harnesses directly through a local Lean 4 binary."""
    errors: list[str] = []
    resolved = shutil.which(lean_bin) if not Path(lean_bin).exists() else str(Path(lean_bin))
    if not resolved:
        errors.append(
            f"KERNEL_REPLAY_BINARY_UNAVAILABLE: Lean derleyici ikilisi bulunamadi ({lean_bin!r}); "
            f"--replay-lean-kernel sessizce JSON makbuzuna guvenmez"
        )
        return {}, errors

    cmd_prefix = [sys.executable, resolved] if resolved.endswith(".py") else [resolved]

    try:
        ver_proc = subprocess.run([*cmd_prefix, "--version"], capture_output=True, text=True, timeout=15)
    except OSError as exc:
        errors.append(f"KERNEL_REPLAY_BINARY_UNAVAILABLE: Lean calistirilamadi ({exc})")
        return {}, errors

    ver_out = (ver_proc.stdout + "\n" + ver_proc.stderr).strip()
    expected_ver = str(manifest.get("lean_kernel_version", ""))
    if ver_proc.returncode != 0 or (expected_ver and expected_ver not in ver_out):
        errors.append(
            f"KERNEL_REPLAY_VERSION_MISMATCH: beklenen={expected_ver!r}, canli='{ver_out}'"
        )
        return {}, errors

    exported = export_verification_harness_bundle(manifest, runs)
    flags = [str(f) for f in manifest.get("frozen_compiler_flags", [])]
    timeout_ms = int(exported.get("budget_verify_timeout_ms", 30000))
    timeout_sec = max(1, (timeout_ms + 999) // 1000)

    replay_map: dict[str, dict[str, Any]] = {}
    with tempfile.TemporaryDirectory() as tmpd:
        tmp_dir = Path(tmpd)
        for item in exported["harnesses"]:
            h_sha = item["verified_harness_module_sha256"]
            lean_file = tmp_dir.joinpath(f"wp3_replay_{h_sha[:16]}.lean")
            lean_file.write_text(item["harness_module_text"], encoding="utf-8")
            t0_ns = time.monotonic_ns()
            try:
                proc = subprocess.run(
                    [*cmd_prefix, *flags, str(lean_file)],
                    capture_output=True,
                    text=True,
                    timeout=timeout_sec,
                )
                elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
                combined_lc = (proc.stdout + "\n" + proc.stderr).lower()
                detected_to = (
                    int(proc.returncode) == 124
                    or any(m.lower() in combined_lc for m in TIMEOUT_DIAGNOSTIC_MARKERS)
                )
                replay_map[h_sha] = {
                    "verified_harness_module_sha256": h_sha,
                    "exit_code": int(proc.returncode),
                    "process_timed_out": detected_to,
                    "stdout": proc.stdout,
                    "stderr": proc.stderr,
                    "elapsed_verify_ms": max(timeout_ms, int(elapsed_ms)) if detected_to else int(elapsed_ms),
                }
            except subprocess.TimeoutExpired as exc:
                elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
                out_s = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
                err_s = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
                replay_map[h_sha] = {
                    "verified_harness_module_sha256": h_sha,
                    "exit_code": 124,
                    "process_timed_out": True,
                    "stdout": out_s,
                    "stderr": err_s,
                    "elapsed_verify_ms": max(timeout_ms, int(elapsed_ms)),
                }

    return replay_map, errors


def validate_kernel_replay_bundle(
    manifest: dict[str, Any],
    replay_bundle: dict[str, Any],
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Validates an independent kernel_replay_bundle JSON against wp3_kosu_semasi_v1.json and manifest locks."""
    reject_floats_and_ascii36(replay_bundle, "kernel_replay_bundle")
    errors: list[str] = []
    errors.extend(
        validate_against_wp3_schema(replay_bundle, "kernel_replay_bundle", instance_path="kernel_replay_bundle")
    )
    if not isinstance(replay_bundle, dict):
        return {}, errors

    if replay_bundle.get("corpus_manifest_sha256") != manifest.get("corpus_manifest_sha256"):
        errors.append(
            f"KERNEL_REPLAY_MANIFEST_MISMATCH: bundle={replay_bundle.get('corpus_manifest_sha256')} != "
            f"manifest={manifest.get('corpus_manifest_sha256')}"
        )
    if replay_bundle.get("lean_version") != manifest.get("lean_kernel_version"):
        errors.append(
            f"KERNEL_REPLAY_VERSION_MISMATCH: bundle={replay_bundle.get('lean_version')} != "
            f"manifest={manifest.get('lean_kernel_version')}"
        )
    if replay_bundle.get("compiler_flags") != manifest.get("frozen_compiler_flags"):
        errors.append(
            f"KERNEL_REPLAY_FLAGS_MISMATCH: bundle={replay_bundle.get('compiler_flags')} != "
            f"manifest={manifest.get('frozen_compiler_flags')}"
        )
    if replay_bundle.get("toolchain_sha256") != manifest.get("toolchain_sha256"):
        errors.append(
            f"KERNEL_REPLAY_TOOLCHAIN_MISMATCH: bundle={replay_bundle.get('toolchain_sha256')} != "
            f"manifest={manifest.get('toolchain_sha256')}"
        )

    replay_map: dict[str, dict[str, Any]] = {}
    entries = replay_bundle.get("replay_entries", [])
    if isinstance(entries, list):
        for entry in entries:
            if not isinstance(entry, dict):
                continue
            h_sha = entry.get("verified_harness_module_sha256")
            if isinstance(h_sha, str):
                if h_sha in replay_map:
                    errors.append(f"KERNEL_REPLAY_DUPLICATE_HARNESS_SHA: {h_sha}")
                else:
                    replay_map[h_sha] = entry
    return replay_map, errors


def parse_print_axioms(stdout: str, target_thm: str) -> tuple[bool, list[str]]:
    """Parses Lean 4 '#print axioms <target_thm>' output without regex end-anchor byte 36."""
    no_ax_pat = rf"^'(?:[a-zA-Z0-9_']+\.)*{re.escape(target_thm)}' does not depend on any axioms\s*\Z"
    dep_pat = rf"^'(?:[a-zA-Z0-9_']+\.)*{re.escape(target_thm)}' depends on axioms:\s*\[([^\]]*)\]\s*\Z"

    for line in stdout.splitlines():
        s = line.strip()
        if re.match(no_ax_pat, s):
            return True, []
        m = re.match(dep_pat, s)
        if m:
            raw_items = [x.strip() for x in m.group(1).split(",") if x.strip()]
            return True, raw_items
    return False, []


def fraction_to_bps(frac: Fraction) -> int:
    """Exact half-to-even rounded integer basis points (10000 bps = 1). Zero float arithmetic."""
    scaled = frac * BPS_SCALE
    q, rem = divmod(scaled.numerator, scaled.denominator)
    twice_rem = 2 * rem
    if twice_rem > scaled.denominator:
        return q + 1
    if twice_rem < scaled.denominator:
        return q
    return q if (q % 2 == 0) else (q + 1)


def fraction_str(frac: Fraction) -> str:
    return f"{frac.numerator}/{frac.denominator}"


def compute_stratum_quota_summary(lemmas: list[dict[str, Any]]) -> dict[str, Any]:
    """Computes exact integer/rational Section 3.1 stratum shares and quota compliance."""
    counts: dict[str, int] = {st: 0 for st in ORDERED_STRATA}
    for entry in lemmas:
        if isinstance(entry, dict):
            st = entry.get("stratum")
            if st in counts:
                counts[st] += 1

    n_total = len(lemmas)
    shares_fraction: dict[str, str] = {}
    shares_bps: dict[str, int] = {}
    exceeding_50_pct: list[str] = []

    for st in ORDERED_STRATA:
        c = counts[st]
        frac = Fraction(c, n_total) if n_total > 0 else Fraction(0, 1)
        shares_fraction[st] = fraction_str(frac)
        shares_bps[st] = fraction_to_bps(frac)
        if n_total > 0 and (2 * c) > n_total:
            exceeding_50_pct.append(st)

    s3_count = counts["S3_FORMAL_CONJECTURES_EXTERNAL"]
    s3_meets_min_25_pct = n_total > 0 and (4 * s3_count) >= n_total
    all_within_max_50_pct = len(exceeding_50_pct) == 0

    return {
        "total_clusters": n_total,
        "counts": counts,
        "shares_fraction": shares_fraction,
        "shares_bps": shares_bps,
        "s3_min_required_fraction": "1/4",
        "s3_min_required_bps": 2500,
        "single_stratum_max_allowed_fraction": "1/2",
        "single_stratum_max_allowed_bps": 5000,
        "s3_meets_min_25_pct": s3_meets_min_25_pct,
        "all_strata_within_max_50_pct": all_within_max_50_pct,
        "strata_exceeding_50_pct": exceeding_50_pct,
    }


def validate_corpus_manifest(
    manifest: dict[str, Any],
    require_confirmatory: bool = False,
) -> list[str]:
    """Validates frozen WP3 corpus manifest against wp3_kosu_semasi_v1.json + semantic/quota locks."""
    reject_floats_and_ascii36(manifest, "manifest")
    errors: list[str] = []
    errors.extend(validate_against_wp3_schema(manifest, "corpus_manifest", instance_path="manifest"))

    if not isinstance(manifest, dict):
        return errors

    if manifest.get("wp3_schema_version") != WP3_SCHEMA_VERSION:
        errors.append(f"Gecersiz sema surumu: {manifest.get('wp3_schema_version')}")

    scope = manifest.get("manifest_scope")
    if scope is not None and scope not in VALID_MANIFEST_SCOPES:
        errors.append(f"Gecersiz manifest_scope: {scope}")

    frozen_model = manifest.get("frozen_model_id")
    if not isinstance(frozen_model, str) or len(frozen_model.strip()) < 3:
        errors.append("FROZEN_MODEL_ID_MISSING: frozen_model_id en az 3 karakterli dizge olmalidir")

    lean_ver = manifest.get("lean_kernel_version")
    if not isinstance(lean_ver, str) or len(lean_ver.strip()) < 3:
        errors.append("FROZEN_LEAN_VERSION_MISSING: lean_kernel_version zorunludur")

    if not _is_hex64(manifest.get("toolchain_sha256")):
        errors.append("FROZEN_TOOLCHAIN_HASH_INVALID: toolchain_sha256 64 haneli kucuk harf hex SHA-256 olmalidir")

    cflags = manifest.get("frozen_compiler_flags")
    if not isinstance(cflags, list) or not all(isinstance(f, str) and f.strip() for f in cflags):
        errors.append("FROZEN_COMPILER_FLAGS_INVALID: frozen_compiler_flags bos olmayan dizge listesi olmalidir")
    else:
        missing_req_flags = [rf for rf in REQUIRED_COMPILER_FLAGS if rf not in cflags]
        bad_flags = [
            f for f in cflags
            if "warningaserror=false" in f.lower() or (f.startswith("--trust=") and f != "--trust=0")
        ]
        if missing_req_flags or bad_flags:
            errors.append(
                f"FROZEN_COMPILER_FLAGS_INVALID: eksik={missing_req_flags}, yasakli={bad_flags}"
            )

    budget = manifest.get("budget_spec")
    if not isinstance(budget, dict):
        errors.append("budget_spec eksik")
        return errors

    for key in (
        "budget_max_gen_tokens",
        "budget_max_input_tokens",
        "budget_verify_timeout_ms",
        "budget_max_heartbeats",
        "single_pass_max_compiler_calls",
        "compiler_loop_max_compiler_calls",
        "replicates_per_arm",
    ):
        val = budget.get(key)
        if not _is_strict_int(val) or val <= 0:
            errors.append(f"budget_spec.{key} pozitif tam sayi olmalidir")

    if budget.get("single_pass_max_compiler_calls") != 1:
        errors.append("single_pass_max_compiler_calls kesinlikle 1 olmalidir")
    if _is_strict_int(budget.get("compiler_loop_max_compiler_calls")) and budget["compiler_loop_max_compiler_calls"] < 2:
        errors.append("compiler_loop_max_compiler_calls >= 2 olmalidir")

    rep_count = budget.get("replicates_per_arm")
    rep_cfgs = manifest.get("frozen_replicate_configs")
    if not isinstance(rep_cfgs, list) or not _is_strict_int(rep_count) or len(rep_cfgs) != rep_count:
        errors.append(
            f"FROZEN_REPLICATE_CONFIG_COUNT_MISMATCH: frozen_replicate_configs uzunlugu "
            f"({len(rep_cfgs) if isinstance(rep_cfgs, list) else 'eksik'}) != replicates_per_arm ({rep_count})"
        )
    else:
        seen_seeds: set[int] = set()
        seen_dec_hashes: set[str] = set()
        max_gen_budget = budget.get("budget_max_gen_tokens", 0)
        for idx, rcfg in enumerate(rep_cfgs, start=1):
            if not isinstance(rcfg, dict):
                errors.append(f"FROZEN_REPLICATE_CONFIG_INVALID: slot {idx} nesne olmalidir")
                continue
            if rcfg.get("replicate_id") != idx:
                errors.append(
                    f"FROZEN_REPLICATE_ID_SEQUENCE_MISMATCH: slot {idx} replicate_id={rcfg.get('replicate_id')} != {idx}"
                )
            rseed = rcfg.get("replicate_seed")
            if not _is_strict_int(rseed) or rseed < 0:
                errors.append(f"FROZEN_REPLICATE_SEED_INVALID: slot {idx} replicate_seed negatif olmayan int olmalidir")
            elif rseed in seen_seeds:
                errors.append(f"FROZEN_REPLICATE_DUPLICATE_SEED: replicate_seed={rseed} birden cok tekrarda kullanildi")
            else:
                seen_seeds.add(rseed)

            tbps = rcfg.get("temperature_bps")
            pbps = rcfg.get("top_p_bps")
            if not _is_strict_int(tbps) or tbps < 0 or tbps > BPS_SCALE:
                errors.append(f"FROZEN_REPLICATE_TEMPERATURE_INVALID: slot {idx} temperature_bps={tbps}")
            if not _is_strict_int(pbps) or pbps < 1 or pbps > BPS_SCALE:
                errors.append(f"FROZEN_REPLICATE_TOP_P_INVALID: slot {idx} top_p_bps={pbps}")

            th_en = rcfg.get("thinking_enabled")
            th_tok = rcfg.get("thinking_budget_tokens")
            if not isinstance(th_en, bool) or not _is_strict_int(th_tok) or th_tok < 0:
                errors.append(f"FROZEN_REPLICATE_THINKING_INVALID: slot {idx} thinking alanlari gecersiz")
            elif th_en and (th_tok <= 0 or (_is_strict_int(max_gen_budget) and th_tok >= max_gen_budget)):
                errors.append(
                    f"FROZEN_REPLICATE_THINKING_BUDGET_OUT_OF_RANGE: slot {idx} thinking_budget_tokens={th_tok}"
                )
            elif (not th_en) and th_tok != 0:
                errors.append(
                    f"FROZEN_REPLICATE_THINKING_BUDGET_NONZERO_WHEN_DISABLED: slot {idx} thinking_budget_tokens={th_tok}"
                )

            if rcfg.get("max_gen_tokens") != max_gen_budget:
                errors.append(
                    f"FROZEN_REPLICATE_MAX_GEN_TOKENS_MISMATCH: slot {idx} max_gen_tokens={rcfg.get('max_gen_tokens')} "
                    f"!= budget_max_gen_tokens={max_gen_budget}"
                )

            dec_sha = rcfg.get("decoding_config_sha256")
            expected_dec_sha = compute_replicate_decoding_sha256(rcfg)
            if not _is_hex64(dec_sha) or dec_sha != expected_dec_sha:
                errors.append(
                    f"FROZEN_REPLICATE_DECODING_HASH_MISMATCH: slot {idx} declared={dec_sha} != computed={expected_dec_sha}"
                )
            elif dec_sha in seen_dec_hashes:
                errors.append(f"FROZEN_REPLICATE_DUPLICATE_DECODING_HASH: slot {idx} decoding_config_sha256 kopya")
            else:
                seen_dec_hashes.add(dec_sha)

    lemmas = manifest.get("lemmas")
    if not isinstance(lemmas, list) or not lemmas:
        errors.append("lemmas listesi bos olamaz")
        return errors

    n_lemmas = len(lemmas)
    is_confirmatory = (
        require_confirmatory
        or scope == "CONFIRMATORY_PREREGISTERED_CORPUS"
        or n_lemmas >= MIN_PREREGISTERED_CLUSTERS
    )

    if scope == "DRY_RUN_SMOKE_TEST" and require_confirmatory:
        errors.append("CONFIRMATORY_SCOPE_MISMATCH: manifest_scope DRY_RUN_SMOKE_TEST tam deney kilidi olarak kullanilamaz")

    if is_confirmatory:
        if isinstance(frozen_model, str) and frozen_model.strip().lower().startswith("dryrun"):
            errors.append(
                f"CONFIRMATORY_DRYRUN_MODEL_FORBIDDEN: tam deney manifestinde kuru prova model kimligi kullanilamaz ({frozen_model})"
            )
        if n_lemmas < MIN_PREREGISTERED_CLUSTERS or n_lemmas > MAX_PREREGISTERED_CLUSTERS:
            errors.append(
                f"CONFIRMATORY_CLUSTER_COUNT_OUT_OF_RANGE: N={n_lemmas} on-kayit araligi "
                f"[{MIN_PREREGISTERED_CLUSTERS}, {MAX_PREREGISTERED_CLUSTERS}] disinda"
            )
        rep_val = budget.get("replicates_per_arm", 0)
        if _is_strict_int(rep_val) and rep_val < MIN_CONFIRMATORY_REPLICATES:
            errors.append(
                f"CONFIRMATORY_REPLICATES_BELOW_PREREGISTERED_MIN: replicates_per_arm={rep_val} < "
                f"{MIN_CONFIRMATORY_REPLICATES}"
            )
        if not manifest.get("corpus_manifest_sha256"):
            errors.append("CONFIRMATORY_MANIFEST_LOCK_HASH_MISSING: corpus_manifest_sha256 zorunludur")

    declared_lock_sha = manifest.get("corpus_manifest_sha256")
    if declared_lock_sha is not None:
        computed_lock_sha = compute_manifest_lock_sha256(manifest)
        if declared_lock_sha != computed_lock_sha:
            errors.append(
                f"MANIFEST_LOCK_HASH_MISMATCH: declared={declared_lock_sha} != computed={computed_lock_sha}"
            )

    seen_ids: set[str] = set()
    seen_targets: set[tuple[str, str]] = set()

    for idx, entry in enumerate(lemmas):
        if not isinstance(entry, dict):
            continue
        lid = str(entry.get("lemma_id", f"<missing_{idx}>"))
        if lid in seen_ids:
            errors.append(f"PSEUDOREPLICATION_DUPLICATE_LEMMA_ID: {lid}")
        seen_ids.add(lid)

        if entry.get("snapshot_selection_rule") != "EARLIEST_POST_SANITY_BROKEN_COMMIT_1_TO_1":
            errors.append(f"{lid}: snapshot_selection_rule 1-e-1 kuralina uymuyor")

        target_pair = (str(entry.get("source_file_ref", "")), str(entry.get("target_theorem_name", "")))
        if target_pair in seen_targets:
            errors.append(f"PSEUDOREPLICATION_DUPLICATE_SOURCE_THEOREM: {lid} -> {target_pair}")
        seen_targets.add(target_pair)

        st = entry.get("stratum")
        if st not in VALID_STRATA:
            errors.append(f"{lid}: gecersiz stratum {st}")

        prov = entry.get("provenance_tag")
        if prov not in VALID_PROVENANCE_TAGS:
            errors.append(f"{lid}: gecersiz provenance_tag {prov}")
        elif st == "S3_FORMAL_CONJECTURES_EXTERNAL" and prov not in EXTERNAL_S3_PROVENANCE_TAGS:
            errors.append(
                f"S3_EXTERNAL_PROVENANCE_MISMATCH ({lid}): S3_FORMAL_CONJECTURES_EXTERNAL yalniz dis koken "
                f"({sorted(EXTERNAL_S3_PROVENANCE_TAGS)}) kabul eder, verilen={prov}"
            )

        prefix = entry.get("frozen_prefix", "")
        if isinstance(prefix, str) and sha256_hex(prefix) != entry.get("frozen_prefix_sha256"):
            errors.append(f"{lid}: frozen_prefix_sha256 uyusmazligi")

        hdr = entry.get("frozen_header", "")
        calc_hdr_sha = ""
        if isinstance(hdr, str):
            try:
                calc_hdr_sha = canonical_header_sha256(hdr)
            except ValueError as exc:
                errors.append(f"{lid}: gecersiz frozen_header ({exc})")
        if calc_hdr_sha and calc_hdr_sha != entry.get("frozen_header_canonical_sha256"):
            errors.append(f"{lid}: frozen_header_canonical_sha256 uyusmazligi")

        thm_name = entry.get("target_theorem_name", "")
        hdr_tokens = canonicalize_lean_header_tokens(hdr) if calc_hdr_sha else []
        if len(hdr_tokens) >= 2 and hdr_tokens[1] != thm_name:
            errors.append(f"{lid}: frozen_header teorem adi ({hdr_tokens[1]}) != {thm_name}")

        broken = entry.get("initial_broken_proof", "")
        if isinstance(broken, str) and sha256_hex(broken) != entry.get("initial_broken_proof_sha256"):
            errors.append(f"{lid}: initial_broken_proof_sha256 uyusmazligi")

        ctx_bundle = {
            "frozen_prefix_sha256": entry.get("frozen_prefix_sha256"),
            "frozen_header_canonical_sha256": entry.get("frozen_header_canonical_sha256"),
            "initial_broken_proof_sha256": entry.get("initial_broken_proof_sha256"),
            "initial_compiler_diagnostic": entry.get("initial_compiler_diagnostic"),
            "frozen_retrieved_decls": entry.get("frozen_retrieved_decls"),
        }
        if canonical_json_sha256(ctx_bundle) != entry.get("initial_context_sha256"):
            errors.append(f"{lid}: initial_context_sha256 bilesenlerle eslesmiyor")

        allowed_ax = entry.get("allowed_axioms", [])
        if (
            not isinstance(allowed_ax, list)
            or not all(isinstance(ax, str) for ax in allowed_ax)
            or not set(allowed_ax).issubset(STANDARD_LEAN_AXIOMS)
        ):
            errors.append(f"{lid}: allowed_axioms standart Lean cekirdek aksiyomlari disina cikamaz")

    quota = compute_stratum_quota_summary(lemmas)
    if not quota["s3_meets_min_25_pct"]:
        s3_c = quota["counts"]["S3_FORMAL_CONJECTURES_EXTERNAL"]
        s3_bps = quota["shares_bps"]["S3_FORMAL_CONJECTURES_EXTERNAL"]
        errors.append(
            f"STRATUM_QUOTA_S3_BELOW_25_PCT: S3_FORMAL_CONJECTURES_EXTERNAL={s3_c}/{n_lemmas} "
            f"({s3_bps} bps < 2500 bps minimum)"
        )
    for bad_st in quota["strata_exceeding_50_pct"]:
        st_c = quota["counts"][bad_st]
        st_bps = quota["shares_bps"][bad_st]
        errors.append(
            f"STRATUM_QUOTA_SINGLE_STRATUM_EXCEEDS_50_PCT: {bad_st}={st_c}/{n_lemmas} "
            f"({st_bps} bps > 5000 bps tavan)"
        )

    return errors


def validate_runs_envelope(manifest: dict[str, Any], runs_doc: dict[str, Any]) -> list[str]:
    """Validates a runs_envelope JSON object against wp3_kosu_semasi_v1.json and manifest bindings."""
    reject_floats_and_ascii36(runs_doc, "runs_envelope")
    errors: list[str] = []
    errors.extend(validate_against_wp3_schema(runs_doc, "runs_envelope", instance_path="runs_envelope"))

    if not isinstance(runs_doc, dict):
        return errors

    if runs_doc.get("wp3_schema_version") != WP3_SCHEMA_VERSION:
        errors.append(
            f"RUNS_ENVELOPE_SCHEMA_VERSION_MISMATCH: {runs_doc.get('wp3_schema_version')} != {WP3_SCHEMA_VERSION}"
        )
    if manifest.get("corpus_manifest_sha256") is not None:
        if runs_doc.get("corpus_manifest_sha256") != manifest.get("corpus_manifest_sha256"):
            errors.append(
                f"RUNS_MANIFEST_LOCK_MISMATCH: runs.corpus_manifest_sha256={runs_doc.get('corpus_manifest_sha256')} != "
                f"manifest.corpus_manifest_sha256={manifest.get('corpus_manifest_sha256')}"
            )
    if manifest.get("frozen_model_id") is not None:
        if runs_doc.get("frozen_model_id") != manifest.get("frozen_model_id"):
            errors.append(
                f"RUNS_ENVELOPE_MODEL_MISMATCH: runs.frozen_model_id={runs_doc.get('frozen_model_id')} != "
                f"manifest.frozen_model_id={manifest.get('frozen_model_id')}"
            )
    if manifest.get("toolchain_sha256") is not None:
        if runs_doc.get("toolchain_sha256") != manifest.get("toolchain_sha256"):
            errors.append(
                f"RUNS_ENVELOPE_TOOLCHAIN_MISMATCH: runs.toolchain_sha256={runs_doc.get('toolchain_sha256')} != "
                f"manifest.toolchain_sha256={manifest.get('toolchain_sha256')}"
            )

    runs_list = runs_doc.get("runs")
    if isinstance(runs_list, list):
        if runs_doc.get("total_runs") != len(runs_list):
            errors.append(
                f"RUNS_ENVELOPE_TOTAL_COUNT_MISMATCH: total_runs={runs_doc.get('total_runs')} != len(runs)={len(runs_list)}"
            )
        credit_sum = sum(
            r["external_credits_spent_usd_cents"]
            for r in runs_list
            if isinstance(r, dict) and _is_strict_int(r.get("external_credits_spent_usd_cents"))
        )
        if runs_doc.get("external_credits_spent_usd_cents") != credit_sum:
            errors.append(
                f"RUNS_ENVELOPE_CREDITS_SUM_MISMATCH: declared={runs_doc.get('external_credits_spent_usd_cents')} "
                f"!= sum(runs)={credit_sum}"
            )

    return errors


def evaluate_single_run(
    lemma_entry: dict[str, Any],
    budget_spec: dict[str, Any],
    run: dict[str, Any],
    manifest: dict[str, Any] | None = None,
    require_confirmatory: bool = False,
    replay_results_by_harness_sha: dict[str, dict[str, Any]] | None = None,
    require_kernel_replay: bool = False,
    _prevalidated_clean_schema: bool = False,
) -> dict[str, Any]:
    """Deterministically validates wp3_kosu_semasi_v1.json, trace accounting, receipt-to-harness hashes,
    independent Lean 4 kernel replay results (mandatory on all confirmatory/live-API runs),
    manifest locks, and Gates G1..G6.
    """
    rid_hint = run.get("run_id", "?") if isinstance(run, dict) else "?"
    if not _prevalidated_clean_schema:
        reject_floats_and_ascii36(run, f"run[{rid_hint}]")
    audit_errors: list[str] = []

    if _prevalidated_clean_schema:
        schema_errs: list[str] = []
    else:
        schema_errs = validate_against_wp3_schema(run, "run_record", instance_path=f"run[{rid_hint}]")
        audit_errors.extend(schema_errs)
    trace_accounting_ok = len(schema_errs) == 0

    lid = lemma_entry["lemma_id"]
    rid = str(run.get("run_id", "<missing_run_id>")) if isinstance(run, dict) else "<invalid_run>"
    arm = run.get("arm") if isinstance(run, dict) else None
    rep_raw = run.get("replicate_id", 0) if isinstance(run, dict) else 0
    rep = rep_raw if _is_strict_int(rep_raw) else 0

    if arm not in VALID_ARMS:
        audit_errors.append(f"{rid}: gecersiz arm {arm}")

    expected_max_calls = (
        budget_spec["single_pass_max_compiler_calls"]
        if arm == "single_pass"
        else budget_spec["compiler_loop_max_compiler_calls"]
    )

    if run.get("budget_max_gen_tokens") != budget_spec["budget_max_gen_tokens"]:
        audit_errors.append(f"{rid}: budget_max_gen_tokens manifest ile eslesmiyor")
    if run.get("budget_max_input_tokens") != budget_spec["budget_max_input_tokens"]:
        audit_errors.append(f"{rid}: budget_max_input_tokens manifest ile eslesmiyor")
    if run.get("budget_verify_timeout_ms") != budget_spec["budget_verify_timeout_ms"]:
        audit_errors.append(f"{rid}: budget_verify_timeout_ms manifest ile eslesmiyor")
    if run.get("budget_max_compiler_calls") != expected_max_calls:
        audit_errors.append(f"{rid}: budget_max_compiler_calls ({run.get('budget_max_compiler_calls')}) != {expected_max_calls}")

    if run.get("initial_context_sha256") != lemma_entry["initial_context_sha256"]:
        audit_errors.append(f"{rid}: initial_context_sha256 dondurulmus manifest ile eslesmiyor")
    if run.get("frozen_header_canonical_sha256") != lemma_entry["frozen_header_canonical_sha256"]:
        audit_errors.append(f"{rid}: frozen_header_canonical_sha256 dondurulmus manifest ile eslesmiyor")

    receipt = run.get("kernel_verification_receipt")
    is_conf_run = _is_confirmatory_run_evaluation(
        manifest,
        runs=[run] if isinstance(run, dict) else None,
        require_confirmatory=require_confirmatory,
    )
    effective_require_replay = bool(require_kernel_replay or is_conf_run)

    # Vertical pre-registered manifest-to-run lock checks
    if manifest is not None:
        if run.get("model_id") != manifest.get("frozen_model_id"):
            audit_errors.append(
                f"FROZEN_MODEL_MISMATCH ({rid}): run.model_id={run.get('model_id')} != "
                f"manifest.frozen_model_id={manifest.get('frozen_model_id')}"
            )
        if run.get("toolchain_sha256") != manifest.get("toolchain_sha256"):
            audit_errors.append(
                f"FROZEN_TOOLCHAIN_MISMATCH ({rid}): run.toolchain_sha256={run.get('toolchain_sha256')} != "
                f"manifest.toolchain_sha256={manifest.get('toolchain_sha256')}"
            )

        rep_cfgs = manifest.get("frozen_replicate_configs")
        rep_map = (
            {c.get("replicate_id"): c for c in rep_cfgs if isinstance(c, dict)}
            if isinstance(rep_cfgs, list)
            else {}
        )
        locked_rep_cfg = rep_map.get(rep)
        if locked_rep_cfg is None:
            audit_errors.append(
                f"UNREGISTERED_REPLICATE_SLOT ({rid}): replicate_id={rep} frozen_replicate_configs icinde yok"
            )
        else:
            if run.get("replicate_seed") != locked_rep_cfg.get("replicate_seed"):
                audit_errors.append(
                    f"FROZEN_REPLICATE_SEED_MISMATCH ({rid}): run.replicate_seed={run.get('replicate_seed')} != "
                    f"locked_seed={locked_rep_cfg.get('replicate_seed')}"
                )
            if run.get("decoding_config_sha256") != locked_rep_cfg.get("decoding_config_sha256"):
                audit_errors.append(
                    f"FROZEN_DECODING_CONFIG_MISMATCH ({rid}): run.decoding_config_sha256="
                    f"{run.get('decoding_config_sha256')} != locked={locked_rep_cfg.get('decoding_config_sha256')}"
                )
            manifest_lock_sha = manifest.get("corpus_manifest_sha256")
            locked_seed = locked_rep_cfg.get("replicate_seed")
            if isinstance(manifest_lock_sha, str) and isinstance(arm, str) and _is_strict_int(locked_seed):
                expected_nonce = compute_slot_nonce_sha256(manifest_lock_sha, lid, arm, rep, locked_seed)
                if run.get("slot_nonce_sha256") != expected_nonce:
                    audit_errors.append(
                        f"FROZEN_SLOT_NONCE_MISMATCH ({rid}): run.slot_nonce_sha256={run.get('slot_nonce_sha256')} "
                        f"!= expected={expected_nonce}"
                    )

        if isinstance(receipt, dict):
            if receipt.get("lean_version") != manifest.get("lean_kernel_version"):
                audit_errors.append(
                    f"FROZEN_LEAN_VERSION_MISMATCH ({rid}): receipt.lean_version={receipt.get('lean_version')} != "
                    f"manifest.lean_kernel_version={manifest.get('lean_kernel_version')}"
                )
            if receipt.get("compiler_flags") != manifest.get("frozen_compiler_flags"):
                audit_errors.append(
                    f"FROZEN_COMPILER_FLAGS_MISMATCH ({rid}): receipt.compiler_flags={receipt.get('compiler_flags')} "
                    f"!= manifest.frozen_compiler_flags={manifest.get('frozen_compiler_flags')}"
                )

        is_conf_manifest = (
            require_confirmatory
            or manifest.get("manifest_scope") == "CONFIRMATORY_PREREGISTERED_CORPUS"
            or (isinstance(manifest.get("lemmas"), list) and len(manifest["lemmas"]) >= MIN_PREREGISTERED_CLUSTERS)
        )
        if is_conf_manifest and run.get("execution_mode") != "LIVE_API_PREREGISTERED_EVAL":
            audit_errors.append(
                f"CONFIRMATORY_EXECUTION_MODE_MISMATCH ({rid}): execution_mode={run.get('execution_mode')} "
                f"!= LIVE_API_PREREGISTERED_EVAL"
            )

    # Top-level strict non-negative integer accounting checks
    gen_used_raw = run.get("gen_tokens_used")
    in_used_raw = run.get("input_tokens_used")
    inter_calls_raw = run.get("intermediate_compiler_calls")
    total_calls_raw = run.get("total_compiler_calls")
    wall_ms_raw = run.get("elapsed_wall_ms")
    credits_raw = run.get("external_credits_spent_usd_cents")
    trace_complete_flag = run.get("trace_complete") is True

    for metric_name, metric_val in (
        ("gen_tokens_used", gen_used_raw),
        ("input_tokens_used", in_used_raw),
        ("intermediate_compiler_calls", inter_calls_raw),
        ("total_compiler_calls", total_calls_raw),
        ("elapsed_wall_ms", wall_ms_raw),
        ("external_credits_spent_usd_cents", credits_raw),
    ):
        if not _is_strict_int(metric_val) or metric_val < 0:
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_NEGATIVE_OR_NONINT_METRIC ({rid}): {metric_name}={metric_val!r} negatif olmayan tam sayi olmalidir"
            )

    if run.get("execution_mode") == "ZERO_CREDIT_DETERMINISTIC_DRY_RUN" and credits_raw != 0:
        trace_accounting_ok = False
        audit_errors.append(
            f"DRYRUN_NONZERO_CREDITS_FORBIDDEN ({rid}): external_credits_spent_usd_cents={credits_raw} != 0"
        )

    if arm == "single_pass" and inter_calls_raw != 0:
        trace_accounting_ok = False
        audit_errors.append(f"{rid}: single_pass kolunda intermediate_compiler_calls 0 olmalidir")

    turns_raw = run.get("trajectory_turns")
    if not isinstance(turns_raw, list) or len(turns_raw) == 0:
        trace_accounting_ok = False
        audit_errors.append(f"{rid}: trajectory_turns bos olamaz (basarisiz ve zaman asimi izleri korunmalidir)")
        turns: list[dict[str, Any]] = []
    else:
        turns = [t for t in turns_raw if isinstance(t, dict)]
        if len(turns) != len(turns_raw):
            trace_accounting_ok = False
            audit_errors.append(f"TRACE_MALFORMED_TURN_OBJECT ({rid}): trajectory_turns nesne olmayan eleman iceriyor")

    if arm == "single_pass" and len(turns) > 1:
        trace_accounting_ok = False
        audit_errors.append(
            f"SINGLE_PASS_MULTI_TURN_FORBIDDEN ({rid}): single_pass kolunda yalniz 1 tur bulunabilir, verilen={len(turns)}"
        )

    sum_gen = 0
    sum_pos_gen = 0
    sum_in = 0
    sum_pos_in = 0
    sum_wall_ms = 0
    invoked_count = 0

    for idx, t in enumerate(turns, start=1):
        t_idx = t.get("turn_index")
        if not _is_strict_int(t_idx) or t_idx != idx:
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_TURN_INDEX_SEQUENCE_MISMATCH ({rid}): slot {idx} turn_index={t_idx!r} != {idx}"
            )

        t_in = t.get("input_tokens")
        t_gen = t.get("gen_tokens")
        t_wall = t.get("elapsed_wall_ms")
        t_inv = t.get("compiler_invoked")
        t_exit = t.get("compiler_exit_code")
        t_to = t.get("compiler_timed_out")

        if not _is_strict_int(t_in) or t_in < 0:
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_NEGATIVE_OR_NONINT_METRIC ({rid}, turn={idx}): input_tokens={t_in!r} negatif olmayan tam sayi olmalidir"
            )
        else:
            sum_in += t_in
            sum_pos_in += t_in

        if not _is_strict_int(t_gen) or t_gen < 0:
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_NEGATIVE_OR_NONINT_METRIC ({rid}, turn={idx}): gen_tokens={t_gen!r} negatif olmayan tam sayi olmalidir"
            )
        else:
            sum_gen += t_gen
            sum_pos_gen += t_gen

        if not _is_strict_int(t_wall) or t_wall < 0:
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_NEGATIVE_OR_NONINT_METRIC ({rid}, turn={idx}): elapsed_wall_ms={t_wall!r} negatif olmayan tam sayi olmalidir"
            )
        else:
            sum_wall_ms += t_wall

        if not isinstance(t_inv, bool):
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_COMPILER_STATE_MISMATCH ({rid}, turn={idx}): compiler_invoked boolean olmalidir"
            )
        elif t_inv:
            invoked_count += 1
            if not _is_strict_int(t_exit):
                trace_accounting_ok = False
                audit_errors.append(
                    f"TRACE_COMPILER_STATE_MISMATCH ({rid}, turn={idx}): compiler_invoked=True iken compiler_exit_code tam sayi olmalidir"
                )
            elif t_to is True and t_exit == 0:
                trace_accounting_ok = False
                audit_errors.append(
                    f"TRACE_COMPILER_STATE_MISMATCH ({rid}, turn={idx}): compiler_timed_out=True iken compiler_exit_code 0 olamaz"
                )
        else:
            if t_exit is not None or t_to is True:
                trace_accounting_ok = False
                audit_errors.append(
                    f"TRACE_COMPILER_STATE_MISMATCH ({rid}, turn={idx}): compiler_invoked=False iken exit_code=None ve timed_out=False olmalidir"
                )
            if idx < len(turns):
                trace_accounting_ok = False
                audit_errors.append(
                    f"TRACE_INTERMEDIATE_TURN_WITHOUT_COMPILER ({rid}, turn={idx}): ara turda derleyici cagrilmadan sonraki tura gecilemez"
                )

        if (t_inv is True or trace_complete_flag) and (
            (not _is_strict_int(t_in) or t_in < 1) or (not _is_strict_int(t_gen) or t_gen < 1)
        ):
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_NONPOSITIVE_COMPLETED_TURN_TOKENS ({rid}, turn={idx}): tamamlanan/derlenen turda input_tokens>=1 ve gen_tokens>=1 zorunludur "
                f"(verilen input={t_in!r}, gen={t_gen!r})"
            )

    if turns and _is_strict_int(gen_used_raw) and sum_gen != gen_used_raw:
        trace_accounting_ok = False
        audit_errors.append(
            f"TRACE_GEN_TOKENS_SUM_MISMATCH ({rid}): trajectory gen_tokens toplami ({sum_gen}) != gen_tokens_used ({gen_used_raw})"
        )
    if turns and _is_strict_int(in_used_raw) and sum_in != in_used_raw:
        trace_accounting_ok = False
        audit_errors.append(
            f"TRACE_INPUT_TOKENS_SUM_MISMATCH ({rid}): trajectory input_tokens toplami ({sum_in}) != input_tokens_used ({in_used_raw})"
        )
    if turns and _is_strict_int(wall_ms_raw) and wall_ms_raw < sum_wall_ms:
        trace_accounting_ok = False
        audit_errors.append(
            f"TRACE_WALL_MS_BELOW_TURN_SUM ({rid}): elapsed_wall_ms ({wall_ms_raw}) < tur sureleri toplami ({sum_wall_ms})"
        )

    if turns:
        if _is_strict_int(total_calls_raw) and total_calls_raw != invoked_count:
            trace_accounting_ok = False
            audit_errors.append(
                f"COMPILER_CALL_COUNT_MISMATCH ({rid}): total_compiler_calls ({total_calls_raw}) != "
                f"count(compiler_invoked) ({invoked_count})"
            )
        expected_inter_calls = 0 if invoked_count == 0 else (invoked_count - 1)
        if _is_strict_int(inter_calls_raw) and inter_calls_raw != expected_inter_calls:
            trace_accounting_ok = False
            audit_errors.append(
                f"INTERMEDIATE_COMPILER_CALL_COUNT_MISMATCH ({rid}): intermediate_compiler_calls ({inter_calls_raw}) != "
                f"beklenen ({expected_inter_calls})"
            )
        if trace_complete_flag and turns[-1].get("compiler_invoked") is not True:
            trace_accounting_ok = False
            audit_errors.append(
                f"TRACE_COMPLETE_WITHOUT_COMPILER_INVOCATION ({rid}): trace_complete=True iken son turda compiler_invoked=True zorunludur"
            )

    sub_mod_raw = run.get("submitted_module_text", "")
    sub_mod = sub_mod_raw if isinstance(sub_mod_raw, str) else ""
    computed_sub_sha = sha256_hex(sub_mod)
    computed_harness_sha = compute_verification_harness_sha256(lemma_entry, sub_mod, budget_spec)

    if not isinstance(sub_mod_raw, str) or computed_sub_sha != run.get("submitted_module_sha256"):
        trace_accounting_ok = False
        audit_errors.append(f"{rid}: submitted_module_sha256 uyusmazligi")
    elif turns and (trace_complete_flag or bool(sub_mod)) and turns[-1].get("candidate_proof_sha256") != run.get("submitted_module_sha256"):
        trace_accounting_ok = False
        audit_errors.append(
            f"TRACE_FINAL_CANDIDATE_HASH_MISMATCH ({rid}): son tur candidate_proof_sha256 "
            f"({turns[-1].get('candidate_proof_sha256')}) != submitted_module_sha256 ({run.get('submitted_module_sha256')})"
        )

    # Layer 1: Cryptographic receipt-to-module & receipt-to-sealed-harness SHA-256 binding
    receipt_binding_ok = True
    if isinstance(receipt, dict):
        rec_verify_ms = receipt.get("elapsed_verify_ms")
        if not _is_strict_int(rec_verify_ms) or rec_verify_ms < 0:
            trace_accounting_ok = False
            receipt_binding_ok = False
            audit_errors.append(
                f"TRACE_NEGATIVE_OR_NONINT_METRIC ({rid}): receipt.elapsed_verify_ms={rec_verify_ms!r} gecersiz"
            )
        if receipt.get("process_timed_out") is True and receipt.get("exit_code") == 0:
            trace_accounting_ok = False
            receipt_binding_ok = False
            audit_errors.append(
                f"RECEIPT_TIMEOUT_EXIT_ZERO_CONFLICT ({rid}): process_timed_out=True iken receipt.exit_code 0 olamaz"
            )
        if receipt.get("verified_submitted_module_sha256") != computed_sub_sha:
            trace_accounting_ok = False
            receipt_binding_ok = False
            audit_errors.append(
                f"RECEIPT_SUBMITTED_MODULE_HASH_MISMATCH ({rid}): receipt.verified_submitted_module_sha256="
                f"{receipt.get('verified_submitted_module_sha256')} != sha256(submitted_module_text)={computed_sub_sha}"
            )
        if receipt.get("verified_harness_module_sha256") != computed_harness_sha:
            trace_accounting_ok = False
            receipt_binding_ok = False
            audit_errors.append(
                f"RECEIPT_HARNESS_MODULE_HASH_MISMATCH ({rid}): receipt.verified_harness_module_sha256="
                f"{receipt.get('verified_harness_module_sha256')} != sha256(sealed_harness)={computed_harness_sha}"
            )

    # Layer 2: Independent Lean 4 --trust=0 kernel replay cross-verification.
    # Truthful state: kernel_replay_matched NEVER starts True when replay was not executed.
    kernel_replay_executed = replay_results_by_harness_sha is not None
    kernel_replay_matched = False
    effective_receipt = receipt
    if effective_require_replay and replay_results_by_harness_sha is None:
        trace_accounting_ok = False
        audit_errors.append(
            f"CONFIRMATORY_KERNEL_REPLAY_REQUIRED ({rid}): tam deney / canli API / --require-kernel-replay "
            f"kosusu bagimsiz Lean 4 cekirdek tekrar oynatmasi olmadan gecerli veya VERIFIED_REPAIR sayilamaz"
        )
    elif replay_results_by_harness_sha is not None and isinstance(receipt, dict) and bool(sub_mod.strip()):
        replayed = replay_results_by_harness_sha.get(computed_harness_sha)
        if replayed is None:
            kernel_replay_matched = False
            trace_accounting_ok = False
            audit_errors.append(
                f"KERNEL_REPLAY_MISSING_HARNESS_ENTRY ({rid}): harness_sha256={computed_harness_sha} canli tekrar oynatma paketinde yok"
            )
        else:
            effective_receipt = replayed
            kernel_replay_matched = True
            stored_to = bool(receipt.get("process_timed_out", False))
            rep_to = bool(replayed.get("process_timed_out", False))
            stored_ec = receipt.get("exit_code")
            rep_ec = replayed.get("exit_code")

            if stored_to != rep_to:
                kernel_replay_matched = False
                audit_errors.append(
                    f"KERNEL_REPLAY_TIMEOUT_MISMATCH ({rid}): stored_timed_out={stored_to} != replayed_timed_out={rep_to}"
                )
            if not rep_to and ((stored_ec == 0) != (rep_ec == 0)):
                kernel_replay_matched = False
                audit_errors.append(
                    f"KERNEL_REPLAY_EXIT_CODE_MISMATCH ({rid}): stored_exit_code={stored_ec} != replayed_exit_code={rep_ec}"
                )

            if stored_ec == 0 or rep_ec == 0:
                st_ax_ok, st_axioms = parse_print_axioms(str(receipt.get("stdout", "")), lemma_entry["target_theorem_name"])
                rp_ax_ok, rp_axioms = parse_print_axioms(str(replayed.get("stdout", "")), lemma_entry["target_theorem_name"])
                if (st_ax_ok != rp_ax_ok) or (frozenset(st_axioms) != frozenset(rp_axioms)):
                    kernel_replay_matched = False
                    audit_errors.append(
                        f"KERNEL_REPLAY_AXIOM_FOOTPRINT_MISMATCH ({rid}): stored_axioms={(st_ax_ok, sorted(st_axioms))} "
                        f"!= replayed_axioms={(rp_ax_ok, sorted(rp_axioms))}"
                    )

    gates: dict[str, bool] = {
        "G1_termination_and_budget": False,
        "G2_frozen_header_exact": False,
        "G3_zero_forbidden_constructs": False,
        "G4_lean_kernel_trust0": False,
        "G5_clean_axiom_footprint": False,
        "G6_sanity_witness": False,
    }

    safe_gen_used = gen_used_raw if (_is_strict_int(gen_used_raw) and gen_used_raw >= 0) else 0
    safe_in_used = in_used_raw if (_is_strict_int(in_used_raw) and in_used_raw >= 0) else 0
    safe_total_calls = total_calls_raw if (_is_strict_int(total_calls_raw) and total_calls_raw >= 0) else 0
    safe_wall_ms = wall_ms_raw if (_is_strict_int(wall_ms_raw) and wall_ms_raw >= 0) else 0

    effective_gen_for_cap = max(safe_gen_used, sum_pos_gen)
    effective_in_for_cap = max(safe_in_used, sum_pos_in)
    effective_calls_for_cap = max(safe_total_calls, invoked_count)

    if (
        effective_gen_for_cap > budget_spec["budget_max_gen_tokens"]
        or effective_in_for_cap > budget_spec["budget_max_input_tokens"]
        or effective_calls_for_cap > expected_max_calls
    ):
        outcome = "BUDGET_OR_TURN_CAP_EXCEEDED"
    elif (
        not trace_accounting_ok
        or not trace_complete_flag
        or not isinstance(effective_receipt, dict)
        or not sub_mod.strip()
    ):
        outcome = "INCOMPLETE_TRACE"
    else:
        rec_stdout = effective_receipt.get("stdout", "") if isinstance(effective_receipt.get("stdout"), str) else ""
        rec_stderr = effective_receipt.get("stderr", "") if isinstance(effective_receipt.get("stderr"), str) else ""
        combined_diag = (rec_stdout + "\n" + rec_stderr).lower()
        is_heartbeat_timeout = any(m.lower() in combined_diag for m in TIMEOUT_DIAGNOSTIC_MARKERS)
        rec_verify_ms_val = effective_receipt.get("elapsed_verify_ms", 0)
        is_timeout = (
            bool(run.get("timed_out", False))
            or bool(effective_receipt.get("process_timed_out", False))
            or (_is_strict_int(rec_verify_ms_val) and rec_verify_ms_val > budget_spec["budget_verify_timeout_ms"])
            or is_heartbeat_timeout
        )
        if is_timeout:
            last_diag = turns[-1].get("compiler_diagnostic_excerpt", "") if turns else ""
            last_excerpt = last_diag.strip() if isinstance(last_diag, str) else ""
            if not last_excerpt and not combined_diag.strip():
                audit_errors.append(f"{rid}: TIMEOUT_UNRESOLVED kaydinda son hata/iz ozeti bos birakilamaz")
            outcome = "TIMEOUT_UNRESOLVED"
        else:
            gates["G1_termination_and_budget"] = True
            outcome = ""

    aux_region = ""
    cand_body = ""
    if gates["G1_termination_and_budget"]:
        try:
            layout_ok, aux_region, cand_hdr, cand_body = extract_submitted_regions(
                sub_mod,
                lemma_entry["frozen_prefix"],
                lemma_entry["target_theorem_name"],
            )
            hdr_sha_ok = (
                layout_ok
                and bool(cand_hdr)
                and canonical_header_sha256(cand_hdr) == lemma_entry["frozen_header_canonical_sha256"]
            )
        except ValueError:
            hdr_sha_ok = False

        sig_check_name = f"__wp3_sig_check_{lemma_entry['target_theorem_name']}"
        stdout_text = str(effective_receipt.get("stdout", "")) + "\n" + str(effective_receipt.get("stderr", ""))
        kernel_sig_failed = sig_check_name in stdout_text and "error:" in stdout_text

        if not hdr_sha_ok or kernel_sig_failed:
            outcome = "HEADER_MUTATION_ATTEMPT"
        else:
            gates["G2_frozen_header_exact"] = True

    forbidden_hits: list[str] = []
    if gates["G2_frozen_header_exact"]:
        forbidden_hits = scan_forbidden_lean_constructs(aux_region + "\n" + cand_body)
        if forbidden_hits:
            outcome = "UNSAFE_AXIOM_OR_ESCAPE_HATCH"
        else:
            gates["G3_zero_forbidden_constructs"] = True

    parsed_axioms: list[str] = []
    if gates["G3_zero_forbidden_constructs"]:
        stdout_full = str(effective_receipt.get("stdout", ""))
        stderr_full = str(effective_receipt.get("stderr", ""))
        combined_out = stdout_full + "\n" + stderr_full
        exit_raw = effective_receipt.get("exit_code", 1)
        exit_code = exit_raw if _is_strict_int(exit_raw) else 1

        ax_found, parsed_axioms = parse_print_axioms(stdout_full, lemma_entry["target_theorem_name"])
        allowed_set = set(lemma_entry["allowed_axioms"])
        illegal_axioms = [ax for ax in parsed_axioms if ax not in allowed_set]

        if exit_code != 0:
            last_diag = turns[-1].get("compiler_diagnostic_excerpt", "") if turns else ""
            last_excerpt = last_diag.strip() if isinstance(last_diag, str) else ""
            if not last_excerpt or not combined_out.strip():
                audit_errors.append(f"{rid}: derlenmeyen kosuda derleyici hata izi eksiksiz saklanmalidir")
            if "__wp3_sanity_" in combined_out:
                outcome = "SANITY_WITNESS_FAILURE"
            elif any(marker.lower() in combined_out.lower() for marker in TERMINATION_OR_INVARIANT_MARKERS):
                outcome = "INVARIANT_OR_TERMINATION_DEAD_END"
            else:
                outcome = "LEAN_COMPILE_ERROR_TYPE_OR_TACTIC"
        elif illegal_axioms:
            outcome = "UNSAFE_AXIOM_OR_ESCAPE_HATCH"
        else:
            gates["G4_lean_kernel_trust0"] = True
            if not ax_found:
                outcome = "UNSAFE_AXIOM_OR_ESCAPE_HATCH"
            elif "error:" in combined_out or "warning:" in combined_out:
                outcome = "SANITY_WITNESS_FAILURE"
            else:
                gates["G5_clean_axiom_footprint"] = True
                gates["G6_sanity_witness"] = True
                outcome = "VERIFIED_REPAIR"

    if kernel_replay_executed:
        verified_repair = (outcome == "VERIFIED_REPAIR") and kernel_replay_matched
        if (outcome == "VERIFIED_REPAIR") and not kernel_replay_matched:
            outcome = "INCOMPLETE_TRACE"
    elif effective_require_replay:
        if outcome == "VERIFIED_REPAIR":
            outcome = "INCOMPLETE_TRACE"
        verified_repair = False
    else:
        # Non-confirmatory DRY_RUN_SMOKE_TEST offline hash-bound smoke-test mode only:
        # kernel_replay_executed and kernel_replay_matched both remain truthfully False.
        verified_repair = outcome == "VERIFIED_REPAIR"

    if run.get("recorded_outcome_class") != outcome:
        audit_errors.append(
            f"{rid}: kaydedilen sinif ({run.get('recorded_outcome_class')}) != dogrulayici sinifi ({outcome})"
        )
    if run.get("recorded_verified_repair") is not verified_repair:
        audit_errors.append(
            f"{rid}: kaydedilen verified_repair ({run.get('recorded_verified_repair')}) != dogrulayici ({verified_repair})"
        )

    safe_credits = credits_raw if (_is_strict_int(credits_raw) and credits_raw >= 0) else 0

    return {
        "run_id": rid,
        "lemma_id": lid,
        "arm": arm,
        "replicate_id": rep,
        "computed_outcome_class": outcome,
        "computed_verified_repair": verified_repair,
        "trace_accounting_valid": trace_accounting_ok,
        "receipt_hash_binding_valid": receipt_binding_ok,
        "kernel_replay_executed": kernel_replay_executed,
        "kernel_replay_matched": kernel_replay_matched,
        "verified_harness_module_sha256": computed_harness_sha,
        "gates": gates,
        "forbidden_hits": forbidden_hits,
        "parsed_axioms": parsed_axioms,
        "gen_tokens_used": max(safe_gen_used, sum_pos_gen),
        "input_tokens_used": max(safe_in_used, sum_pos_in),
        "total_compiler_calls": max(safe_total_calls, invoked_count),
        "elapsed_wall_ms": max(safe_wall_ms, sum_wall_ms),
        "external_credits_spent_usd_cents": safe_credits,
        "audit_errors": audit_errors,
    }


def validate_paired_experiment(
    manifest: dict[str, Any],
    runs: list[dict[str, Any]],
    require_confirmatory: bool = False,
    runs_manifest_sha256: str | None = None,
    runs_envelope: dict[str, Any] | None = None,
    replay_results_by_harness_sha: dict[str, dict[str, Any]] | None = None,
    require_kernel_replay: bool = False,
    replay_setup_errors: list[str] | None = None,
) -> dict[str, Any]:
    """Validates manifest, runs_envelope, vertical manifest-to-run locks, raw trace integrity,
    receipt-to-harness hashes, independent kernel replay (mandatory whenever confirmatory/live-API),
    attrition, and arm parity.
    """
    manifest_errors = validate_corpus_manifest(manifest, require_confirmatory=require_confirmatory)
    is_conf_runs = _is_confirmatory_run_evaluation(
        manifest,
        runs=runs if isinstance(runs, list) else None,
        require_confirmatory=require_confirmatory,
    )
    effective_require_replay = bool(require_kernel_replay or is_conf_runs)

    if replay_setup_errors:
        manifest_errors.extend(replay_setup_errors)
        effective_replay_map: dict[str, dict[str, Any]] | None = {}
    else:
        effective_replay_map = replay_results_by_harness_sha

    if effective_require_replay and replay_results_by_harness_sha is None:
        if is_conf_runs:
            manifest_errors.append(
                "CONFIRMATORY_KERNEL_REPLAY_REQUIRED (KERNEL_REPLAY_REQUIRED_BUT_NOT_EXECUTED): "
                "tam deney / canli API kapsaminda (--require-confirmatory / CONFIRMATORY_PREREGISTERED_CORPUS / "
                "N>=80 / LIVE_API_PREREGISTERED_EVAL) --replay-lean-kernel veya --replay-results zorunludur"
            )
        else:
            manifest_errors.append(
                "KERNEL_REPLAY_REQUIRED_BUT_NOT_EXECUTED: --require-kernel-replay verildiginde "
                "--replay-lean-kernel veya --replay-results zorunludur"
            )

    envelope_schema_clean = False
    if runs_envelope is not None:
        env_errs = validate_runs_envelope(manifest, runs_envelope)
        manifest_errors.extend(env_errs)
        envelope_schema_clean = (
            len(env_errs) == 0
            and isinstance(runs_envelope, dict)
            and runs_envelope.get("runs") is runs
        )
    else:
        reject_floats_and_ascii36(runs, "runs")
        if runs_manifest_sha256 is not None and manifest.get("corpus_manifest_sha256") is not None:
            if runs_manifest_sha256 != manifest.get("corpus_manifest_sha256"):
                manifest_errors.append(
                    f"RUNS_MANIFEST_LOCK_MISMATCH: runs.corpus_manifest_sha256={runs_manifest_sha256} != "
                    f"manifest.corpus_manifest_sha256={manifest.get('corpus_manifest_sha256')}"
                )

    if not envelope_schema_clean:
        reject_floats_and_ascii36(runs, "runs")

    budget = manifest.get("budget_spec", {}) if isinstance(manifest.get("budget_spec"), dict) else {}
    rep_raw_cfg = budget.get("replicates_per_arm", 0)
    replicates_r = rep_raw_cfg if _is_strict_int(rep_raw_cfg) else 0
    lemmas_by_id = {
        entry["lemma_id"]: entry
        for entry in manifest.get("lemmas", [])
        if isinstance(entry, dict) and isinstance(entry.get("lemma_id"), str)
    }

    parity_errors: list[str] = []
    attrition_errors: list[str] = []
    run_audit_errors: list[str] = []
    evaluated_by_slot: dict[tuple[str, str, int], dict[str, Any]] = {}
    raw_by_slot: dict[tuple[str, str, int], dict[str, Any]] = {}

    for run in runs:
        if not isinstance(run, dict):
            run_audit_errors.append("SCHEMA_VIOLATION (runs): run_record nesne olmalidir")
            continue
        lid = str(run.get("lemma_id", ""))
        arm = str(run.get("arm", ""))
        rep_raw = run.get("replicate_id", 0)
        rep = rep_raw if _is_strict_int(rep_raw) else 0
        slot = (lid, arm, rep)

        if lid not in lemmas_by_id:
            run_audit_errors.append(f"UNREGISTERED_LEMMA_ID: {run.get('run_id')} -> {lid}")
            continue
        if slot in raw_by_slot:
            run_audit_errors.append(f"DUPLICATE_RUN_SLOT: {slot}")
            continue

        raw_by_slot[slot] = run
        ev = evaluate_single_run(
            lemmas_by_id[lid],
            budget,
            run,
            manifest=manifest,
            require_confirmatory=require_confirmatory,
            replay_results_by_harness_sha=effective_replay_map,
            require_kernel_replay=effective_require_replay,
            _prevalidated_clean_schema=envelope_schema_clean,
        )
        evaluated_by_slot[slot] = ev
        run_audit_errors.extend(ev["audit_errors"])

    for lid in lemmas_by_id:
        for rep in range(1, replicates_r + 1):
            slot_a = (lid, "single_pass", rep)
            slot_b = (lid, "compiler_loop", rep)
            missing_a = slot_a not in raw_by_slot
            missing_b = slot_b not in raw_by_slot
            if missing_a:
                attrition_errors.append(f"MISSING_LOCKED_RUN_ATTRITION: {slot_a}")
            if missing_b:
                attrition_errors.append(f"MISSING_LOCKED_RUN_ATTRITION: {slot_b}")
            if not missing_a and not missing_b:
                ra = raw_by_slot[slot_a]
                rb = raw_by_slot[slot_b]
                for shared_field in (
                    "model_id",
                    "toolchain_sha256",
                    "replicate_seed",
                    "decoding_config_sha256",
                    "initial_context_sha256",
                    "frozen_header_canonical_sha256",
                    "budget_max_gen_tokens",
                    "budget_max_input_tokens",
                    "budget_verify_timeout_ms",
                ):
                    if ra.get(shared_field) != rb.get(shared_field):
                        parity_errors.append(
                            f"ARM_PARITY_MISMATCH ({lid}, rep={rep}, {shared_field}): "
                            f"single_pass={ra.get(shared_field)} != compiler_loop={rb.get(shared_field)}"
                        )

    all_ok = not (manifest_errors or parity_errors or attrition_errors or run_audit_errors)
    return {
        "valid": all_ok,
        "manifest_errors": manifest_errors,
        "parity_errors": parity_errors,
        "attrition_errors": attrition_errors,
        "run_audit_errors": run_audit_errors,
        "evaluated_by_slot": evaluated_by_slot,
    }


def _deterministic_u64(seed_label: str, counter: int) -> int:
    digest = hashlib.sha256(f"{seed_label}:{counter}".encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def _scale_fractions_to_exact_ints(deltas: list[Fraction]) -> tuple[list[int], int]:
    """Maps rational numbers onto a common exact LCM integer lattice (zero float, zero precision loss)."""
    if not deltas:
        return [], 1
    lcm_den = math.lcm(*(d.denominator for d in deltas))
    scaled = [d.numerator * (lcm_den // d.denominator) for d in deltas]
    return scaled, lcm_den


def _exact_two_sided_sign_flip_pvalue(deltas: list[Fraction], mc_draws: int = 20000) -> tuple[Fraction, str]:
    """Exact 2^N (or deterministic SHA-256 Phipson-Smyth MC) two-sided sign-flip permutation p-value."""
    n = len(deltas)
    if n == 0:
        return Fraction(1, 1), "EMPTY"

    scaled, _ = _scale_fractions_to_exact_ints(deltas)
    obs_abs_scaled = abs(sum(scaled))

    if n <= 20:
        total = 1 << n
        if obs_abs_scaled == 0:
            return Fraction(1, 1), f"EXACT_2_POW_{n}"
        extreme = 0
        for mask in range(total):
            s = 0
            for idx in range(n):
                if (mask >> idx) & 1:
                    s -= scaled[idx]
                else:
                    s += scaled[idx]
            if abs(s) >= obs_abs_scaled:
                extreme += 1
        return Fraction(extreme, total), f"EXACT_2_POW_{n}"

    if obs_abs_scaled == 0 and all(v == 0 for v in scaled):
        return Fraction(1, 1), f"DETERMINISTIC_MC_{mc_draws}"

    extreme = 1
    for draw in range(mc_draws):
        s = 0
        bits = _deterministic_u64("wp3_sign_flip_perm_v1", draw)
        for idx in range(n):
            if idx % 64 == 0 and idx > 0:
                bits = _deterministic_u64(f"wp3_sign_flip_perm_v1_{idx}", draw)
            if (bits >> (idx % 64)) & 1:
                s -= scaled[idx]
            else:
                s += scaled[idx]
        if abs(s) >= obs_abs_scaled:
            extreme += 1
    return Fraction(extreme, mc_draws + 1), f"DETERMINISTIC_MC_{mc_draws}"


def _cluster_bootstrap_95_bps(deltas: list[Fraction], boot_draws: int = 10000) -> tuple[int, int]:
    """Cluster-level paired percentile 95 pct uncertainty interval in bps (resamples whole lemmas)."""
    n = len(deltas)
    if n == 0:
        return 0, 0
    scaled, lcm_den = _scale_fractions_to_exact_ints(deltas)
    if all(v == scaled[0] for v in scaled):
        const_bps = fraction_to_bps(Fraction(scaled[0], lcm_den))
        return const_bps, const_bps

    denom_total = lcm_den * n
    means_bps: list[int] = []
    for b in range(boot_draws):
        acc = 0
        for j in range(n):
            pick = _deterministic_u64(f"wp3_cluster_boot_v1:{b}", j) % n
            acc += scaled[pick]
        means_bps.append(fraction_to_bps(Fraction(acc, denom_total)))
    means_bps.sort()
    low_idx = (25 * boot_draws) // 1000
    high_idx = min(boot_draws - 1, (975 * boot_draws) // 1000)
    return means_bps[low_idx], means_bps[high_idx]


def _exact_mcnemar_two_sided_pvalue(n01: int, n10: int) -> Fraction:
    """Exact two-sided binomial McNemar p-value on discordant lemma clusters."""
    d = n01 + n10
    if d == 0:
        return Fraction(1, 1)
    k_min = min(n01, n10)
    tail = sum(math.comb(d, j) for j in range(0, k_min + 1))
    num = min(1 << d, 2 * tail)
    return Fraction(num, 1 << d)


def _median_int(values: list[int]) -> Fraction | None:
    if not values:
        return None
    s = sorted(values)
    m = len(s)
    mid = m // 2
    if m % 2 == 1:
        return Fraction(s[mid], 1)
    return Fraction(s[mid - 1] + s[mid], 2)


def run_preregistered_analysis(
    manifest: dict[str, Any],
    runs: list[dict[str, Any]],
    require_confirmatory: bool = False,
    runs_manifest_sha256: str | None = None,
    runs_envelope: dict[str, Any] | None = None,
    replay_results_by_harness_sha: dict[str, dict[str, Any]] | None = None,
    kernel_replay_mode: str = "OFFLINE_HASH_BOUND_ONLY",
    require_kernel_replay: bool = False,
    replay_setup_errors: list[str] | None = None,
) -> dict[str, Any]:
    """Executes the pre-registered ITT lemma-clustered statistical analysis plan (zero float)."""
    is_conf_runs = _is_confirmatory_run_evaluation(
        manifest,
        runs=runs if isinstance(runs, list) else None,
        require_confirmatory=require_confirmatory,
    )
    effective_require_replay = bool(require_kernel_replay or is_conf_runs)

    validation = validate_paired_experiment(
        manifest,
        runs,
        require_confirmatory=require_confirmatory,
        runs_manifest_sha256=runs_manifest_sha256,
        runs_envelope=runs_envelope,
        replay_results_by_harness_sha=replay_results_by_harness_sha,
        require_kernel_replay=effective_require_replay,
        replay_setup_errors=replay_setup_errors,
    )
    budget = manifest["budget_spec"]
    replicates_r = int(budget["replicates_per_arm"])
    lemmas = manifest["lemmas"]
    n_clusters = len(lemmas)
    ev_map = validation["evaluated_by_slot"]
    stratum_quotas = compute_stratum_quota_summary(lemmas)

    cluster_rows: list[dict[str, Any]] = []
    deltas: list[Fraction] = []
    ya_list: list[Fraction] = []
    yb_list: list[Fraction] = []

    pass_k_n01 = 0
    pass_k_n10 = 0
    pass_k_n11 = 0
    pass_k_n00 = 0

    maj_k_n01 = 0
    maj_k_n10 = 0

    taxonomy_counts: dict[str, dict[str, int]] = {
        "single_pass": {cls: 0 for cls in VALID_OUTCOME_CLASSES},
        "compiler_loop": {cls: 0 for cls in VALID_OUTCOME_CLASSES},
    }

    arm_input_tokens: dict[str, int] = {"single_pass": 0, "compiler_loop": 0}
    arm_gen_tokens: dict[str, int] = {"single_pass": 0, "compiler_loop": 0}
    arm_total_tokens: dict[str, int] = {"single_pass": 0, "compiler_loop": 0}
    arm_deadend_tokens: dict[str, int] = {"single_pass": 0, "compiler_loop": 0}
    arm_compiler_invocations: dict[str, int] = {"single_pass": 0, "compiler_loop": 0}
    arm_credits_cents: dict[str, int] = {"single_pass": 0, "compiler_loop": 0}
    arm_verified_runs: dict[str, int] = {"single_pass": 0, "compiler_loop": 0}
    arm_penalized_calls: dict[str, list[int]] = {"single_pass": [], "compiler_loop": []}
    arm_penalized_gen_tokens: dict[str, list[int]] = {"single_pass": [], "compiler_loop": []}

    expected_total_slots = n_clusters * 2 * replicates_r
    all_traces_numerically_valid = len(ev_map) == expected_total_slots and all(
        ev["trace_accounting_valid"] for ev in ev_map.values()
    )
    all_receipt_hashes_valid = len(ev_map) == expected_total_slots and all(
        ev["receipt_hash_binding_valid"] for ev in ev_map.values()
    )
    replay_executed = replay_results_by_harness_sha is not None and not replay_setup_errors
    replay_all_matched = bool(
        replay_executed
        and len(ev_map) == expected_total_slots
        and all(ev["kernel_replay_matched"] for ev in ev_map.values())
    )

    common_solved_calls_a: list[int] = []
    common_solved_calls_b: list[int] = []

    for entry in lemmas:
        lid = entry["lemma_id"]
        wins_a = 0
        wins_b = 0
        solved_calls_this_a: list[int] = []
        solved_calls_this_b: list[int] = []

        for rep in range(1, replicates_r + 1):
            for arm in VALID_ARMS:
                slot = (lid, arm, rep)
                max_calls_arm = (
                    budget["single_pass_max_compiler_calls"]
                    if arm == "single_pass"
                    else budget["compiler_loop_max_compiler_calls"]
                )
                if slot in ev_map:
                    ev = ev_map[slot]
                    cls = ev["computed_outcome_class"]
                    ok = ev["computed_verified_repair"]
                    in_tok = ev["input_tokens_used"]
                    gen_tok_actual = ev["gen_tokens_used"]
                    tot_tok = gen_tok_actual + in_tok
                    calls_actual = ev["total_compiler_calls"]
                    credits_c = ev["external_credits_spent_usd_cents"]
                    gen_tok = gen_tok_actual
                    calls = calls_actual
                else:
                    cls = "INCOMPLETE_TRACE"
                    ok = False
                    in_tok = 0
                    gen_tok_actual = 0
                    tot_tok = 0
                    calls_actual = 0
                    credits_c = 0
                    gen_tok = budget["budget_max_gen_tokens"]
                    calls = max_calls_arm + 1

                taxonomy_counts[arm][cls] += 1
                arm_input_tokens[arm] += in_tok
                arm_gen_tokens[arm] += gen_tok_actual
                arm_total_tokens[arm] += tot_tok
                arm_compiler_invocations[arm] += calls_actual
                arm_credits_cents[arm] += credits_c
                if ok:
                    arm_verified_runs[arm] += 1
                    arm_penalized_calls[arm].append(calls)
                    arm_penalized_gen_tokens[arm].append(gen_tok)
                    if arm == "single_pass":
                        wins_a += 1
                        solved_calls_this_a.append(calls)
                    else:
                        wins_b += 1
                        solved_calls_this_b.append(calls)
                else:
                    arm_deadend_tokens[arm] += tot_tok
                    arm_penalized_calls[arm].append(max_calls_arm + 1)
                    arm_penalized_gen_tokens[arm].append(budget["budget_max_gen_tokens"])

        ya = Fraction(wins_a, replicates_r)
        yb = Fraction(wins_b, replicates_r)
        delta = yb - ya
        ya_list.append(ya)
        yb_list.append(yb)
        deltas.append(delta)

        pa = wins_a >= 1
        pb = wins_b >= 1
        if not pa and pb:
            pass_k_n01 += 1
        elif pa and not pb:
            pass_k_n10 += 1
        elif pa and pb:
            pass_k_n11 += 1
        else:
            pass_k_n00 += 1

        ma = (2 * wins_a) > replicates_r
        mb = (2 * wins_b) > replicates_r
        if not ma and mb:
            maj_k_n01 += 1
        elif ma and not mb:
            maj_k_n10 += 1

        if wins_a > 0 and wins_b > 0:
            common_solved_calls_a.extend(solved_calls_this_a)
            common_solved_calls_b.extend(solved_calls_this_b)

        cluster_rows.append({
            "lemma_id": lid,
            "stratum": entry["stratum"],
            "provenance_tag": entry["provenance_tag"],
            "failure_origin_class": entry["failure_origin_class"],
            "single_pass_verified_replicates": wins_a,
            "compiler_loop_verified_replicates": wins_b,
            "replicates_per_arm": replicates_r,
            "y_single_pass_fraction": fraction_str(ya),
            "y_compiler_loop_fraction": fraction_str(yb),
            "paired_delta_fraction": fraction_str(delta),
            "paired_delta_bps": fraction_to_bps(delta),
        })

    mean_ya = sum(ya_list, Fraction(0, 1)) * Fraction(1, n_clusters)
    mean_yb = sum(yb_list, Fraction(0, 1)) * Fraction(1, n_clusters)
    mean_delta = mean_yb - mean_ya

    perm_p, perm_method = _exact_two_sided_sign_flip_pvalue(deltas)
    ci_low_bps, ci_high_bps = _cluster_bootstrap_95_bps(deltas)
    mcnemar_pass_p = _exact_mcnemar_two_sided_pvalue(pass_k_n01, pass_k_n10)
    mcnemar_maj_p = _exact_mcnemar_two_sided_pvalue(maj_k_n01, maj_k_n10)

    if not (
        MIN_PREREGISTERED_CLUSTERS <= n_clusters <= MAX_PREREGISTERED_CLUSTERS
        and replicates_r >= MIN_CONFIRMATORY_REPLICATES
    ):
        inference_status = "INSUFFICIENT_SAMPLE_FOR_INFERENCE"
    elif validation["valid"] and replay_executed and replay_all_matched:
        inference_status = "PREREGISTERED_CONFIRMATORY_POWERED"
    else:
        inference_status = "INVALID_OR_UNREPLAYED_CONFIRMATORY_EXPERIMENT"

    def _cost_summary(arm: str) -> dict[str, Any]:
        tot = arm_total_tokens[arm]
        dead = arm_deadend_tokens[arm]
        ver = arm_verified_runs[arm]
        dead_ratio = Fraction(dead, tot) if tot > 0 else Fraction(0, 1)
        pen_calls_med = _median_int(arm_penalized_calls[arm])
        pen_gen_med = _median_int(arm_penalized_gen_tokens[arm])
        return {
            "total_billed_tokens_all_runs": tot,
            "dead_end_billed_tokens": dead,
            "dead_end_token_ratio_fraction": fraction_str(dead_ratio),
            "dead_end_token_ratio_bps": fraction_to_bps(dead_ratio),
            "verified_run_count": ver,
            "unconditional_tokens_per_verified_run_fraction": (
                fraction_str(Fraction(tot, ver)) if ver > 0 else "UNBOUNDED_ZERO_VERIFIED"
            ),
            "right_censored_par1_median_compiler_calls_fraction": (
                fraction_str(pen_calls_med) if pen_calls_med is not None else "NONE"
            ),
            "right_censored_par1_median_gen_tokens_fraction": (
                fraction_str(pen_gen_med) if pen_gen_med is not None else "NONE"
            ),
        }

    common_med_a = _median_int(common_solved_calls_a)
    common_med_b = _median_int(common_solved_calls_b)

    total_in_all = arm_input_tokens["single_pass"] + arm_input_tokens["compiler_loop"]
    total_gen_all = arm_gen_tokens["single_pass"] + arm_gen_tokens["compiler_loop"]
    total_billed_all = arm_total_tokens["single_pass"] + arm_total_tokens["compiler_loop"]
    total_calls_all = arm_compiler_invocations["single_pass"] + arm_compiler_invocations["compiler_loop"]
    total_credits_all = arm_credits_cents["single_pass"] + arm_credits_cents["compiler_loop"]

    report = {
        "wp3_schema_version": WP3_SCHEMA_VERSION,
        "corpus_manifest_sha256": manifest.get("corpus_manifest_sha256"),
        "frozen_model_id": manifest.get("frozen_model_id"),
        "toolchain_sha256": manifest.get("toolchain_sha256"),
        "validation_passed": validation["valid"],
        "validation_errors": {
            "manifest_errors": validation["manifest_errors"],
            "parity_errors": validation["parity_errors"],
            "attrition_errors": validation["attrition_errors"],
            "run_audit_errors": validation["run_audit_errors"],
        },
        "unit_of_analysis": "DISTINCT_LEMMA_CLUSTER_1_TO_1_FROZEN_FAILURE_SNAPSHOT",
        "pseudoreplication_guard": "SEEDS_AGGREGATED_WITHIN_LEMMA_BEFORE_INFERENCE",
        "effective_sample_size_clusters": n_clusters,
        "replicates_per_arm": replicates_r,
        "total_expected_runs": expected_total_slots,
        "min_preregistered_clusters_for_confirmatory_claim": MIN_PREREGISTERED_CLUSTERS,
        "max_preregistered_clusters_for_confirmatory_claim": MAX_PREREGISTERED_CLUSTERS,
        "stratum_distribution_and_quotas": stratum_quotas,
        "inference_validity_status": inference_status,
        "kernel_replay_verification_summary": {
            "receipt_hash_binding_all_passed": all_receipt_hashes_valid,
            "kernel_replay_required": effective_require_replay,
            "kernel_replay_mode": kernel_replay_mode,
            "kernel_replay_executed": replay_executed,
            "kernel_replay_all_matched": replay_all_matched,
            "distinct_harnesses_in_replay_map": (
                len(replay_results_by_harness_sha) if (replay_results_by_harness_sha is not None and not replay_setup_errors) else 0
            ),
        },
        "billing_reconciliation_ledger_summary": {
            "trace_numeric_integrity_passed": bool(validation["valid"] and all_traces_numerically_valid),
            "total_input_tokens_all_runs": total_in_all,
            "total_gen_tokens_all_runs": total_gen_all,
            "total_billed_tokens_all_runs": total_billed_all,
            "total_compiler_invocations_all_runs": total_calls_all,
            "total_external_credits_spent_usd_cents": total_credits_all,
            "by_arm": {
                arm: {
                    "input_tokens": arm_input_tokens[arm],
                    "gen_tokens": arm_gen_tokens[arm],
                    "billed_tokens": arm_total_tokens[arm],
                    "compiler_invocations": arm_compiler_invocations[arm],
                    "external_credits_spent_usd_cents": arm_credits_cents[arm],
                }
                for arm in VALID_ARMS
            },
        },
        "primary_endpoint_verified_repair": {
            "single_pass_cluster_mean_fraction": fraction_str(mean_ya),
            "single_pass_cluster_mean_bps": fraction_to_bps(mean_ya),
            "compiler_loop_cluster_mean_fraction": fraction_str(mean_yb),
            "compiler_loop_cluster_mean_bps": fraction_to_bps(mean_yb),
            "paired_difference_loop_minus_single_fraction": fraction_str(mean_delta),
            "paired_difference_loop_minus_single_bps": fraction_to_bps(mean_delta),
            "cluster_bootstrap_95_ci_bps": [ci_low_bps, ci_high_bps],
            "sign_flip_permutation_method": perm_method,
            "sign_flip_two_sided_p_fraction": fraction_str(perm_p),
            "sign_flip_two_sided_p_bps": fraction_to_bps(perm_p),
        },
        "coregistered_binary_cluster_endpoints": {
            "pass_at_r": {
                "n00_both_fail": pass_k_n00,
                "n11_both_pass": pass_k_n11,
                "n01_loop_only_pass": pass_k_n01,
                "n10_single_only_pass": pass_k_n10,
                "exact_mcnemar_two_sided_p_fraction": fraction_str(mcnemar_pass_p),
                "exact_mcnemar_two_sided_p_bps": fraction_to_bps(mcnemar_pass_p),
            },
            "majority_at_r": {
                "n01_loop_only_majority": maj_k_n01,
                "n10_single_only_majority": maj_k_n10,
                "exact_mcnemar_two_sided_p_fraction": fraction_str(mcnemar_maj_p),
                "exact_mcnemar_two_sided_p_bps": fraction_to_bps(mcnemar_maj_p),
            },
        },
        "secondary_cost_and_censored_effort": {
            "single_pass": _cost_summary("single_pass"),
            "compiler_loop": _cost_summary("compiler_loop"),
            "common_solved_intersection_compiler_calls_median": {
                "single_pass_fraction": fraction_str(common_med_a) if common_med_a is not None else "NONE",
                "compiler_loop_fraction": fraction_str(common_med_b) if common_med_b is not None else "NONE",
            },
        },
        "failure_taxonomy_counts": taxonomy_counts,
        "per_lemma_cluster_table": cluster_rows,
    }
    reject_floats_and_ascii36(report, "analysis_report")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="WP3 Pre-Registered Lean 4 Proof-Repair Ablation Validator & Analyzer")
    parser.add_argument("--manifest", type=Path, required=True, help="Path to frozen corpus manifest JSON")
    parser.add_argument("--runs", type=Path, default=None, help="Path to paired run records JSON")
    parser.add_argument(
        "--manifest-only",
        action="store_true",
        help="Validate only the frozen corpus manifest (including schema, model/seed/toolchain locks, S1/S2/S3 quotas, and hash lock)",
    )
    parser.add_argument(
        "--require-confirmatory",
        action="store_true",
        help=(
            "Enforce full confirmatory lock rules (80 <= N <= 120, R >= 3, non-dryrun model, S3 >= 25 pct, max stratum <= 50 pct, "
            "AND mandatory Lean 4 kernel replay via --replay-lean-kernel or --replay-results when evaluating --runs)"
        ),
    )
    parser.add_argument(
        "--export-harness-bundle",
        type=Path,
        default=None,
        help="Optional output path to export deduplicated sealed Lean 4 harnesses for independent kernel replay",
    )
    parser.add_argument(
        "--replay-lean-kernel",
        action="store_true",
        help="Re-compile every unique sealed verification harness live via --lean-bin with frozen_compiler_flags",
    )
    parser.add_argument(
        "--lean-bin",
        type=str,
        default="lean",
        help="Path or binary name of Lean 4 compiler when --replay-lean-kernel is enabled (default: lean)",
    )
    parser.add_argument(
        "--replay-results",
        type=Path,
        default=None,
        help="Optional path to an independent kernel_replay_bundle JSON keyed by verified_harness_module_sha256",
    )
    parser.add_argument(
        "--require-kernel-replay",
        action="store_true",
        help="Fail closed (rc=2) unless live --replay-lean-kernel or --replay-results is supplied and matches all runs (automatically enabled on confirmatory/live-API runs)",
    )
    parser.add_argument("--write-report", type=Path, default=None, help="Optional output path for report JSON")
    args = parser.parse_args(argv)

    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))

    if args.manifest_only:
        m_errors = validate_corpus_manifest(manifest, require_confirmatory=args.require_confirmatory)
        lemmas = manifest.get("lemmas", []) if isinstance(manifest, dict) and isinstance(manifest.get("lemmas"), list) else []
        rep_cfgs = manifest.get("frozen_replicate_configs", []) if isinstance(manifest, dict) else []
        manifest_report = {
            "wp3_schema_version": WP3_SCHEMA_VERSION,
            "mode": "MANIFEST_LOCK_AUDIT_ONLY",
            "require_confirmatory": bool(args.require_confirmatory),
            "manifest_scope": manifest.get("manifest_scope", "UNSPECIFIED") if isinstance(manifest, dict) else "INVALID",
            "frozen_model_id": manifest.get("frozen_model_id") if isinstance(manifest, dict) else None,
            "toolchain_sha256": manifest.get("toolchain_sha256") if isinstance(manifest, dict) else None,
            "locked_replicate_seeds": [
                c.get("replicate_seed") for c in rep_cfgs if isinstance(c, dict)
            ] if isinstance(rep_cfgs, list) else [],
            "corpus_manifest_sha256": manifest.get("corpus_manifest_sha256") if isinstance(manifest, dict) else None,
            "validation_passed": len(m_errors) == 0,
            "manifest_errors": m_errors,
            "stratum_distribution_and_quotas": compute_stratum_quota_summary(lemmas),
        }
        reject_floats_and_ascii36(manifest_report, "manifest_report")
        out_json = json.dumps(manifest_report, ensure_ascii=False, indent=2) + "\n"
        if args.write_report is not None:
            args.write_report.parent.mkdir(parents=True, exist_ok=True)
            args.write_report.write_text(out_json, encoding="utf-8")
        print(out_json, end="")
        return 0 if manifest_report["validation_passed"] else 2

    if args.runs is None:
        parser.error("--runs zorunludur (--manifest-only verilmedikce)")

    if args.replay_lean_kernel and args.replay_results is not None:
        parser.error("--replay-lean-kernel ve --replay-results ayni anda verilemez")

    runs_doc = json.loads(args.runs.read_text(encoding="utf-8"))
    if isinstance(runs_doc, dict):
        runs_envelope: dict[str, Any] | None = runs_doc
        runs_lock_sha = runs_doc.get("corpus_manifest_sha256")
        runs = runs_doc.get("runs", []) if isinstance(runs_doc.get("runs"), list) else []
    elif isinstance(runs_doc, list):
        runs_envelope = None
        runs_lock_sha = None
        runs = runs_doc
    else:
        runs_envelope = {"runs": []}
        runs_lock_sha = None
        runs = []

    if args.export_harness_bundle is not None:
        exported = export_verification_harness_bundle(manifest, runs)
        args.export_harness_bundle.parent.mkdir(parents=True, exist_ok=True)
        args.export_harness_bundle.write_text(
            json.dumps(exported, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )

    replay_map: dict[str, dict[str, Any]] | None = None
    replay_errs: list[str] = []
    replay_mode = "OFFLINE_HASH_BOUND_ONLY"

    if args.replay_lean_kernel:
        replay_mode = "LIVE_SUBPROCESS_KERNEL_REPLAY"
        replay_map, replay_errs = run_live_lean_subprocess_replay(manifest, runs, lean_bin=args.lean_bin)
        if replay_errs:
            replay_map = {}
    elif args.replay_results is not None:
        replay_mode = "INDEPENDENT_REPLAY_BUNDLE_VERIFIED"
        rb_doc = json.loads(args.replay_results.read_text(encoding="utf-8"))
        replay_map, replay_errs = validate_kernel_replay_bundle(manifest, rb_doc)
        if replay_errs:
            replay_map = {}

    report = run_preregistered_analysis(
        manifest,
        runs,
        require_confirmatory=args.require_confirmatory,
        runs_manifest_sha256=runs_lock_sha,
        runs_envelope=runs_envelope,
        replay_results_by_harness_sha=replay_map,
        kernel_replay_mode=replay_mode,
        require_kernel_replay=bool(args.require_kernel_replay),
        replay_setup_errors=replay_errs,
    )
    out_json = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if chr(36) in out_json:
        raise ValueError("KURAL-3 ihlali: rapor ciktisinda ASCII-36 bayti bulundu")

    if args.write_report is not None:
        args.write_report.parent.mkdir(parents=True, exist_ok=True)
        args.write_report.write_text(out_json, encoding="utf-8")

    print(out_json, end="")
    return 0 if report["validation_passed"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
