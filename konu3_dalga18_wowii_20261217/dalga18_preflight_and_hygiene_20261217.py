#!/usr/bin/env python3
"""Dalga-18 PR Disiplini, Palomar v0.4 Mechanical Preflight ve Cok-Kanalli Sevkiyat Araci.

KONU-3-LEAN4-META-DENETIM / KOMUTAN-DALGA-20261217-18-fsporkulubu9 / KOL-10:
1. Challenge.lean module basligi bekcisi (source.module_required regresyon onleyici).
2. Solution.lean module basligi ve yorum-haric Lean 4 lexer duzeyinde yasakli jeton bekcisi
   (sorry, admit, native_decide, axiom, Lean.ofReduceBool vb.).
3. comparator.json icinde external_kernels yasagi (yerinde_cmp.sh sozlesmesi) ve
   permitted_axioms == ["propext", "Quot.sound", "Classical.choice"] zorunlulugu.
4. formalization.yaml v0.4 zorunlu 10 blok ve teorem hizalama dogrulamasi.
5. Paket genelinde 0 chr(36) ve .py dosyalarinda 0 ast.Assert hijyen denetimi.
6. Deterministik SHA256SUMS, Palomar registration identity SHA-256 ve cok-kanalli sevkiyat plani.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import io
import json
import os
import pathlib
import re
import shutil
import sys
import tempfile
import unittest
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

try:
    import yaml as _yaml_mod  # type: ignore
except Exception:
    _yaml_mod = None

ASCII_DOLLAR_BYTE = 36
DOLLAR_CHR = chr(ASCII_DOLLAR_BYTE)
APOSTROPHE_CHR = chr(39)
GUILLEMET_OPEN = "\u00ab"
GUILLEMET_CLOSE = "\u00bb"

CANONICAL_PERMITTED_AXIOMS: Tuple[str, ...] = (
    "propext",
    "Quot.sound",
    "Classical.choice",
)
CANONICAL_AXIOM_SET: Set[str] = set(CANONICAL_PERMITTED_AXIOMS)

MANDATORY_FORMALIZATION_V04_BLOCKS: Tuple[str, ...] = (
    "version",
    "project",
    "classification",
    "sources",
    "related_formalizations",
    "status",
    "automation",
    "fidelity",
    "review",
    "alignment",
)

IGNORED_DIR_NAMES: Set[str] = {
    ".lake",
    ".git",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".surumler",
    ".cache",
}

FORBIDDEN_SOLUTION_IDENTS: Dict[str, str] = {
    "sorry": "sorry",
    "admit": "admit",
    "native_decide": "native_decide",
    "axiom": "axiom",
    "sorryAx": "sorryAx",
    "ofReduceBool": "Lean.ofReduceBool",
    "Lean.ofReduceBool": "Lean.ofReduceBool",
    "ofReduceNat": "Lean.ofReduceNat",
    "Lean.ofReduceNat": "Lean.ofReduceNat",
    "trustCompiler": "trustCompiler",
    "Lean.trustCompiler": "trustCompiler",
    "skipKernelTC": "skipKernelTC",
    "proofAsSorry": "proofAsSorry",
    "lcProof": "lcProof",
    "implemented_by": "implemented_by",
    "unsafe": "unsafe",
}

REPO_SLUG_RE = re.compile(r"\A[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z")
PALOMAR_ID_RE = re.compile(r"\APALOMAR-\d{4}-\d{2}-\d{2}-\d{6}\Z")
TOP_YAML_KEY_RE = re.compile(r"\A([A-Za-z_][A-Za-z0-9_]*):(?:\s*(.*))?\Z")
PALOMAR_ENTRY_PREFIX = "https://palomar-registry.org/entry.html?id="


class LeanLexError(ValueError):
    """Raised when a Lean 4 source file has unclosed block comments or strings."""


class LeanToken:
    """Single Lean 4 lexical token with 1-indexed line and column coordinates."""

    def __init__(self, kind: str, value: str, line: int, col: int) -> None:
        self.kind = kind
        self.value = value
        self.line = line
        self.col = col

    def to_dict(self) -> Dict[str, Any]:
        return {
            "kind": self.kind,
            "value": self.value,
            "line": self.line,
            "col": self.col,
        }


def tokenize_lean4(source: str) -> List[LeanToken]:
    """Tokenize Lean 4 source while stripping nested block comments and line comments."""
    tokens: List[LeanToken] = []
    n = len(source)
    i = 0
    line = 1
    col = 1

    while i < n:
        ch = source[i]
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
        if ch in (" ", "\t", "\r", "\f", "\v"):
            i += 1
            col += 1
            continue

        # Nested block comment /- ... -/ (including doc-comment /-- ... -/)
        if i + 1 < n and ch == "/" and source[i + 1] == "-":
            start_line = line
            start_col = col
            is_doc = (
                i + 2 < n
                and source[i + 2] == "-"
                and not (i + 3 < n and source[i + 3] == "/")
            )
            i += 2
            col += 2
            depth = 1
            while i < n and depth > 0:
                if i + 1 < n and source[i] == "/" and source[i + 1] == "-":
                    depth += 1
                    i += 2
                    col += 2
                elif i + 1 < n and source[i] == "-" and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                    col += 2
                elif source[i] == "\n":
                    i += 1
                    line += 1
                    col = 1
                else:
                    i += 1
                    col += 1
            if depth != 0:
                raise LeanLexError(
                    f"Unclosed block comment starting at {start_line}:{start_col}"
                )
            if is_doc:
                tokens.append(LeanToken("DOC_COMMENT", "/--", start_line, start_col))
            continue

        # Line comment -- ...
        if i + 1 < n and ch == "-" and source[i + 1] == "-":
            while i < n and source[i] != "\n":
                i += 1
                col += 1
            continue

        # String literal "..."
        if ch == "\"":
            start_line = line
            start_col = col
            i += 1
            col += 1
            buf: List[str] = []
            closed = False
            while i < n:
                c = source[i]
                if c == "\\":
                    if i + 1 >= n:
                        raise LeanLexError(
                            f"Unterminated string escape at {line}:{col}"
                        )
                    buf.append(source[i : i + 2])
                    if source[i + 1] == "\n":
                        line += 1
                        col = 1
                    else:
                        col += 2
                    i += 2
                elif c == "\"":
                    i += 1
                    col += 1
                    closed = True
                    break
                elif c == "\n":
                    buf.append(c)
                    i += 1
                    line += 1
                    col = 1
                else:
                    buf.append(c)
                    i += 1
                    col += 1
            if not closed:
                raise LeanLexError(
                    f"Unterminated string literal starting at {start_line}:{start_col}"
                )
            tokens.append(LeanToken("STRING", "".join(buf), start_line, start_col))
            continue

        # Guillemet identifier
        if ch == GUILLEMET_OPEN:
            start_line = line
            start_col = col
            i += 1
            col += 1
            start_idx = i
            while i < n and source[i] != GUILLEMET_CLOSE:
                if source[i] == "\n":
                    raise LeanLexError(
                        f"Unterminated guillemet identifier at {start_line}:{start_col}"
                    )
                i += 1
                col += 1
            if i >= n:
                raise LeanLexError(
                    f"Unterminated guillemet identifier at {start_line}:{start_col}"
                )
            val = source[start_idx:i]
            i += 1
            col += 1
            tokens.append(LeanToken("IDENT", val, start_line, start_col))
            continue

        # Character literal at token boundary (identifiers consume trailing apostrophes below)
        if ch == APOSTROPHE_CHR:
            if (
                i + 2 < n
                and source[i + 1] not in ("\\", "\n")
                and source[i + 2] == APOSTROPHE_CHR
            ):
                tokens.append(LeanToken("CHAR", source[i : i + 3], line, col))
                i += 3
                col += 3
                continue
            if (
                i + 3 < n
                and source[i + 1] == "\\"
                and source[i + 3] == APOSTROPHE_CHR
            ):
                tokens.append(LeanToken("CHAR", source[i : i + 4], line, col))
                i += 4
                col += 4
                continue
            tokens.append(LeanToken("PUNCT", ch, line, col))
            i += 1
            col += 1
            continue

        # Identifier or keyword
        if ch.isalpha() or ch == "_":
            start_line = line
            start_col = col
            start_idx = i
            i += 1
            col += 1
            while i < n and (
                source[i].isalnum()
                or source[i] in ("_", APOSTROPHE_CHR, "?", "!")
            ):
                i += 1
                col += 1
            tokens.append(
                LeanToken("IDENT", source[start_idx:i], start_line, start_col)
            )
            continue

        # Numeric literal
        if ch.isdigit():
            start_line = line
            start_col = col
            start_idx = i
            i += 1
            col += 1
            while i < n and (source[i].isalnum() or source[i] == "_"):
                i += 1
                col += 1
            tokens.append(
                LeanToken("NUMBER", source[start_idx:i], start_line, start_col)
            )
            continue

        tokens.append(LeanToken("PUNCT", ch, line, col))
        i += 1
        col += 1

    return tokens


def _make_violation(
    gate: str, code: str, path: str, summary: str, line: int = 0
) -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "gate": gate,
        "code": code,
        "path": path,
        "summary": summary,
    }
    if line > 0:
        out["line"] = line
    return out


def check_challenge_lean(pkg_dir: pathlib.Path) -> Tuple[bool, List[Dict[str, Any]]]:
    """Gate 1: Verify Challenge.lean begins with the module header keyword."""
    violations: List[Dict[str, Any]] = []
    chal_path = pkg_dir / "Challenge.lean"
    if not chal_path.is_file():
        violations.append(
            _make_violation(
                "gate1_challenge_module",
                "source.challenge_missing",
                "Challenge.lean",
                "Challenge.lean is missing from package root.",
            )
        )
        return False, violations

    text = chal_path.read_text(encoding="utf-8")
    if len(text.splitlines()) > 1000:
        violations.append(
            _make_violation(
                "gate1_challenge_module",
                "source.challenge_line_limit",
                "Challenge.lean",
                "Challenge.lean exceeds 1000-line Palomar limit.",
            )
        )

    try:
        tokens = tokenize_lean4(text)
    except LeanLexError as exc:
        violations.append(
            _make_violation(
                "gate1_challenge_module",
                "source.lex_error",
                "Challenge.lean",
                str(exc),
            )
        )
        return False, violations

    if not tokens:
        violations.append(
            _make_violation(
                "gate1_challenge_module",
                "source.module_required",
                "Challenge.lean",
                "Challenge.lean is empty and lacks the module header keyword.",
            )
        )
        return False, violations

    if tokens[0].kind == "DOC_COMMENT":
        violations.append(
            _make_violation(
                "gate1_challenge_module",
                "source.module_required",
                "Challenge.lean",
                "Doc-comment cannot precede module header in Challenge.lean.",
                tokens[0].line,
            )
        )
        return False, violations

    first_code = next((t for t in tokens if t.kind != "DOC_COMMENT"), None)
    if first_code is None or first_code.kind != "IDENT" or first_code.value != "module":
        bad_line = first_code.line if first_code is not None else 1
        violations.append(
            _make_violation(
                "gate1_challenge_module",
                "source.module_required",
                "Challenge.lean",
                "Challenge.lean must begin with the module header keyword.",
                bad_line,
            )
        )

    return len(violations) == 0, violations


def check_solution_lean(pkg_dir: pathlib.Path) -> Tuple[bool, List[Dict[str, Any]]]:
    """Gate 2: Verify Solution.lean module header and 0 forbidden tokens in code."""
    violations: List[Dict[str, Any]] = []
    sol_path = pkg_dir / "Solution.lean"
    if not sol_path.is_file():
        violations.append(
            _make_violation(
                "gate2_solution_lexer",
                "source.solution_missing",
                "Solution.lean",
                "Solution.lean is missing from package root.",
            )
        )
        return False, violations

    text = sol_path.read_text(encoding="utf-8")
    if len(text.splitlines()) > 10000:
        violations.append(
            _make_violation(
                "gate2_solution_lexer",
                "source.solution_line_limit",
                "Solution.lean",
                "Solution.lean exceeds 10000-line Palomar limit.",
            )
        )

    try:
        tokens = tokenize_lean4(text)
    except LeanLexError as exc:
        violations.append(
            _make_violation(
                "gate2_solution_lexer",
                "source.lex_error",
                "Solution.lean",
                str(exc),
            )
        )
        return False, violations

    if not tokens:
        violations.append(
            _make_violation(
                "gate2_solution_lexer",
                "source.module_required",
                "Solution.lean",
                "Solution.lean is empty and lacks the module header keyword.",
            )
        )
        return False, violations

    if tokens[0].kind == "DOC_COMMENT":
        violations.append(
            _make_violation(
                "gate2_solution_lexer",
                "source.module_required",
                "Solution.lean",
                "Doc-comment cannot precede module header in Solution.lean.",
                tokens[0].line,
            )
        )

    code_tokens = [t for t in tokens if t.kind != "DOC_COMMENT"]
    if not code_tokens or code_tokens[0].kind != "IDENT" or code_tokens[0].value != "module":
        bad_line = code_tokens[0].line if code_tokens else 1
        violations.append(
            _make_violation(
                "gate2_solution_lexer",
                "source.module_required",
                "Solution.lean",
                "Solution.lean must begin with the module header keyword.",
                bad_line,
            )
        )

    theorem_decl_count = 0
    num_code = len(code_tokens)
    idx = 0
    while idx < num_code:
        tok = code_tokens[idx]
        if tok.kind == "IDENT":
            if tok.value in ("theorem", "lemma"):
                theorem_decl_count += 1
            if (
                tok.value == "Lean"
                and idx + 2 < num_code
                and code_tokens[idx + 1].kind == "PUNCT"
                and code_tokens[idx + 1].value == "."
                and code_tokens[idx + 2].kind == "IDENT"
                and code_tokens[idx + 2].value
                in ("ofReduceBool", "ofReduceNat", "trustCompiler")
            ):
                joined = f"Lean.{code_tokens[idx + 2].value}"
                violations.append(
                    _make_violation(
                        "gate2_solution_lexer",
                        f"solution.forbidden_token:{joined}",
                        "Solution.lean",
                        f"Forbidden token {joined} found in Solution.lean code.",
                        tok.line,
                    )
                )
                idx += 3
                continue
            if tok.value in FORBIDDEN_SOLUTION_IDENTS:
                canon = FORBIDDEN_SOLUTION_IDENTS[tok.value]
                violations.append(
                    _make_violation(
                        "gate2_solution_lexer",
                        f"solution.forbidden_token:{canon}",
                        "Solution.lean",
                        f"Forbidden token {canon} found in Solution.lean code.",
                        tok.line,
                    )
                )
        elif (
            tok.kind == "PUNCT"
            and tok.value == "@"
            and idx + 2 < num_code
            and code_tokens[idx + 1].kind == "PUNCT"
            and code_tokens[idx + 1].value == "["
            and code_tokens[idx + 2].kind == "IDENT"
            and code_tokens[idx + 2].value in ("extern", "implemented_by")
        ):
            attr_name = code_tokens[idx + 2].value
            violations.append(
                _make_violation(
                    "gate2_solution_lexer",
                    f"solution.forbidden_attribute:{attr_name}",
                    "Solution.lean",
                    f"Forbidden attribute @[{attr_name}] found in Solution.lean code.",
                    tok.line,
                )
            )
        idx += 1

    if theorem_decl_count == 0:
        violations.append(
            _make_violation(
                "gate2_solution_lexer",
                "solution.no_theorem_declared",
                "Solution.lean",
                "Solution.lean declares zero theorem/lemma items.",
            )
        )

    return len(violations) == 0, violations


def check_comparator_json(
    pkg_dir: pathlib.Path,
) -> Tuple[bool, List[Dict[str, Any]], Dict[str, Any]]:
    """Gate 3: Verify comparator.json lacks external_kernels and uses exact permitted_axioms."""
    violations: List[Dict[str, Any]] = []
    cmp_path = pkg_dir / "comparator.json"
    if not cmp_path.is_file():
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.missing",
                "comparator.json",
                "comparator.json is missing from package root.",
            )
        )
        return False, violations, {}

    try:
        cfg = json.loads(cmp_path.read_text(encoding="utf-8"))
    except Exception as exc:
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.invalid_json",
                "comparator.json",
                f"Invalid JSON in comparator.json: {exc}",
            )
        )
        return False, violations, {}

    if not isinstance(cfg, dict):
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.not_object",
                "comparator.json",
                "comparator.json root value must be a JSON object.",
            )
        )
        return False, violations, {}

    if "external_kernels" in cfg:
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.external_kernels_forbidden",
                "comparator.json",
                "external_kernels must NOT appear in comparator.json (yerinde_cmp.sh contract).",
            )
        )

    if cfg.get("challenge_module") != "Challenge":
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.invalid_challenge_module",
                "comparator.json",
                "challenge_module must be Challenge.",
            )
        )

    if cfg.get("solution_module") != "Solution":
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.invalid_solution_module",
                "comparator.json",
                "solution_module must be Solution.",
            )
        )

    thms = cfg.get("theorem_names")
    if (
        not isinstance(thms, list)
        or len(thms) == 0
        or not all(isinstance(x, str) and bool(x.strip()) for x in thms)
        or len(set(thms)) != len(thms)
    ):
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.invalid_theorem_names",
                "comparator.json",
                "theorem_names must be a non-empty list of unique non-empty strings.",
            )
        )

    axioms = cfg.get("permitted_axioms")
    if not isinstance(axioms, list) or tuple(axioms) != CANONICAL_PERMITTED_AXIOMS:
        violations.append(
            _make_violation(
                "gate3_comparator_json",
                "comparator.invalid_permitted_axioms",
                "comparator.json",
                "permitted_axioms must equal [propext, Quot.sound, Classical.choice].",
            )
        )

    return len(violations) == 0, violations, cfg


def parse_formalization_blocks_stdlib(yaml_text: str) -> Dict[str, Any]:
    """Deterministic stdlib parser for top-level formalization.yaml v0.4 blocks."""
    blocks: Dict[str, List[str]] = {}
    inline_vals: Dict[str, str] = {}
    current_key: Optional[str] = None

    for raw_line in yaml_text.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if not raw_line[0].isspace():
            m = TOP_YAML_KEY_RE.match(raw_line)
            if not m:
                raise ValueError(f"Malformed top-level YAML line: {raw_line[:80]}")
            current_key = m.group(1)
            rest = (m.group(2) or "").strip()
            if rest.startswith("#"):
                rest = ""
            blocks.setdefault(current_key, [])
            inline_vals[current_key] = rest
        else:
            if current_key is None:
                raise ValueError("Indented YAML line before any top-level block key.")
            blocks[current_key].append(stripped)

    parsed: Dict[str, Any] = {}
    for key, child_lines in blocks.items():
        inl = inline_vals.get(key, "")
        if key == "version":
            unquoted = inl.strip("\"").strip()
            parsed[key] = unquoted
        elif child_lines:
            parsed[key] = child_lines
        elif inl in ("[]",):
            parsed[key] = []
        elif inl in ("{}",):
            parsed[key] = {}
        else:
            parsed[key] = inl
    return parsed


def check_formalization_yaml(
    pkg_dir: pathlib.Path,
    expected_theorems: Optional[Sequence[str]] = None,
    force_stdlib_yaml: bool = False,
) -> Tuple[bool, List[Dict[str, Any]]]:
    """Gate 4: Verify formalization.yaml v0.4 mandatory blocks and theorem alignment."""
    violations: List[Dict[str, Any]] = []
    fy_path = pkg_dir / "formalization.yaml"
    if not fy_path.is_file():
        violations.append(
            _make_violation(
                "gate4_formalization_yaml",
                "metadata.missing_file",
                "formalization.yaml",
                "formalization.yaml is missing from package root.",
            )
        )
        return False, violations

    raw_text = fy_path.read_text(encoding="utf-8")
    try:
        stdlib_blocks = parse_formalization_blocks_stdlib(raw_text)
    except ValueError as exc:
        violations.append(
            _make_violation(
                "gate4_formalization_yaml",
                "metadata.yaml_parse_error",
                "formalization.yaml",
                str(exc),
            )
        )
        return False, violations

    data: Dict[str, Any] = stdlib_blocks
    used_pyyaml = False
    if _yaml_mod is not None and not force_stdlib_yaml:
        try:
            loaded = _yaml_mod.safe_load(raw_text)
        except Exception as exc:
            violations.append(
                _make_violation(
                    "gate4_formalization_yaml",
                    "metadata.yaml_parse_error",
                    "formalization.yaml",
                    f"YAML syntax error: {exc}",
                )
            )
            return False, violations
        if not isinstance(loaded, dict):
            violations.append(
                _make_violation(
                    "gate4_formalization_yaml",
                    "metadata.not_mapping",
                    "formalization.yaml",
                    "formalization.yaml root must be a YAML mapping.",
                )
            )
            return False, violations
        data = loaded
        used_pyyaml = True

    for block in MANDATORY_FORMALIZATION_V04_BLOCKS:
        if block not in data or block not in stdlib_blocks:
            violations.append(
                _make_violation(
                    "gate4_formalization_yaml",
                    f"metadata.missing_block:{block}",
                    "formalization.yaml",
                    f"Mandatory Palomar v0.4 block missing: {block}",
                )
            )
            continue
        val = data[block]
        if val is None or val == "" or val == {}:
            violations.append(
                _make_violation(
                    "gate4_formalization_yaml",
                    f"metadata.empty_block:{block}",
                    "formalization.yaml",
                    f"Mandatory Palomar v0.4 block is empty: {block}",
                )
            )
        elif block == "sources" and isinstance(val, list) and len(val) == 0:
            violations.append(
                _make_violation(
                    "gate4_formalization_yaml",
                    "metadata.empty_block:sources",
                    "formalization.yaml",
                    "Mandatory Palomar v0.4 sources block must contain at least one source.",
                )
            )

    if data.get("version") != "v0.4":
        violations.append(
            _make_violation(
                "gate4_formalization_yaml",
                "metadata.invalid_version",
                "formalization.yaml",
                "formalization.yaml version must be v0.4.",
            )
        )

    has_exact_v04_line = any(
        ln.strip() == "version: \"v0.4\"" for ln in raw_text.splitlines()
    )
    if not has_exact_v04_line:
        violations.append(
            _make_violation(
                "gate4_formalization_yaml",
                "metadata.invalid_version_line",
                "formalization.yaml",
                "formalization.yaml must contain exact top-level line version: \"v0.4\".",
            )
        )

    if used_pyyaml and isinstance(data.get("status"), dict):
        st = data["status"]
        if st.get("sorry_count") != 0 or st.get("sorry_in_definitions") != 0:
            violations.append(
                _make_violation(
                    "gate4_formalization_yaml",
                    "metadata.nonzero_sorry_count",
                    "formalization.yaml",
                    "status.sorry_count and status.sorry_in_definitions must both be 0.",
                )
            )
        st_axioms = st.get("axioms")
        if not isinstance(st_axioms, list) or not set(st_axioms).issubset(CANONICAL_AXIOM_SET):
            violations.append(
                _make_violation(
                    "gate4_formalization_yaml",
                    "metadata.invalid_status_axioms",
                    "formalization.yaml",
                    "status.axioms must be a subset of permitted standard Lean axioms.",
                )
            )
    else:
        status_lines = stdlib_blocks.get("status", [])
        if isinstance(status_lines, list):
            if "sorry_count: 0" not in status_lines or "sorry_in_definitions: 0" not in status_lines:
                violations.append(
                    _make_violation(
                        "gate4_formalization_yaml",
                        "metadata.nonzero_sorry_count",
                        "formalization.yaml",
                        "status block must declare sorry_count: 0 and sorry_in_definitions: 0.",
                    )
                )

    if expected_theorems:
        for thm in expected_theorems:
            if thm not in raw_text:
                violations.append(
                    _make_violation(
                        "gate4_formalization_yaml",
                        "metadata.theorem_alignment_mismatch",
                        "formalization.yaml",
                        f"Theorem {thm} from comparator.json is not aligned in formalization.yaml.",
                    )
                )

    return len(violations) == 0, violations


def iter_package_files(
    pkg_dir: pathlib.Path, include_sha256sums: bool = True
) -> List[Tuple[str, pathlib.Path]]:
    """Return deterministically sorted (posix_rel_path, full_path) for package files."""
    collected: List[Tuple[str, pathlib.Path]] = []
    for root, dirs, files in os.walk(pkg_dir):
        dirs[:] = sorted(d for d in dirs if d not in IGNORED_DIR_NAMES)
        for fname in sorted(files):
            if not include_sha256sums and fname == "SHA256SUMS":
                continue
            fpath = pathlib.Path(root) / fname
            if not fpath.is_file():
                continue
            rel_posix = fpath.relative_to(pkg_dir).as_posix()
            collected.append((rel_posix, fpath))
    collected.sort(key=lambda item: item[0])
    return collected


def count_python_ast_asserts(py_source: str, filename: str = "<memory>") -> List[int]:
    """Return 1-indexed line numbers of any ast.Assert nodes (works under python3 -O)."""
    tree = ast.parse(py_source, filename=filename)
    lines: List[int] = [
        int(getattr(node, "lineno", 1))
        for node in ast.walk(tree)
        if isinstance(node, ast.Assert)
    ]
    lines.sort()
    return lines


def check_package_hygiene(
    pkg_dir: pathlib.Path,
) -> Tuple[bool, List[Dict[str, Any]], Dict[str, Any]]:
    """Gate 5: Verify 0 chr(36) in ALL package files and 0 ast.Assert in .py files."""
    violations: List[Dict[str, Any]] = []
    files = iter_package_files(pkg_dir, include_sha256sums=True)
    total_chr36 = 0
    total_py_asserts = 0
    py_files_checked = 0

    for rel_posix, fpath in files:
        raw = fpath.read_bytes()
        c36 = raw.count(ASCII_DOLLAR_BYTE)
        if c36 > 0:
            total_chr36 += c36
            violations.append(
                _make_violation(
                    "gate5_hygiene",
                    "hygiene.chr36_forbidden",
                    rel_posix,
                    f"File {rel_posix} contains {c36} forbidden chr(36) byte(s).",
                )
            )
        if fpath.suffix == ".py":
            py_files_checked += 1
            try:
                py_text = raw.decode("utf-8")
                assert_lines = count_python_ast_asserts(py_text, filename=rel_posix)
            except (UnicodeDecodeError, SyntaxError) as exc:
                violations.append(
                    _make_violation(
                        "gate5_hygiene",
                        "hygiene.python_syntax_error",
                        rel_posix,
                        f"Python parse failure in {rel_posix}: {exc}",
                    )
                )
                continue
            if assert_lines:
                total_py_asserts += len(assert_lines)
                violations.append(
                    _make_violation(
                        "gate5_hygiene",
                        "hygiene.python_assert_forbidden",
                        rel_posix,
                        f"File {rel_posix} contains {len(assert_lines)} ast.Assert node(s) at lines {assert_lines}.",
                        assert_lines[0],
                    )
                )

    stats = {
        "files_scanned": len(files),
        "python_files_scanned": py_files_checked,
        "total_chr36": total_chr36,
        "total_ast_assert": total_py_asserts,
    }
    return len(violations) == 0, violations, stats


def compute_deterministic_sha256sums(pkg_dir: pathlib.Path) -> Tuple[str, Dict[str, str]]:
    """Gate 6a: Build deterministic sorted GNU-format SHA256SUMS manifest."""
    files = iter_package_files(pkg_dir, include_sha256sums=False)
    lines: List[str] = []
    per_file: Dict[str, str] = {}
    for rel_posix, fpath in files:
        digest = hashlib.sha256(fpath.read_bytes()).hexdigest()
        per_file[rel_posix] = digest
        lines.append(f"{digest}  {rel_posix}")
    manifest_text = "\n".join(lines) + ("\n" if lines else "")
    return manifest_text, per_file


def verify_sha256sums(
    pkg_dir: pathlib.Path, manifest_text: str
) -> Tuple[bool, List[str]]:
    """Verify a SHA256SUMS manifest matches deterministic live package hashes 1-to-1."""
    errors: List[str] = []
    expected_text, expected_map = compute_deterministic_sha256sums(pkg_dir)
    raw_lines = [ln for ln in manifest_text.splitlines() if ln.strip()]
    observed_paths: List[str] = []
    observed_map: Dict[str, str] = {}

    for idx, ln in enumerate(raw_lines, start=1):
        if "  " not in ln:
            errors.append(f"Line {idx}: malformed separator (expected two spaces).")
            continue
        digest, rel_path = ln.split("  ", 1)
        if len(digest) != 64 or not all(c in "0123456789abcdef" for c in digest):
            errors.append(f"Line {idx}: invalid 64-hex lowercase SHA-256 digest.")
            continue
        if rel_path in observed_map:
            errors.append(f"Line {idx}: duplicate entry for {rel_path}.")
            continue
        observed_paths.append(rel_path)
        observed_map[rel_path] = digest

    if observed_paths != sorted(observed_paths):
        errors.append("SHA256SUMS entries are not deterministically sorted.")

    for rel_path, exp_sha in expected_map.items():
        if rel_path not in observed_map:
            errors.append(f"Missing file in SHA256SUMS: {rel_path}")
        elif observed_map[rel_path] != exp_sha:
            errors.append(
                f"Digest mismatch for {rel_path}: expected {exp_sha}, got {observed_map[rel_path]}"
            )

    for rel_path in observed_map:
        if rel_path not in expected_map:
            errors.append(f"Unexpected extra file in SHA256SUMS: {rel_path}")

    if not errors and manifest_text != expected_text:
        errors.append("Canonical trailing-newline formatting mismatch in SHA256SUMS.")

    return len(errors) == 0, errors


def compute_registration_identity(
    repository: str,
    project_path: str = "",
    comparator_path: str = "comparator.json",
) -> str:
    """Gate 6b: sha256(lower_repo + NUL + project_path + NUL + comparator_path)."""
    repo_clean = repository.strip().lower()
    if not REPO_SLUG_RE.match(repo_clean):
        raise ValueError(f"Invalid GitHub repository slug: {repository}")

    proj_clean = project_path.strip().strip("/")
    if ".." in proj_clean.split("/"):
        raise ValueError(f"Invalid project_path traversal: {project_path}")

    comp_clean = comparator_path.strip()
    if not comp_clean or comp_clean.startswith("/") or ".." in comp_clean.split("/"):
        raise ValueError(f"Invalid comparator_path: {comparator_path}")

    payload = (
        repo_clean.encode("utf-8")
        + b"\x00"
        + proj_clean.encode("utf-8")
        + b"\x00"
        + comp_clean.encode("utf-8")
    )
    return hashlib.sha256(payload).hexdigest()


def compute_registration_identity_sha256(
    repository: str,
    comparator_config_path: str = "comparator.json",
    project_path: str = "",
) -> str:
    """Compatibility signature matching tools/palomar_sevkiyat_pipeline.py."""
    return compute_registration_identity(
        repository=repository,
        project_path=project_path,
        comparator_path=comparator_config_path,
    )


def render_fc_formal_proof_attribute(palomar_id: str) -> str:
    """Render upstream formal-conjectures @[formal_proof ...] attribute clause."""
    clean_id = palomar_id.strip()
    if not PALOMAR_ID_RE.match(clean_id):
        raise ValueError(f"Invalid Palomar entry ID: {palomar_id}")
    return f"formal_proof using lean4 at \"{PALOMAR_ENTRY_PREFIX}{clean_id}\""


def sanitize_markdown_chr36(md_text: str) -> Tuple[str, int]:
    """Replace paired Markdown inline/display math chr(36) delimiters with backticks."""
    count_before = md_text.count(DOLLAR_CHR)
    if count_before == 0:
        return md_text, 0

    out_chars: List[str] = []
    in_math = False
    i = 0
    n = len(md_text)
    while i < n:
        if md_text[i] == DOLLAR_CHR:
            if i + 1 < n and md_text[i + 1] == DOLLAR_CHR:
                out_chars.append("`")
                in_math = not in_math
                i += 2
                continue
            out_chars.append("`")
            in_math = not in_math
            i += 1
            continue
        out_chars.append(md_text[i])
        i += 1
    cleaned = "".join(out_chars)
    return cleaned, count_before


def stage_clean_palomar_bundle(
    src_dir: pathlib.Path, dst_dir: pathlib.Path
) -> Dict[str, Any]:
    """Stage a hygienic Palomar bundle copy in dst_dir without mutating src_dir."""
    dst_dir.mkdir(parents=True, exist_ok=True)
    sanitized_files: Dict[str, int] = {}
    copied_count = 0
    for rel_posix, src_file in iter_package_files(src_dir, include_sha256sums=False):
        target = dst_dir / rel_posix
        target.parent.mkdir(parents=True, exist_ok=True)
        if src_file.suffix.lower() == ".md":
            raw_txt = src_file.read_text(encoding="utf-8")
            clean_txt, removed = sanitize_markdown_chr36(raw_txt)
            target.write_text(clean_txt, encoding="utf-8")
            if removed > 0:
                sanitized_files[rel_posix] = removed
        else:
            shutil.copy2(src_file, target)
        copied_count += 1
    sha_text, _ = compute_deterministic_sha256sums(dst_dir)
    (dst_dir / "SHA256SUMS").write_text(sha_text, encoding="utf-8")
    return {
        "copied_files": copied_count,
        "sanitized_markdown_chr36": sanitized_files,
        "sha256sums_written": True,
    }


def check_palomar_package(
    pkg_dir: pathlib.Path,
    repository: str = "alpalbayrak91-boop/wowii87-palomar",
    project_path: str = "",
    comparator_path: str = "comparator.json",
) -> Dict[str, Any]:
    """Run all 6 Dalga-18 Palomar v0.4 preflight and hygiene gates on pkg_dir."""
    pkg_dir = pkg_dir.resolve()
    violations: List[Dict[str, Any]] = []

    g1_ok, g1_v = check_challenge_lean(pkg_dir)
    violations.extend(g1_v)

    g2_ok, g2_v = check_solution_lean(pkg_dir)
    violations.extend(g2_v)

    g3_ok, g3_v, cmp_cfg = check_comparator_json(pkg_dir)
    violations.extend(g3_v)

    thm_names = (
        cmp_cfg.get("theorem_names")
        if isinstance(cmp_cfg.get("theorem_names"), list)
        else []
    )
    g4_ok, g4_v = check_formalization_yaml(pkg_dir, expected_theorems=thm_names)
    violations.extend(g4_v)

    g5_ok, g5_v, hygiene_stats = check_package_hygiene(pkg_dir)
    violations.extend(g5_v)

    sha_text, per_file_sha = compute_deterministic_sha256sums(pkg_dir)
    sha_digest = hashlib.sha256(sha_text.encode("utf-8")).hexdigest()
    g6_ok = True
    existing_sha_file = pkg_dir / "SHA256SUMS"
    if existing_sha_file.is_file():
        ok_sha, sha_errs = verify_sha256sums(
            pkg_dir, existing_sha_file.read_text(encoding="utf-8")
        )
        if not ok_sha:
            g6_ok = False
            for err in sha_errs:
                violations.append(
                    _make_violation(
                        "gate6_identity_and_sha256sums",
                        "integrity.sha256sums_mismatch",
                        "SHA256SUMS",
                        err,
                    )
                )

    try:
        reg_identity = compute_registration_identity(
            repository=repository,
            project_path=project_path,
            comparator_path=comparator_path,
        )
    except ValueError as exc:
        g6_ok = False
        reg_identity = ""
        violations.append(
            _make_violation(
                "gate6_identity_and_sha256sums",
                "identity.invalid_parameters",
                comparator_path,
                str(exc),
            )
        )

    core_palomar_passed = g1_ok and g2_ok and g3_ok and g4_ok and g6_ok
    passed = core_palomar_passed and g5_ok

    return {
        "passed": passed,
        "core_palomar_passed": core_palomar_passed,
        "package_dir": pkg_dir.name,
        "gates": {
            "gate1_challenge_module": g1_ok,
            "gate2_solution_lexer": g2_ok,
            "gate3_comparator_json": g3_ok,
            "gate4_formalization_yaml": g4_ok,
            "gate5_hygiene": g5_ok,
            "gate6_identity_and_sha256sums": g6_ok,
        },
        "hygiene": hygiene_stats,
        "registration_identity": {
            "repository": repository.strip().lower(),
            "project_path": project_path.strip().strip("/"),
            "comparator_path": comparator_path.strip(),
            "identity_sha256": reg_identity,
        },
        "sha256sums_digest": sha_digest,
        "file_hashes": per_file_sha,
        "sha256sums": sha_text,
        "violations": violations,
    }


def build_multichannel_shipment_plan(
    pkg_dir: pathlib.Path,
    repository: str,
    upstream_fc_target: str,
    project_path: str = "",
    comparator_path: str = "comparator.json",
    palomar_id_opt: str = "",
) -> Dict[str, Any]:
    """Build Dalga-18 multi-channel shipment plan (Palomar v0.4 + FC PR discipline + SHA256SUMS)."""
    audit = check_palomar_package(
        pkg_dir=pkg_dir,
        repository=repository,
        project_path=project_path,
        comparator_path=comparator_path,
    )
    slug = repository.strip().lower().split("/")[-1].replace("-", "_")
    extra = project_path.strip().strip("/")
    if extra:
        sub = re.sub(r"[^a-z0-9]+", "_", extra.lower()).strip("_")
        if sub:
            slug = f"{slug}__{sub}"

    fc_attr = (
        render_fc_formal_proof_attribute(palomar_id_opt)
        if palomar_id_opt
        else "PENDING_PALOMAR_REGISTRATION_ID"
    )
    return {
        "ready_for_release": audit["passed"],
        "pr_discipline": {
            "max_open_prs_per_upstream_repo": 1,
            "local_tests_required_before_push": True,
            "zero_chr36_enforced": audit["hygiene"]["total_chr36"] == 0,
            "zero_ast_assert_enforced": audit["hygiene"]["total_ast_assert"] == 0,
        },
        "channels": {
            "palomar_v04_registry": {
                "repository": repository.strip().lower(),
                "identity_sha256": audit["registration_identity"]["identity_sha256"],
                "state_token_filename": f"palomar_{slug}.json",
                "comparator_path": comparator_path,
                "project_path": project_path,
            },
            "formal_conjectures_upstream": {
                "target": upstream_fc_target,
                "formal_proof_attribute": fc_attr,
            },
            "integrity_manifest": {
                "sha256sums_digest": audit["sha256sums_digest"],
                "file_count": len(audit["file_hashes"]),
            },
        },
        "preflight": audit,
    }


def _locate_wowii87_reference_dir() -> pathlib.Path:
    here = pathlib.Path(__file__).resolve().parent / "wowii87_palomar_20261217"
    if here.is_dir():
        return here
    cwd_candidate = pathlib.Path.cwd() / "konu3_leankapi" / "wowii87_palomar_20261217"
    if cwd_candidate.is_dir():
        return cwd_candidate
    raise FileNotFoundError("wowii87_palomar_20261217 reference package directory not found.")


def _write_synthetic_valid_package(target_dir: pathlib.Path) -> None:
    target_dir.mkdir(parents=True, exist_ok=True)
    (target_dir / "lean-toolchain").write_text(
        "leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8"
    )
    (target_dir / "lakefile.toml").write_text(
        "name = \"synthetic_palomar\"\n"
        "version = \"0.1.0\"\n"
        "defaultTargets = [\"Challenge\", \"Solution\"]\n",
        encoding="utf-8",
    )
    (target_dir / "Challenge.lean").write_text(
        "module\n\n@[expose] public section\n\ntheorem demo_thm : 1 + 1 = 2 := by\n  sorry\n",
        encoding="utf-8",
    )
    (target_dir / "Solution.lean").write_text(
        "module\n\n/- Comment mentioning sorry and native_decide and axiom safely -/\n"
        "@[expose] public section\n\ntheorem demo_thm : 1 + 1 = 2 := by\n  rfl\n",
        encoding="utf-8",
    )
    (target_dir / "comparator.json").write_text(
        json.dumps(
            {
                "challenge_module": "Challenge",
                "solution_module": "Solution",
                "theorem_names": ["demo_thm"],
                "permitted_axioms": list(CANONICAL_PERMITTED_AXIOMS),
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    (target_dir / "formalization.yaml").write_text(
        "version: \"v0.4\"\n\n"
        "project:\n  name: \"Synthetic Demo\"\n  license: \"Apache-2.0\"\n\n"
        "classification:\n  arxiv: [\"math.CO\"]\n\n"
        "sources:\n  - title: \"Demo Source\"\n    type: \"other\"\n\n"
        "related_formalizations: []\n\n"
        "status:\n  scope: \"Proved demo_thm\"\n  sorry_count: 0\n  sorry_in_definitions: 0\n"
        "  axioms: [\"propext\", \"Quot.sound\", \"Classical.choice\"]\n\n"
        "automation:\n  methods:\n    - method: \"agent\"\n\n"
        "fidelity:\n  divergences: \"none\"\n\n"
        "review:\n  status: \"self-assessed\"\n  reviewers: [\"none\"]\n\n"
        "alignment:\n  statements:\n    - lean: \"demo_thm\"\n      module: \"Solution\"\n      status: \"proved\"\n",
        encoding="utf-8",
    )
    (target_dir / "README.md").write_text(
        "# Synthetic Palomar v0.4 Package\n\nVerified with 0 forbidden bytes.\n",
        encoding="utf-8",
    )


class TestDalga18PreflightAndHygiene(unittest.TestCase):
    """Self-contained 12-test suite safe under python3 -O (zero ast.Assert)."""

    def test_01_self_hygiene_zero_chr36_and_zero_ast_assert(self) -> None:
        self_path = pathlib.Path(__file__).resolve()
        raw = self_path.read_bytes()
        self.assertEqual(raw.count(ASCII_DOLLAR_BYTE), 0)
        txt = raw.decode("utf-8")
        self.assertEqual(count_python_ast_asserts(txt, filename=self_path.name), [])
        host_prefix = "/" + "home" + "/"
        self.assertNotIn(host_prefix, txt)

    def test_02_wowii87_reference_package_live_and_staged_100pct_pass(self) -> None:
        ref_dir = _locate_wowii87_reference_dir()
        raw_report = check_palomar_package(
            ref_dir,
            repository="Alpalbayrak91-boop/wowii87-palomar",
            project_path="",
            comparator_path="comparator.json",
        )
        self.assertTrue(raw_report["core_palomar_passed"], msg=str(raw_report["violations"]))
        self.assertTrue(raw_report["gates"]["gate1_challenge_module"])
        self.assertTrue(raw_report["gates"]["gate2_solution_lexer"])
        self.assertTrue(raw_report["gates"]["gate3_comparator_json"])
        self.assertTrue(raw_report["gates"]["gate4_formalization_yaml"])
        self.assertTrue(raw_report["gates"]["gate6_identity_and_sha256sums"])
        for core_file in (
            "Challenge.lean",
            "Solution.lean",
            "comparator.json",
            "formalization.yaml",
            "lakefile.toml",
            "lean-toolchain",
        ):
            self.assertIn(core_file, raw_report["file_hashes"])
            self.assertEqual((ref_dir / core_file).read_bytes().count(ASCII_DOLLAR_BYTE), 0)

        with tempfile.TemporaryDirectory() as tmp:
            staged_dir = pathlib.Path(tmp) / "wowii87_palomar_20261217"
            stage_info = stage_clean_palomar_bundle(ref_dir, staged_dir)
            self.assertGreaterEqual(stage_info["copied_files"], 7)
            staged_report = check_palomar_package(
                staged_dir,
                repository="Alpalbayrak91-boop/wowii87-palomar",
                project_path="",
                comparator_path="comparator.json",
            )
            self.assertTrue(staged_report["passed"], msg=str(staged_report["violations"]))
            self.assertEqual(staged_report["violations"], [])
            self.assertEqual(staged_report["hygiene"]["total_chr36"], 0)
            self.assertEqual(staged_report["hygiene"]["total_ast_assert"], 0)
            for core_file in (
                "Challenge.lean",
                "Solution.lean",
                "comparator.json",
                "formalization.yaml",
                "lakefile.toml",
                "lean-toolchain",
            ):
                self.assertEqual(
                    staged_report["file_hashes"][core_file],
                    raw_report["file_hashes"][core_file],
                )

    def test_03_regression_challenge_missing_module_header_wowii255_kourovka1925(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp)
            _write_synthetic_valid_package(pkg)
            (pkg / "Challenge.lean").write_text(
                "import Mathlib.Combinatorics.SimpleGraph.Basic\n\ntheorem demo_thm : 1 + 1 = 2 := by sorry\n",
                encoding="utf-8",
            )
            rep = check_palomar_package(pkg)
            self.assertFalse(rep["passed"])
            self.assertFalse(rep["gates"]["gate1_challenge_module"])
            codes = [v["code"] for v in rep["violations"] if v["path"] == "Challenge.lean"]
            self.assertIn("source.module_required", codes)

    def test_04_regression_doc_comment_before_module_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp)
            _write_synthetic_valid_package(pkg)
            (pkg / "Challenge.lean").write_text(
                "/-- Illegal doc comment before module -/\nmodule\ntheorem demo_thm : 1 + 1 = 2 := by sorry\n",
                encoding="utf-8",
            )
            rep = check_palomar_package(pkg)
            self.assertFalse(rep["gates"]["gate1_challenge_module"])
            codes = [v["code"] for v in rep["violations"]]
            self.assertIn("source.module_required", codes)

    def test_05_regression_solution_forbidden_tokens_and_nested_comment_immunity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp)
            _write_synthetic_valid_package(pkg)
            (pkg / "Solution.lean").write_text(
                "module\n"
                "/- outer /- nested sorry admit native_decide axiom Lean.ofReduceBool -/ outer end -/\n"
                "-- line comment: sorry admit native_decide axiom Lean.ofReduceBool\n"
                "theorem demo_thm : 1 + 1 = 2 := by\n"
                "  have h" + APOSTROPHE_CHR + " : 1 = 1 := rfl\n"
                "  rfl\n",
                encoding="utf-8",
            )
            clean_rep = check_palomar_package(pkg)
            self.assertTrue(clean_rep["passed"], msg=str(clean_rep["violations"]))

            bad_snippets = [
                ("theorem demo_thm : 1 + 1 = 2 := by sorry", "solution.forbidden_token:sorry"),
                ("theorem demo_thm : 1 + 1 = 2 := by admit", "solution.forbidden_token:admit"),
                ("theorem demo_thm : 1 + 1 = 2 := by native_decide", "solution.forbidden_token:native_decide"),
                ("axiom fake_ax : 1 + 1 = 2\ntheorem demo_thm : 1 + 1 = 2 := fake_ax", "solution.forbidden_token:axiom"),
                ("def bad := Lean.ofReduceBool true true rfl\ntheorem demo_thm : 1 + 1 = 2 := rfl", "solution.forbidden_token:Lean.ofReduceBool"),
            ]
            for body, expected_code in bad_snippets:
                (pkg / "Solution.lean").write_text(f"module\n\n{body}\n", encoding="utf-8")
                bad_rep = check_palomar_package(pkg)
                self.assertFalse(bad_rep["passed"])
                self.assertFalse(bad_rep["gates"]["gate2_solution_lexer"])
                codes = [v["code"] for v in bad_rep["violations"]]
                self.assertIn(expected_code, codes)

    def test_06_regression_comparator_external_kernels_and_permitted_axioms(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp)
            _write_synthetic_valid_package(pkg)
            (pkg / "comparator.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "Challenge",
                        "solution_module": "Solution",
                        "theorem_names": ["demo_thm"],
                        "permitted_axioms": list(CANONICAL_PERMITTED_AXIOMS),
                        "external_kernels": {"nanoda": ["/usr/bin/nanoda_bin"]},
                    }
                ),
                encoding="utf-8",
            )
            rep_ext = check_palomar_package(pkg)
            self.assertFalse(rep_ext["gates"]["gate3_comparator_json"])
            self.assertIn(
                "comparator.external_kernels_forbidden",
                [v["code"] for v in rep_ext["violations"]],
            )

            (pkg / "comparator.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "Challenge",
                        "solution_module": "Solution",
                        "theorem_names": ["demo_thm"],
                        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice", "Lean.ofReduceBool"],
                    }
                ),
                encoding="utf-8",
            )
            rep_ax = check_palomar_package(pkg)
            self.assertFalse(rep_ax["gates"]["gate3_comparator_json"])
            self.assertIn(
                "comparator.invalid_permitted_axioms",
                [v["code"] for v in rep_ax["violations"]],
            )

    def test_07_regression_formalization_yaml_v04_mandatory_blocks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp)
            _write_synthetic_valid_package(pkg)
            full_yaml = (pkg / "formalization.yaml").read_text(encoding="utf-8")

            ok_std, v_std = check_formalization_yaml(
                pkg, expected_theorems=["demo_thm"], force_stdlib_yaml=True
            )
            self.assertTrue(ok_std, msg=str(v_std))

            (pkg / "formalization.yaml").write_text(
                full_yaml.replace("v0.4", "v0.3"), encoding="utf-8"
            )
            rep_ver = check_palomar_package(pkg)
            self.assertFalse(rep_ver["gates"]["gate4_formalization_yaml"])

            without_alignment = full_yaml.split("alignment:")[0]
            (pkg / "formalization.yaml").write_text(without_alignment, encoding="utf-8")
            rep_blk = check_palomar_package(pkg)
            self.assertFalse(rep_blk["gates"]["gate4_formalization_yaml"])
            self.assertIn(
                "metadata.missing_block:alignment",
                [v["code"] for v in rep_blk["violations"]],
            )

    def test_08_regression_chr36_and_python_ast_assert_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp)
            _write_synthetic_valid_package(pkg)
            (pkg / "NOTES.txt").write_text(
                "price is 10 " + DOLLAR_CHR + "\n", encoding="utf-8"
            )
            bad_assert_kw = "ass" + "ert"
            (pkg / "helper.py").write_text(
                f"def f(x):\n    {bad_assert_kw} x > 0\n    return x\n",
                encoding="utf-8",
            )
            rep = check_palomar_package(pkg)
            self.assertFalse(rep["passed"])
            self.assertFalse(rep["gates"]["gate5_hygiene"])
            codes = [v["code"] for v in rep["violations"]]
            self.assertIn("hygiene.chr36_forbidden", codes)
            self.assertIn("hygiene.python_assert_forbidden", codes)
            self.assertEqual(rep["hygiene"]["total_chr36"], 1)
            self.assertEqual(rep["hygiene"]["total_ast_assert"], 1)

    def test_09_palomar_registration_identity_sha256_vectors(self) -> None:
        expected_e141 = hashlib.sha256(
            b"alpalbayrak91-boop/erdos141-palomar\x00\x00comparator.json"
        ).hexdigest()
        got_e141 = compute_registration_identity(
            "Alpalbayrak91-boop/Erdos141-Palomar", "", "comparator.json"
        )
        self.assertEqual(got_e141, expected_e141)
        self.assertEqual(
            compute_registration_identity_sha256(
                "Alpalbayrak91-boop/Erdos141-Palomar", "comparator.json", ""
            ),
            expected_e141,
        )

        expected_sub = hashlib.sha256(
            b"alpalbayrak91-boop/fc-oeis-palomar\x00OeisPalomar/A189286\x00OeisPalomar/A189286/comparator.json"
        ).hexdigest()
        got_sub = compute_registration_identity(
            "Alpalbayrak91-boop/fc-oeis-palomar",
            "/OeisPalomar/A189286/",
            "OeisPalomar/A189286/comparator.json",
        )
        self.assertEqual(got_sub, expected_sub)

        with self.assertRaises(ValueError):
            compute_registration_identity("invalid_repo_without_slash")
        with self.assertRaises(ValueError):
            compute_registration_identity(
                "alpalbayrak91-boop/wowii87-palomar", "", "../comparator.json"
            )

    def test_10_deterministic_sha256sums_and_tamper_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp)
            _write_synthetic_valid_package(pkg)
            lake_dir = pkg / ".lake" / "build"
            lake_dir.mkdir(parents=True, exist_ok=True)
            (lake_dir / "noise.olean").write_bytes(b"cached" + bytes([ASCII_DOLLAR_BYTE]))

            m1, map1 = compute_deterministic_sha256sums(pkg)
            m2, map2 = compute_deterministic_sha256sums(pkg)
            self.assertEqual(m1, m2)
            self.assertEqual(map1, map2)
            self.assertNotIn(".lake", m1)

            ok, errs = verify_sha256sums(pkg, m1)
            self.assertTrue(ok, msg=str(errs))

            (pkg / "SHA256SUMS").write_text(m1, encoding="utf-8")
            self.assertTrue(check_palomar_package(pkg)["passed"])

            (pkg / "README.md").write_text("tampered\n", encoding="utf-8")
            rep_tampered = check_palomar_package(pkg)
            self.assertFalse(rep_tampered["passed"])
            self.assertFalse(rep_tampered["gates"]["gate6_identity_and_sha256sums"])
            self.assertIn(
                "integrity.sha256sums_mismatch",
                [v["code"] for v in rep_tampered["violations"]],
            )

    def test_11_cli_check_dir_and_stage_clean_verify(self) -> None:
        ref_dir = _locate_wowii87_reference_dir()
        buf_out = io.StringIO()
        rc_clean = main(
            [
                "--check-dir",
                str(ref_dir),
                "--repo",
                "alpalbayrak91-boop/wowii87-palomar",
                "--stage-clean-verify",
            ],
            stdout=buf_out,
        )
        self.assertEqual(rc_clean, 0)
        payload = json.loads(buf_out.getvalue())
        self.assertTrue(payload["passed"])
        self.assertEqual(payload["hygiene"]["total_chr36"], 0)

        with tempfile.TemporaryDirectory() as tmp:
            broken = pathlib.Path(tmp)
            _write_synthetic_valid_package(broken)
            (broken / "Challenge.lean").write_text(
                "theorem no_mod : 1 = 1 := by sorry\n", encoding="utf-8"
            )
            buf_bad = io.StringIO()
            rc_bad = main(["--check-dir", str(broken)], stdout=buf_bad)
            self.assertEqual(rc_bad, 1)
            bad_payload = json.loads(buf_bad.getvalue())
            self.assertFalse(bad_payload["passed"])

    def test_12_multichannel_shipment_plan_and_fc_formal_proof_attr(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ref_dir = _locate_wowii87_reference_dir()
            staged = pathlib.Path(tmp) / "wowii87_staged"
            stage_clean_palomar_bundle(ref_dir, staged)
            plan = build_multichannel_shipment_plan(
                pkg_dir=staged,
                repository="Alpalbayrak91-boop/wowii87-palomar",
                upstream_fc_target="FormalConjectures/WrittenOnTheWallII/GraphConjecture87.lean:conjecture87",
                palomar_id_opt="PALOMAR-2026-12-17-000187",
            )
            self.assertTrue(plan["ready_for_release"])
            self.assertEqual(
                plan["pr_discipline"]["max_open_prs_per_upstream_repo"], 1
            )
            self.assertEqual(
                plan["channels"]["palomar_v04_registry"]["state_token_filename"],
                "palomar_wowii87_palomar.json",
            )
            self.assertIn(
                "PALOMAR-2026-12-17-000187",
                plan["channels"]["formal_conjectures_upstream"]["formal_proof_attribute"],
            )
        with self.assertRaises(ValueError):
            render_fc_formal_proof_attribute("NOT-A-PALOMAR-ID")


def run_self_tests(verbosity: int = 2) -> Tuple[bool, str]:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(
        TestDalga18PreflightAndHygiene
    )
    stream = io.StringIO()
    runner = unittest.TextTestRunner(stream=stream, verbosity=verbosity)
    result = runner.run(suite)
    return result.wasSuccessful(), stream.getvalue()


def main(
    argv: Optional[Sequence[str]] = None,
    stdout: Optional[io.TextIOBase] = None,
) -> int:
    out_stream = stdout if stdout is not None else sys.stdout
    parser = argparse.ArgumentParser(
        description="Dalga-18 Palomar v0.4 Mechanical Preflight, Hygiene & Multi-Channel Shipment Tool"
    )
    parser.add_argument(
        "--check-dir",
        default="",
        help="Path to Palomar v0.4 package directory to audit.",
    )
    parser.add_argument(
        "--repo",
        default="alpalbayrak91-boop/wowii87-palomar",
        help="GitHub owner/repo slug for Palomar registration identity calculation.",
    )
    parser.add_argument(
        "--project-path",
        default="",
        help="Optional project subdirectory inside repository.",
    )
    parser.add_argument(
        "--comparator-path",
        default="comparator.json",
        help="Relative path to comparator.json inside repository.",
    )
    parser.add_argument(
        "--stage-clean-verify",
        action="store_true",
        help="Stage an ephemeral Markdown-sanitized copy in TemporaryDirectory and audit it without mutating disk.",
    )
    parser.add_argument(
        "--emit-sha256sums",
        action="store_true",
        help="Print deterministic SHA256SUMS manifest text only.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run the 12-test python3 -O unittest verification suite.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.self_test or not args.check_dir:
        ok, report_txt = run_self_tests(verbosity=2)
        out_stream.write(report_txt)
        return 0 if ok else 1

    target_dir = pathlib.Path(args.check_dir)
    if not target_dir.is_dir():
        err_obj = {
            "passed": False,
            "error": f"Directory not found: {args.check_dir}",
        }
        out_stream.write(json.dumps(err_obj, indent=2) + "\n")
        return 2

    if args.emit_sha256sums:
        sha_text, _ = compute_deterministic_sha256sums(target_dir)
        out_stream.write(sha_text)
        return 0

    if args.stage_clean_verify:
        with tempfile.TemporaryDirectory() as tmp:
            staged = pathlib.Path(tmp) / target_dir.name
            stage_meta = stage_clean_palomar_bundle(target_dir, staged)
            report = check_palomar_package(
                pkg_dir=staged,
                repository=args.repo,
                project_path=args.project_path,
                comparator_path=args.comparator_path,
            )
            report["staged_clean_copy"] = stage_meta
            out_stream.write(json.dumps(report, indent=2) + "\n")
            return 0 if report["passed"] else 1

    report = check_palomar_package(
        pkg_dir=target_dir,
        repository=args.repo,
        project_path=args.project_path,
        comparator_path=args.comparator_path,
    )
    out_stream.write(json.dumps(report, indent=2) + "\n")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
