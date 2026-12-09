# SPDX-License-Identifier: MIT
r"""Hardened 4-State Lexer and Pre-Build Meta-Auditor v2 for Lean 4.36.0 / Formal-Conjectures Patches.

Package: STRAT-2386188C2D
Topic: KONU-4-ONCU-ARGE-VITRIN
Account: fsporkulubu9

Closes 4 live counterexamples discovered in proofgate/fc_patch_meta_auditor_v1.py:
- CE-FC-01 (String-literal block-comment poisoning): `def s := "/-"` blinded v1 comment stripper,
  hiding downstream `sorry`, `axiom`, and `native_decide` tokens.
- CE-FC-02 (Indented / inline-attribute declaration blindness): 2-space indented or inline
  `@[category ...]` theorem inside `namespace` bypassed `DECL_HEAD_RE` and `INV-FC-02:
  Blocking research_open_with_proof`.
- CE-FC-03 (Modified axiom bypass): `private axiom`, `scoped axiom`, `local axiom`, `opaque`, or
  `@[...] axiom` bypassed `^\s*axiom\s+`.
- CE-FC-04 (Guillemet identifier & linter-all escape): `Lean.<<ofReduceBool>>`, `<<sorryAx>>`,
  `<<native_decide>>`, and `set_option linter.all false` bypassed `FORBIDDEN_BYPASS_RE`.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Dict, List, Optional, Tuple

VALID_CATEGORIES = frozenset(
    {"research open", "research solved", "textbook", "API", "test"}
)
DOCSTRING_REQUIRED_CATEGORIES = frozenset(
    {"research open", "research solved", "textbook"}
)

GUILLEMET_OPEN = "\u00ab"
GUILLEMET_CLOSE = "\u00bb"

FORBIDDEN_BYPASS_V2_RE = re.compile(
    r"\b(?:admit|native_decide|sorryAx|implemented_by|extern|unsafe|"
    r"ofReduceBool|trustCompiler|skipKernelTC)\b|"
    r"(?:^|[;\s\]])(?:private\s+|protected\s+|scoped\s+|local\s+|noncomputable\s+)*axiom\s+|"
    r"set_option\s+linter\.[A-Za-z0-9_.]+\s+false",
    re.MULTILINE,
)

SORRY_TOKEN_RE = re.compile(r"\bsorry\b")

DECL_HEAD_V2_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|scoped|local|noncomputable|partial|unsafe)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|opaque|axiom|example)\b"
    r"(?:\s+(?P<name>[A-Za-z0-9_'\u00ab\u00bb.]+))?"
)

INLINE_ATTR_BLOCK_RE = re.compile(r"@\[([^\]]*)\]")
CATEGORY_ATTR_RE = re.compile(
    r"\bcategory\s+(research\s+open|research\s+solved|textbook|API|test)\b"
)
AMS_ATTR_RE = re.compile(r"\bAMS\b([^,\]]*)")


@dataclass(frozen=True)
class DeclAuditRecordV2:
    kind: str
    name: str
    is_private: bool
    categories: Tuple[str, ...]
    ams_groups: Tuple[Tuple[str, ...], ...]
    has_docstring: bool
    has_sorry: bool
    in_namespace: bool
    line_no: int


@dataclass(frozen=True)
class AuditVerdictV2:
    passed: bool
    gate_results: Dict[str, bool]
    violations: Tuple[str, ...]
    upstream_sorry_count: int
    patched_sorry_count: int
    max_line_cols: int
    decl_count: int
    unclosed_comment_depth: int
    unclosed_string: bool


def normalize_guillemets(code_text: str) -> str:
    """Replace Lean 4 guillemet escapes <<ident>> with spaces in code-only text."""
    return code_text.replace(GUILLEMET_OPEN, " ").replace(GUILLEMET_CLOSE, " ")


def lex_strip_comments_and_strings_v2(lean_src: str) -> Tuple[str, int, bool]:
    """4-state deterministic lexer stripping comments and string contents while preserving lines.

    States:
      0 = CODE
      1 = LINE_COMMENT (`-- ... \n`)
      2 = BLOCK_COMMENT (`/- ... -/` with arbitrary nesting depth >= 1)
      3 = STRING_LITERAL (`" ... "` with `\\` escape handling; string contents blanked so
          `/-` or `--` or `sorry` inside string literals cannot poison comment depth or counts).
    Returns (sanitized_code, unclosed_block_comment_depth, unclosed_string_literal).
    """
    out: List[str] = []
    i = 0
    n = len(lean_src)
    nl = chr(10)
    quote = chr(34)
    bslash = chr(92)
    state = 0
    block_depth = 0

    while i < n:
        ch = lean_src[i]
        if state == 0:
            if lean_src.startswith("--", i):
                state = 1
                out.append("  ")
                i += 2
                continue
            if lean_src.startswith("/-", i):
                state = 2
                block_depth = 1
                out.append("  ")
                i += 2
                continue
            if ch == quote:
                state = 3
                out.append(quote)
                i += 1
                continue
            out.append(ch)
            i += 1
        elif state == 1:
            if ch == nl:
                state = 0
                out.append(nl)
            else:
                out.append(" ")
            i += 1
        elif state == 2:
            if lean_src.startswith("/-", i):
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if lean_src.startswith("-/", i):
                block_depth -= 1
                out.append("  ")
                i += 2
                if block_depth == 0:
                    state = 0
                continue
            out.append(nl if ch == nl else " ")
            i += 1
        else:
            if ch == bslash and i + 1 < n:
                nxt = lean_src[i + 1]
                out.append(" ")
                out.append(nl if nxt == nl else " ")
                i += 2
                continue
            if ch == quote:
                state = 0
                out.append(quote)
                i += 1
                continue
            out.append(nl if ch == nl else " ")
            i += 1

    unclosed_str = state == 3
    return "".join(out), block_depth, unclosed_str


def count_code_sorries_v2(lean_src: str) -> int:
    code_only, _, _ = lex_strip_comments_and_strings_v2(lean_src)
    norm = normalize_guillemets(code_only)
    return len(SORRY_TOKEN_RE.findall(norm))


def parse_declarations_v2(lean_src: str) -> List[DeclAuditRecordV2]:
    nl = chr(10)
    lines = lean_src.splitlines()
    code_only, _, _ = lex_strip_comments_and_strings_v2(lean_src)
    code_lines = code_only.splitlines()

    ns_depth = 0
    ns_at_line: List[int] = []
    for cl in code_lines:
        stripped = cl.strip()
        if stripped.startswith("namespace "):
            ns_depth += 1
        elif stripped.startswith("end ") and ns_depth > 0:
            ns_depth -= 1
        ns_at_line.append(ns_depth)

    decl_starts: List[Tuple[int, bool, str, str]] = []
    for idx, cl in enumerate(code_lines):
        m = DECL_HEAD_V2_RE.match(cl)
        if m:
            mods = m.group("mods") or ""
            is_priv = "private" in mods.split()
            kind_raw = m.group("kind")
            kind = "def" if kind_raw in ("def", "abbrev", "opaque") else kind_raw
            raw_name = m.group("name") or f"<example@{idx + 1}>"
            clean_name = raw_name.replace(GUILLEMET_OPEN, "").replace(GUILLEMET_CLOSE, "")
            decl_starts.append((idx, is_priv, kind, clean_name))

    records: List[DeclAuditRecordV2] = []
    for pos, (line_idx, is_priv, kind, name) in enumerate(decl_starts):
        prev_end = decl_starts[pos - 1][0] + 1 if pos > 0 else 0
        next_start = decl_starts[pos + 1][0] if pos + 1 < len(decl_starts) else len(lines)

        mod_start = line_idx
        j = line_idx - 1
        in_doc = False
        while j >= prev_end:
            raw_s = lines[j].strip()
            if in_doc:
                mod_start = j
                if raw_s.startswith("/--"):
                    in_doc = False
                j -= 1
                continue
            if not raw_s:
                break
            if raw_s.startswith("@[ ".strip()) or raw_s.endswith("]"):
                mod_start = j
                j -= 1
                continue
            if raw_s.endswith("-/"):
                mod_start = j
                if not raw_s.startswith("/--"):
                    in_doc = True
                j -= 1
                continue
            break

        modifier_raw = nl.join(lines[mod_start:line_idx])
        inline_attrs = " ".join(INLINE_ATTR_BLOCK_RE.findall(code_lines[line_idx]))
        modifier_code = nl.join(code_lines[mod_start:line_idx]) + " " + inline_attrs
        has_doc = "/--" in modifier_raw

        cats = tuple(CATEGORY_ATTR_RE.findall(modifier_code))
        ams_groups: List[Tuple[str, ...]] = []
        for ams_m in AMS_ATTR_RE.finditer(modifier_code):
            nums = tuple(tok for tok in ams_m.group(1).split() if tok)
            ams_groups.append(nums)

        body_end = next_start
        k = next_start - 1
        in_next_doc = False
        while k > line_idx:
            rs = lines[k].strip()
            if in_next_doc:
                body_end = k
                if rs.startswith("/--"):
                    in_next_doc = False
                k -= 1
                continue
            if rs.startswith("@["):
                body_end = k
                k -= 1
                continue
            if rs.endswith("-/"):
                body_end = k
                if not rs.startswith("/--"):
                    in_next_doc = True
                k -= 1
                continue
            break

        body_code = normalize_guillemets(nl.join(code_lines[line_idx:body_end]))
        has_sorry = bool(SORRY_TOKEN_RE.search(body_code))
        in_ns = ns_at_line[line_idx] > 0 or "." in name

        records.append(
            DeclAuditRecordV2(
                kind=kind,
                name=name,
                is_private=is_priv,
                categories=cats,
                ams_groups=tuple(ams_groups),
                has_docstring=has_doc,
                has_sorry=has_sorry,
                in_namespace=in_ns,
                line_no=line_idx + 1,
            )
        )
    return records


def extract_patch_author_email(patch_text: str) -> Optional[str]:
    for line in patch_text.splitlines()[:10]:
        if line.startswith("From: "):
            m = re.search(r"<([^>]+)>", line)
            return m.group(1) if m else line[len("From: ") :].strip()
    return None


def audit_fc_patch_v2(
    upstream_lean: str,
    patched_lean: str,
    patch_text: str,
    require_noreply: bool = True,
    max_cols: int = 100,
) -> AuditVerdictV2:
    violations: List[str] = []
    code_only_patched, unclosed_depth, unclosed_str = lex_strip_comments_and_strings_v2(patched_lean)
    norm_code_patched = normalize_guillemets(code_only_patched)
    decls = parse_declarations_v2(patched_lean)

    g1_ok = True
    seen_names: Dict[str, int] = {}
    for d in decls:
        if d.kind == "example":
            continue
        if d.name in seen_names:
            g1_ok = False
            violations.append(
                f"INV-FC-01: Duplicate declaration '{d.name}' at line {d.line_no} "
                f"(previously declared at line {seen_names[d.name]})"
            )
        else:
            seen_names[d.name] = d.line_no

    g2_ok = True
    for d in decls:
        if d.kind in ("theorem", "lemma", "example"):
            if len(d.categories) == 0:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Missing @[category ...] attribute on {d.kind} '{d.name}' (line {d.line_no})"
                )
            elif len(d.categories) > 1:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Duplicate @[category ...] attribute on {d.kind} '{d.name}' (line {d.line_no})"
                )
            else:
                cat = " ".join(d.categories[0].split())
                if cat not in VALID_CATEGORIES:
                    g2_ok = False
                    violations.append(f"INV-FC-02: Invalid category '{cat}' on '{d.name}'")
                if cat == "research open" and not d.has_sorry and d.kind != "example":
                    g2_ok = False
                    violations.append(
                        f"INV-FC-02: Blocking research_open_with_proof on '{d.name}' (line {d.line_no})"
                    )
                if cat in DOCSTRING_REQUIRED_CATEGORIES and not d.has_docstring and d.kind in ("theorem", "lemma"):
                    g2_ok = False
                    violations.append(
                        f"INV-FC-02: Missing docstring for category '{cat}' on '{d.name}' (line {d.line_no})"
                    )

            if len(d.ams_groups) == 0:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Missing @[AMS ...] attribute on {d.kind} '{d.name}' (line {d.line_no})"
                )
            elif len(d.ams_groups) > 1:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: Multiple AMS tags on '{d.name}' (line {d.line_no}); combine into single AMS tag"
                )
            else:
                nums = d.ams_groups[0]
                if len(nums) == 0:
                    g2_ok = False
                    violations.append(f"INV-FC-02: Empty AMS tag on '{d.name}' (line {d.line_no})")
                else:
                    parsed_ints: List[int] = []
                    for tok in nums:
                        if (len(tok) > 1 and tok.startswith("0")) or not tok.isdigit():
                            g2_ok = False
                            violations.append(
                                f"INV-FC-02: Invalid or zero-padded AMS subject '{tok}' on '{d.name}'"
                            )
                        else:
                            parsed_ints.append(int(tok))
                    if len(parsed_ints) == len(nums) and parsed_ints != sorted(set(parsed_ints)):
                        g2_ok = False
                        violations.append(
                            f"INV-FC-02: Unsorted or duplicate AMS subjects {nums} on '{d.name}'"
                        )
        elif d.kind == "def":
            cats_norm = [" ".join(c.split()) for c in d.categories]
            if "research open" in cats_norm and not d.has_sorry:
                g2_ok = False
                violations.append(
                    f"INV-FC-02: research open definition '{d.name}' has no sorry (line {d.line_no})"
                )

    g3_ok = True
    email = extract_patch_author_email(patch_text)
    if require_noreply:
        if not email or not email.endswith("@users.noreply.github.com"):
            g3_ok = False
            violations.append(
                f"INV-FC-03: Author email '{email}' is not a GitHub noreply address (GH007 risk)"
            )

    patched_lines = patched_lean.splitlines()
    observed_max_cols = max((len(line) for line in patched_lines), default=0)
    for idx, line in enumerate(patched_lines, start=1):
        if len(line) > max_cols:
            g3_ok = False
            violations.append(
                f"INV-FC-03: Line {idx} has {len(line)} columns (> {max_cols})"
            )

    for d in decls:
        if not d.in_namespace:
            g3_ok = False
            violations.append(
                f"INV-FC-03: Declaration '{d.name}' at line {d.line_no} is outside any namespace"
            )

    g4_ok = True
    if unclosed_depth != 0 or unclosed_str:
        g4_ok = False
        violations.append(
            f"INV-FC-04: Unclosed lexical block (comment_depth={unclosed_depth}, unclosed_string={unclosed_str})"
        )

    up_sorries = count_code_sorries_v2(upstream_lean)
    pat_sorries = count_code_sorries_v2(patched_lean)
    if not (pat_sorries < up_sorries):
        g4_ok = False
        violations.append(
            f"INV-FC-04: Expected strict sorry reduction, got {up_sorries} -> {pat_sorries}"
        )

    for bm in FORBIDDEN_BYPASS_V2_RE.finditer(norm_code_patched):
        g4_ok = False
        violations.append(f"INV-FC-04: Forbidden soundness bypass token '{bm.group(0).strip()}'")

    for d in decls:
        if d.kind == "axiom":
            g4_ok = False
            violations.append(f"INV-FC-04: Axiom declaration '{d.name}' forbidden at line {d.line_no}")

    gates = {
        "INV-FC-01": g1_ok,
        "INV-FC-02": g2_ok,
        "INV-FC-03": g3_ok,
        "INV-FC-04": g4_ok,
    }
    return AuditVerdictV2(
        passed=g1_ok and g2_ok and g3_ok and g4_ok,
        gate_results=gates,
        violations=tuple(violations),
        upstream_sorry_count=up_sorries,
        patched_sorry_count=pat_sorries,
        max_line_cols=observed_max_cols,
        decl_count=len(decls),
        unclosed_comment_depth=unclosed_depth,
        unclosed_string=unclosed_str,
    )
