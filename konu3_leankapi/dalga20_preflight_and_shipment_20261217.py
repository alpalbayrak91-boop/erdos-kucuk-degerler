#!/usr/bin/env python3
"""Dalga-20 Palomar v0.4 + Upstream FormalConjecturesForMathlib Tanim-Sadakati On-Denetim ve Cok-Kanalli Sevkiyat Araci.

KONU-3-LEAN4-META-DENETIM / KOMUTAN-DALGA-20261217-20-fsporkulubu9 / KOL-10:
1. Gate 1 (gate1_challenge_module): Challenge.lean module basligi bekcisi (source.module_required).
2. Gate 2 (gate2_solution_lexer): Solution.lean module basligi ve yorum-haric Lean 4 lexer yasakli jeton bekcisi.
3. Gate 3 (gate3_comparator_json): comparator.json external_kernels yasagi ve 3 standart aksiyom zorunlulugu.
4. Gate 4 (gate4_formalization_yaml): formalization.yaml v0.4 zorunlu 10 blok ve teorem hizalamasi.
5. Gate 5 (gate5_hygiene): Paket genelinde 0 chr(36) ve .py dosyalarinda 0 ast.Assert hijyen denetimi.
6. Gate 6 (gate6_identity_and_sha256sums): Deterministik SHA256SUMS + Palomar kayit kimligi SHA-256.
7. Gate 7 (gate7_three_kernel_receipt): cmp_out_3kernel_receipt.json sema denetimi (judgement == accepted,
   Lean default + nanoda + con-ron success, con-ron accepted N declarations (--verified), config.theorem_names esitligi).
8. Gate 8 (gate8_upstream_statement_parity): Upstream FormalConjectures .lean dosyasindaki hedef
   theorem <name> : ... := by sorry bildirimini yorum ve bosluk-normalize Lean 4 jeton dizisi olarak
   Challenge.lean icindeki hedef teorem bildirimiyle jeton-jeton karsilastirarak %100 ifade sadakatini dogrular.
"""
from __future__ import annotations

import argparse
import ast
import base64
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
LEAN_POSTFIX_COMPL_CHR = "\u1d9c"

CANONICAL_PERMITTED_AXIOMS: Tuple[str, ...] = (
    "propext",
    "Quot.sound",
    "Classical.choice",
)
CANONICAL_AXIOM_SET: Set[str] = set(CANONICAL_PERMITTED_AXIOMS)

REQUIRED_THREE_KERNELS: Tuple[str, ...] = (
    "Lean default",
    "nanoda",
    "con-ron",
)

RECEIPT_PIPELINE_STAGES: Tuple[str, ...] = (
    "resolve_dependencies",
    "build_challenge",
    "build_solution",
    "export_challenge",
    "export_solution",
    "compare_statements",
    "check_axioms",
)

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

TOP_LEVEL_COMMAND_STOP_IDENTS: Set[str] = {
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "opaque",
    "axiom",
    "example",
    "structure",
    "class",
    "instance",
    "inductive",
    "coinductive",
    "namespace",
    "section",
    "end",
    "variable",
    "universe",
    "open",
    "export",
    "import",
    "public",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "mutual",
    "syntax",
    "macro",
    "macro_rules",
    "elab",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "set_option",
    "attribute",
    "omit",
    "include",
}

DECLARATION_PREFIX_MODIFIERS: Set[str] = {
    "noncomputable",
    "private",
    "protected",
    "partial",
    "unsafe",
    "scoped",
}

REPO_SLUG_RE = re.compile(r"\A[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z")
PALOMAR_ID_RE = re.compile(r"\APALOMAR-\d{4}-\d{2}-\d{2}-\d{6}\Z")
TOP_YAML_KEY_RE = re.compile(r"\A([A-Za-z_][A-Za-z0-9_]*):(?:\s*(.*))?\Z")
CON_RON_ACCEPTED_RE = re.compile(r"accepted\s+(\d+)\s+declarations\s+\(--verified\)")
PALOMAR_ENTRY_PREFIX = "https://palomar-registry.org/entry.html?id="

PINNED_UPSTREAM_WOWII_BLOBS: Dict[str, Dict[str, str]] = {
    "wowii128_palomar_20261217": {
        "rel_path": "FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean",
        "git_blob_sha1": "7ce0aefd3ea5406a4d1929e38de4d337a6149f21",
        "theorem_fq": "WrittenOnTheWallII.GraphConjecture128.conjecture128",
        "expected_con_ron": "9781",
        "repo_slug": "alpalbayrak91-boop/wowii128-palomar",
        "b64": "Ly0KQ29weXJpZ2h0IDIwMjYgVGhlIEZvcm1hbCBDb25qZWN0dXJlcyBBdXRob3JzLgoKTGljZW5zZWQgdW5kZXIgdGhlIEFwYWNoZSBMaWNlbnNlLCBWZXJzaW9uIDIuMCAodGhlICJMaWNlbnNlIik7CnlvdSBtYXkgbm90IHVzZSB0aGlzIGZpbGUgZXhjZXB0IGluIGNvbXBsaWFuY2Ugd2l0aCB0aGUgTGljZW5zZS4KWW91IG1heSBvYnRhaW4gYSBjb3B5IG9mIHRoZSBMaWNlbnNlIGF0CgogICAgaHR0cHM6Ly93d3cuYXBhY2hlLm9yZy9saWNlbnNlcy9MSUNFTlNFLTIuMAoKVW5sZXNzIHJlcXVpcmVkIGJ5IGFwcGxpY2FibGUgbGF3IG9yIGFncmVlZCB0byBpbiB3cml0aW5nLCBzb2Z0d2FyZQpkaXN0cmlidXRlZCB1bmRlciB0aGUgTGljZW5zZSBpcyBkaXN0cmlidXRlZCBvbiBhbiAiQVMgSVMiIEJBU0lTLApXSVRIT1VUIFdBUlJBTlRJRVMgT1IgQ09ORElUSU9OUyBPRiBBTlkgS0lORCwgZWl0aGVyIGV4cHJlc3Mgb3IgaW1wbGllZC4KU2VlIHRoZSBMaWNlbnNlIGZvciB0aGUgc3BlY2lmaWMgbGFuZ3VhZ2UgZ292ZXJuaW5nIHBlcm1pc3Npb25zIGFuZApsaW1pdGF0aW9ucyB1bmRlciB0aGUgTGljZW5zZS4KLS8KbW9kdWxlCgpwdWJsaWMgaW1wb3J0IEZvcm1hbENvbmplY3R1cmVzVXRpbAoKLy0hCiMgV3JpdHRlbiBvbiB0aGUgV2FsbCBJSSAtIENvbmplY3R1cmUgMTI4CgoqUmVmZXJlbmNlOioKW0UuIERlTGFWaW5hLCBXcml0dGVuIG9uIHRoZSBXYWxsIElJLCBDb25qZWN0dXJlcyBvZiBHcmFmZml0aS5wY10oaHR0cHM6Ly93d3cudWhkLmVkdS9hY2FkZW1pY3Mvc2NpZW5jZXMvbWF0aGVtYXRpY3Mtc3RhdGlzdGljcy93b3dpaS9pbmRleC5odG1sKQoKVGhlIHJlZ2lzdGVyIChjaGVja2VkIDExIERlY2VtYmVyIDIwMjYpIGxpc3RzIHRoaXMgY29uamVjdHVyZSBhcyBjbG9zZWQgYnkgYSBjb3VudGVyZXhhbXBsZS4KLS8KCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbgoKbmFtZXNwYWNlIFdyaXR0ZW5PblRoZVdhbGxJSS5HcmFwaENvbmplY3R1cmUxMjgKCm9wZW4gU2ltcGxlR3JhcGgKCi8tLQpXT1dJSSBbQ29uamVjdHVyZSAxMjhdKGh0dHBzOi8vd3d3LnVoZC5lZHUvYWNhZGVtaWNzL3NjaWVuY2VzL21hdGhlbWF0aWNzLXN0YXRpc3RpY3Mvd293aWkvaW5kZXguaHRtbCkKY2xhaW1zIHRoYXQgZm9yIGEgY29ubmVjdGVkIGJpcGFydGl0ZSBncmFwaCAkRyQgd2l0aCBzaWRlcyAkWCQgYW5kICRZJCwgJHxYfCBcbGUgfFl8JCwKJCRcbXUoRykgXGdlIFxtaW5ce1xtYXRocm17ZnJlcX0oXGRlbHRhKEcpKSwgXG1hdGhybXtmcmVxfShcc2lnbWEoRykpLCBcRGVsdGEoWSlcfSwkJAp3aGVyZSAkXG11KEcpJCBpcyB0aGUgbWF0Y2hpbmcgbnVtYmVyLCAkXG1hdGhybXtmcmVxfShrKSQgaXMgdGhlIG51bWJlciBvZiB2ZXJ0aWNlcyBvZiBkZWdyZWUgJGskLAokXGRlbHRhKEcpJCBhbmQgJFxzaWdtYShHKSQgYXJlIHRoZSBzbWFsbGVzdCBhbmQgc2Vjb25kIHNtYWxsZXN0IGVudHJpZXMgb2YgdGhlIGRlZ3JlZSBzZXF1ZW5jZSwKYW5kICRcRGVsdGEoWSkkIGlzIHRoZSBsYXJnZXN0IGRlZ3JlZSBvZiBhIHZlcnRleCBvZiAkWSQuCgpUaGUgY2xhaW0gaXMgZmFsc2UuIFRha2UgdGhlIGRvdWJsZSBzdGFyIHdpdGggdHdvIGFkamFjZW50IGNlbnRyZXMgYW5kIHR3byBsZWF2ZXMgYXQgZWFjaCBjZW50cmUKKCQ2JCB2ZXJ0aWNlcykuIEJvdGggc2lkZXMgaGF2ZSAkMyQgdmVydGljZXMgYW5kIGNvbnRhaW4gYSBjZW50cmUsIHNvICRcRGVsdGEoWSkgPSAzJCBmb3IgZWl0aGVyCmNob2ljZSBvZiAkWCQuIEhlcmUgJFxtdSA9IDIkLCB3aGlsZSBmb3VyIHZlcnRpY2VzIGhhdmUgZGVncmVlICQxID0gXGRlbHRhID0gXHNpZ21hJCwgc28gdGhlIHJpZ2h0CnNpZGUgaXMgJDMkLgotLwpAW2NhdGVnb3J5IHJlc2VhcmNoIHNvbHZlZCwgQU1TIDVdCnRoZW9yZW0gY29uamVjdHVyZTEyOCA6CiAgICDCrCDiiIAgKM6xIDogVHlwZSkgW0ZpbnR5cGUgzrFdIFtEZWNpZGFibGVFcSDOsV0gKEcgOiBTaW1wbGVHcmFwaCDOsSkgW0RlY2lkYWJsZVJlbCBHLkFkal0KICAgICAgKFggOiBGaW5zZXQgzrEpLCBHLkNvbm5lY3RlZCDihpIgKOKIgCB1IOKIiCBYLCDiiIAgdiDiiIggWCwgwqwgRy5BZGogdSB2KSDihpIKICAgICAgKOKIgCB1IOKIiSBYLCDiiIAgdiDiiIkgWCwgwqwgRy5BZGogdSB2KSDihpIgWC5jYXJkIOKJpCBY4bacLmNhcmQg4oaSCiAgICAgIGxldCBkIDo9IGRlZ3JlZVNlcXVlbmNlIEcKICAgICAgbGV0IGZyZXEgOiDihJUg4oaSIOKElSA6PSBmdW4gayA9PiAoRmluc2V0LnVuaXYuZmlsdGVyIGZ1biB2ID0+IEcuZGVncmVlIHYgPSBrKS5jYXJkCiAgICAgICgobWluIChtaW4gKGZyZXEgKGQuZ2V0RCAwIDApKSAoZnJlcSAoZC5nZXREIDEgMCkpKSAoWOG2nC5zdXAgZnVuIHYgPT4gRy5kZWdyZWUgdikgOiDihJUpIDog4oSdKSDiiaQKICAgICAgICBHLm1hdGNoaW5nTnVtYmVyIDo9IGJ5CiAgc29ycnkKCmVuZCBXcml0dGVuT25UaGVXYWxsSUkuR3JhcGhDb25qZWN0dXJlMTI4Cg==",
    },
    "wowii62_palomar_20261217": {
        "rel_path": "FormalConjectures/WrittenOnTheWallII/GraphConjecture62.lean",
        "git_blob_sha1": "1b2e5d2db14b6e6332b20492da538c3580872cf9",
        "theorem_fq": "WrittenOnTheWallII.GraphConjecture62.conjecture62",
        "expected_con_ron": "5888",
        "repo_slug": "alpalbayrak91-boop/wowii62-palomar",
        "b64": "Ly0KQ29weXJpZ2h0IDIwMjYgVGhlIEZvcm1hbCBDb25qZWN0dXJlcyBBdXRob3JzLgoKTGljZW5zZWQgdW5kZXIgdGhlIEFwYWNoZSBMaWNlbnNlLCBWZXJzaW9uIDIuMCAodGhlICJMaWNlbnNlIik7CnlvdSBtYXkgbm90IHVzZSB0aGlzIGZpbGUgZXhjZXB0IGluIGNvbXBsaWFuY2Ugd2l0aCB0aGUgTGljZW5zZS4KWW91IG1heSBvYnRhaW4gYSBjb3B5IG9mIHRoZSBMaWNlbnNlIGF0CgogICAgaHR0cHM6Ly93d3cuYXBhY2hlLm9yZy9saWNlbnNlcy9MSUNFTlNFLTIuMAoKVW5sZXNzIHJlcXVpcmVkIGJ5IGFwcGxpY2FibGUgbGF3IG9yIGFncmVlZCB0byBpbiB3cml0aW5nLCBzb2Z0d2FyZQpkaXN0cmlidXRlZCB1bmRlciB0aGUgTGljZW5zZSBpcyBkaXN0cmlidXRlZCBvbiBhbiAiQVMgSVMiIEJBU0lTLApXSVRIT1VUIFdBUlJBTlRJRVMgT1IgQ09ORElUSU9OUyBPRiBBTlkgS0lORCwgZWl0aGVyIGV4cHJlc3Mgb3IgaW1wbGllZC4KU2VlIHRoZSBMaWNlbnNlIGZvciB0aGUgc3BlY2lmaWMgbGFuZ3VhZ2UgZ292ZXJuaW5nIHBlcm1pc3Npb25zIGFuZApsaW1pdGF0aW9ucyB1bmRlciB0aGUgTGljZW5zZS4KLS8KbW9kdWxlCgpwdWJsaWMgaW1wb3J0IEZvcm1hbENvbmplY3R1cmVzVXRpbAoKLy0hCiMgV3JpdHRlbiBvbiB0aGUgV2FsbCBJSSAtIENvbmplY3R1cmUgNjIKCipSZWZlcmVuY2U6KgpbRS4gRGVMYVZpbmEsIFdyaXR0ZW4gb24gdGhlIFdhbGwgSUksIENvbmplY3R1cmVzIG9mIEdyYWZmaXRpLnBjXShodHRwczovL3d3dy51aGQuZWR1L2FjYWRlbWljcy9zY2llbmNlcy9tYXRoZW1hdGljcy1zdGF0aXN0aWNzL3dvd2lpL2luZGV4Lmh0bWwpCgpUaGUgcmVnaXN0ZXIgKGNoZWNrZWQgMTEgRGVjZW1iZXIgMjAyNikgbGlzdHMgdGhpcyBjb25qZWN0dXJlIGFzIGNsb3NlZCBieSBhIGNvdW50ZXJleGFtcGxlLgotLwoKQFtleHBvc2VdIHB1YmxpYyBzZWN0aW9uCgpuYW1lc3BhY2UgV3JpdHRlbk9uVGhlV2FsbElJLkdyYXBoQ29uamVjdHVyZTYyCgpvcGVuIFNpbXBsZUdyYXBoCgpvcGVuIHNjb3BlZCBDbGFzc2ljYWwgaW4KLy0tCldPV0lJIFtDb25qZWN0dXJlIDYyXShodHRwczovL3d3dy51aGQuZWR1L2FjYWRlbWljcy9zY2llbmNlcy9tYXRoZW1hdGljcy1zdGF0aXN0aWNzL3dvd2lpL2luZGV4Lmh0bWwpCmNsYWltcyB0aGF0IGZvciBhIHNpbXBsZSBjb25uZWN0ZWQgZ3JhcGggJEckLAokJGYoRykgXGdlIFxnYW1tYShHKSArIFxsYW1iZGFfe1xtYXh9KEcpIC0gMSwkJAp3aGVyZSAkZihHKSQgaXMgdGhlIG9yZGVyIG9mIGEgbGFyZ2VzdCBpbmR1Y2VkIGZvcmVzdCwgJFxnYW1tYShHKSQgaXMgdGhlIGRvbWluYXRpb24gbnVtYmVyLCBhbmQKJFxsYW1iZGFfe1xtYXh9KEcpJCBpcyB0aGUgbGFyZ2VzdCAkXGxhbWJkYSh2KSQsIHdoZXJlICRcbGFtYmRhKHYpJCBpcyB0aGUgaW5kZXBlbmRlbmNlIG51bWJlciBvZgp0aGUgc3ViZ3JhcGggaW5kdWNlZCBieSB0aGUgbmVpZ2hib3VycyBvZiAkdiQuCgpUaGUgY2xhaW0gaXMgZmFsc2UuIFRha2UgdGhlIHZlcnRpY2VzICQwLCBcZG90cywgOCQgYW5kIHRoZSBlZGdlcyAkMDMsIDA0LCAwNiwgMDcsIDE1LCAxNiwgMTcsIDE4LAoyNSwgMjYsIDI3LCAyOCwgMzQsIDM2LCAzOCwgNDcsIDQ4JC4gSGVyZSAkZiA9IDUkLCAkXGdhbW1hID0gMyQgYW5kICRcbGFtYmRhX3tcbWF4fSA9IDQkLCBzbyB0aGUKcmlnaHQgc2lkZSBpcyAkNiQuCi0vCkBbY2F0ZWdvcnkgcmVzZWFyY2ggc29sdmVkLCBBTVMgNV0KdGhlb3JlbSBjb25qZWN0dXJlNjIgOgogICAgwqwg4oiAICjOsSA6IFR5cGUpIFtGaW50eXBlIM6xXSBbRGVjaWRhYmxlRXEgzrFdIChHIDogU2ltcGxlR3JhcGggzrEpIFtEZWNpZGFibGVSZWwgRy5BZGpdLAogICAgICBHLkNvbm5lY3RlZCDihpIKICAgICAgKEcuZG9taW5hdGlvbk51bWJlciArIEZpbnNldC51bml2LnN1cCAoZnVuIHYgPT4gaW5kZXBOZWlnaGJvcnNDYXJkIEcgdikgOiDihKQpIC0gMSDiiaQKICAgICAgICBHLmxhcmdlc3RJbmR1Y2VkRm9yZXN0U2l6ZSA6PSBieQogIHNvcnJ5CgplbmQgV3JpdHRlbk9uVGhlV2FsbElJLkdyYXBoQ29uamVjdHVyZTYyCg==",
    },
    "wowii204_palomar_20261217": {
        "rel_path": "FormalConjectures/WrittenOnTheWallII/GraphConjecture204.lean",
        "git_blob_sha1": "259dfad2929b5cf4ca0596620501def4e8913198",
        "theorem_fq": "WrittenOnTheWallII.GraphConjecture204.conjecture204",
        "expected_con_ron": "11480",
        "repo_slug": "alpalbayrak91-boop/wowii204-palomar",
        "b64": "Ly0KQ29weXJpZ2h0IDIwMjYgVGhlIEZvcm1hbCBDb25qZWN0dXJlcyBBdXRob3JzLgoKTGljZW5zZWQgdW5kZXIgdGhlIEFwYWNoZSBMaWNlbnNlLCBWZXJzaW9uIDIuMCAodGhlICJMaWNlbnNlIik7CnlvdSBtYXkgbm90IHVzZSB0aGlzIGZpbGUgZXhjZXB0IGluIGNvbXBsaWFuY2Ugd2l0aCB0aGUgTGljZW5zZS4KWW91IG1heSBvYnRhaW4gYSBjb3B5IG9mIHRoZSBMaWNlbnNlIGF0CgogICAgaHR0cHM6Ly93d3cuYXBhY2hlLm9yZy9saWNlbnNlcy9MSUNFTlNFLTIuMAoKVW5sZXNzIHJlcXVpcmVkIGJ5IGFwcGxpY2FibGUgbGF3IG9yIGFncmVlZCB0byBpbiB3cml0aW5nLCBzb2Z0d2FyZQpkaXN0cmlidXRlZCB1bmRlciB0aGUgTGljZW5zZSBpcyBkaXN0cmlidXRlZCBvbiBhbiAiQVMgSVMiIEJBU0lTLApXSVRIT1VUIFdBUlJBTlRJRVMgT1IgQ09ORElUSU9OUyBPRiBBTlkgS0lORCwgZWl0aGVyIGV4cHJlc3Mgb3IgaW1wbGllZC4KU2VlIHRoZSBMaWNlbnNlIGZvciB0aGUgc3BlY2lmaWMgbGFuZ3VhZ2UgZ292ZXJuaW5nIHBlcm1pc3Npb25zIGFuZApsaW1pdGF0aW9ucyB1bmRlciB0aGUgTGljZW5zZS4KLS8KbW9kdWxlCgpwdWJsaWMgaW1wb3J0IEZvcm1hbENvbmplY3R1cmVzVXRpbAoKLy0hCiMgV3JpdHRlbiBvbiB0aGUgV2FsbCBJSSAtIENvbmplY3R1cmUgMjA0CgoqUmVmZXJlbmNlOioKW0UuIERlTGFWaW5hLCBXcml0dGVuIG9uIHRoZSBXYWxsIElJLCBDb25qZWN0dXJlcyBvZiBHcmFmZml0aS5wY10oaHR0cHM6Ly93d3cudWhkLmVkdS9hY2FkZW1pY3Mvc2NpZW5jZXMvbWF0aGVtYXRpY3Mtc3RhdGlzdGljcy93b3dpaS9pbmRleC5odG1sKQoKVGhlIHJlZ2lzdGVyIChjaGVja2VkIDExIERlY2VtYmVyIDIwMjYpIGxpc3RzIHRoaXMgY29uamVjdHVyZSBhcyBjbG9zZWQgYnkgYSBjb3VudGVyZXhhbXBsZS4KLS8KCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbgoKbmFtZXNwYWNlIFdyaXR0ZW5PblRoZVdhbGxJSS5HcmFwaENvbmplY3R1cmUyMDQKCm9wZW4gU2ltcGxlR3JhcGgKCi8tLQpXT1dJSSBbQ29uamVjdHVyZSAyMDRdKGh0dHBzOi8vd3d3LnVoZC5lZHUvYWNhZGVtaWNzL3NjaWVuY2VzL21hdGhlbWF0aWNzLXN0YXRpc3RpY3Mvd293aWkvaW5kZXguaHRtbCkKY2xhaW1zIHRoYXQgYSBzaW1wbGUgY29ubmVjdGVkIGdyYXBoICRHJCBvbiAkbiA+IDEkIHZlcnRpY2VzIGhhcyBhIEhhbWlsdG9uaWFuIHBhdGggaWYKJCRcbWF0aHJte2NpcmN9X3tcbWF0aHJte2luZH19KEcpIFxnZSAyICsgXG1hdGhybXttZWRpYW59KFxvdmVybGluZXtHfSksJCQKd2hlcmUgJFxtYXRocm17Y2lyY31fe1xtYXRocm17aW5kfX0oRykkIGlzIHRoZSBudW1iZXIgb2YgdmVydGljZXMgb2YgYSBsYXJnZXN0IGluZHVjZWQgY3ljbGUgYW5kCiRcbWF0aHJte21lZGlhbn0oXG92ZXJsaW5le0d9KSQgaXMgdGhlIG1lZGlhbiBvZiB0aGUgZGVncmVlIHNlcXVlbmNlIG9mIHRoZSBjb21wbGVtZW50LgoKVGhlIGNsYWltIGlzIGZhbHNlLiBUYWtlIHRoZSBiaXBhcnRpdGUgZ3JhcGggd2l0aCBwYXJ0cyAkXHthLCBiLCBjXH0kIGFuZCAkXHt4XzEsIFxkb3RzLCB4XzVcfSQsCndoZXJlICR4XzEkIGFuZCAkeF8yJCBhcmUgYWRqYWNlbnQgdG8gJGEkLCAkYiQgYW5kICRjJCwgYW5kICR4XzMkLCAkeF80JCwgJHhfNSQgYXJlIGFkamFjZW50IHRvCiRce2EsIGJcfSQsICRce2EsIGNcfSQsICRce2IsIGNcfSQgKCQ4JCB2ZXJ0aWNlcykuIFRoZSBwYXJ0cyBkaWZmZXIgaW4gc2l6ZSBieSAkMiQsIHNvIHRoZXJlIGlzIG5vCkhhbWlsdG9uaWFuIHBhdGguIFRoZSBjeWNsZSAkYSB4XzMgYiB4XzUgYyB4XzQkIGlzIGluZHVjZWQsIGFuZCB0aGUgbWVkaWFuIGRlZ3JlZSBvZiB0aGUgY29tcGxlbWVudAppcyAkNCQuCi0vCkBbY2F0ZWdvcnkgcmVzZWFyY2ggc29sdmVkLCBBTVMgNV0KdGhlb3JlbSBjb25qZWN0dXJlMjA0IDoKICAgIMKsIOKIgCAozrEgOiBUeXBlKSBbRmludHlwZSDOsV0gW0RlY2lkYWJsZUVxIM6xXSAoRyA6IFNpbXBsZUdyYXBoIM6xKSBbRGVjaWRhYmxlUmVsIEcuQWRqXSwKICAgICAgRy5Db25uZWN0ZWQg4oaSIDEgPCBGaW50eXBlLmNhcmQgzrEg4oaSCiAgICAgIGxldCBkIDo9IGRlZ3JlZVNlcXVlbmNlIEfhtpwKICAgICAgbGV0IG4gOj0gRmludHlwZS5jYXJkIM6xCiAgICAgIGxldCBtZWRpYW4gOiDihJ0gOj0KICAgICAgICBpZiBPZGQgbiB0aGVuIGQuZ2V0RCAobiAvIDIpIDAgZWxzZSAoZC5nZXREIChuIC8gMiAtIDEpIDAgKyBkLmdldEQgKG4gLyAyKSAwKSAvIDIKICAgICAgMiArIG1lZGlhbiDiiaQgKHNTdXAge2sgfCAzIOKJpCBrIOKIpyAoY3ljbGVHcmFwaCBrKS5Jc0luZENvbnRhaW5lZCBHfSA6IOKElSkg4oaSCiAgICAgICAg4oiDIGEgYiA6IM6xLCDiiIMgcCA6IEcuV2FsayBhIGIsIHAuSXNIYW1pbHRvbmlhbiA6PSBieQogIHNvcnJ5CgplbmQgV3JpdHRlbk9uVGhlV2FsbElJLkdyYXBoQ29uamVjdHVyZTIwNAo=",
    },
    "wowii212_palomar_20261217": {
        "rel_path": "FormalConjectures/WrittenOnTheWallII/GraphConjecture212.lean",
        "git_blob_sha1": "647d51bbda742eb400a5e5475a57ee212e98b509",
        "theorem_fq": "WrittenOnTheWallII.GraphConjecture212.conjecture212",
        "expected_con_ron": "8653",
        "repo_slug": "alpalbayrak91-boop/wowii212-palomar",
        "b64": "Ly0KQ29weXJpZ2h0IDIwMjYgVGhlIEZvcm1hbCBDb25qZWN0dXJlcyBBdXRob3JzLgoKTGljZW5zZWQgdW5kZXIgdGhlIEFwYWNoZSBMaWNlbnNlLCBWZXJzaW9uIDIuMCAodGhlICJMaWNlbnNlIik7CnlvdSBtYXkgbm90IHVzZSB0aGlzIGZpbGUgZXhjZXB0IGluIGNvbXBsaWFuY2Ugd2l0aCB0aGUgTGljZW5zZS4KWW91IG1heSBvYnRhaW4gYSBjb3B5IG9mIHRoZSBMaWNlbnNlIGF0CgogICAgaHR0cHM6Ly93d3cuYXBhY2hlLm9yZy9saWNlbnNlcy9MSUNFTlNFLTIuMAoKVW5sZXNzIHJlcXVpcmVkIGJ5IGFwcGxpY2FibGUgbGF3IG9yIGFncmVlZCB0byBpbiB3cml0aW5nLCBzb2Z0d2FyZQpkaXN0cmlidXRlZCB1bmRlciB0aGUgTGljZW5zZSBpcyBkaXN0cmlidXRlZCBvbiBhbiAiQVMgSVMiIEJBU0lTLApXSVRIT1VUIFdBUlJBTlRJRVMgT1IgQ09ORElUSU9OUyBPRiBBTlkgS0lORCwgZWl0aGVyIGV4cHJlc3Mgb3IgaW1wbGllZC4KU2VlIHRoZSBMaWNlbnNlIGZvciB0aGUgc3BlY2lmaWMgbGFuZ3VhZ2UgZ292ZXJuaW5nIHBlcm1pc3Npb25zIGFuZApsaW1pdGF0aW9ucyB1bmRlciB0aGUgTGljZW5zZS4KLS8KbW9kdWxlCgpwdWJsaWMgaW1wb3J0IEZvcm1hbENvbmplY3R1cmVzVXRpbAoKLy0hCiMgV3JpdHRlbiBvbiB0aGUgV2FsbCBJSSAtIENvbmplY3R1cmUgMjEyCgoqUmVmZXJlbmNlOioKW0UuIERlTGFWaW5hLCBXcml0dGVuIG9uIHRoZSBXYWxsIElJLCBDb25qZWN0dXJlcyBvZiBHcmFmZml0aS5wY10oaHR0cHM6Ly93d3cudWhkLmVkdS9hY2FkZW1pY3Mvc2NpZW5jZXMvbWF0aGVtYXRpY3Mtc3RhdGlzdGljcy93b3dpaS9pbmRleC5odG1sKQoKVGhlIHJlZ2lzdGVyIChjaGVja2VkIDEzIERlY2VtYmVyIDIwMjYpIGxpc3RzIHRoaXMgY29uamVjdHVyZSBhcyBjbG9zZWQgYnkgYSBjb3VudGVyZXhhbXBsZS4KLS8KCkBbZXhwb3NlXSBwdWJsaWMgc2VjdGlvbgoKbmFtZXNwYWNlIFdyaXR0ZW5PblRoZVdhbGxJSS5HcmFwaENvbmplY3R1cmUyMTIKCm9wZW4gU2ltcGxlR3JhcGgKCi8tLQpXT1dJSSBbQ29uamVjdHVyZSAyMTJdKGh0dHBzOi8vd3d3LnVoZC5lZHUvYWNhZGVtaWNzL3NjaWVuY2VzL21hdGhlbWF0aWNzLXN0YXRpc3RpY3Mvd293aWkvaW5kZXguaHRtbCkKY2xhaW1zIHRoYXQgYSBzaW1wbGUgY29ubmVjdGVkIGdyYXBoICRHJCBvbiAkbiA+IDEkIHZlcnRpY2VzIGhhcyBhIEhhbWlsdG9uaWFuIHBhdGggaWYKJCQyIFxiaWdsKFxtYXRocm17bWVkaWFufShcb3ZlcmxpbmV7R30pIC0gMVxiaWdyKSBcbGUgfE4oQSkgXHNldG1pbnVzIEF8LCQkCndoZXJlICRcbWF0aHJte21lZGlhbn0oXG92ZXJsaW5le0d9KSQgaXMgdGhlIG1lZGlhbiBvZiB0aGUgZGVncmVlIHNlcXVlbmNlIG9mIHRoZSBjb21wbGVtZW50CiRcb3ZlcmxpbmV7R30kICh0aGUgbWVhbiBvZiB0aGUgdHdvIG1pZGRsZSBlbnRyaWVzIHdoZW4gJG4kIGlzIGV2ZW4pLCAkQSQgaXMgdGhlIHNldCBvZiB2ZXJ0aWNlcyBvZgptaW5pbXVtIGRlZ3JlZSwgYW5kICROKEEpJCBpcyB0aGUgc2V0IG9mIHZlcnRpY2VzIGFkamFjZW50IHRvIGEgdmVydGV4IG9mICRBJC4KClRoZSBjbGFpbSBpcyBmYWxzZS4gVGFrZSB0aGUgdmVydGljZXMgJDAsIFxkb3RzLCAxMCQgYW5kIHRoZSBlZGdlcyAkMFx0ZXh0ey19NSQsICQwXHRleHR7LX02JCwKJDBcdGV4dHstfTckLCAkMFx0ZXh0ey19OCQsICQwXHRleHR7LX05JCwgJDBcdGV4dHstfTEwJCwgJDFcdGV4dHstfTYkLCAkMVx0ZXh0ey19NyQsICQyXHRleHR7LX05JCwKJDJcdGV4dHstfTEwJCwgJDNcdGV4dHstfTkkLCAkM1x0ZXh0ey19MTAkLCAkNFx0ZXh0ey19OSQsICQ0XHRleHR7LX0xMCQsICQ1XHRleHR7LX04JCwgJDZcdGV4dHstfTckLAokNlx0ZXh0ey19OCQsICQ2XHRleHR7LX05JCwgJDZcdGV4dHstfTEwJCwgJDdcdGV4dHstfTgkLCAkN1x0ZXh0ey19OSQsICQ3XHRleHR7LX0xMCQsICQ4XHRleHR7LX05JCwKJDhcdGV4dHstfTEwJC4gUmVtb3ZpbmcgJDkkIGFuZCAkMTAkIGxlYXZlcyBmb3VyIGNvbXBvbmVudHMsIHRocmVlIG9mIHRoZW0gdGhlIHNpbmdsZSB2ZXJ0aWNlcyAkMiQsCiQzJCBhbmQgJDQkLCBzbyB0aGVyZSBpcyBubyBIYW1pbHRvbmlhbiBwYXRoLiBUaGUgY29tcGxlbWVudCBoYXMgbWVkaWFuIGRlZ3JlZSAkNCQsIGFuZAokQSA9IFx7MSwgXGRvdHMsIDVcfSQgd2l0aCAkTihBKSBcc2V0bWludXMgQSA9IFx7MCwgNiwgNywgOCwgOSwgMTBcfSQsIHNvIHRoZSBjb25kaXRpb24gcmVhZHMKJDYgXGxlIDYkLgotLwpAW2NhdGVnb3J5IHJlc2VhcmNoIHNvbHZlZCwgQU1TIDVdCnRoZW9yZW0gY29uamVjdHVyZTIxMiA6CiAgICDCrCDiiIAgKM6xIDogVHlwZSkgW0ZpbnR5cGUgzrFdIFtEZWNpZGFibGVFcSDOsV0gKEcgOiBTaW1wbGVHcmFwaCDOsSkgW0RlY2lkYWJsZVJlbCBHLkFkal0sCiAgICAgIEcuQ29ubmVjdGVkIOKGkiAxIDwgRmludHlwZS5jYXJkIM6xIOKGkgogICAgICBsZXQgZCA6PSBkZWdyZWVTZXF1ZW5jZSBH4bacCiAgICAgIGxldCBuIDo9IEZpbnR5cGUuY2FyZCDOsQogICAgICBsZXQgbWVkaWFuIDog4oSdIDo9CiAgICAgICAgaWYgT2RkIG4gdGhlbiBkLmdldEQgKG4gLyAyKSAwIGVsc2UgKGQuZ2V0RCAobiAvIDIgLSAxKSAwICsgZC5nZXREIChuIC8gMikgMCkgLyAyCiAgICAgIGxldCBBIDo9IEZpbnNldC51bml2LmZpbHRlciBmdW4gdiA9PiBHLmRlZ3JlZSB2ID0gRy5taW5EZWdyZWUKICAgICAgbGV0IE5BIDo9IEZpbnNldC51bml2LmZpbHRlciBmdW4gdiA9PiDiiIMgdSDiiIggQSwgRy5BZGogdSB2CiAgICAgIDIgKiAobWVkaWFuIC0gMSkg4omkIChOQSBcIEEpLmNhcmQg4oaSCiAgICAgICAg4oiDIGEgYiA6IM6xLCDiiIMgcCA6IEcuV2FsayBhIGIsIHAuSXNIYW1pbHRvbmlhbiA6PSBieQogIHNvcnJ5CgplbmQgV3JpdHRlbk9uVGhlV2FsbElJLkdyYXBoQ29uamVjdHVyZTIxMgo=",
    },
}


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


def _is_lean_ident_start(ch: str) -> bool:
    if ch == LEAN_POSTFIX_COMPL_CHR:
        return False
    return ch.isalpha() or ch == "_"


def _is_lean_ident_continue(ch: str) -> bool:
    if ch == LEAN_POSTFIX_COMPL_CHR:
        return False
    return ch.isalnum() or ch in ("_", APOSTROPHE_CHR, "?", "!")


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

        if i + 1 < n and ch == "-" and source[i + 1] == "-":
            while i < n and source[i] != "\n":
                i += 1
                col += 1
            continue

        if ch == '"':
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
                elif c == '"':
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

        if _is_lean_ident_start(ch):
            start_line = line
            start_col = col
            start_idx = i
            i += 1
            col += 1
            while i < n and _is_lean_ident_continue(source[i]):
                i += 1
                col += 1
            tokens.append(
                LeanToken("IDENT", source[start_idx:i], start_line, start_col)
            )
            continue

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


def compute_git_blob_sha1(raw_bytes: bytes) -> str:
    """Compute standard Git blob SHA-1: sha1('blob ' + len + NUL + raw_bytes)."""
    header = f"blob {len(raw_bytes)}\x00".encode("utf-8")
    return hashlib.sha1(header + raw_bytes).hexdigest()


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
            unquoted = inl.strip('"').strip()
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
        ln.strip() == 'version: "v0.4"' for ln in raw_text.splitlines()
    )
    if not has_exact_v04_line:
        violations.append(
            _make_violation(
                "gate4_formalization_yaml",
                "metadata.invalid_version_line",
                "formalization.yaml",
                'formalization.yaml must contain exact top-level line version: "v0.4".',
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


def check_three_kernel_receipt(
    pkg_dir: pathlib.Path,
    expected_theorems: Optional[Sequence[str]] = None,
    require_receipt: bool = False,
    receipt_filename: str = "cmp_out_3kernel_receipt.json",
) -> Tuple[bool, List[Dict[str, Any]], Dict[str, Any]]:
    """Gate 7: Verify cmp_out_3kernel_receipt.json 3-kernel (Lean default, nanoda, con-ron) acceptance."""
    violations: List[Dict[str, Any]] = []
    rcpt_path = pkg_dir / receipt_filename
    summary: Dict[str, Any] = {
        "present": rcpt_path.is_file(),
        "receipt_file": receipt_filename,
        "judgement": None,
        "kernels_verified": {},
        "con_ron_accepted_declarations": None,
        "theorem_names_match": None,
    }

    if not rcpt_path.is_file():
        if require_receipt:
            violations.append(
                _make_violation(
                    "gate7_three_kernel_receipt",
                    "receipt.missing",
                    receipt_filename,
                    f"Required 3-kernel receipt {receipt_filename} is missing.",
                )
            )
            return False, violations, summary
        return True, [], summary

    try:
        payload = json.loads(rcpt_path.read_text(encoding="utf-8"))
    except Exception as exc:
        violations.append(
            _make_violation(
                "gate7_three_kernel_receipt",
                "receipt.invalid_json",
                receipt_filename,
                f"Invalid JSON in {receipt_filename}: {exc}",
            )
        )
        return False, violations, summary

    if not isinstance(payload, dict):
        violations.append(
            _make_violation(
                "gate7_three_kernel_receipt",
                "receipt.not_object",
                receipt_filename,
                f"{receipt_filename} root value must be a JSON object.",
            )
        )
        return False, violations, summary

    top_judgement = payload.get("judgement")
    summary["judgement"] = top_judgement
    if top_judgement != "accepted":
        violations.append(
            _make_violation(
                "gate7_three_kernel_receipt",
                "receipt.not_accepted",
                receipt_filename,
                f"Expected top-level judgement == accepted, got {top_judgement!r}.",
            )
        )

    report = payload.get("report")
    if not isinstance(report, dict):
        violations.append(
            _make_violation(
                "gate7_three_kernel_receipt",
                "receipt.missing_report",
                receipt_filename,
                "Missing or non-object report field in 3-kernel receipt.",
            )
        )
        return False, violations, summary

    for stage_name in RECEIPT_PIPELINE_STAGES:
        if stage_name in report:
            stage_obj = report.get(stage_name)
            if not isinstance(stage_obj, dict) or stage_obj.get("judgement") != "success":
                got_j = stage_obj.get("judgement") if isinstance(stage_obj, dict) else None
                violations.append(
                    _make_violation(
                        "gate7_three_kernel_receipt",
                        f"receipt.stage_failed:{stage_name}",
                        receipt_filename,
                        f"Pipeline stage {stage_name} did not succeed (judgement={got_j!r}).",
                    )
                )

    kernel_reports = report.get("kernel_reports")
    if not isinstance(kernel_reports, dict):
        violations.append(
            _make_violation(
                "gate7_three_kernel_receipt",
                "receipt.missing_kernel_reports",
                receipt_filename,
                "Missing or non-object report.kernel_reports in 3-kernel receipt.",
            )
        )
    else:
        for kname in REQUIRED_THREE_KERNELS:
            if kname not in kernel_reports:
                summary["kernels_verified"][kname] = False
                violations.append(
                    _make_violation(
                        "gate7_three_kernel_receipt",
                        f"receipt.missing_kernel:{kname}",
                        receipt_filename,
                        f"Required kernel {kname!r} missing from kernel_reports.",
                    )
                )
                continue
            kobj = kernel_reports[kname]
            k_judgement = kobj.get("judgement") if isinstance(kobj, dict) else None
            is_ok = k_judgement == "success"
            summary["kernels_verified"][kname] = is_ok
            if not is_ok:
                violations.append(
                    _make_violation(
                        "gate7_three_kernel_receipt",
                        f"receipt.kernel_failed:{kname}",
                        receipt_filename,
                        f"Kernel {kname!r} judgement must be success, got {k_judgement!r}.",
                    )
                )

        if "con-ron" in kernel_reports and isinstance(kernel_reports["con-ron"], dict):
            con_out = kernel_reports["con-ron"].get("output")
            proc_obj = con_out.get("proc") if isinstance(con_out, dict) else None
            stdout_txt = proc_obj.get("stdout", "") if isinstance(proc_obj, dict) else ""
            stderr_txt = proc_obj.get("stderr", "") if isinstance(proc_obj, dict) else ""
            combined = f"{stdout_txt}\n{stderr_txt}"
            m = CON_RON_ACCEPTED_RE.search(combined)
            if not m:
                violations.append(
                    _make_violation(
                        "gate7_three_kernel_receipt",
                        "receipt.con_ron_verified_missing",
                        receipt_filename,
                        "con-ron output lacks 'accepted N declarations (--verified)' proof receipt.",
                    )
                )
            else:
                decl_count = int(m.group(1))
                summary["con_ron_accepted_declarations"] = decl_count
                if decl_count <= 0:
                    violations.append(
                        _make_violation(
                            "gate7_three_kernel_receipt",
                            "receipt.con_ron_zero_declarations",
                            receipt_filename,
                            f"con-ron accepted declaration count must be > 0, got {decl_count}.",
                        )
                    )

    cfg = report.get("config")
    if not isinstance(cfg, dict):
        violations.append(
            _make_violation(
                "gate7_three_kernel_receipt",
                "receipt.missing_config",
                receipt_filename,
                "Missing or non-object report.config in 3-kernel receipt.",
            )
        )
    else:
        rcpt_thms = cfg.get("theorem_names")
        if (
            not isinstance(rcpt_thms, list)
            or len(rcpt_thms) == 0
            or not all(isinstance(x, str) and bool(x.strip()) for x in rcpt_thms)
        ):
            summary["theorem_names_match"] = False
            violations.append(
                _make_violation(
                    "gate7_three_kernel_receipt",
                    "receipt.invalid_config_theorem_names",
                    receipt_filename,
                    "report.config.theorem_names must be a non-empty list of strings.",
                )
            )
        elif expected_theorems is not None and len(expected_theorems) > 0:
            matches = list(rcpt_thms) == list(expected_theorems)
            summary["theorem_names_match"] = matches
            if not matches:
                violations.append(
                    _make_violation(
                        "gate7_three_kernel_receipt",
                        "receipt.theorem_names_mismatch",
                        receipt_filename,
                        f"report.config.theorem_names {rcpt_thms} != comparator.json {list(expected_theorems)}.",
                    )
                )
        else:
            summary["theorem_names_match"] = True

        if cfg.get("challenge_module") != "Challenge" or cfg.get("solution_module") != "Solution":
            violations.append(
                _make_violation(
                    "gate7_three_kernel_receipt",
                    "receipt.invalid_config_modules",
                    receipt_filename,
                    "report.config must target Challenge and Solution modules.",
                )
            )

        rcpt_axioms = cfg.get("permitted_axioms")
        if not isinstance(rcpt_axioms, list) or tuple(rcpt_axioms) != CANONICAL_PERMITTED_AXIOMS:
            violations.append(
                _make_violation(
                    "gate7_three_kernel_receipt",
                    "receipt.invalid_config_axioms",
                    receipt_filename,
                    "report.config.permitted_axioms must equal [propext, Quot.sound, Classical.choice].",
                )
            )

    return len(violations) == 0, violations, summary


def _read_dotted_ident(code_tokens: Sequence[LeanToken], start_idx: int) -> Tuple[List[str], int]:
    """Read IDENT ('.' IDENT)* starting at start_idx and return (parts, next_idx)."""
    n = len(code_tokens)
    if start_idx >= n or code_tokens[start_idx].kind != "IDENT":
        return [], start_idx
    parts: List[str] = [code_tokens[start_idx].value]
    idx = start_idx + 1
    while (
        idx + 1 < n
        and code_tokens[idx].kind == "PUNCT"
        and code_tokens[idx].value == "."
        and code_tokens[idx + 1].kind == "IDENT"
    ):
        parts.append(code_tokens[idx + 1].value)
        idx += 2
    return parts, idx


def _skip_bracketed_group(code_tokens: Sequence[LeanToken], open_idx: int) -> int:
    """Advance past a balanced (...), [...], or {...} group starting at open_idx."""
    n = len(code_tokens)
    open_ch = code_tokens[open_idx].value
    close_map = {"(": ")", "[": "]", "{": "}"}
    if open_ch not in close_map:
        return open_idx + 1
    depth = 1
    idx = open_idx + 1
    while idx < n and depth > 0:
        tok = code_tokens[idx]
        if tok.kind == "PUNCT":
            if tok.value in close_map:
                depth += 1
            elif tok.value in (")", "]", "}"):
                depth -= 1
        idx += 1
    return idx


def _is_top_level_command_boundary(
    code_tokens: Sequence[LeanToken], idx: int
) -> bool:
    """Return True when code_tokens[idx] begins a new top-level Lean 4 command at bracket depth 0."""
    n = len(code_tokens)
    if idx >= n:
        return True
    tok = code_tokens[idx]
    if (
        tok.kind == "PUNCT"
        and tok.value == "@"
        and idx + 1 < n
        and code_tokens[idx + 1].kind == "PUNCT"
        and code_tokens[idx + 1].value == "["
    ):
        return True
    if (
        tok.kind == "PUNCT"
        and tok.value == "#"
        and idx + 1 < n
        and code_tokens[idx + 1].kind == "IDENT"
    ):
        return True
    if tok.kind == "IDENT" and tok.value in TOP_LEVEL_COMMAND_STOP_IDENTS:
        return True
    return False


def extract_lean_theorem_declarations(source: str) -> Dict[str, Dict[str, Any]]:
    """Parse Lean 4 source into comment/whitespace-normalized theorem declarations keyed by fq_name."""
    all_tokens = tokenize_lean4(source)
    code_tokens = [t for t in all_tokens if t.kind != "DOC_COMMENT"]
    n = len(code_tokens)

    scope_stack: List[Tuple[str, List[str], List[Tuple[str, str]]]] = []
    declarations: Dict[str, Dict[str, Any]] = {}

    def current_namespace_parts() -> List[str]:
        parts: List[str] = []
        for skind, sparts, _ in scope_stack:
            if skind == "namespace":
                parts.extend(sparts)
        return parts

    def current_active_variables() -> List[Tuple[str, str]]:
        acc: List[Tuple[str, str]] = []
        for _, _, svars in scope_stack:
            acc.extend(svars)
        return list(acc)

    root_variables: List[Tuple[str, str]] = []
    idx = 0
    while idx < n:
        tok = code_tokens[idx]

        if (
            tok.kind == "PUNCT"
            and tok.value == "@"
            and idx + 1 < n
            and code_tokens[idx + 1].kind == "PUNCT"
            and code_tokens[idx + 1].value == "["
        ):
            idx = _skip_bracketed_group(code_tokens, idx + 1)
            continue

        if tok.kind == "IDENT" and tok.value == "open":
            scan = idx + 1
            depth = 0
            found_in = -1
            while scan < n:
                st = code_tokens[scan]
                if st.kind == "PUNCT":
                    if st.value in ("(", "[", "{"):
                        depth += 1
                    elif st.value in (")", "]", "}"):
                        depth = max(0, depth - 1)
                if depth == 0:
                    if st.kind == "IDENT" and st.value == "in":
                        found_in = scan
                        break
                    if _is_top_level_command_boundary(code_tokens, scan):
                        break
                scan += 1
            if found_in != -1:
                idx = found_in + 1
                continue
            idx = scan
            continue

        if tok.kind == "IDENT" and tok.value == "namespace":
            ns_parts, next_idx = _read_dotted_ident(code_tokens, idx + 1)
            if ns_parts:
                scope_stack.append(("namespace", ns_parts, []))
            idx = next_idx
            continue

        if tok.kind == "IDENT" and tok.value == "section":
            if (
                idx + 1 < n
                and code_tokens[idx + 1].kind == "IDENT"
                and code_tokens[idx + 1].value not in TOP_LEVEL_COMMAND_STOP_IDENTS
            ):
                sec_parts, next_idx = _read_dotted_ident(code_tokens, idx + 1)
                scope_stack.append(("section", sec_parts, []))
                idx = next_idx
            else:
                scope_stack.append(("section", [], []))
                idx += 1
            continue

        if tok.kind == "IDENT" and tok.value == "end":
            end_parts, next_idx = _read_dotted_ident(code_tokens, idx + 1)
            if not end_parts:
                if scope_stack:
                    scope_stack.pop()
            else:
                remaining = list(end_parts)
                while remaining and scope_stack:
                    _, top_parts, _ = scope_stack[-1]
                    if len(top_parts) <= len(remaining) and remaining[-len(top_parts) :] == top_parts:
                        remaining = remaining[: len(remaining) - len(top_parts)]
                        scope_stack.pop()
                    else:
                        scope_stack.pop()
                        break
            idx = next_idx
            continue

        if tok.kind == "IDENT" and tok.value == "variable":
            scan = idx + 1
            var_toks: List[Tuple[str, str]] = []
            while scan < n and code_tokens[scan].kind == "PUNCT" and code_tokens[scan].value in ("(", "[", "{"):
                end_grp = _skip_bracketed_group(code_tokens, scan)
                for vt in code_tokens[scan:end_grp]:
                    var_toks.append((vt.kind, vt.value))
                scan = end_grp
            if scope_stack:
                scope_stack[-1][2].extend(var_toks)
            else:
                root_variables.extend(var_toks)
            idx = scan
            continue

        if tok.kind == "IDENT" and tok.value in DECLARATION_PREFIX_MODIFIERS:
            idx += 1
            continue

        if tok.kind == "IDENT" and tok.value == "theorem":
            thm_start_line = tok.line
            name_parts, body_start = _read_dotted_ident(code_tokens, idx + 1)
            if not name_parts:
                idx += 1
                continue
            raw_name = ".".join(name_parts)
            ns_parts = current_namespace_parts()
            fq_name = ".".join(ns_parts + name_parts) if ns_parts else raw_name

            scan = body_start
            depth = 0
            while scan < n:
                st = code_tokens[scan]
                if st.kind == "PUNCT":
                    if st.value in ("(", "[", "{"):
                        depth += 1
                        scan += 1
                        continue
                    if st.value in (")", "]", "}"):
                        depth = max(0, depth - 1)
                        scan += 1
                        continue
                if depth == 0 and _is_top_level_command_boundary(code_tokens, scan):
                    break
                scan += 1

            body_slice = list(code_tokens[body_start:scan])
            body_pairs: List[Tuple[str, str]] = [(t.kind, t.value) for t in body_slice]

            ends_by_sorry = (
                len(body_pairs) >= 4
                and body_pairs[-4:]
                == [
                    ("PUNCT", ":"),
                    ("PUNCT", "="),
                    ("IDENT", "by"),
                    ("IDENT", "sorry"),
                ]
            )
            ends_direct_sorry = (
                len(body_pairs) >= 3
                and body_pairs[-3:]
                == [
                    ("PUNCT", ":"),
                    ("PUNCT", "="),
                    ("IDENT", "sorry"),
                ]
            )
            if ends_by_sorry:
                statement_core = body_pairs[:-4]
                stub_kind = "by_sorry"
            elif ends_direct_sorry:
                statement_core = body_pairs[:-3]
                stub_kind = "direct_sorry"
            else:
                statement_core = body_pairs
                stub_kind = "non_sorry"

            canonical_tail = [
                ("PUNCT", ":"),
                ("PUNCT", "="),
                ("IDENT", "by"),
                ("IDENT", "sorry"),
            ]
            normalized_tokens: List[Tuple[str, str]] = (
                [("IDENT", "theorem"), ("IDENT", fq_name)]
                + statement_core
                + (canonical_tail if stub_kind in ("by_sorry", "direct_sorry") else [])
            )

            declarations[fq_name] = {
                "fq_name": fq_name,
                "raw_name": raw_name,
                "line": thm_start_line,
                "stub_kind": stub_kind,
                "statement_core_tokens": statement_core,
                "normalized_tokens": normalized_tokens,
                "raw_body_tokens": [
                    {"kind": t.kind, "value": t.value, "line": t.line, "col": t.col}
                    for t in body_slice
                ],
                "active_scope_variables": list(root_variables) + current_active_variables(),
            }
            idx = scan
            continue

        idx += 1

    return declarations


def _match_declaration_by_target(
    decls: Dict[str, Dict[str, Any]], target_name: str
) -> Optional[Dict[str, Any]]:
    """Resolve target_name against extracted declarations (exact fq_name, or unambiguous short name)."""
    clean = target_name.strip()
    if clean in decls:
        return decls[clean]
    if "." not in clean:
        candidates = [
            d for fq, d in decls.items() if d["raw_name"] == clean or fq.endswith(f".{clean}")
        ]
        if len(candidates) == 1:
            return candidates[0]
    return None


def check_upstream_statement_parity(
    pkg_dir: pathlib.Path,
    upstream_fc_lean: Optional[pathlib.Path] = None,
    target_theorems: Optional[Sequence[str]] = None,
    require_upstream: bool = False,
) -> Tuple[bool, List[Dict[str, Any]], Dict[str, Any]]:
    """Gate 8: Mechanically verify 100% Lean 4 token-level statement parity with upstream FormalConjectures."""
    violations: List[Dict[str, Any]] = []
    summary: Dict[str, Any] = {
        "checked": upstream_fc_lean is not None or require_upstream,
        "upstream_file": upstream_fc_lean.name if upstream_fc_lean is not None else None,
        "upstream_git_blob_sha1": None,
        "statement_token_parity": None,
        "theorems_checked": [],
        "per_theorem": {},
    }

    if upstream_fc_lean is None:
        if require_upstream:
            violations.append(
                _make_violation(
                    "gate8_upstream_statement_parity",
                    "upstream.not_provided",
                    "Challenge.lean",
                    "Upstream FormalConjectures .lean file was required by Gate 8 but not provided.",
                )
            )
            summary["statement_token_parity"] = False
            return False, violations, summary
        return True, [], summary

    if not upstream_fc_lean.is_file():
        violations.append(
            _make_violation(
                "gate8_upstream_statement_parity",
                "upstream.file_missing",
                str(upstream_fc_lean.name),
                f"Upstream FormalConjectures file not found: {upstream_fc_lean.name}",
            )
        )
        summary["statement_token_parity"] = False
        return False, violations, summary

    chal_path = pkg_dir / "Challenge.lean"
    if not chal_path.is_file():
        violations.append(
            _make_violation(
                "gate8_upstream_statement_parity",
                "upstream.challenge_missing",
                "Challenge.lean",
                "Challenge.lean is missing from package root.",
            )
        )
        summary["statement_token_parity"] = False
        return False, violations, summary

    up_bytes = upstream_fc_lean.read_bytes()
    summary["upstream_git_blob_sha1"] = compute_git_blob_sha1(up_bytes)

    try:
        up_decls = extract_lean_theorem_declarations(up_bytes.decode("utf-8"))
    except (UnicodeDecodeError, LeanLexError) as exc:
        violations.append(
            _make_violation(
                "gate8_upstream_statement_parity",
                "upstream.lex_error",
                upstream_fc_lean.name,
                f"Failed to lex upstream Lean file: {exc}",
            )
        )
        summary["statement_token_parity"] = False
        return False, violations, summary

    try:
        ch_decls = extract_lean_theorem_declarations(chal_path.read_text(encoding="utf-8"))
    except (UnicodeDecodeError, LeanLexError) as exc:
        violations.append(
            _make_violation(
                "gate8_upstream_statement_parity",
                "upstream.challenge_lex_error",
                "Challenge.lean",
                f"Failed to lex Challenge.lean: {exc}",
            )
        )
        summary["statement_token_parity"] = False
        return False, violations, summary

    targets: List[str] = (
        [t.strip() for t in target_theorems if t and t.strip()]
        if target_theorems
        else sorted(up_decls.keys())
    )
    if not targets:
        violations.append(
            _make_violation(
                "gate8_upstream_statement_parity",
                "upstream.no_target_theorems",
                upstream_fc_lean.name,
                "Zero target theorems found to verify between upstream and Challenge.lean.",
            )
        )
        summary["statement_token_parity"] = False
        return False, violations, summary

    all_parity = True
    for thm in targets:
        summary["theorems_checked"].append(thm)
        up_d = _match_declaration_by_target(up_decls, thm)
        ch_d = _match_declaration_by_target(ch_decls, thm)

        if up_d is None:
            all_parity = False
            summary["per_theorem"][thm] = {"statement_token_parity": False, "reason": "missing_in_upstream"}
            violations.append(
                _make_violation(
                    "gate8_upstream_statement_parity",
                    f"upstream.theorem_not_found:{thm}",
                    upstream_fc_lean.name,
                    f"Target theorem {thm} not found in upstream {upstream_fc_lean.name}.",
                )
            )
            continue

        if ch_d is None:
            all_parity = False
            summary["per_theorem"][thm] = {"statement_token_parity": False, "reason": "missing_in_challenge"}
            violations.append(
                _make_violation(
                    "gate8_upstream_statement_parity",
                    f"upstream.challenge_theorem_not_found:{thm}",
                    "Challenge.lean",
                    f"Target theorem {thm} not found in Challenge.lean.",
                )
            )
            continue

        thm_ok = True
        if up_d["fq_name"] != ch_d["fq_name"]:
            thm_ok = False
            violations.append(
                _make_violation(
                    "gate8_upstream_statement_parity",
                    f"upstream.namespace_or_name_mismatch:{thm}",
                    "Challenge.lean",
                    f"Fully-qualified name mismatch: upstream={up_d['fq_name']} vs Challenge={ch_d['fq_name']}.",
                    int(ch_d["line"]),
                )
            )

        if up_d["stub_kind"] not in ("by_sorry", "direct_sorry") or ch_d["stub_kind"] not in (
            "by_sorry",
            "direct_sorry",
        ):
            thm_ok = False
            violations.append(
                _make_violation(
                    "gate8_upstream_statement_parity",
                    f"upstream.invalid_proof_stub:{thm}",
                    "Challenge.lean",
                    f"Theorem {thm} must end with ':= by sorry' (upstream={up_d['stub_kind']}, Challenge={ch_d['stub_kind']}).",
                    int(ch_d["line"]),
                )
            )

        if up_d["active_scope_variables"] != ch_d["active_scope_variables"]:
            thm_ok = False
            violations.append(
                _make_violation(
                    "gate8_upstream_statement_parity",
                    f"upstream.scope_variable_mismatch:{thm}",
                    "Challenge.lean",
                    (
                        f"Active section/namespace variable binders differ for {thm}: "
                        f"upstream_count={len(up_d['active_scope_variables'])} vs "
                        f"challenge_count={len(ch_d['active_scope_variables'])}."
                    ),
                    int(ch_d["line"]),
                )
            )

        up_toks: List[Tuple[str, str]] = up_d["normalized_tokens"]
        ch_toks: List[Tuple[str, str]] = ch_d["normalized_tokens"]
        first_diff: Optional[Dict[str, Any]] = None
        if up_toks != ch_toks:
            thm_ok = False
            min_len = min(len(up_toks), len(ch_toks))
            diff_idx = min_len
            for k in range(min_len):
                if up_toks[k] != ch_toks[k]:
                    diff_idx = k
                    break
            exp_tok = up_toks[diff_idx] if diff_idx < len(up_toks) else ("<EOF>", "<EOF>")
            got_tok = ch_toks[diff_idx] if diff_idx < len(ch_toks) else ("<EOF>", "<EOF>")
            first_diff = {
                "token_index": diff_idx,
                "upstream_token": {"kind": exp_tok[0], "value": exp_tok[1]},
                "challenge_token": {"kind": got_tok[0], "value": got_tok[1]},
                "upstream_token_count": len(up_toks),
                "challenge_token_count": len(ch_toks),
            }
            violations.append(
                _make_violation(
                    "gate8_upstream_statement_parity",
                    f"upstream.statement_token_mismatch:{thm}",
                    "Challenge.lean",
                    (
                        f"Statement token mismatch in {thm} at token #{diff_idx}: "
                        f"upstream={exp_tok[1]!r} ({exp_tok[0]}) vs "
                        f"Challenge={got_tok[1]!r} ({got_tok[0]}) "
                        f"(lengths {len(up_toks)} vs {len(ch_toks)})."
                    ),
                    int(ch_d["line"]),
                )
            )

        if not thm_ok:
            all_parity = False

        summary["per_theorem"][thm] = {
            "fq_name": up_d["fq_name"],
            "statement_token_parity": thm_ok,
            "normalized_token_count": len(up_toks),
            "challenge_token_count": len(ch_toks),
            "scope_variable_token_count": len(up_d["active_scope_variables"]),
            "first_diff": first_diff,
        }

    summary["statement_token_parity"] = all_parity
    return len(violations) == 0, violations, summary


def render_fc_formal_proof_attribute(palomar_id: str) -> str:
    """Render upstream formal-conjectures @[formal_proof ...] attribute clause."""
    clean_id = palomar_id.strip()
    if not PALOMAR_ID_RE.match(clean_id):
        raise ValueError(f"Invalid Palomar entry ID: {palomar_id}")
    return f'formal_proof using lean4 at "{PALOMAR_ENTRY_PREFIX}{clean_id}"'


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
    repository: str = "alpalbayrak91-boop/wowii128-palomar",
    project_path: str = "",
    comparator_path: str = "comparator.json",
    upstream_fc_lean: Optional[pathlib.Path] = None,
    target_theorems: Optional[Sequence[str]] = None,
    require_three_kernel_receipt: bool = False,
    require_upstream_parity: bool = False,
) -> Dict[str, Any]:
    """Run all 8 Dalga-20 Palomar v0.4 preflight, 3-kernel receipt, and upstream parity gates."""
    pkg_dir = pkg_dir.resolve()
    violations: List[Dict[str, Any]] = []

    g1_ok, g1_v = check_challenge_lean(pkg_dir)
    violations.extend(g1_v)

    g2_ok, g2_v = check_solution_lean(pkg_dir)
    violations.extend(g2_v)

    g3_ok, g3_v, cmp_cfg = check_comparator_json(pkg_dir)
    violations.extend(g3_v)

    thm_names: List[str] = (
        list(cmp_cfg.get("theorem_names"))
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

    g7_ok, g7_v, receipt_summary = check_three_kernel_receipt(
        pkg_dir=pkg_dir,
        expected_theorems=thm_names,
        require_receipt=require_three_kernel_receipt,
    )
    violations.extend(g7_v)

    effective_targets = list(target_theorems) if target_theorems else thm_names
    g8_ok, g8_v, upstream_summary = check_upstream_statement_parity(
        pkg_dir=pkg_dir,
        upstream_fc_lean=upstream_fc_lean,
        target_theorems=effective_targets,
        require_upstream=require_upstream_parity,
    )
    violations.extend(g8_v)

    core_palomar_passed = g1_ok and g2_ok and g3_ok and g4_ok and g6_ok and g7_ok and g8_ok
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
            "gate7_three_kernel_receipt": g7_ok,
            "gate8_upstream_statement_parity": g8_ok,
        },
        "hygiene": hygiene_stats,
        "three_kernel_receipt": receipt_summary,
        "upstream_parity": upstream_summary,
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
    upstream_fc_lean: Optional[pathlib.Path] = None,
    require_three_kernel_receipt: bool = False,
) -> Dict[str, Any]:
    """Build Dalga-20 8-gate multi-channel shipment plan (Palomar v0.4 + 3-kernel + FC parity)."""
    audit = check_palomar_package(
        pkg_dir=pkg_dir,
        repository=repository,
        project_path=project_path,
        comparator_path=comparator_path,
        upstream_fc_lean=upstream_fc_lean,
        require_three_kernel_receipt=require_three_kernel_receipt,
        require_upstream_parity=upstream_fc_lean is not None,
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
            "three_kernel_receipt_verified": audit["gates"]["gate7_three_kernel_receipt"],
            "upstream_statement_parity_verified": audit["gates"]["gate8_upstream_statement_parity"],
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
                "statement_token_parity": audit["upstream_parity"]["statement_token_parity"],
            },
            "integrity_manifest": {
                "sha256sums_digest": audit["sha256sums_digest"],
                "file_count": len(audit["file_hashes"]),
                "con_ron_accepted_declarations": audit["three_kernel_receipt"][
                    "con_ron_accepted_declarations"
                ],
            },
        },
        "preflight": audit,
    }


def _locate_reference_package_dir(pkg_name: str) -> pathlib.Path:
    here = pathlib.Path(__file__).resolve().parent / pkg_name
    if here.is_dir():
        return here
    cwd_candidate = pathlib.Path.cwd() / "konu3_leankapi" / pkg_name
    if cwd_candidate.is_dir():
        return cwd_candidate
    raise FileNotFoundError(f"{pkg_name} reference package directory not found.")


def _discover_live_fc_checkout_root() -> Optional[pathlib.Path]:
    """Locate a live FormalConjectures checkout root relative to workspace without hardcoded host paths."""
    env_root = os.environ.get("FORMAL_CONJECTURES_ROOT", "").strip()
    if env_root:
        cand = pathlib.Path(env_root)
        if (cand / "FormalConjectures").is_dir():
            return cand

    self_resolved = pathlib.Path(__file__).resolve()
    candidates: List[pathlib.Path] = [
        pathlib.Path.cwd(),
        pathlib.Path.cwd() / "fc-upstream",
    ]
    for ancestor in self_resolved.parents:
        candidates.append(ancestor / "matematik-hatti" / "fc-upstream")
        candidates.append(ancestor / "formal-conjectures")
    for cand in candidates:
        try:
            if (cand / "FormalConjectures" / "WrittenOnTheWallII").is_dir():
                return cand
        except OSError:
            continue
    return None


def _materialize_or_locate_upstream_wowii_file(
    pkg_name: str, scratch_dir: pathlib.Path
) -> Tuple[pathlib.Path, str]:
    """Return (upstream_lean_path, source_mode) verified against pinned GitHub git blob SHA-1."""
    meta = PINNED_UPSTREAM_WOWII_BLOBS[pkg_name]
    rel_path = meta["rel_path"]
    expected_sha1 = meta["git_blob_sha1"]

    live_root = _discover_live_fc_checkout_root()
    if live_root is not None:
        live_file = live_root / rel_path
        if live_file.is_file():
            live_sha1 = compute_git_blob_sha1(live_file.read_bytes())
            if live_sha1 == expected_sha1:
                return live_file, "live_checkout"

    raw_bytes = base64.b64decode(meta["b64"].encode("ascii"))
    got_sha1 = compute_git_blob_sha1(raw_bytes)
    if got_sha1 != expected_sha1:
        raise ValueError(
            f"Pinned upstream blob SHA-1 mismatch for {rel_path}: {got_sha1} != {expected_sha1}"
        )
    ephemeral_path = scratch_dir / rel_path
    ephemeral_path.parent.mkdir(parents=True, exist_ok=True)
    ephemeral_path.write_bytes(raw_bytes)
    return ephemeral_path, "pinned_github_blob_snapshot"


def _write_synthetic_valid_package(
    target_dir: pathlib.Path,
    include_receipt: bool = True,
) -> pathlib.Path:
    """Write a complete 8-gate-valid synthetic package and return a matching upstream .lean file path."""
    target_dir.mkdir(parents=True, exist_ok=True)
    (target_dir / "lean-toolchain").write_text(
        "leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8"
    )
    (target_dir / "lakefile.toml").write_text(
        'name = "synthetic_palomar"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["Challenge", "Solution"]\n',
        encoding="utf-8",
    )
    (target_dir / "Challenge.lean").write_text(
        "module\n\n"
        "@[expose] public section\n\n"
        "namespace SyntheticBench\n\n"
        "theorem demo_thm (α : Type) [Fintype α] [Nontrivial α] (n : Nat) (h : 1 ≤ n) :\n"
        "    0 ≤ n := by\n"
        "  sorry\n\n"
        "end SyntheticBench\n",
        encoding="utf-8",
    )
    (target_dir / "Solution.lean").write_text(
        "module\n\n"
        "/- Comment mentioning sorry and native_decide and axiom safely -/\n"
        "@[expose] public section\n\n"
        "namespace SyntheticBench\n\n"
        "theorem demo_thm (α : Type) [Fintype α] [Nontrivial α] (n : Nat) (h : 1 ≤ n) :\n"
        "    0 ≤ n := by\n"
        "  exact Nat.zero_le n\n\n"
        "end SyntheticBench\n",
        encoding="utf-8",
    )
    (target_dir / "comparator.json").write_text(
        json.dumps(
            {
                "challenge_module": "Challenge",
                "solution_module": "Solution",
                "theorem_names": ["SyntheticBench.demo_thm"],
                "permitted_axioms": list(CANONICAL_PERMITTED_AXIOMS),
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    (target_dir / "formalization.yaml").write_text(
        'version: "v0.4"\n\n'
        'project:\n  name: "Synthetic Demo"\n  license: "Apache-2.0"\n\n'
        'classification:\n  arxiv: ["math.CO"]\n\n'
        'sources:\n  - title: "Demo Source"\n    type: "other"\n\n'
        "related_formalizations: []\n\n"
        'status:\n  scope: "Proved SyntheticBench.demo_thm"\n  sorry_count: 0\n  sorry_in_definitions: 0\n'
        '  axioms: ["propext", "Quot.sound", "Classical.choice"]\n\n'
        'automation:\n  methods:\n    - method: "agent"\n\n'
        'fidelity:\n  divergences: "none"\n\n'
        'review:\n  status: "self-assessed"\n  reviewers: ["none"]\n\n'
        'alignment:\n  statements:\n    - lean: "SyntheticBench.demo_thm"\n      module: "Solution"\n      status: "proved"\n',
        encoding="utf-8",
    )
    (target_dir / "README.md").write_text(
        "# Synthetic Palomar v0.4 Package\n\nVerified with 0 forbidden bytes.\n",
        encoding="utf-8",
    )
    if include_receipt:
        receipt_obj = {
            "version": "0.1.0",
            "sandboxed": True,
            "judgement": "accepted",
            "report": {
                "resolve_dependencies": {"judgement": "success"},
                "build_challenge": {"judgement": "success"},
                "build_solution": {"judgement": "success"},
                "export_challenge": {"judgement": "success"},
                "export_solution": {"judgement": "success"},
                "compare_statements": {"judgement": "success"},
                "check_axioms": {"judgement": "success"},
                "kernel_reports": {
                    "Lean default": {
                        "judgement": "success",
                        "output": {"proc": {"stdout": "", "stderr": ""}},
                    },
                    "nanoda": {
                        "judgement": "success",
                        "output": {"proc": {"stdout": "", "stderr": ""}},
                    },
                    "con-ron": {
                        "judgement": "success",
                        "output": {
                            "proc": {
                                "stdout": "con-ron: accepted 4200 declarations (--verified)\n",
                                "stderr": "",
                            }
                        },
                    },
                },
                "config": {
                    "challenge_module": "Challenge",
                    "solution_module": "Solution",
                    "theorem_names": ["SyntheticBench.demo_thm"],
                    "permitted_axioms": list(CANONICAL_PERMITTED_AXIOMS),
                },
            },
        }
        (target_dir / "cmp_out_3kernel_receipt.json").write_text(
            json.dumps(receipt_obj, indent=2) + "\n", encoding="utf-8"
        )

    upstream_dir = target_dir.parent / "_upstream_fc_synthetic"
    upstream_dir.mkdir(parents=True, exist_ok=True)
    upstream_file = upstream_dir / "SyntheticBench.lean"
    upstream_file.write_text(
        "/- Upstream header comment -/\n"
        "module\n\n"
        "public import FormalConjecturesUtil\n\n"
        "@[expose] public section\n\n"
        "namespace SyntheticBench\n\n"
        "/-- Upstream docstring with arbitrary spacing and formatting. -/\n"
        "@[category research solved, AMS 5]\n"
        "theorem   demo_thm\n"
        "    (α : Type)   [Fintype α] [Nontrivial α]\n"
        "    (n : Nat) (h : 1 ≤ n) : 0 ≤ n := by\n"
        "  -- upstream comment inside proof stub\n"
        "  sorry\n\n"
        "end SyntheticBench\n",
        encoding="utf-8",
    )
    return upstream_file


class TestDalga20PreflightAndShipment(unittest.TestCase):
    """Self-contained 16-test suite safe under python3 -O (zero ast.Assert, zero chr(36))."""

    def _verify_live_wowii_package_all_8_gates(self, pkg_name: str) -> None:
        meta = PINNED_UPSTREAM_WOWII_BLOBS[pkg_name]
        pkg_dir = _locate_reference_package_dir(pkg_name)
        with tempfile.TemporaryDirectory() as tmp:
            up_file, mode = _materialize_or_locate_upstream_wowii_file(
                pkg_name, pathlib.Path(tmp)
            )
            self.assertIn(mode, ("live_checkout", "pinned_github_blob_snapshot"))
            report = check_palomar_package(
                pkg_dir=pkg_dir,
                repository=meta["repo_slug"],
                project_path="",
                comparator_path="comparator.json",
                upstream_fc_lean=up_file,
                require_three_kernel_receipt=True,
                require_upstream_parity=True,
            )
            self.assertTrue(report["passed"], msg=str(report["violations"]))
            self.assertEqual(report["violations"], [])
            for gate_key in (
                "gate1_challenge_module",
                "gate2_solution_lexer",
                "gate3_comparator_json",
                "gate4_formalization_yaml",
                "gate5_hygiene",
                "gate6_identity_and_sha256sums",
                "gate7_three_kernel_receipt",
                "gate8_upstream_statement_parity",
            ):
                self.assertTrue(report["gates"][gate_key], msg=f"{pkg_name} failed {gate_key}")

            self.assertEqual(report["hygiene"]["total_chr36"], 0)
            self.assertEqual(report["hygiene"]["total_ast_assert"], 0)
            self.assertTrue(report["three_kernel_receipt"]["present"])
            self.assertEqual(report["three_kernel_receipt"]["judgement"], "accepted")
            self.assertEqual(
                report["three_kernel_receipt"]["kernels_verified"],
                {"Lean default": True, "nanoda": True, "con-ron": True},
            )
            self.assertEqual(
                report["three_kernel_receipt"]["con_ron_accepted_declarations"],
                int(meta["expected_con_ron"]),
            )
            self.assertTrue(report["three_kernel_receipt"]["theorem_names_match"])
            self.assertTrue(report["upstream_parity"]["checked"])
            self.assertEqual(
                report["upstream_parity"]["upstream_git_blob_sha1"],
                meta["git_blob_sha1"],
            )
            self.assertTrue(report["upstream_parity"]["statement_token_parity"])
            self.assertIn(
                meta["theorem_fq"],
                report["upstream_parity"]["per_theorem"],
            )
            self.assertTrue(
                report["upstream_parity"]["per_theorem"][meta["theorem_fq"]][
                    "statement_token_parity"
                ]
            )

    def test_01_self_hygiene_zero_chr36_zero_ast_assert_and_no_host_path(self) -> None:
        self_path = pathlib.Path(__file__).resolve()
        raw = self_path.read_bytes()
        self.assertEqual(raw.count(ASCII_DOLLAR_BYTE), 0)
        txt = raw.decode("utf-8")
        self.assertEqual(count_python_ast_asserts(txt, filename=self_path.name), [])
        host_prefix = "/" + "home" + "/"
        self.assertNotIn(host_prefix, txt)

    def test_02_live_wowii128_gates_1_to_8_full_parity(self) -> None:
        self._verify_live_wowii_package_all_8_gates("wowii128_palomar_20261217")

    def test_03_live_wowii62_gates_1_to_8_full_parity(self) -> None:
        self._verify_live_wowii_package_all_8_gates("wowii62_palomar_20261217")

    def test_04_live_wowii204_gates_1_to_8_full_parity(self) -> None:
        self._verify_live_wowii_package_all_8_gates("wowii204_palomar_20261217")

    def test_05_live_wowii212_gates_1_to_8_full_parity(self) -> None:
        self._verify_live_wowii_package_all_8_gates("wowii212_palomar_20261217")

    def test_06_gate7_regression_missing_nanoda_or_rejected_or_thm_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp) / "pkg"
            up_file = _write_synthetic_valid_package(pkg, include_receipt=True)
            base_rcpt = json.loads((pkg / "cmp_out_3kernel_receipt.json").read_text(encoding="utf-8"))

            base_rep = check_palomar_package(
                pkg,
                upstream_fc_lean=up_file,
                require_three_kernel_receipt=True,
                require_upstream_parity=True,
            )
            self.assertTrue(base_rep["passed"], msg=str(base_rep["violations"]))

            no_nanoda = json.loads(json.dumps(base_rcpt))
            del no_nanoda["report"]["kernel_reports"]["nanoda"]
            (pkg / "cmp_out_3kernel_receipt.json").write_text(
                json.dumps(no_nanoda), encoding="utf-8"
            )
            rep_a = check_palomar_package(pkg, upstream_fc_lean=up_file)
            self.assertFalse(rep_a["passed"])
            self.assertFalse(rep_a["gates"]["gate7_three_kernel_receipt"])
            self.assertIn(
                "receipt.missing_kernel:nanoda",
                [v["code"] for v in rep_a["violations"]],
            )

            rej_rcpt = json.loads(json.dumps(base_rcpt))
            rej_rcpt["judgement"] = "rejected"
            rej_rcpt["report"]["kernel_reports"]["con-ron"]["judgement"] = "failure"
            rej_rcpt["report"]["kernel_reports"]["con-ron"]["output"]["proc"]["stdout"] = "error"
            (pkg / "cmp_out_3kernel_receipt.json").write_text(
                json.dumps(rej_rcpt), encoding="utf-8"
            )
            rep_b = check_palomar_package(pkg, upstream_fc_lean=up_file)
            self.assertFalse(rep_b["gates"]["gate7_three_kernel_receipt"])
            codes_b = [v["code"] for v in rep_b["violations"]]
            self.assertIn("receipt.not_accepted", codes_b)
            self.assertIn("receipt.kernel_failed:con-ron", codes_b)
            self.assertIn("receipt.con_ron_verified_missing", codes_b)

            bad_thm = json.loads(json.dumps(base_rcpt))
            bad_thm["report"]["config"]["theorem_names"] = ["SyntheticBench.wrong_thm"]
            (pkg / "cmp_out_3kernel_receipt.json").write_text(
                json.dumps(bad_thm), encoding="utf-8"
            )
            rep_c = check_palomar_package(pkg, upstream_fc_lean=up_file)
            self.assertFalse(rep_c["gates"]["gate7_three_kernel_receipt"])
            self.assertIn(
                "receipt.theorem_names_mismatch",
                [v["code"] for v in rep_c["violations"]],
            )

            (pkg / "cmp_out_3kernel_receipt.json").unlink()
            rep_d = check_palomar_package(
                pkg,
                upstream_fc_lean=up_file,
                require_three_kernel_receipt=True,
            )
            self.assertFalse(rep_d["gates"]["gate7_three_kernel_receipt"])
            self.assertIn("receipt.missing", [v["code"] for v in rep_d["violations"]])

    def test_07_gate8_regression_single_token_operator_drift_le_to_lt(self) -> None:
        ref_204 = _locate_reference_package_dir("wowii204_palomar_20261217")
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = pathlib.Path(tmp)
            up_204, _ = _materialize_or_locate_upstream_wowii_file(
                "wowii204_palomar_20261217", tmp_path
            )
            mutated_pkg = tmp_path / "mutated_wowii204"
            shutil.copytree(
                ref_204,
                mutated_pkg,
                ignore=shutil.ignore_patterns(".lake", ".surumler", "__pycache__"),
            )
            orig_chal = (mutated_pkg / "Challenge.lean").read_text(encoding="utf-8")
            drifted_chal = orig_chal.replace("2 + median ≤", "2 + median <", 1)
            self.assertNotEqual(orig_chal, drifted_chal)
            (mutated_pkg / "Challenge.lean").write_text(drifted_chal, encoding="utf-8")

            rep = check_palomar_package(
                pkg_dir=mutated_pkg,
                repository="alpalbayrak91-boop/wowii204-palomar",
                upstream_fc_lean=up_204,
                require_upstream_parity=True,
            )
            self.assertFalse(rep["passed"])
            self.assertFalse(rep["gates"]["gate8_upstream_statement_parity"])
            self.assertFalse(rep["upstream_parity"]["statement_token_parity"])
            codes = [v["code"] for v in rep["violations"]]
            self.assertIn(
                "upstream.statement_token_mismatch:WrittenOnTheWallII.GraphConjecture204.conjecture204",
                codes,
            )
            thm_info = rep["upstream_parity"]["per_theorem"][
                "WrittenOnTheWallII.GraphConjecture204.conjecture204"
            ]
            self.assertEqual(thm_info["first_diff"]["upstream_token"]["value"], "≤")
            self.assertEqual(thm_info["first_diff"]["challenge_token"]["value"], "<")

    def test_08_gate8_regression_missing_nontrivial_binder_and_scope_variable(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = pathlib.Path(tmp)
            pkg = tmp_path / "pkg"
            up_file = _write_synthetic_valid_package(pkg, include_receipt=True)

            orig_chal = (pkg / "Challenge.lean").read_text(encoding="utf-8")
            missing_nontrivial = orig_chal.replace(" [Nontrivial α]", "", 1)
            (pkg / "Challenge.lean").write_text(missing_nontrivial, encoding="utf-8")
            rep_a = check_palomar_package(
                pkg, upstream_fc_lean=up_file, require_upstream_parity=True
            )
            self.assertFalse(rep_a["passed"])
            self.assertFalse(rep_a["gates"]["gate8_upstream_statement_parity"])
            self.assertFalse(rep_a["upstream_parity"]["statement_token_parity"])
            self.assertIn(
                "upstream.statement_token_mismatch:SyntheticBench.demo_thm",
                [v["code"] for v in rep_a["violations"]],
            )

            (pkg / "Challenge.lean").write_text(orig_chal, encoding="utf-8")
            up_with_scope_var = up_file.read_text(encoding="utf-8").replace(
                "namespace SyntheticBench\n",
                "namespace SyntheticBench\n\nvariable [Subsingleton Bool]\n",
                1,
            )
            up_file.write_text(up_with_scope_var, encoding="utf-8")
            rep_b = check_palomar_package(
                pkg, upstream_fc_lean=up_file, require_upstream_parity=True
            )
            self.assertFalse(rep_b["passed"])
            self.assertFalse(rep_b["gates"]["gate8_upstream_statement_parity"])
            self.assertIn(
                "upstream.scope_variable_mismatch:SyntheticBench.demo_thm",
                [v["code"] for v in rep_b["violations"]],
            )

    def test_09_gate1_regression_challenge_missing_or_doc_before_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp) / "pkg"
            _write_synthetic_valid_package(pkg, include_receipt=False)
            (pkg / "Challenge.lean").write_text(
                "import Mathlib.Combinatorics.SimpleGraph.Basic\n\ntheorem demo_thm : 1 + 1 = 2 := by sorry\n",
                encoding="utf-8",
            )
            rep_no_mod = check_palomar_package(pkg)
            self.assertFalse(rep_no_mod["passed"])
            self.assertFalse(rep_no_mod["gates"]["gate1_challenge_module"])
            self.assertIn(
                "source.module_required",
                [v["code"] for v in rep_no_mod["violations"] if v["path"] == "Challenge.lean"],
            )

            (pkg / "Challenge.lean").write_text(
                "/-- Illegal doc comment before module -/\nmodule\ntheorem demo_thm : 1 + 1 = 2 := by sorry\n",
                encoding="utf-8",
            )
            rep_doc = check_palomar_package(pkg)
            self.assertFalse(rep_doc["gates"]["gate1_challenge_module"])
            self.assertIn(
                "source.module_required", [v["code"] for v in rep_doc["violations"]]
            )

    def test_10_gate2_regression_solution_forbidden_tokens_and_comment_immunity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp) / "pkg"
            _write_synthetic_valid_package(pkg, include_receipt=False)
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
                (
                    "theorem demo_thm : 1 + 1 = 2 := by native_decide",
                    "solution.forbidden_token:native_decide",
                ),
                (
                    "axiom fake_ax : 1 + 1 = 2\ntheorem demo_thm : 1 + 1 = 2 := fake_ax",
                    "solution.forbidden_token:axiom",
                ),
                (
                    "def bad := Lean.ofReduceBool true true rfl\ntheorem demo_thm : 1 + 1 = 2 := rfl",
                    "solution.forbidden_token:Lean.ofReduceBool",
                ),
                (
                    '@[extern "c_fn"] def ext_fn : Nat := 0\ntheorem demo_thm : 1 + 1 = 2 := rfl',
                    "solution.forbidden_attribute:extern",
                ),
            ]
            for body, expected_code in bad_snippets:
                (pkg / "Solution.lean").write_text(f"module\n\n{body}\n", encoding="utf-8")
                bad_rep = check_palomar_package(pkg)
                self.assertFalse(bad_rep["passed"])
                self.assertFalse(bad_rep["gates"]["gate2_solution_lexer"])
                self.assertIn(expected_code, [v["code"] for v in bad_rep["violations"]])

    def test_11_gate3_regression_comparator_external_kernels_and_axioms(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp) / "pkg"
            _write_synthetic_valid_package(pkg, include_receipt=False)
            (pkg / "comparator.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "Challenge",
                        "solution_module": "Solution",
                        "theorem_names": ["SyntheticBench.demo_thm"],
                        "permitted_axioms": list(CANONICAL_PERMITTED_AXIOMS),
                        "external_kernels": {"nanoda": ["nanoda_bin"]},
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
                        "theorem_names": ["SyntheticBench.demo_thm"],
                        "permitted_axioms": [
                            "propext",
                            "Quot.sound",
                            "Classical.choice",
                            "Lean.ofReduceBool",
                        ],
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

    def test_12_gate4_regression_formalization_yaml_v04_blocks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp) / "pkg"
            _write_synthetic_valid_package(pkg, include_receipt=False)
            full_yaml = (pkg / "formalization.yaml").read_text(encoding="utf-8")

            ok_std, v_std = check_formalization_yaml(
                pkg,
                expected_theorems=["SyntheticBench.demo_thm"],
                force_stdlib_yaml=True,
            )
            self.assertTrue(ok_std, msg=str(v_std))

            (pkg / "formalization.yaml").write_text(
                full_yaml.replace("v0.4", "v0.3"), encoding="utf-8"
            )
            self.assertFalse(
                check_palomar_package(pkg)["gates"]["gate4_formalization_yaml"]
            )

            without_alignment = full_yaml.split("alignment:")[0]
            (pkg / "formalization.yaml").write_text(without_alignment, encoding="utf-8")
            rep_blk = check_palomar_package(pkg)
            self.assertFalse(rep_blk["gates"]["gate4_formalization_yaml"])
            self.assertIn(
                "metadata.missing_block:alignment",
                [v["code"] for v in rep_blk["violations"]],
            )

    def test_13_gate5_regression_chr36_and_python_ast_assert_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp) / "pkg"
            _write_synthetic_valid_package(pkg, include_receipt=False)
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

    def test_14_gate6_palomar_registration_identity_and_sha256sums_tamper(self) -> None:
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

        with tempfile.TemporaryDirectory() as tmp:
            pkg = pathlib.Path(tmp) / "pkg"
            _write_synthetic_valid_package(pkg, include_receipt=False)
            lake_dir = pkg / ".lake" / "build"
            lake_dir.mkdir(parents=True, exist_ok=True)
            (lake_dir / "noise.olean").write_bytes(b"cached" + bytes([ASCII_DOLLAR_BYTE]))

            m1, _ = compute_deterministic_sha256sums(pkg)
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

    def test_15_cli_check_dir_with_upstream_fc_and_three_kernel_flags(self) -> None:
        ref_204 = _locate_reference_package_dir("wowii204_palomar_20261217")
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = pathlib.Path(tmp)
            up_204, _ = _materialize_or_locate_upstream_wowii_file(
                "wowii204_palomar_20261217", tmp_path
            )
            buf_out = io.StringIO()
            rc_clean = main(
                [
                    "--check-dir",
                    str(ref_204),
                    "--repo",
                    "alpalbayrak91-boop/wowii204-palomar",
                    "--upstream-fc",
                    str(up_204),
                    "--require-3kernel-receipt",
                ],
                stdout=buf_out,
            )
            self.assertEqual(rc_clean, 0)
            payload = json.loads(buf_out.getvalue())
            self.assertTrue(payload["passed"])
            self.assertTrue(payload["gates"]["gate7_three_kernel_receipt"])
            self.assertTrue(payload["gates"]["gate8_upstream_statement_parity"])
            self.assertEqual(
                payload["three_kernel_receipt"]["con_ron_accepted_declarations"],
                11480,
            )

    def test_16_multichannel_shipment_plan_with_8_gates_and_fc_attribute(self) -> None:
        ref_128 = _locate_reference_package_dir("wowii128_palomar_20261217")
        with tempfile.TemporaryDirectory() as tmp:
            up_128, _ = _materialize_or_locate_upstream_wowii_file(
                "wowii128_palomar_20261217", pathlib.Path(tmp)
            )
            plan = build_multichannel_shipment_plan(
                pkg_dir=ref_128,
                repository="Alpalbayrak91-boop/wowii128-palomar",
                upstream_fc_target="FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean:conjecture128",
                palomar_id_opt="PALOMAR-2026-12-17-000128",
                upstream_fc_lean=up_128,
                require_three_kernel_receipt=True,
            )
            self.assertTrue(plan["ready_for_release"])
            self.assertTrue(plan["pr_discipline"]["three_kernel_receipt_verified"])
            self.assertTrue(plan["pr_discipline"]["upstream_statement_parity_verified"])
            self.assertEqual(
                plan["channels"]["palomar_v04_registry"]["state_token_filename"],
                "palomar_wowii128_palomar.json",
            )
            self.assertTrue(
                plan["channels"]["formal_conjectures_upstream"]["statement_token_parity"]
            )
            self.assertEqual(
                plan["channels"]["integrity_manifest"]["con_ron_accepted_declarations"],
                9781,
            )
            self.assertIn(
                "PALOMAR-2026-12-17-000128",
                plan["channels"]["formal_conjectures_upstream"]["formal_proof_attribute"],
            )


def run_self_tests(verbosity: int = 2) -> Tuple[bool, str]:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(
        TestDalga20PreflightAndShipment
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
        description="Dalga-20 8-Gate Palomar v0.4, 3-Kernel Receipt & Upstream FormalConjectures Parity Tool"
    )
    parser.add_argument(
        "--check-dir",
        default="",
        help="Path to Palomar v0.4 package directory to audit.",
    )
    parser.add_argument(
        "--repo",
        default="alpalbayrak91-boop/wowii128-palomar",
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
        "--upstream-fc",
        default="",
        help="Path to upstream FormalConjectures .lean file for Gate 8 token-parity audit.",
    )
    parser.add_argument(
        "--target-theorem",
        action="append",
        default=[],
        help="Optional explicit target theorem name(s) for Gate 8 (defaults to comparator.json theorem_names).",
    )
    parser.add_argument(
        "--require-3kernel-receipt",
        action="store_true",
        help="Require cmp_out_3kernel_receipt.json to exist and pass Gate 7.",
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
        help="Run the 16-test python3 -O unittest verification suite.",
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

    upstream_fc_path = pathlib.Path(args.upstream_fc) if args.upstream_fc else None
    explicit_targets = list(args.target_theorem) if args.target_theorem else None

    if args.stage_clean_verify:
        with tempfile.TemporaryDirectory() as tmp:
            staged = pathlib.Path(tmp) / target_dir.name
            stage_meta = stage_clean_palomar_bundle(target_dir, staged)
            report = check_palomar_package(
                pkg_dir=staged,
                repository=args.repo,
                project_path=args.project_path,
                comparator_path=args.comparator_path,
                upstream_fc_lean=upstream_fc_path,
                target_theorems=explicit_targets,
                require_three_kernel_receipt=args.require_3kernel_receipt,
                require_upstream_parity=upstream_fc_path is not None,
            )
            report["staged_clean_copy"] = stage_meta
            out_stream.write(json.dumps(report, indent=2) + "\n")
            return 0 if report["passed"] else 1

    report = check_palomar_package(
        pkg_dir=target_dir,
        repository=args.repo,
        project_path=args.project_path,
        comparator_path=args.comparator_path,
        upstream_fc_lean=upstream_fc_path,
        target_theorems=explicit_targets,
        require_three_kernel_receipt=args.require_3kernel_receipt,
        require_upstream_parity=upstream_fc_path is not None,
    )
    out_stream.write(json.dumps(report, indent=2) + "\n")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
