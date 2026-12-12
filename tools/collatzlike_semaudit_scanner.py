#!/usr/bin/env python3
# Dosya: tools/collatzlike_semaudit_scanner.py
# Hedef isler: IS-YF-COLLATZ-LIKE, IS-AALPESS-422D13, IS-MASA4-KOSULLU-DUZELTME-20261209 (KONU-4-ONCU-ARGE-VITRIN)
"""Static + bounded-countermodel misformalization scanner for CollatzLike.lean."""

from __future__ import annotations
import argparse
import dataclasses
import json
import pathlib
import re
import sys


@dataclasses.dataclass
class Finding:
    decl_name: str
    rule_id: str
    severity: str
    detail: str
    countermodel: str | None = None


DECL_PATTERN = re.compile(
    r"(?:/--(?P<doc>.*?)-/\s*)?"
    r"\b(?P<kind>theorem|lemma|conjecture)\s+(?P<name>[A-Za-z0-9_'.]+)"
    r"(?P<body>.*?)(?=(?:/--|\b(?:theorem|lemma|conjecture|def|abbrev|end|namespace)\b|\Z))",
    re.DOTALL,
)


def strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL)
    no_line = re.sub(r"--[^\n]*", " ", no_block)
    return no_line


def extract_signature(raw_body: str) -> str:
    clean = strip_lean_comments(raw_body)
    parts = re.split(r":=\s*(?:by\b)?", clean, maxsplit=1)
    return " ".join(parts[0].split())


def bounded_zero_orbit_countermodel(max_steps: int = 32) -> str:
    """Evaluates canonical Collatz-like 0-fixed extension T(0)=0 against target 1."""
    x = 0
    for step in range(max_steps + 1):
        if x == 1:
            return ""
        x = (x // 2) if (x % 2 == 0) else (3 * x + 1)
    return f"n=0 -> T^[k](0)=0 != 1 (checked k=0..{max_steps})"


def _is_monotone_telescoping_nat_diff(sig: str) -> bool:
    """Detects structurally monotone Nat differences of the form f(a + L) - f(a)."""
    # Example: ((a + L) * k) / n - (a * k) / n
    m = re.search(
        r"\(\s*\(\s*([A-Za-z0-9_']+)\s*\+\s*[A-Za-z0-9_']+\s*\)\s*\*\s*([A-Za-z0-9_']+)\s*\)\s*/\s*([A-Za-z0-9_']+)"
        r"\s*-\s*"
        r"\(\s*\1\s*\*\s*\2\s*\)\s*/\s*\3\b",
        sig,
    )
    return bool(m)


def _is_explicit_floor_div_context(sig: str) -> bool:
    """Detects sound floor-division identities/bounds where Nat.div truncation is intentional."""
    # 1) Paired floor-division identity or telescoping difference with same denominator: (... / d) ... (... / d)
    div_denoms = re.findall(r"/\s*([A-Za-z0-9_']+|\([^\)]+\))", sig)
    if len(div_denoms) >= 2 and len(set(div_denoms)) < len(div_denoms):
        return True
    # 2) Multiplicative floor-division upper bound: (d * m <= A) -> m <= A / d (with lower bound on d)
    if re.search(r"\*\s*[A-Za-z0-9_']+\s*≤\s*[A-Za-z0-9_']+", sig) and re.search(
        r"[A-Za-z0-9_']+\s*≤\s*[A-Za-z0-9_']+\s*/\s*(?:[A-Za-z0-9_']+|\([^\)]+\))", sig
    ):
        return True
    return False


def scan_lean_source(source: str) -> list[Finding]:
    findings: list[Finding] = []
    for match in DECL_PATTERN.finditer(source):
        doc = " ".join((match.group("doc") or "").split())
        name = match.group("name")
        sig = extract_signature(match.group("body"))

        # PG-CL-01: Existential implication (∃ x, P x → Q x) without universal inner binder
        if re.search(r"∃[^,∀]+,\s*(?!∀)[^∀→∧]+→", sig):
            findings.append(
                Finding(
                    decl_name=name,
                    rule_id="PG-CL-01",
                    severity="HIGH",
                    detail="Varolussal icerme (∃ x, P x → Q x): P(x) yanlis olan tek bir tanik ifadeyi bosluktan dogrular; '∧' kullanilmali.",
                    countermodel="Witness x=0 whenever ¬P(0) holds.",
                )
            )

        # PG-CL-02: Zero-period cycle f^[k + m] n = f^[k] n without m > 0
        iter_match = re.search(r"\^\[\s*([A-Za-z0-9_']+)\s*\+\s*([A-Za-z0-9_']+)\s*\]", sig)
        if iter_match:
            period_var = re.escape(iter_match.group(2))
            pos_guard = re.search(
                rf"(?:0\s*<\s*{period_var}|{period_var}\s*>\s*0|1\s*≤\s*{period_var}|{period_var}\s*≥\s*1|{period_var}\s*≠\s*0)",
                sig,
            )
            if not pos_guard:
                findings.append(
                    Finding(
                        decl_name=name,
                        rule_id="PG-CL-02",
                        severity="CRITICAL",
                        detail=f"Dongu periyodu '{iter_match.group(2)}' icin pozitiflik kosulu (0 < {iter_match.group(2)}) eksik.",
                        countermodel=f"{iter_match.group(2)}=0 secildiginde f^[k+0](n)=f^[k](n) her f icin önemsizce dogrudur.",
                    )
                )

        # PG-CL-03: Orbit reaches 1 over Nat without n > 0 guard
        binds_nat_n = bool(re.search(r"\b(?:∀\s*)?\(?\s*n\b[^:=\)]*:\s*(?:ℕ|Nat)\b", sig))
        reaches_one = bool(re.search(r"(?:\^\[[^\]]+\]\s*n\s*=\s*1|iterate\s+\S+\s+\S+\s+n\s*=\s*1)", sig))
        has_n_pos = bool(
            re.search(r"(?:0\s*<\s*n|n\s*>\s*0|1\s*≤\s*n|n\s*≥\s*1|n\s*≠\s*0|ℕ\+|PNat)", sig)
        )
        if binds_nat_n and reaches_one and not has_n_pos:
            findings.append(
                Finding(
                    decl_name=name,
                    rule_id="PG-CL-03",
                    severity="CRITICAL",
                    detail="n : ℕ uzerinde 1'e ulasma iddiasinda n > 0 varsayimi eksik.",
                    countermodel=bounded_zero_orbit_countermodel(),
                )
            )

        # PG-CL-04: Truncating Nat subtraction without lower bound, Int/Real cast, or monotone telescoping diff
        uses_nat = bool(re.search(r":\s*(?:ℕ|Nat)\b", sig))
        uses_signed = bool(re.search(r":\s*(?:ℤ|Int|ℚ|ℝ|Rat|Real)\b", sig))
        has_sub = bool(re.search(r"[A-Za-z0-9_\)]\s*-\s*[A-Za-z0-9_\(]", sig))
        has_le_guard = bool(re.search(r"(?:≤|<|≥|>)", sig))
        if uses_nat and not uses_signed and has_sub and not has_le_guard and not _is_monotone_telescoping_nat_diff(sig):
            findings.append(
                Finding(
                    decl_name=name,
                    rule_id="PG-CL-04",
                    severity="MEDIUM",
                    detail="ℕ uzerinde alt-sinir korumasiz cikarma (-) budanarak 0 uretebilir.",
                    countermodel="a < b durumunda Lean Nat.sub a b = 0 dondurur.",
                )
            )

        # PG-CL-05: Division '/' without divisibility '∣', modulo '%', Q/R field, or explicit floor-div identity/bound
        has_div = bool(re.search(r"[A-Za-z0-9_\)]\s*/\s*[A-Za-z0-9_\(]", sig))
        has_div_guard = bool(re.search(r"(?:∣|%|:?\s*(?:ℚ|ℝ|Rat|Real)\b)", sig))
        if has_div and not has_div_guard and not _is_explicit_floor_div_context(sig):
            findings.append(
                Finding(
                    decl_name=name,
                    rule_id="PG-CL-05",
                    severity="MEDIUM",
                    detail="Bolunebilirlik ('∣') veya mod ('%') korumasi olmadan tamsayi/dogal sayi bolmesi ('/') kullanilmis.",
                )
            )

        # PG-CL-06: Docstring uniform bound vs reversed ∀ n, ∃ C quantifier
        if re.search(r"(?:uniformly bounded|universal constant|there exists a constant[^.]*for all)", doc, re.I):
            if re.search(r"∀[^,]+,\s*∃", sig) and not re.search(r"∃[^,]+,\s*∀", sig):
                findings.append(
                    Finding(
                        decl_name=name,
                        rule_id="PG-CL-06",
                        severity="HIGH",
                        detail="Belge yorumu duzgun sinirlilik (∃ C, ∀ n) isterken Lean ifadesi (∀ n, ∃ C) niceleyici sirasini ters cevirmis.",
                    )
                )

        # PG-CL-07: Extremum on potentially empty set/Finset
        if re.search(r"\b(?:sInf|sSup|Finset\.sup'?|Finset\.inf'?|Finset\.max'?|Finset\.min'?)\b", sig):
            if not re.search(r"(?:Nonempty|≠\s*∅)", sig):
                findings.append(
                    Finding(
                        decl_name=name,
                        rule_id="PG-CL-07",
                        severity="MEDIUM",
                        detail="Bos kume korumasi (Nonempty / ≠ ∅) olmadan ekstremum operatoru kullanilmis.",
                    )
                )

    return findings


def run_selftest() -> int:
    defective_cases = [
        ("PG-CL-01", "theorem bad1 (f : ℕ → ℕ) : ∃ n : ℕ, Odd n → f n = 1 := by sorry"),
        ("PG-CL-02", "theorem bad2 (f : ℕ → ℕ) (n : ℕ) : ∃ k m : ℕ, f^[k + m] n = f^[k] n := by sorry"),
        ("PG-CL-03", "theorem bad3 (f : ℕ → ℕ) (n : ℕ) : ∃ k : ℕ, f^[k] n = 1 := by sorry"),
        ("PG-CL-04", "theorem bad4 (f : ℕ → ℕ) (n : ℕ) : f (n - 1) = n := by sorry"),
        ("PG-CL-05", "theorem bad5 (n : ℕ) : (3 * n + 1) / 2 = n := by sorry"),
        (
            "PG-CL-06",
            "/-- Every trajectory is uniformly bounded by a universal constant. -/\n"
            "theorem bad6 (f : ℕ → ℕ) : ∀ n : ℕ, ∃ C : ℕ, f n ≤ C := by sorry",
        ),
        ("PG-CL-07", "theorem bad7 (S : Set ℕ) : sInf S = 1 := by sorry"),
        ("PG-CL-05", "theorem bad5b (n : ℕ) : (n + 1) / 2 = n := by sorry"),
    ]
    sound_cases = [
        "theorem ok1 (f : ℕ → ℕ) : ∃ n : ℕ, Odd n ∧ f n = 1 := by sorry",
        "theorem ok2 (f : ℕ → ℕ) (n : ℕ) (hn : 0 < n) : ∃ k m : ℕ, 0 < m ∧ f^[k + m] n = f^[k] n := by sorry",
        "theorem ok3 (f : ℕ → ℕ) (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, f^[k] n = 1 := by sorry",
        "theorem ok4 (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) : f (n - 1) ≤ n := by sorry",
        "theorem ok5 (n : ℕ) (hd : 2 ∣ 3 * n + 1) : (3 * n + 1) / 2 ≥ n := by sorry",
        (
            "/-- Every trajectory is uniformly bounded by a universal constant. -/\n"
            "theorem ok6 (f : ℕ → ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0 < n → f n ≤ C := by sorry"
        ),
        "theorem ok7 (S : Set ℕ) (hS : S.Nonempty) : sInf S ≥ 0 := by sorry",
        "theorem ok8_div_sub_neg_eq (a b n : Nat) (hn : 0 < n) (ha : a ≤ b * n) : (b * n - a) / n = b - (a + n - 1) / n := by sorry",
        "theorem ok9_sumRange_euclidBit (k n a L : Nat) : sumRange (euclidBit k n) a L = ((a + L) * k) / n - (a * k) / n := by sorry",
        "theorem ok10_heilbronn_pigeonhole_min_bound (n A m : Nat) (hn : 3 ≤ n) (hsum : (n - 2) * m ≤ A) : m ≤ A / (n - 2) := by sorry",
    ]

    total = len(defective_cases) + len(sound_cases)
    passed = 0
    for expected_rule, snippet in defective_cases:
        rules = {f.rule_id for f in scan_lean_source(snippet)}
        assert expected_rule in rules, f"Expected {expected_rule}, got {rules}"
        passed += 1

    for snippet in sound_cases:
        res = scan_lean_source(snippet)
        assert res == [], f"Unexpected false positive: {res}"
        passed += 1

    print(f"SELFTEST_OK: {passed}/{total} assertions passed.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="CollatzLike Lean 4 misformalization scanner")
    parser.add_argument("lean_file", nargs="?", help="Path to .lean file to audit")
    parser.add_argument("--selftest", action="store_true", help="Run built-in self-tests")
    parser.add_argument("--json", action="store_true", help="Emit JSON findings")
    args = parser.parse_args()

    if args.selftest:
        return run_selftest()
    if not args.lean_file:
        parser.error("Provide a .lean file path or --selftest")

    src = pathlib.Path(args.lean_file).read_text(encoding="utf-8")
    findings = scan_lean_source(src)
    if args.json:
        print(json.dumps([dataclasses.asdict(f) for f in findings], ensure_ascii=False, indent=2))
    else:
        for f in findings:
            print(f"[{f.severity}] {f.rule_id} @ {f.decl_name}: {f.detail} | CM={f.countermodel}")
        print(f"TOTAL_FINDINGS={len(findings)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
