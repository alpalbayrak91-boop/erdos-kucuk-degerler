#!/usr/bin/env python3
"""FLEX-OM-DERIN-84A4F1CC: Independent Statement-Hash, Hygiene, and Arithmetic Auditor
for Oeis113010Audit.lean (OEIS A113010, n=0..35 and d=2..256).

Zero external dependencies, zero floating-point arithmetic in exact checks.
"""
from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import re
import sys
import unittest
from typing import Any

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
OUT_DIR = pathlib.Path(__file__).resolve().parent
LEAN_PATH = ROOT_DIR / "Oeis113010Audit.lean"
GATE_JSON_PATH = ROOT_DIR / "lean_kapisi_result.json"
EVIDENCE_JSON_PATH = OUT_DIR / "oeis113010_audit_evidence.json"

EXPECTED_LEAN_SHA256 = "aee350eaa8f969ed3f54e1d32efd98d53b2e97bd59c8778264b96311e0626a07"
EXPECTED_LEAN_BYTES = 22169

# Official OEIS A113010 values for n=0..35 (verified against OEIS 2026-01 local copy & oeis.org/A113010)
OEIS_A113010_0_35 = [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 4, 8, 16, 32, 64, 128, 256, 512, 1024,
    4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048,
    8, 16, 32, 64, 128, 256,
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_str(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/(?!\s*\Z)", "", text, flags=re.DOTALL)
    no_block = re.sub(r"/-.*?-/", "", no_block, flags=re.DOTALL)
    return re.sub(r"--.*$", "", no_block, flags=re.MULTILINE)


def lean_digits_10(n: int) -> list[int]:
    """Exact mirror of Mathlib Nat.digits 10 n (digits 10 0 = [])."""
    if n == 0:
        return []
    out: list[int] = []
    while n > 0:
        out.append(n % 10)
        n //= 10
    return out


def a_lean(n: int) -> int:
    d = lean_digits_10(n)
    return len(d) ** sum(d)


def a_math(n: int) -> int:
    d_len = len(lean_digits_10(max(1, n)))
    d_sum = sum(lean_digits_10(n))
    return d_len ** d_sum


def dec_sum_tree(k: int, n: int) -> int:
    if k == 0:
        return n % 10
    if n <= 9:
        return n
    p = 10 ** (2 ** (k - 1))
    return dec_sum_tree(k - 1, n % p) + dec_sum_tree(k - 1, n // p)


def sum_digits_str(n: int) -> int:
    return sum(ord(ch) - 48 for ch in str(n))


def extract_public_theorems(lean_text: str) -> tuple[list[dict[str, Any]], list[str]]:
    """Extract all top-level public `theorem` and `private theorem` declarations with exact statements."""
    lines = lean_text.splitlines()
    public_thms: list[dict[str, Any]] = []
    private_thms: list[str] = []

    i = 0
    n_lines = len(lines)
    while i < n_lines:
        line = lines[i]
        m_priv = re.match(r"^private\s+theorem\s+([A-Za-z0-9_]+)\b", line)
        if m_priv:
            private_thms.append(m_priv.group(1))
            i += 1
            continue
        m_pub = re.match(r"^theorem\s+([A-Za-z0-9_]+)\b", line)
        if m_pub:
            name = m_pub.group(1)
            start_line = i + 1
            buf = [line]
            j = i
            # Collect until `:=` or pattern-match line starting with `  |`
            while j + 1 < n_lines:
                if ":=" in lines[j]:
                    break
                if re.match(r"^\s*\|\s", lines[j + 1]):
                    break
                j += 1
                buf.append(lines[j])
            raw_block = "\n".join(buf)
            if ":=" in raw_block:
                stmt_raw, proof_head = raw_block.split(":=", 1)
                stmt_raw = stmt_raw.rstrip()
                proof_head = proof_head.strip()
            else:
                stmt_raw = raw_block.rstrip()
                proof_head = "pattern_match"

            if proof_head == "rfl":
                proof_kind = "rfl_kernel_reduction"
            elif proof_head == "by decide":
                proof_kind = "decide"
            elif proof_head == "pattern_match":
                proof_kind = "structural_induction_match"
            else:
                proof_kind = "structural_tactic_proof"

            canonical = re.sub(r"\s+", " ", stmt_raw).strip()
            public_thms.append({
                "index": len(public_thms) + 1,
                "name": name,
                "full_name": f"OeisA113010Audit.{name}",
                "start_line": start_line,
                "end_header_line": j + 1,
                "proof_kind": proof_kind,
                "statement_raw": stmt_raw,
                "statement_canonical": canonical,
                "statement_raw_sha256": sha256_str(stmt_raw),
                "statement_canonical_sha256": sha256_str(canonical),
            })
            i = j + 1
            continue
        i += 1
    return public_thms, private_thms


def parse_lean_brackets(lean_text: str) -> list[dict[str, Any]]:
    pattern = re.compile(
        r"^def\s+(brackets_\d+_\d+)\s*:.*?\:=\s*(\[.*\])\s*$", re.MULTILINE
    )
    blocks: list[dict[str, Any]] = []
    for block_name, list_str in pattern.findall(lean_text):
        parsed = ast.literal_eval(list_str)
        tuples = [(int(x[0]), int(x[1]), int(x[2])) for x in parsed]
        blocks.append({
            "block_name": block_name,
            "d_min": tuples[0][0],
            "d_max": tuples[-1][0],
            "digit_lengths": len(tuples),
            "candidates": sum(t[2] for t in tuples),
            "brackets": tuples,
        })
    return blocks


def run_full_audit() -> dict[str, Any]:
    lean_bytes = LEAN_PATH.read_bytes()
    lean_text = lean_bytes.decode("utf-8")
    lean_sha256 = sha256_bytes(lean_bytes)
    assert lean_sha256 == EXPECTED_LEAN_SHA256, f"SHA mismatch: {lean_sha256}"
    assert len(lean_bytes) == EXPECTED_LEAN_BYTES, f"Size mismatch: {len(lean_bytes)}"

    # Hygiene check
    stripped = strip_lean_comments(lean_text)
    forbidden = ["sorry", "admit", "axiom", "native_decide", "set_option", "unsafe", "implemented_by", "extern"]
    hygiene_hits = {kw: len(re.findall(rf"\b{kw}\b", stripped)) for kw in forbidden}
    assert all(v == 0 for v in hygiene_hits.values()), f"Hygiene hits: {hygiene_hits}"

    # Extract 35 public theorems
    public_thms, private_thms = extract_public_theorems(lean_text)
    assert len(public_thms) == 35, f"Expected 35 public theorems, got {len(public_thms)}"
    assert len(private_thms) == 3, f"Expected 3 private theorems, got {len(private_thms)}"

    manifest_payload = [
        {"full_name": t["full_name"], "statement_canonical": t["statement_canonical"]}
        for t in public_thms
    ]
    manifest_sha256 = sha256_str(json.dumps(manifest_payload, ensure_ascii=False, separators=(",", ":")))

    # Cross-check with lean_kapisi_result.json theorem list
    gate_data = json.loads(GATE_JSON_PATH.read_text(encoding="utf-8"))
    gate_thms = gate_data["teoremler"]
    extracted_names = [t["full_name"] for t in public_thms]
    assert extracted_names == gate_thms, "Theorem list mismatch vs lean_kapisi_result.json"

    # n = 0..35 table and n = 0..100000 fixed-point scan
    n0_35_rows: list[dict[str, Any]] = []
    for n in range(36):
        al = a_lean(n)
        am = a_math(n)
        assert al == am == OEIS_A113010_0_35[n], f"Mismatch at n={n}"
        d_list = lean_digits_10(n)
        n0_35_rows.append({
            "n": n,
            "digits_len_lean": len(d_list),
            "digits_len_math": len(lean_digits_10(max(1, n))),
            "digits_sum": sum(d_list),
            "a_n": al,
            "is_fixed_point": (al == n),
        })

    fixed_0_100k = [n for n in range(100001) if a_lean(n) == n]
    assert fixed_0_100k == [1, 32]
    assert all(a_lean(n) == a_math(n) for n in range(100001))

    # d = 2..256 exact integer brackets and 134 candidates
    lean_blocks = parse_lean_brackets(lean_text)
    lean_flat = [t for b in lean_blocks for t in b["brackets"]]

    recomputed_brackets: list[tuple[int, int, int]] = []
    candidates: list[dict[str, Any]] = []
    for d in range(2, 257):
        p_lo = 10 ** (d - 1)
        p_hi = 10 ** d
        s_lo = 1
        val = d
        while val < p_lo:
            s_lo += 1
            val *= d
        assert pow(d, s_lo - 1) < p_lo <= pow(d, s_lo)
        k = 0
        v = val
        while v < p_hi:
            s = s_lo + k
            v_str = str(v)
            assert len(v_str) == d
            ds_str = sum_digits_str(v)
            ds_tree = dec_sum_tree(8, v)
            assert ds_str == ds_tree
            delta = ds_str - s
            candidates.append({
                "d": d,
                "s": s,
                "digit_sum": ds_str,
                "delta": delta,
                "is_fixed_point": (delta == 0),
                "mod9_congruent": ((v - s) % 9 == 0),
                "trailing_zeros": len(v_str) - len(v_str.rstrip("0")),
                "d_mod10": d % 10,
                "leading_6": v_str[:6],
                "trailing_6": v_str[-6:],
            })
            k += 1
            v *= d
        assert pow(d, s_lo + k) >= p_hi
        recomputed_brackets.append((d, s_lo, k))

    assert recomputed_brackets == lean_flat, "Bracket parity mismatch!"

    cand_100 = [c for c in candidates if c["d"] <= 100]
    cand_200 = [c for c in candidates if c["d"] <= 200]
    fixed_cands = [c for c in candidates if c["is_fixed_point"]]
    neg_cands = [c for c in candidates if c["delta"] < 0]
    pos_cands = [c for c in candidates if c["delta"] > 0]
    mod9_pass = [c for c in candidates if c["mod9_congruent"]]
    mod9_nonfixed = [c for c in mod9_pass if not c["is_fixed_point"]]
    near_misses = sorted([c for c in candidates if not c["is_fixed_point"]], key=lambda c: (abs(c["delta"]), c["d"]))[:12]
    trailing_zero_cands = [c for c in candidates if c["d_mod10"] == 0]

    assert [(c["d"], c["s"]) for c in fixed_cands] == [(2, 5)]

    summary = {
        "file": {
            "workspace_path": "oeis113010_audit_20261211/Oeis113010Audit.lean",
            "bytes": len(lean_bytes),
            "lines": len(lean_text.splitlines()),
            "sha256": lean_sha256,
            "hygiene_comment_stripped_hits": hygiene_hits,
            "public_theorem_count": len(public_thms),
            "private_theorem_count": len(private_thms),
            "private_theorems": private_thms,
            "statement_manifest_sha256": manifest_sha256,
        },
        "proof_kind_breakdown": {
            k: sum(1 for t in public_thms if t["proof_kind"] == k)
            for k in sorted({t["proof_kind"] for t in public_thms})
        },
        "theorems": public_thms,
        "n0_to_35": n0_35_rows,
        "fixed_points_0_to_100000": fixed_0_100k,
        "d2_to_256": {
            "digit_length_count": len(recomputed_brackets),
            "bracket_blocks": [
                {k: v for k, v in b.items() if k != "brackets"} for b in lean_blocks
            ],
            "brackets_parity_with_lean": True,
            "candidates_d2_100": len(cand_100),
            "candidates_d2_200": len(cand_200),
            "candidates_d2_256": len(candidates),
            "empty_digit_lengths_k0": sum(1 for _, _, k in recomputed_brackets if k == 0),
            "single_candidate_lengths_k1": sum(1 for _, _, k in recomputed_brackets if k == 1),
            "double_candidate_lengths_k2": sum(1 for _, _, k in recomputed_brackets if k == 2),
            "triple_candidate_lengths_k3": sum(1 for _, _, k in recomputed_brackets if k == 3),
            "fixed_points": fixed_cands,
            "negative_delta_count": len(neg_cands),
            "negative_delta_candidates": neg_cands,
            "positive_delta_count": len(pos_cands),
            "min_delta_candidate": min(candidates, key=lambda c: c["delta"]),
            "max_delta_candidate": max(candidates, key=lambda c: c["delta"]),
            "mod9_congruent_count": len(mod9_pass),
            "mod9_nonfixed_candidates": mod9_nonfixed,
            "trailing_zero_d_mod10_candidates": trailing_zero_cands,
            "top12_near_misses": near_misses,
            "all_134_candidates": candidates,
        },
    }
    EVIDENCE_JSON_PATH.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return summary


class TestOmDerin84A4F1CC(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.summary = run_full_audit()

    def test_file_integrity_and_hygiene(self) -> None:
        f = self.summary["file"]
        self.assertEqual(f["sha256"], EXPECTED_LEAN_SHA256)
        self.assertEqual(f["bytes"], EXPECTED_LEAN_BYTES)
        self.assertEqual(f["public_theorem_count"], 35)
        self.assertEqual(f["private_theorem_count"], 3)
        self.assertTrue(all(v == 0 for v in f["hygiene_comment_stripped_hits"].values()))

    def test_n0_35_and_fixed_points(self) -> None:
        vals = [r["a_n"] for r in self.summary["n0_to_35"]]
        self.assertEqual(vals, OEIS_A113010_0_35)
        self.assertEqual(self.summary["fixed_points_0_to_100000"], [1, 32])

    def test_d2_256_brackets_and_candidates(self) -> None:
        d = self.summary["d2_to_256"]
        self.assertTrue(d["brackets_parity_with_lean"])
        self.assertEqual(d["digit_length_count"], 255)
        self.assertEqual(d["candidates_d2_200"], 110)
        self.assertEqual(d["candidates_d2_256"], 134)
        self.assertEqual([(c["d"], c["s"]) for c in d["fixed_points"]], [(2, 5)])

    def test_theorem_hashes_unique_and_nonempty(self) -> None:
        thms = self.summary["theorems"]
        hashes = [t["statement_canonical_sha256"] for t in thms]
        self.assertEqual(len(hashes), 35)
        self.assertEqual(len(set(hashes)), 35)


if __name__ == "__main__":
    if "--test" in sys.argv:
        sys.argv.remove("--test")
        unittest.main(verbosity=2)
    else:
        res = run_full_audit()
        print("LEAN_SHA256:", res["file"]["sha256"])
        print("STATEMENT_MANIFEST_SHA256:", res["file"]["statement_manifest_sha256"])
        print("PUBLIC_THEOREMS:", res["file"]["public_theorem_count"], "PRIVATE:", res["file"]["private_theorem_count"])
        print("PROOF_KINDS:", res["proof_kind_breakdown"])
        d = res["d2_to_256"]
        print("CANDIDATES:", d["candidates_d2_100"], d["candidates_d2_200"], d["candidates_d2_256"])
        print("K_DIST (0,1,2,3):", d["empty_digit_lengths_k0"], d["single_candidate_lengths_k1"], d["double_candidate_lengths_k2"], d["triple_candidate_lengths_k3"])
        print("NEG_DELTA:", d["negative_delta_count"], [(c["d"], c["s"], c["digit_sum"], c["delta"]) for c in d["negative_delta_candidates"]])
        print("MOD9_CONGRUENT:", d["mod9_congruent_count"], "NONFIXED:", [(c["d"], c["s"], c["delta"]) for c in d["mod9_nonfixed_candidates"]])
        print("MIN_DELTA:", d["min_delta_candidate"]["d"], d["min_delta_candidate"]["s"], d["min_delta_candidate"]["delta"])
        print("MAX_DELTA:", d["max_delta_candidate"]["d"], d["max_delta_candidate"]["s"], d["max_delta_candidate"]["delta"])
        print("TOP12_NEAR_MISSES:", [(c["d"], c["s"], c["digit_sum"], c["delta"]) for c in d["top12_near_misses"]])
        print("TRAILING_ZERO_CANDS:", [(c["d"], c["s"], c["digit_sum"], c["delta"], c["trailing_zeros"]) for c in d["trailing_zero_d_mod10_candidates"]])
