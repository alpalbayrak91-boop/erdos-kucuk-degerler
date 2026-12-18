"""Unit tests for Erdos 272 K1 (Dalga 6-7) COI=0 Forensic & Mathematical Audit.

Package : FLEX-202612130947-140C7C
Topic   : KONU-E272-K1-E-G3
Referee : mahmutmaho3169 (ultra-6, Gemini Carbon)
"""

from __future__ import annotations

import ast
import importlib.util
import itertools
import json
import sys
import tempfile
import unittest
from pathlib import Path


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _load_verifier():
    mod_path = (
        _repo_root()
        / "e272"
        / "kod"
        / "coi0_k1_dalga67_forensic_verifier_20261218.py"
    )
    spec = importlib.util.spec_from_file_location(
        "coi0_k1_dalga67_forensic_verifier_20261218",
        mod_path,
    )
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load verifier spec from {mod_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


class TestErdos272K1Coi0Dalga67Audit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.root = _repo_root()
        cls.mod = _load_verifier()

    def test_01_opsec_and_zero_ascii36_across_140c7c_files(self) -> None:
        forbidden_prefix = "/" + "home" + "/" + "alp"
        rel_paths = [
            "formal/Erdos272K1Coi0Dalga7TdA000982AndLgb11Pure.lean",
            "e272/lean/Erdos272_K1_COI0_Dalga7_TeoremN_Kopru_Ve_SinirKeskinligi_Ultra6_20261218.lean",
            "e272/kod/coi0_k1_dalga67_forensic_verifier_20261218.py",
            "tests/test_e272_k1_coi0_dalga67_140c7c.py",
        ]
        optional_monograph = self.root / "e272/teslim/COI0_HAKEM_K1_DALGA67_ULTRA6_20261218.md"
        if optional_monograph.is_file():
            rel_paths.append("e272/teslim/COI0_HAKEM_K1_DALGA67_ULTRA6_20261218.md")

        for rel in rel_paths:
            full = self.root / rel
            self.assertTrue(full.is_file(), f"Missing expected file: {rel}")
            raw = full.read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 byte found in {rel}")
            txt = raw.decode("utf-8")
            self.assertNotIn(forbidden_prefix, txt, f"Forbidden host path in {rel}")

    def test_02_zero_ast_assert_in_verifier_module(self) -> None:
        verifier_path = (
            self.root
            / "e272"
            / "kod"
            / "coi0_k1_dalga67_forensic_verifier_20261218.py"
        )
        tree = ast.parse(verifier_path.read_text(encoding="utf-8"))
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

    def test_03_lean_scanner_comment_stripping_accuracy(self) -> None:
        sample = (
            "/- outer /- nested sorry decide native_decide -/ still comment -/\n"
            "-- line sorry decide\n"
            'def msg : String := "sorry decide"\n'
            "theorem clean_thm : 1 + 1 = 2 := rfl\n"
        )
        stripped = self.mod.strip_lean_comments_and_strings(sample)
        self.assertNotIn("sorry", stripped)
        self.assertNotIn("decide", stripped)
        self.assertNotIn("native_decide", stripped)
        self.assertIn("theorem clean_thm", stripped)

    def test_04_shipped_lean_declarations_and_zero_decide(self) -> None:
        pure_scan = self.mod.scan_lean_file(
            self.root / "formal" / "Erdos272K1Coi0Dalga7TdA000982AndLgb11Pure.lean"
        )
        self.assertEqual(pure_scan["sorry"], 0)
        self.assertEqual(pure_scan["admit"], 0)
        self.assertEqual(pure_scan["axiom_decl"], 0)
        self.assertEqual(pure_scan["decide_count"], 0)
        self.assertEqual(pure_scan["native_decide"], 0)
        self.assertEqual(pure_scan["print_axioms"], 10)
        self.assertGreaterEqual(pure_scan["theorems"], 10)

        bridge_scan = self.mod.scan_lean_file(
            self.root
            / "e272"
            / "lean"
            / "Erdos272_K1_COI0_Dalga7_TeoremN_Kopru_Ve_SinirKeskinligi_Ultra6_20261218.lean"
        )
        self.assertEqual(bridge_scan["sorry"], 0)
        self.assertEqual(bridge_scan["admit"], 0)
        self.assertEqual(bridge_scan["axiom_decl"], 0)
        self.assertEqual(bridge_scan["decide_count"], 0)
        self.assertEqual(bridge_scan["native_decide"], 0)
        self.assertEqual(bridge_scan["print_axioms"], 15)
        self.assertGreaterEqual(bridge_scan["theorems"], 15)

    def test_05_is_ap_empty_divergence_and_nonempty_equivalence(self) -> None:
        self.assertTrue(self.mod.is_ap_dalga7(frozenset()))
        self.assertFalse(self.mod.is_ap_teorem_n(frozenset()))
        pts = [-3, -2, -1, 0, 1, 2, 3, 4]
        for k in range(1, len(pts) + 1):
            for sub in itertools.combinations(pts, k):
                self.assertEqual(
                    self.mod.is_ap_dalga7(sub),
                    self.mod.is_ap_teorem_n(sub),
                    f"Mismatch on non-empty set {sub}",
                )

    def test_06_canonical_w1_g3_zeroloss_and_bridge_451_triples(self) -> None:
        res = self.mod.verify_teorem_n_dalga7_bridge()
        self.assertEqual(res["triples_checked"], 451)
        self.assertEqual(res["mismatches"], 0)
        self.assertGreaterEqual(res["legal_triples"], 15)
        self.assertGreaterEqual(res["zeroloss_triples"], 5)

    def test_07_teorem_td_oeis_a000982_closed_form_and_recurrence(self) -> None:
        res = self.mod.verify_teorem_td_and_a000982()
        self.assertEqual(res["oeis_id"], "A000982")
        self.assertEqual(
            res["first_13"],
            [0, 0, 0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50],
        )
        self.assertEqual(res["n_closed_form_verified_up_to"], 500)
        self.assertGreaterEqual(res["td_families_checked"], 1550)

    def test_08_lgb_diophantine_uniqueness_and_m11_phase_transition(self) -> None:
        res = self.mod.verify_lgb_phase_transition()
        self.assertEqual(res["unique_span10_pair"], [2, 3])
        self.assertEqual(res["r2_m6_16"][10], 14)
        self.assertEqual(res["r2_m6_16"][11], 15)
        for m_val in range(11, 21):
            self.assertEqual(res["witness_m11_20"][m_val], 2 * m_val - 7)

    def test_09_bcube_quadratic_m2_refutation_and_online_repair(self) -> None:
        res = self.mod.verify_bcube_and_repaired_linda()
        for m_val in range(1, 13):
            self.assertEqual(res["bcube_deficits_m1_12"][m_val], m_val * m_val)
        self.assertGreater(res["l2_triples_checked"], 1000)
        self.assertLessEqual(res["max_online_minus_budget"], 0)
        self.assertGreater(res["ungated_global_hbound_failures_in_N7"], 0)

    def test_10_cli_entrypoint_json_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_json = Path(tmpdir) / "audit.json"
            rc = self.mod.main(["--json-out", str(out_json)])
            self.assertEqual(rc, 0)
            payload = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(payload["status"], "ALL_COI0_CHECKS_PASSED")
            self.assertEqual(payload["package"], "FLEX-202612130947-140C7C")


if __name__ == "__main__":
    unittest.main()
