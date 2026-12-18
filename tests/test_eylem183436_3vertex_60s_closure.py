# SPDX-License-Identifier: MIT
"""Unit & witness-integrity tests for STRAT-771F8478E7 (EYLEM-183436)
in erdos-kucuk-degerler. Compatible with both `python3` and `python3 -O`.
"""
from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import sys
import tempfile
import unittest

ERDOS_ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLS_DIR = ERDOS_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_eylem183436_3vertex_60s_closure as ver_mod  # noqa: E402


class TestEylem183436ThreeVertex60sClosure(unittest.TestCase):
    def test_zero_ascii36_zero_assert_and_zero_host_path(self) -> None:
        for fp in (
            TOOLS_DIR / "verify_eylem183436_3vertex_60s_closure.py",
            pathlib.Path(__file__).resolve(),
            ver_mod.DEFAULT_LEAN_FILE,
        ):
            self.assertTrue(fp.is_file(), f"Missing {fp}")
            src = fp.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"ASCII 36 found in {fp.name}")
            self.assertNotIn("/" + "home/" + "alp", src, f"Host path in {fp.name}")
            if fp.suffix == ".py":
                tree = ast.parse(src, filename=fp.name)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(asserts), 0, f"Raw assert in {fp.name}")

    def test_lean_soundness_static_audit(self) -> None:
        audit = ver_mod.audit_lean_file_static(ver_mod.DEFAULT_LEAN_FILE)
        self.assertTrue(audit["ok"], f"Lean static audit failed: {audit}")
        self.assertFalse(audit["has_sorry"])
        self.assertFalse(audit["has_custom_axiom"])
        self.assertFalse(audit["has_decide"])
        self.assertGreaterEqual(audit["theorem_count"], 9)

    def test_live_witness_package_and_negative_mutations(self) -> None:
        res = ver_mod.verify_closure_package()
        self.assertTrue(res["ok"], f"Closure package verification failed: {res}")
        self.assertEqual(res["package_code"], "STRAT-771F8478E7")
        self.assertEqual(res["eylem_id"], 183436)
        self.assertEqual(res["verified_eylem183436_witnesses"], 16)
        self.assertEqual(res["verified_v6_repaired_witnesses"], 3)

        # Negative mutation 1: corrupt sidecar SHA-256 must fail closed
        raw_bytes = ver_mod.DEFAULT_WITNESS_JSON.read_bytes()
        with tempfile.TemporaryDirectory(prefix="eylem183436_neg_") as td:
            tmp_json = pathlib.Path(td) / "mut.json"
            tmp_sha = pathlib.Path(td) / "mut.json.sha256"
            tmp_json.write_bytes(raw_bytes)
            tmp_sha.write_text("0" * 64 + "  mut.json\n", encoding="utf-8")
            neg_sha = ver_mod.verify_closure_package(witness_json_path=tmp_json)
            self.assertFalse(neg_sha["ok"])
            self.assertTrue(any("SHA256_MISMATCH" in e for e in neg_sha["errors"]))

            # Negative mutation 2: inject LB > UB conflict and update SHA-256
            doc = json.loads(raw_bytes.decode("utf-8"))
            doc["eylem183436_16_triple_comparison"][0]["joint_certified"]["lb"] = (
                doc["eylem183436_16_triple_comparison"][0]["joint_certified"]["ub"] + 5
            )
            mut_bytes = (json.dumps(doc, sort_keys=True) + "\n").encode("utf-8")
            tmp_json.write_bytes(mut_bytes)
            tmp_sha.write_text(
                hashlib.sha256(mut_bytes).hexdigest() + "  mut.json\n",
                encoding="utf-8",
            )
            neg_lb = ver_mod.verify_closure_package(witness_json_path=tmp_json)
            self.assertFalse(neg_lb["ok"])


if __name__ == "__main__":
    unittest.main()
