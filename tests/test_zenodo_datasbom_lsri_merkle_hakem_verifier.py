import ast
import hashlib
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import zenodo_datasbom_lsri_merkle_hakem_verifier as mod


class TestZenodoDataSbomLsriMerkleHakemVerifier(unittest.TestCase):
    def test_01_kural3_zero_chr36_and_pure_ast_gate(self):
        py_path = REPO_ROOT / "tools" / "zenodo_datasbom_lsri_merkle_hakem_verifier.py"
        lean_path = REPO_ROOT / "formal" / "ZenodoDataSbomLsriMerkleTrust0.lean"
        for p in (py_path, lean_path, Path(__file__).resolve()):
            self.assertTrue(p.is_file())
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)

        self.assertEqual(mod.zenodo_datasbom_lsri_merkle_gate_bps.__code__.co_names, ())
        tree = ast.parse(py_path.read_text(encoding="utf-8"))
        fn_nodes = [
            n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name == "zenodo_datasbom_lsri_merkle_gate_bps"
        ]
        self.assertEqual(len(fn_nodes), 1)
        for sub in ast.walk(fn_nodes[0]):
            self.assertNotIsInstance(sub, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.Try))

        self.assertEqual(mod.zenodo_datasbom_lsri_merkle_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(mod.zenodo_datasbom_lsri_merkle_gate_bps(False, 80, 80, 80, 80), -35000)
        self.assertEqual(mod.zenodo_datasbom_lsri_merkle_gate_bps(-1, 80, 80, 80, 80), -31000)
        self.assertEqual(mod.zenodo_datasbom_lsri_merkle_gate_bps(101, 80, 80, 80, 80), -31000)
        self.assertEqual(mod.zenodo_datasbom_lsri_merkle_gate_bps(59, 80, 80, 80, 80), -29000)
        self.assertEqual(mod.zenodo_datasbom_lsri_merkle_gate_bps(80, 80, 80, 80, 80), 19200)

    def test_02_rfc6962_merkle_and_ed25519_webcrypto_parity(self):
        res = mod.run_independent_referee_audit()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["merkle_root_sha256"], mod.EXPECTED_MERKLE_ROOT_HEX)
        self.assertEqual(res["ed25519_pubkey_hex"], mod.EXPECTED_ED25519_PUBKEY_HEX)
        self.assertEqual(res["ed25519_sig_hex"], mod.EXPECTED_ED25519_SIG_HEX)
        self.assertEqual(
            res["single_bit_root_hamming_leaves_0_to_7"],
            [122, 121, 125, 131, 132, 138, 118, 123],
        )
        self.assertEqual(res["exhaustive_single_byte_trials"], 2040)
        self.assertEqual(res["exhaustive_rejected"], 2040)
        self.assertEqual(res["exhaustive_localized_exact"], 2040)

    def test_03_dup_tail_oeis_candidate_and_a080791_identity(self):
        res = mod.run_independent_referee_audit()
        self.assertEqual(
            res["dup_tail_internal_calls_1_to_20"],
            [0, 1, 3, 3, 6, 6, 7, 7, 11, 11, 12, 12, 14, 14, 15, 15, 20, 20, 21, 21],
        )
        self.assertEqual(res["rfc6962_internal_calls_1_to_20"], list(range(20)))
        self.assertEqual(
            res["redundancy_overhead_a080791_1_to_20"],
            [0, 0, 1, 0, 2, 1, 1, 0, 3, 2, 2, 1, 2, 1, 1, 0, 4, 3, 3, 2],
        )
        for n in range(1, 257):
            d_n = mod.duplicate_tail_internal_calls(n)
            r_n = mod.rfc6962_odd_promotion_internal_calls(n)
            self.assertEqual(r_n, n - 1)
            self.assertEqual(d_n - r_n, mod.a080791_nonleading_binary_zeros(n - 1))

    def test_04_lean_file_theorems_and_zero_sorry(self):
        lean_path = REPO_ROOT / "formal" / "ZenodoDataSbomLsriMerkleTrust0.lean"
        text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("axiom ", text)
        for thm in (
            "merkle_tamper_changes_root",
            "merkle_localize_exact",
            "trust0_clean_accept",
            "trust0_forgery_reject",
            "trust0_leaf_tamper_reject",
            "trust0_accept_iff",
            "observed_thresholds_met",
            "dup_merkle_calls_1_to_20",
            "rfc6962_merkle_calls_and_a080791_diff_1_to_20",
            "rfc6962_step_conservation",
        ):
            self.assertIn(f"theorem {thm}", text)
            self.assertIn(f"#print axioms {thm}", text)


if __name__ == "__main__":
    unittest.main()
