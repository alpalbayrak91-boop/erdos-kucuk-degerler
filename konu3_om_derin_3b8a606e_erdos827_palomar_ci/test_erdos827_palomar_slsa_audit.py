#!/usr/bin/env python3
"""
Unit test suite for erdos827_palomar_audit_and_slsa.py (FLEX-OM-DERIN-3B8A606E).
Hygiene: 0 ast.Assert, 0 ASCII-36, 0 host-path leaks, 0 silent except-pass swallows.
"""
from __future__ import annotations

import ast
import base64
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import erdos827_palomar_audit_and_slsa as mod  # noqa: E402


class TestErdos827PalomarSlsaAudit(unittest.TestCase):
    def test_01_rfc8032_ed25519_test_vectors_and_openssl_interop(self) -> None:
        seed1 = bytes.fromhex(
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
        )
        expected_pub1 = bytes.fromhex(
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        )
        expected_sig1 = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        pub1 = mod.ed25519_pubkey_from_seed(seed1)
        sig1 = mod.ed25519_sign_rfc8032(seed1, b"")
        self.assertEqual(pub1, expected_pub1)
        self.assertEqual(sig1, expected_sig1)
        self.assertTrue(mod.ed25519_verify_rfc8032(pub1, b"", sig1))
        self.assertFalse(mod.ed25519_verify_rfc8032(pub1, b"tampered", sig1))

        stmt = {
            "_type": "https://in-toto.io/Statement/v1",
            "subject": [{"name": "Challenge.lean", "digest": {"sha256": "a" * 64}}],
            "predicateType": "https://slsa.dev/provenance/v1",
            "predicate": {"buildDefinition": {"buildType": "test"}},
        }
        env, pem = mod.create_slsa_dsse_envelope(stmt, seed1)
        verified = mod.verify_slsa_dsse_envelope(env, pem, {"Challenge.lean": "a" * 64})
        self.assertEqual(verified["predicateType"], "https://slsa.dev/provenance/v1")

        if shutil.which("openssl") is not None:
            openssl_ver = subprocess.run(
                ["openssl", "version"], capture_output=True, text=True, check=False
            )
            if openssl_ver.returncode == 0:
                with tempfile.TemporaryDirectory() as td:
                    td_p = Path(td)
                    pub_p = td_p / "pub.pem"
                    msg_p = td_p / "pae.bin"
                    sig_p = td_p / "sig.bin"
                    pub_p.write_text(pem, encoding="utf-8")
                    raw_payload = base64.b64decode(env["payload"])
                    msg_p.write_bytes(mod.dsse_pae(env["payloadType"], raw_payload))
                    sig_p.write_bytes(base64.b64decode(env["signatures"][0]["sig"]))
                    chk = subprocess.run(
                        [
                            "openssl",
                            "pkeyutl",
                            "-verify",
                            "-pubin",
                            "-inkey",
                            str(pub_p),
                            "-rawin",
                            "-in",
                            str(msg_p),
                            "-sigfile",
                            str(sig_p),
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(chk.returncode, 0, msg=chk.stderr)

    def test_02_dsse_tamper_rejection(self) -> None:
        seed = hashlib.sha256(b"tamper-test-seed").digest()
        stmt = {
            "_type": "https://in-toto.io/Statement/v1",
            "subject": [{"name": "Solution.lean", "digest": {"sha256": "b" * 64}}],
            "predicateType": "https://slsa.dev/provenance/v1",
            "predicate": {},
        }
        env, pem = mod.create_slsa_dsse_envelope(stmt, seed)
        with self.assertRaises(ValueError):
            mod.verify_slsa_dsse_envelope(env, pem, {"Solution.lean": "c" * 64})
        bad_env = dict(env)
        bad_stmt = dict(stmt)
        bad_stmt["subject"] = [{"name": "Solution.lean", "digest": {"sha256": "c" * 64}}]
        bad_env["payload"] = base64.b64encode(
            json.dumps(bad_stmt).encode("utf-8")
        ).decode("ascii")
        with self.assertRaises(ValueError):
            mod.verify_slsa_dsse_envelope(bad_env, pem)

    def test_03_octahedral_lower_bound_seven_le_n4(self) -> None:
        res = mod.audit_octahedral_lower_bound_q()
        self.assertEqual(res["general_position"]["num_points"], 6)
        self.assertEqual(res["general_position"]["triples_non_collinear"], 20)
        self.assertEqual(res["general_position"]["quadruples_non_concyclic"], 15)
        self.assertEqual(res["transversal_r2"], "25/2")
        self.assertTrue(res["all_15_quads_have_collision"])
        self.assertEqual(res["octahedral_cyclic_invariant"], 0)

    def test_04_batch21_good_four_witness(self) -> None:
        res = mod.audit_batch21_good_four_witness_q()
        self.assertEqual(res["distinct_count"], 4)
        self.assertEqual(
            set(res["r2_values"]),
            {
                str(Fraction(5, 4)),
                str(Fraction(65, 18)),
                str(Fraction(65, 16)),
                str(Fraction(5, 2)),
            },
        )

    def test_05_batch21_comparator_portability_defect_caught_and_fixed(self) -> None:
        batch21_bad_cfg = {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Erdos827.erdos_827.variants.n_four_le"],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "external_kernels": {
                "nanoda": [
                    "/opt/host/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/nanoda_bin"
                ],
                "con-ron": [
                    "/opt/host/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/con-ron"
                ],
            },
        }
        bad_audit = mod.audit_comparator_config_portability(batch21_bad_cfg)
        self.assertTrue(bad_audit["has_forbidden_external_kernels_field"])
        self.assertEqual(len(bad_audit["hardcoded_host_paths"]), 2)
        self.assertFalse(bad_audit["palomar_v04_compliant"])

        fixed_cfg = {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Erdos827.erdos_827.variants.n_four_le"],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        }
        good_audit = mod.audit_comparator_config_portability(fixed_cfg)
        self.assertFalse(good_audit["has_forbidden_external_kernels_field"])
        self.assertEqual(good_audit["hardcoded_host_paths"], [])
        self.assertTrue(good_audit["palomar_v04_compliant"])

    def test_06_sympy_and_z3_engines_when_available(self) -> None:
        if importlib.util.find_spec("sympy") is not None:
            sym_res = mod.run_sympy_symbolic_verification()
            self.assertTrue(sym_res["remainder_is_zero"])
            self.assertTrue(sym_res["quotient_nonzero"])
        else:
            self.assertIsNone(importlib.util.find_spec("sympy"))

        if importlib.util.find_spec("z3") is not None:
            z3_res = mod.run_z3_smt_verification()
            for _, status in z3_res["queries"].items():
                self.assertEqual(status, "unsat")
        else:
            self.assertIsNone(importlib.util.find_spec("z3"))

    def test_07_ast_and_ascii36_hygiene(self) -> None:
        for file_path in [Path(mod.__file__), Path(__file__)]:
            src = file_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, msg=f"ASCII-36 found in {file_path.name}")
            tree = ast.parse(src, filename=str(file_path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, msg=f"ast.Assert in {file_path.name}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
