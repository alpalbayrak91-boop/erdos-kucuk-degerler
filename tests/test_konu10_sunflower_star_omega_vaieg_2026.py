# SPDX-License-Identifier: MIT
"""Unit tests for OMEGA-LEAN + ProofGate/VAIEG + CHRONO-HYPERMEM 2026 Sunflower suite."""

from __future__ import annotations

import json
import unittest
from pathlib import Path


from tools import konu10_sunflower_star_omega_vaieg_2026 as _TOOL_MOD


def _load_tool_module():
    repo_root = Path(__file__).resolve().parents[1]
    return _TOOL_MOD, repo_root


class TestKonu10SunflowerStarOmegaVaieg2026(unittest.TestCase):
    def test_rfc8032_ed25519_and_tamper_rejection(self) -> None:
        mod, _ = _load_tool_module()
        self.assertTrue(mod.verify_rfc8032_test_vector_1())
        pub = mod.ed25519_public_key(mod.VAIEG_DOMAIN_SEED)
        msg = b"konu10-sunflower-2026"
        sig = mod.ed25519_sign(mod.VAIEG_DOMAIN_SEED, msg)
        self.assertTrue(mod.ed25519_verify(pub, msg, sig))
        self.assertFalse(mod.ed25519_verify(pub, msg + b"x", sig))
        bad_sig = bytes([sig[0] ^ 1]) + sig[1:]
        self.assertFalse(mod.ed25519_verify(pub, msg, bad_sig))

    def test_chrono_hypermem_bitemporal_retraction_quarantine(self) -> None:
        mod, _ = _load_tool_module()
        retracted = next(
            r for r in mod.CORPUS_2026 if r["record_id"] == "ZENODO-18260198-RETRACTED-V1"
        )
        # Active during pre-retraction window on 2026-01-15 12:00 UTC
        self.assertTrue(mod.chrono_query_active(retracted, 1768478400, 1768478400))
        # Quarantined at and after retraction tx timestamp 1768497423
        self.assertFalse(mod.chrono_query_active(retracted, 1768497423, 1768497423))
        self.assertFalse(mod.chrono_query_active(retracted, 1797035700, 1797035700))

    def test_dual_engine_exact_s1_and_triple_plateau(self) -> None:
        mod, _ = _load_tool_module()
        duality = mod.enumerate_s1_via_triangle_free_duality(max_l=3)
        self.assertEqual([duality[i][0] for i in range(4)], [2, 5, 13, 28])
        direct2 = mod.enumerate_s1_direct_hypergraphs(2)
        direct3 = mod.enumerate_s1_direct_hypergraphs(3)
        self.assertEqual(duality[2], direct2)
        self.assertEqual(duality[3], direct3)
        # Near-extremal m = 2l + 1 uniqueness for l = 3 (> 2) vs C_5 exception at l = 2
        self.assertEqual(dict(direct2[1])[5], 2)
        self.assertEqual(dict(direct3[1])[7], 1)
        # Triple plateau 8, 8, 8 at l = 4, 5, 6 and l + 2 closed form for l >= 6
        w_seq = mod.VERIFIED_W2L_TRIPLE_PLATEAU_L1_TO_12
        self.assertEqual(w_seq[3:6], (8, 8, 8))
        for l_val in range(6, 13):
            self.assertEqual(w_seq[l_val - 1], mod.closed_form_w2l_for_l_ge_6(l_val))

    def test_lean_static_gate_and_persisted_signed_report(self) -> None:
        mod, repo_root = _load_tool_module()
        lean_text = (repo_root / mod.LEAN_REL_PATH).read_text(encoding="utf-8")
        audit = mod.audit_lean_source_static(lean_text)
        self.assertTrue(audit["auto_implicit_false"])
        self.assertEqual(audit["sorry_count"], 0)
        self.assertEqual(audit["native_decide_count"], 0)
        self.assertEqual(audit["decide_count"], 0)
        self.assertEqual(audit["custom_axiom_count"], 0)
        self.assertEqual(audit["theorem_count"], 27)
        self.assertTrue(audit["full_axiom_print_coverage"])

        report_path = repo_root / mod.REPORT_REL_PATH
        self.assertTrue(report_path.is_file())
        persisted = json.loads(report_path.read_text(encoding="utf-8"))
        self.assertEqual(persisted["verification_status"], "VERIFIED_TRUST0_ZERO_AXIOM")
        pub = bytes.fromhex(persisted["vaieg_attestation"]["public_key_hex"])
        sig = bytes.fromhex(persisted["vaieg_attestation"]["signature_hex"])
        payload = mod.jcs_canonical_bytes(persisted["report"])
        self.assertTrue(mod.ed25519_verify(pub, payload, sig))
        self.assertEqual(
            persisted["report"]["kernel_checker_metrics"]["exit_code"], 0
        )
        self.assertTrue(
            persisted["report"]["kernel_checker_metrics"]["zero_axioms_all_declarations"]
        )


if __name__ == "__main__":
    unittest.main()
