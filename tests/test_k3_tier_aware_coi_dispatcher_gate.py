#!/usr/bin/env python3
"""Adversarial, counterexample, and Lean-Python parity tests for Tier-Aware COI Gate v2."""

from __future__ import annotations

import ast
import pathlib
import random
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.k3_tier_aware_coi_dispatcher_gate import (  # noqa: E402
    CandidateSpecV2,
    RefereeAttestationV2,
    TierCoiGateError,
    audit_dispatch_coi0,
    audit_dual_approval_v2,
    classify_model_family,
    live_pg17_audit_summary_20261205,
    pure_ast_coi_dual_referee_gate_bps,
    resolve_account_tier,
    resolve_actor_handle,
)

try:
    from tools.k3_oeis_referee_coi_integrity_auditor import (  # noqa: E402
        CandidateRecord as V1Candidate,
        RefereeRecord as V1Referee,
        audit_dual_approval as audit_v1,
    )
except ImportError:
    V1Candidate = None  # type: ignore[assignment,misc]
    V1Referee = None  # type: ignore[assignment,misc]
    audit_v1 = None  # type: ignore[assignment]

try:
    from tools.k3_oeis_coi_hardened_gate import (  # noqa: E402
        HardenedCandidateRecord as V1bCandidate,
        HardenedRefereeRecord as V1bReferee,
        audit_hardened_dual_approval as audit_v1b,
        extract_canonical_actor as extract_v1b_actor,
    )
except ImportError:
    V1bCandidate = None  # type: ignore[assignment,misc]
    V1bReferee = None  # type: ignore[assignment,misc]
    audit_v1b = None  # type: ignore[assignment]
    extract_v1b_actor = None  # type: ignore[assignment]

SHA_A = "0123456789abcdef" * 4
SHA_B = "fedcba9876543210" * 4


class TestK3TierAwareCoiDispatcherGate(unittest.TestCase):
    def test_01_pure_ast_zero_call_and_opsec_hygiene(self) -> None:
        self.assertEqual(pure_ast_coi_dual_referee_gate_bps.__code__.co_names, ())
        src_path = ROOT / "tools" / "k3_tier_aware_coi_dispatcher_gate.py"
        src = src_path.read_text(encoding="utf-8")
        tree = ast.parse(src)
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])
        self.assertNotIn(chr(36), src)
        forbidden_domain = chr(64) + "gmail" + ".com"
        self.assertNotIn(forbidden_domain, src.lower())
        fn_nodes = [
            n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name == "pure_ast_coi_dual_referee_gate_bps"
        ]
        self.assertEqual(len(fn_nodes), 1)
        self.assertEqual([n for n in ast.walk(fn_nodes[0]) if isinstance(n, (ast.Call, ast.Try))], [])
        self.assertEqual(pure_ast_coi_dual_referee_gate_bps(*(True,) * 10), 10000)
        self.assertEqual(pure_ast_coi_dual_referee_gate_bps(False, *(True,) * 9), 0)
        self.assertEqual(pure_ast_coi_dual_referee_gate_bps(1, *(True,) * 9), -35000)  # type: ignore[arg-type]

    def test_02_ce1_pro_tier_carbon_spoof_breaks_v1_and_v1b_closed_in_v2(self) -> None:
        if audit_v1 is not None:
            r1 = audit_v1(
                V1Candidate("OEIS-44035-AFF656-1", "hortazork", 1, 1),
                RefereeRecord := V1Referee(297, "carbon", "Gemini Carbon Independent Referee (taylanyaylan78)", "taylanyaylan78", 0, 0, "ONAY", "ok"),
                V1Referee(303, "neon", "Gemini Neon Independent Referee (parska97)", "parska97", 0, 0, "ONAY", "ok"),
            )
            _ = RefereeRecord
            self.assertEqual(r1["verdict"], "ACCEPT")
        if audit_v1b is not None:
            r1b = audit_v1b(
                V1bCandidate("OEIS-44035-AFF656-1", "hortazork", 1, 1, SHA_A),
                V1bReferee(297, "carbon", "Gemini Carbon Independent Referee (taylanyaylan78)", "FLEX-202612050724-DA5BA2", 0, 0, "ONAY", "ok", SHA_A),
                V1bReferee(303, "neon", "Gemini Neon Independent Referee (parska97)", "NEON-REF-BLG-7BA423A6-20261207", 0, 0, "ONAY", "ok", SHA_A),
            )
            self.assertEqual(r1b["verdict"], "ACCEPT")
        r2 = audit_dual_approval_v2(
            CandidateSpecV2("OEIS-44035-AFF656-1", "hortazork", 1, 1, SHA_A),
            RefereeAttestationV2(297, "carbon", "Gemini Carbon Independent Referee (taylanyaylan78)", "FLEX-202612050724-DA5BA2", 0, 0, "ONAY", "ok", SHA_A, SHA_A),
            RefereeAttestationV2(303, "neon", "Gemini Neon Independent Referee (parska97)", "NEON-REF-BLG-7BA423A6-20261207", 0, 0, "ONAY", "ok", SHA_A, SHA_A),
        )
        self.assertEqual(r2["verdict"], "REJECT")
        self.assertEqual(r2["gate_bps"], 0)
        self.assertIn("CARBON_TIER_CAPABILITY_SPOOF:taylanyaylan78:tier=aiPro:fam=carbon", r2["violations"])

    def test_03_ce2_missing_faruki985310_and_dorg5525_fixed(self) -> None:
        if extract_v1b_actor is not None:
            self.assertEqual(extract_v1b_actor("SAAT-faruki985310-202612052120", "Carbon"), "")
        self.assertEqual(resolve_actor_handle("SAAT-faruki985310-202612052120", "Carbon"), "faruki985310")
        self.assertEqual(resolve_account_tier("faruki985310"), "aiUltra")
        self.assertEqual(resolve_actor_handle("SAAT-dorg5525-202612052120", "Argon"), "dorg5525")
        self.assertEqual(resolve_account_tier("dorg5525"), "aiPro")
        res = audit_dual_approval_v2(
            CandidateSpecV2("OEIS-CLEAN-ULTRA", "mahokardas1", 3, 3, SHA_A),
            RefereeAttestationV2(501, "carbon", "Carbon (faruki985310)", "SAAT-faruki985310-202612052120", 0, 0, "ONAY", "Clean-room Carbon", SHA_B, SHA_A),
            RefereeAttestationV2(502, "neon", "Argon (dorg5525)", "SAAT-dorg5525-202612052120", 0, 0, "ONAY", "Clean-room Argon", SHA_A, SHA_A),
        )
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["gate_bps"], 10000)

    def test_04_ce3_http_transport_caller_spoof_rejected(self) -> None:
        res = audit_dual_approval_v2(
            CandidateSpecV2("OEIS-81757-B326F6-1", "mahokardas1", 3, 3, SHA_A),
            RefereeAttestationV2(
                329,
                "carbon",
                "Carbon",
                "alpess758",
                0,
                0,
                "ONAY",
                "Spoofed session",
                SHA_B,
                SHA_A,
                authenticated_caller="selmanbey72@http:mcp50:google-mcp:tok:5dd23854",
            ),
            RefereeAttestationV2(402, "neon", "Neon", "gugilokan7", 0, 0, "ONAY", "Valid Neon", SHA_A, SHA_A),
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("CARBON_CALLER_IDENTITY_SPOOF:auth=selmanbey72:decl=alpess758", res["violations"])

    def test_05_ce4_model_family_mismatch_rejected(self) -> None:
        self.assertEqual(classify_model_family("Gemini (fsporkulubu9)"), "neonModel")
        self.assertEqual(classify_model_family("Karbon Yuksek (fsporkulubu9)"), "carbonModel")
        res = audit_dual_approval_v2(
            CandidateSpecV2("OEIS-23443-F91B76-1", "mahmutmaho3169", 1, 1, SHA_A),
            RefereeAttestationV2(294, "carbon", "Neon High (fsporkulubu9)", "fsporkulubu9", 0, 0, "ONAY", "Wrong model", SHA_B, SHA_A),
            RefereeAttestationV2(264, "neon", "Gemini (mulayimabi98)", "mulayimabi98", 0, 0, "ONAY", "Valid", SHA_A, SHA_A),
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertTrue(any(v.startswith("CARBON_MODEL_FAMILY_MISMATCH:") for v in res["violations"]))

    def test_06_ce5_live_oeis_unverified_and_bool_int_rejected(self) -> None:
        res = audit_dual_approval_v2(
            CandidateSpecV2("OEIS-TRT-698B1522", "mahokardas1", 1, 1, SHA_A),
            RefereeAttestationV2(
                601, "carbon", "Claude", "fsporkulubu9", 0, 0, "ONAY", "Jan2026 only", SHA_B, SHA_A, live_oeis_verified=False
            ),
            RefereeAttestationV2(
                602, "neon", "Gemini", "gugilokan7", 0, 0, "ONAY", "Hit found", SHA_A, SHA_A, live_oeis_verified=True, live_oeis_matches=1
            ),
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("CARBON_LIVE_OEIS_UNVERIFIED", res["violations"])
        self.assertIn("NEON_LIVE_OEIS_COLLISION:1", res["violations"])
        with self.assertRaises(TierCoiGateError):
            audit_dual_approval_v2(
                CandidateSpecV2("OEIS-BOOL", "mahokardas1", True, 1, SHA_A),  # type: ignore[arg-type]
                RefereeAttestationV2(1, "carbon", "Carbon", "fsporkulubu9", 0, 0, "ONAY", "ok", SHA_B, SHA_A),
                RefereeAttestationV2(2, "neon", "Neon", "gugilokan7", 0, 0, "ONAY", "ok", SHA_A, SHA_A),
            )

    def test_07_dispatcher_coi0_gate_flex_b02f79(self) -> None:
        self.assertEqual(audit_dispatch_coi0("mahokardas1", "mahokardas1", "neon")["verdict"], "REJECT")
        self.assertEqual(audit_dispatch_coi0("mahokardas1", "taylanyaylan78", "carbon")["verdict"], "REJECT")
        self.assertEqual(audit_dispatch_coi0("mahokardas1", "alp7683210", "neon")["verdict"], "REJECT")
        self.assertEqual(audit_dispatch_coi0("mahokardas1", "fsporkulubu9", "carbon", account_active=False)["verdict"], "REJECT")
        ok_c = audit_dispatch_coi0("mahokardas1", "fsporkulubu9", "carbon")
        ok_n = audit_dispatch_coi0("mahokardas1", "taylanyaylan78", "neon")
        self.assertEqual(ok_c["verdict"], "ACCEPT")
        self.assertEqual(ok_n["verdict"], "ACCEPT")

    def test_08_lean_v2_python_differential_parity_1000_trials(self) -> None:
        rng = random.Random(20261205)
        slots = ["fsporkulubu9", "alpess758", "taylanyaylan78", "selmanbey72", "mahokardas1", "alp7683210"]
        models = ["Carbon", "Neon", "bilinmiyor"]
        for idx in range(1000):
            prod = rng.choice(slots)
            c_decl = rng.choice(slots)
            n_decl = rng.choice(slots)
            c_auth = c_decl if rng.random() < 0.8 else rng.choice(slots)
            n_auth = n_decl if rng.random() < 0.8 else rng.choice(slots)
            s_off = rng.choice([1, 3])
            d_off = rng.choice([1, 3])
            c_mod = rng.choice(models)
            n_mod = rng.choice(models)
            c_live = rng.choice([True, False])
            n_live = rng.choice([True, False])
            c_sha = SHA_A if rng.random() < 0.85 else "bad"
            n_sha = SHA_A if rng.random() < 0.85 else "bad"

            py_res = audit_dual_approval_v2(
                CandidateSpecV2(f"FZ-{idx}", prod, s_off, d_off, SHA_A),
                RefereeAttestationV2(
                    1, "carbon", c_mod, c_decl, 0, 0, "ONAY", "r", c_sha, SHA_A,
                    authenticated_caller=c_auth, live_oeis_verified=c_live, live_oeis_matches=0,
                ),
                RefereeAttestationV2(
                    2, "neon", n_mod, n_decl, 0, 0, "ONAY", "r", n_sha, SHA_A,
                    authenticated_caller=n_auth, live_oeis_verified=n_live, live_oeis_matches=0,
                ),
            )
            lean_ref_expected = (
                s_off == d_off
                and prod != c_decl
                and prod != n_decl
                and c_decl != n_decl
                and c_auth == c_decl
                and n_auth == n_decl
                and resolve_account_tier(c_decl) in ("aiUltra", "claudeCarbon")
                and resolve_account_tier(n_decl) in ("aiUltra", "aiPro")
                and c_mod == "Carbon"
                and n_mod == "Neon"
                and c_live
                and n_live
                and c_sha == SHA_A
                and n_sha == SHA_A
            )
            self.assertEqual(py_res["verdict"] == "ACCEPT", lean_ref_expected)

    def test_09_live_pg17_summary_counts(self) -> None:
        summary = live_pg17_audit_summary_20261205()
        self.assertEqual(summary["pg17_total_candidates"], 613)
        self.assertEqual(summary["ikili_onayli_ai_pro_tier_spoofed"], 24)
        self.assertEqual(summary["carbon_onay_ai_pro_tier_spoofed"], 16)
        self.assertEqual(summary["counterexample_ce1_trt_eb3344d7"]["verdict"], "REJECT")
        self.assertEqual(summary["counterexample_ce3_http_caller_spoof"]["verdict"], "REJECT")


if __name__ == "__main__":
    unittest.main()
