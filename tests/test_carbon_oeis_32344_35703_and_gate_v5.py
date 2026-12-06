#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit & adversarial regression suite for tools/carbon_oeis_32344_35703_and_gate_v5.py.

Zero ast.Assert, zero ASCII-36, standalone-closed (stdlib only).
"""

from __future__ import annotations

import ast
import hashlib
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.carbon_oeis_32344_35703_and_gate_v5 import (  # noqa: E402
    CLAIMED_FAN_F_ASM_1_20,
    CLAIMED_HARMONIC_RANDIC_3_16,
    CLAIMED_WHEEL_D_ASM_3_22,
    AncestorCandidateRecordV5,
    HardenedCandidateRecordV5,
    HardenedGateV5Error,
    HardenedRefereeRecordV5,
    audit_hardened_dual_approval_v5,
    build_cleanroom_audit_summary,
    canonical_terms_sha256,
    compute_harmonic_randic_chord_counts,
    extract_domain_min_n,
    fan_closed_form_orbits,
    fan_dhar_bruteforce_orbits,
    fan_kirchhoff_and_palindromic_dp,
    verify_live_oeis_json_api,
    wheel_closed_form_orbits,
    wheel_dhar_bruteforce_orbits,
)

FAN_SHA = "25b54ad746d6845382486f6c583f53d5ef05153b4eea63c4acd5869a664cf9fc"
WHEEL_SHA = "c95e2c1db4b23c2334c820becf7e9fbc87a763d978a1e6374fae0c94dc12c8f4"


class TestCarbonOeis32344AndGateV5(unittest.TestCase):
    def test_fan_sandpile_three_independent_engines_and_sha256(self) -> None:
        closed = [fan_closed_form_orbits(n) for n in range(1, 21)]
        self.assertEqual(tuple(closed), CLAIMED_FAN_F_ASM_1_20)
        _, sha = canonical_terms_sha256(closed)
        self.assertEqual(sha, FAN_SHA)
        for n in range(1, 9):
            t_bf, fix_bf, orb_bf = fan_dhar_bruteforce_orbits(n)
            t_dp, fix_dp, orb_dp = fan_kirchhoff_and_palindromic_dp(n)
            self.assertEqual((t_bf, fix_bf, orb_bf), (t_dp, fix_dp, orb_dp))
            self.assertEqual(orb_bf, closed[n - 1])
        for n in range(9, 21):
            _, _, orb_dp = fan_kirchhoff_and_palindromic_dp(n)
            self.assertEqual(orb_dp, closed[n - 1])

    def test_wheel_sandpile_dhar_vs_burnside_and_sha256(self) -> None:
        closed = [wheel_closed_form_orbits(n) for n in range(3, 23)]
        self.assertEqual(tuple(closed), CLAIMED_WHEEL_D_ASM_3_22)
        _, sha = canonical_terms_sha256(closed)
        self.assertEqual(sha, WHEEL_SHA)
        for n in range(3, 9):
            _, orb_bf = wheel_dhar_bruteforce_orbits(n)
            self.assertEqual(orb_bf, closed[n - 3])

    def test_harmonic_randic_exact_symbolic_ring_closure_slice(self) -> None:
        computed = compute_harmonic_randic_chord_counts(max_n=12)
        for cand_id, expected in CLAIMED_HARMONIC_RANDIC_3_16.items():
            self.assertEqual(computed[cand_id], list(expected[:10]))

    def test_c7_c8_c9_real_world_oeis_32344_8608d8_2_echo_clone_blocked(self) -> None:
        prior = [
            AncestorCandidateRecordV5(
                candidate_id="OEIS-23443-F91B76-2",
                producer_account="mahmutmaho3169@gmail.com",
                terms_sha256=FAN_SHA,
                status="IKILI_ONAYLI",
                created_order=100,
            )
        ]
        clone_cand = HardenedCandidateRecordV5(
            candidate_id="OEIS-32344-8608D8-2",
            producer_account="alpeinstein2018@gmail.com",
            stored_offset=1,
            declared_offset=1,
            terms_sha256=FAN_SHA,
            title="[COI=0 Bagimsiz Hakem Onayi] IS-K10-SANDPILE-CHIRAL-ORBITS-20261205",
            description="Number of Z_2-orbits of recurrent configurations of the Abelian sandpile model on the fan graph F_n (n>=1) with apex sink",
            source_package="SAAT-alpeinstein2-202612051615-SANDPILE-COI0",
            created_order=200,
        )
        res = audit_hardened_dual_approval_v5(
            clone_cand,
            HardenedRefereeRecordV5(
                701, "carbon", "Carbon High (mahmutmaho3169)", "mahmutmaho3169@gmail.com",
                0, 0, "ONAY", "Verified", FAN_SHA, True, 0,
            ),
            HardenedRefereeRecordV5(
                702, "neon", "Gemini Neon (gugilokan7)", "gugilokan7@gmail.com",
                0, 0, "ONAY", "Verified", FAN_SHA, True, 0,
            ),
            prior_ledger=prior,
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("LINEAGE_COI1_CARBON:mahmutmaho3169", res["violations"])
        self.assertIn("DUPLICATE_SHADOW_CANDIDATE:primary=OEIS-23443-F91B76-2:clone=OEIS-32344-8608D8-2", res["violations"])
        self.assertIn("ALREADY_TERMINAL_CANONICAL_SHA256:OEIS-23443-F91B76-2:IKILI_ONAYLI", res["violations"])
        self.assertIn("REFEREE_ECHO_SPAWNED_CANDIDATE:OEIS-32344-8608D8-2", res["violations"])

    def test_c10_implicit_domain_min_n_offset_drift_blocked(self) -> None:
        self.assertEqual(
            extract_domain_min_n("Unlabeled trees on n>=3 vertices admitting an exact Harmonic-neutral single chord"),
            3,
        )
        self.assertEqual(
            extract_domain_min_n("Number of D_n-orbits on the wheel graph W_n (n>=3) with hub sink"),
            3,
        )
        cand = HardenedCandidateRecordV5(
            candidate_id="OEIS-WHEEL-OFFSET-DRIFT",
            producer_account="mahokardas1@gmail.com",
            stored_offset=1,
            declared_offset=1,
            terms_sha256=WHEEL_SHA,
            title="Primary wheel sandpile discovery",
            description="Number of D_n-orbits of recurrent configurations on the wheel graph W_n (n>=3) with hub sink",
            source_package="FLEX-PRIMARY-01",
            created_order=10,
        )
        res = audit_hardened_dual_approval_v5(
            cand,
            HardenedRefereeRecordV5(
                801, "carbon", "Carbon High (fsporkulubu9)", "fsporkulubu9@gmail.com",
                0, 0, "ONAY", "Verified", WHEEL_SHA, True, 0,
            ),
            HardenedRefereeRecordV5(
                802, "neon", "Gemini Pro (mulayimabi98)", "mulayimabi98@gmail.com",
                0, 0, "ONAY", "Verified", WHEEL_SHA, True, 0,
            ),
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("IMPLICIT_DOMAIN_MIN_N_OFFSET_DRIFT:stored=1:domain_min_n=3", res["violations"])

    def test_valid_primary_candidate_with_consistent_offset_accepts(self) -> None:
        cand = HardenedCandidateRecordV5(
            candidate_id="OEIS-23443-F91B76-2",
            producer_account="mahmutmaho3169@gmail.com",
            stored_offset=1,
            declared_offset=1,
            terms_sha256=FAN_SHA,
            title="Primary fan sandpile discovery",
            description="Number of reversal Z_2-orbits of recurrent configurations on F_n for n >= 1",
            source_package="FLEX-202612050312-159A1A",
            created_order=100,
        )
        res = audit_hardened_dual_approval_v5(
            cand,
            HardenedRefereeRecordV5(
                295, "carbon", "Carbon High (fsporkulubu9, producer: mahmutmaho3169)", "fsporkulubu9@gmail.com",
                0, 0, "ONAY", "Clean-room verified", FAN_SHA, True, 0,
            ),
            HardenedRefereeRecordV5(
                263, "neon", "Gemini Pro (mulayimabi98, yazar: mahmutmaho3169)", "mulayimabi98@gmail.com",
                0, 0, "ONAY", "Clean-room verified", FAN_SHA, True, 0,
            ),
        )
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["gate_bps"], 10000)

    def test_live_oeis_json_api_fail_closed_modes(self) -> None:
        terms = list(CLAIMED_FAN_F_ASM_1_20[:10])
        r_403 = verify_live_oeis_json_api(terms, fetcher=lambda _u, _t: (403, "text/html", "<html>Forbidden</html>"))
        self.assertFalse(r_403["dogrulandi"])
        self.assertIsNone(r_403["eslesme_sayisi"])
        self.assertEqual(r_403["neden"], "CANLI_OEIS_HTTP_HATASI")

        r_html = verify_live_oeis_json_api(terms, fetcher=lambda _u, _t: (200, "text/html", "<html>Challenge</html>"))
        self.assertFalse(r_html["dogrulandi"])
        self.assertEqual(r_html["neden"], "CANLI_OEIS_CONTENT_TYPE_HATASI")

        r_bad = verify_live_oeis_json_api(terms, fetcher=lambda _u, _t: (200, "application/json", "{not-json"))
        self.assertFalse(r_bad["dogrulandi"])
        self.assertEqual(r_bad["neden"], "CANLI_OEIS_JSON_HATASI")

        r_clean = verify_live_oeis_json_api(terms, fetcher=lambda _u, _t: (200, "application/json", '{"count": 0, "results": null}'))
        self.assertTrue(r_clean["dogrulandi"])
        self.assertTrue(r_clean["temiz"])
        self.assertEqual(r_clean["eslesme_sayisi"], 0)

    def test_static_hygiene_zero_assert_zero_ascii36_and_summary(self) -> None:
        with self.assertRaises(HardenedGateV5Error):
            canonical_terms_sha256([True])  # type: ignore[list-item]
        for rel in (
            "tools/carbon_oeis_32344_35703_and_gate_v5.py",
            "tests/test_carbon_oeis_32344_35703_and_gate_v5.py",
        ):
            src = (ROOT / rel).read_text(encoding="utf-8")
            tree = ast.parse(src)
            self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])
            self.assertNotIn(chr(36), src)
            self.assertEqual(len(hashlib.sha256(src.encode("utf-8")).hexdigest()), 64)
        summary = build_cleanroom_audit_summary()
        self.assertEqual(summary["fan_f_asm_sha256"], FAN_SHA)
        self.assertEqual(summary["wheel_d_asm_sha256"], WHEEL_SHA)


if __name__ == "__main__":
    unittest.main()
