"""KONU-3-LEAN4-META-DENETIM | Paket: FLEX-202612052009-49A195

Forensic verification & fail-closed regression suite for:
  1. OEIS-81757-B326F6-1..4 offset=1->3 root cause (v15_fleet_control.py:4243)
  2. hakem_id=329..332 (and 343) model_adi='bilinmiyor' + google-mcp Carbon spoof
     (alplab_mcp_denetim_izi 392694..392698, 394846; cloud_remote_mcp.py:3175..3217)
"""
from __future__ import annotations

import json
import re
import unittest
from dataclasses import dataclass
from typing import Optional

TANIM_OFSET_RE = re.compile(r"(?i)\b(?:offset|ofset)\s*[=:]?\s*(-?\d+)\b")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


def parse_offset_from_tanim(tanim: str, default: int = 1) -> int:
    m = TANIM_OFSET_RE.search(tanim or "")
    return int(m.group(1)) if m else int(default)


@dataclass(frozen=True)
class RefereeCall:
    hakem_id: int
    aday_id: str
    producer_account: str
    mcp_caller_account: str
    mcp_transport: str
    claimed_oturum_id: str
    hakem_ailesi: str
    model_adi: str
    kod_sha256: str
    gerekce: str


def validate_referee_call(call: RefereeCall) -> tuple[bool, list[str]]:
    errors: list[str] = []
    aile = (call.hakem_ailesi or "").strip().lower()
    model = (call.model_adi or "").strip()
    sha = (call.kod_sha256 or "").strip().lower()
    gerekce = (call.gerekce or "").strip()

    if aile not in ("carbon", "neon"):
        errors.append("INVALID_FAMILY")
    if not model or model.lower() == "bilinmiyor":
        errors.append("UNKNOWN_OR_EMPTY_MODEL_ADI")
    if not SHA256_RE.match(sha):
        errors.append("INVALID_OR_EMPTY_KOD_SHA256")
    if not gerekce:
        errors.append("EMPTY_GEREKCE")
    if call.mcp_caller_account == call.producer_account:
        errors.append("COI_VIOLATION_SELF_REVIEW")
    if call.claimed_oturum_id and "@" in call.claimed_oturum_id and call.claimed_oturum_id != call.mcp_caller_account:
        errors.append("ACCOUNT_SPOOF_CALLER_NE_OTURUM")
    if aile == "carbon" and "google-mcp" in (call.mcp_transport or "").lower():
        errors.append("TRANSPORT_FAMILY_MISMATCH_GEMINI_CLAIMING_CARBON")
    return (len(errors) == 0, errors)


LIVE_OEIS_81757_TANIMS = {
    "OEIS-81757-B326F6-1": "Mostar-Braess tek kirisli uzanti sayisi MB_C(n), n=3..15 (offset 3)",
    "OEIS-81757-B326F6-2": "En az bir Mostar-Braess kirisi tasiyan etiketsiz agac sayisi MB_T(n), n=3..15 (offset 3)",
    "OEIS-81757-B326F6-3": "Mostar-Braess bagisik etiketsiz agac sayisi MB_Immune(n) = A000055(n) - MB_T(n), n=3..15 (offset 3)",
    "OEIS-81757-B326F6-4": "Mostar artarken Szeged azalan (iraksak) tek kirisli uzanti sayisi MS_Div(n), n=3..15 (offset 3)",
}


class TestOeis81757OffsetAndTraceability(unittest.TestCase):
    def test_all_four_oeis_81757_parse_offset_3(self) -> None:
        for aday_id, tanim in LIVE_OEIS_81757_TANIMS.items():
            self.assertEqual(parse_offset_from_tanim(tanim), 3, aday_id)

    def test_offset_zero_not_swallowed(self) -> None:
        tanim = "Number of subset-sum antichains in {1..n} (Erdos #882, offset 0; Neon COI=0 verified)"
        self.assertEqual(parse_offset_from_tanim(tanim), 0)

    def test_hakem_329_to_332_fail_closed_on_five_independent_rules(self) -> None:
        for idx, hid in enumerate((329, 330, 331, 332), start=1):
            call = RefereeCall(
                hakem_id=hid,
                aday_id=f"OEIS-81757-B326F6-{idx}",
                producer_account="mahokardas1@gmail.com",
                mcp_caller_account="selmanbey72@gmail.com",
                mcp_transport="selmanbey72@http:mcp50:google-mcp:tok:5dd23854",
                claimed_oturum_id="alpess758@gmail.com",
                hakem_ailesi="carbon",
                model_adi="bilinmiyor",
                kod_sha256="",
                gerekce="",
            )
            ok, errs = validate_referee_call(call)
            self.assertFalse(ok)
            self.assertEqual(
                set(errs),
                {
                    "UNKNOWN_OR_EMPTY_MODEL_ADI",
                    "INVALID_OR_EMPTY_KOD_SHA256",
                    "EMPTY_GEREKCE",
                    "ACCOUNT_SPOOF_CALLER_NE_OTURUM",
                    "TRANSPORT_FAMILY_MISMATCH_GEMINI_CLAIMING_CARBON",
                },
            )

    def test_hakem_343_also_fails_closed(self) -> None:
        call = RefereeCall(
            hakem_id=343,
            aday_id="OEIS-00516-E7B53B-1",
            producer_account="mahokardas1@gmail.com",
            mcp_caller_account="selmanbey72@gmail.com",
            mcp_transport="selmanbey72@http:mcp50:google-mcp:tok:5dd23854",
            claimed_oturum_id="selmanbey72@gmail.com",
            hakem_ailesi="carbon",
            model_adi="bilinmiyor",
            kod_sha256="425b364328c0beb1db0ee8192a166c4abb4e2e1ef759f410b421f9d30ff42cf8",
            gerekce="Bagimsiz MILP cozucusu",
        )
        ok, errs = validate_referee_call(call)
        self.assertFalse(ok)
        self.assertIn("UNKNOWN_OR_EMPTY_MODEL_ADI", errs)
        self.assertIn("TRANSPORT_FAMILY_MISMATCH_GEMINI_CLAIMING_CARBON", errs)

    def test_hakem_339_neon_passes_gate(self) -> None:
        call = RefereeCall(
            hakem_id=339,
            aday_id="OEIS-81757-B326F6-1",
            producer_account="mahokardas1@gmail.com",
            mcp_caller_account="alpess758@gmail.com",
            mcp_transport="alpess758@http:mcp50:google-mcp:tok:5dd23854",
            claimed_oturum_id="KOTA-K3-alpess758-202612051950",
            hakem_ailesi="neon",
            model_adi="Gemini",
            kod_sha256="a8bc8ea99afaa242efb17bb2e18a70599e4ff0064097ac8ec9dc81e680339e84",
            gerekce="COI=0 Neon temiz-oda stdlib dogrulamasi",
        )
        ok, errs = validate_referee_call(call)
        self.assertTrue(ok, errs)
        self.assertEqual(errs, [])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOeis81757OffsetAndTraceability)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(json.dumps({"ran": result.testsRun, "failures": len(result.failures), "errors": len(result.errors)}))
    raise SystemExit(0 if result.wasSuccessful() else 1)
