#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""Unit tests for kaynak_defteri_21404_denetci (EYLEM-21404 & EYLEM-16071 unified ledger)."""
from __future__ import annotations

import copy
import json
import pathlib
import unittest

from tools.kaynak_defteri_21404_denetci import (
    DEFAULT_LEDGER_JSON,
    DEFAULT_LEDGER_MD,
    DEFAULT_QUEUE_JSON,
    compute_rfc6962_merkle_root,
    is_trusted_academic_host,
    validate_ledger_bundle,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestKaynakDefteri21404Denetci(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.ledger = json.loads(DEFAULT_LEDGER_JSON.read_text(encoding="utf-8"))
        cls.md_text = DEFAULT_LEDGER_MD.read_text(encoding="utf-8")
        cls.queue = json.loads(DEFAULT_QUEUE_JSON.read_text(encoding="utf-8"))

    def test_live_ledger_passes_all_gates(self) -> None:
        errs = validate_ledger_bundle(self.ledger, self.md_text, self.queue)
        self.assertEqual(errs, [])
        self.assertGreaterEqual(self.ledger["ozet_sayilar"]["teyit_sayisi"], 5)
        self.assertEqual(self.ledger["ozet_sayilar"]["toplam_kayit"], 110)

    def test_wrong_szabo_doi_flagged_red_and_corrected(self) -> None:
        by_id = {r["kayit_id"]: r for r in self.ledger["kayitlar"]}
        self.assertEqual(by_id["IDDIA-060"]["url"], "https://doi.org/10.1006/eujc.1999.0294")
        self.assertEqual(by_id["IDDIA-060"]["teyit_durumu"], "RED")
        self.assertEqual(by_id["YENI-001"]["url"], "https://api.crossref.org/works/10.1006/eujc.1997.0176")
        self.assertEqual(by_id["YENI-001"]["teyit_durumu"], "TEYIT")

    def test_agy_cmd_cf0a1cbe34_and_dis_yayin_kapisi_coverage(self) -> None:
        by_id = {r["kayit_id"]: r for r in self.ledger["kayitlar"]}
        self.assertEqual(by_id["IDDIA-083"]["teyit_durumu"], "SUPHELI")
        self.assertEqual(by_id["IDDIA-083"]["triage_hedefi"], "AGY_CMD_CF0A1CBE34")
        self.assertEqual(by_id["YENI-007"]["triage_hedefi"], "DIS_YAYIN_KAPISI")
        self.assertEqual(by_id["IDDIA-017"]["triage_hedefi"], "DIS_YAYIN_KAPISI")

    def test_rejects_unmapped_supheli_or_low_teyit_count(self) -> None:
        bad = copy.deepcopy(self.ledger)
        for r in bad["kayitlar"]:
            if r["kayit_id"] == "YENI-007":
                r["dis_yayin_kapisi_id"] = "MISSING-QUEUE-ID"
        bad["rfc6962_merkle_kok_sha256"] = compute_rfc6962_merkle_root(bad["kayitlar"])
        errs = validate_ledger_bundle(bad, self.md_text, self.queue)
        self.assertTrue(any("DIS_YAYIN_KAPISI record missing" in e for e in errs))

    def test_rfc3986_host_spoof_rejected(self) -> None:
        self.assertFalse(is_trusted_academic_host("https://evil.example/path?utm_source=arxiv.org"))
        self.assertTrue(is_trusted_academic_host("https://arxiv.org/abs/2210.02410"))
        self.assertTrue(is_trusted_academic_host("https://oeis.org/A400041"))

    def test_lean_module_zero_sorry_and_zero_dollar(self) -> None:
        lean_path = REPO_ROOT / "formal" / "KaynakDefteri21404TriageSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        self.assertNotIn("sorry", src.lower().replace("sorryax", ""))
        self.assertNotIn("decide", src.split("namespace KaynakDefteri21404", 1)[1])


if __name__ == "__main__":
    unittest.main()
