#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Birim Testleri: STRAT-67891C7C38 — dogrulanmis_kaynak_linkleri_v1.json
Kural: Yalniz USD ifadesi kullanilir, sifir para sembolu (chr(36) == 0).
"""

from __future__ import annotations

import hashlib
import json
import sys
import unittest
from pathlib import Path

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(WORKSPACE_ROOT))

from tools.build_dogrulanmis_kaynak_linkleri_v1 import (
    FORBIDDEN_CURRENCY_CODEPOINTS,
    OUTPUT_MAIN_PATH,
    OUTPUT_SHA256_PATH,
    OUTPUT_VERI_PATH,
    build_dogrulanmis_kaynak_linkleri_v1,
)


class TestDogrulanmisKaynakLinkleriV1(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.build_meta = build_dogrulanmis_kaynak_linkleri_v1()
        cls.raw_text = OUTPUT_MAIN_PATH.read_text(encoding="utf-8")
        cls.data = json.loads(cls.raw_text)

    def test_01_physical_files_and_sha256_match(self) -> None:
        self.assertTrue(OUTPUT_MAIN_PATH.exists(), "Ortak Merkez ana JSON dosyasi mevcut olmali")
        self.assertTrue(OUTPUT_VERI_PATH.exists(), "veri/ altindaki yedek JSON dosyasi mevcut olmali")
        self.assertTrue(OUTPUT_SHA256_PATH.exists(), "SHA256 yan dosyasi mevcut olmali")

        actual_sha256 = hashlib.sha256(OUTPUT_MAIN_PATH.read_bytes()).hexdigest()
        veri_sha256 = hashlib.sha256(OUTPUT_VERI_PATH.read_bytes()).hexdigest()
        self.assertEqual(len(actual_sha256), 64)
        self.assertEqual(actual_sha256, veri_sha256)
        self.assertEqual(actual_sha256, self.build_meta["sha256"])
        self.assertEqual(
            actual_sha256,
            "a75fb0552a440c855532041f270a5df93a88479ad81b8f9f0f448688ec295429",
        )
        self.assertIn(actual_sha256, OUTPUT_SHA256_PATH.read_text(encoding="utf-8"))

    def test_02_four_core_categories_populated(self) -> None:
        kat = self.data["kategori_listeleri"]
        self.assertEqual(len(kat["arxiv"]), 13)
        self.assertEqual(len(kat["lean_mathlib"]), 9)
        self.assertEqual(len(kat["erdos_problems"]), 12)
        self.assertEqual(len(kat["oeis"]), 9)
        self.assertEqual(self.data["ozet_istatistikler"]["toplam_dogrulanmis_kaynak_sayisi"], 85)
        self.assertEqual(self.data["ozet_istatistikler"]["cekirdek_4_kategori_toplami"], 43)

    def test_03_every_source_has_url_date_and_1line_author_title_note(self) -> None:
        sources = self.data["dogrulanmis_kaynaklar"]
        self.assertEqual(len(sources), 85)
        for src in sources:
            self.assertTrue(src["url"].startswith("https://"), f"HTTPS olmayan URL: {src['url']}")
            self.assertTrue(src["erisim_tarihi"].endswith("Z"), f"UTC olmayan tarih: {src['erisim_tarihi']}")
            self.assertEqual(src["http_durum_kodu"], 200)
            self.assertTrue(len(src["baslik"]) >= 3)
            self.assertTrue(len(src["yazar_veya_kurum"]) >= 3)
            note = src["dogrulama_notu_1satir"]
            self.assertNotIn("\n", note, "1 satir dogrulama notunda satir sonu olmamali")
            self.assertIn("Baslik", note)
            self.assertIn("yazar/kurum", note)
            self.assertEqual(len(src["icerik_sha256"]), 64)

    def test_04_dead_and_wrong_links_marked_with_official_alternatives(self) -> None:
        dead_links = self.data["olu_ve_yanlis_linkler"]
        self.assertEqual(len(dead_links), 12)
        red_ids = {item["red_id"] for item in dead_links}
        for i in range(1, 13):
            self.assertIn(f"RED-{i:03d}", red_ids)
        for item in dead_links:
            self.assertTrue(len(item["hatali_veya_olu_url"]) > 5)
            self.assertTrue(
                item["alternatif_resmi_kaynak"].startswith("https://"),
                f"Alternatif resmi kaynak HTTPS olmali: {item}",
            )
            self.assertNotIn("\n", item["dogrulama_notu_1satir"])

    def test_05_eylem_closure_and_zero_currency_symbols(self) -> None:
        self.assertEqual(self.data["kapatilan_eylem_idler"], [21404, 16071])
        self.assertEqual(self.data["eylem_kapanis_durumu"]["21404"]["durum"], "KANITLI")
        self.assertEqual(self.data["eylem_kapanis_durumu"]["21404"]["tekrar_sayisi"], 1)
        self.assertEqual(self.data["eylem_kapanis_durumu"]["16071"]["durum"], "YINELENEN")

        for path in (
            OUTPUT_MAIN_PATH,
            WORKSPACE_ROOT / "tools" / "build_dogrulanmis_kaynak_linkleri_v1.py",
            WORKSPACE_ROOT / "tests" / "test_dogrulanmis_kaynak_linkleri_v1.py",
        ):
            content = path.read_text(encoding="utf-8")
            for cp in FORBIDDEN_CURRENCY_CODEPOINTS:
                self.assertNotIn(chr(cp), content, f"{path} icinde yasakli para sembolu (cp={cp}) var")


if __name__ == "__main__":
    unittest.main()
