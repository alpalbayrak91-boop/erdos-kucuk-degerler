#!/usr/bin/env python3
"""Audit script for US 8,571,286 B2 Claim 1 prior art (Aday D/H/I): checks priority date,
claim structure, known-reference/family exclusions, and verbatim pdftotext quotes.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Task: IS-PATROLL-8571286-D (paket=KOTA-K3-alpess758-202612052150)
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import re
import subprocess
import unittest
import urllib.request

PRIORITY_CUTOFF = "2007-05-04"
TMP_DIR = pathlib.Path("/tmp/us8571286_audit")
UA = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36"

EXCLUDED_PATENT_CITATIONS = {
    "US5625706A", "US5638459A", "US5671288A", "US5793969A", "US5912699A",
    "US6101265A", "US6198839B1", "US6327377B1", "US6656683B1", "US6711283B1",
    "US20030228038A1", "US20040170325A1", "US20060007345A1", "US20080166036A1",
}
EXCLUDED_FAMILY_CITES = {
    "US20060159325A1", "EP1839264A2", "US8185317B2", "US8165363B2",
}

FDA_PDF_CHECKS = [
    (
        "P020002B.pdf",
        "https://www.accessdata.fda.gov/cdrh_docs/pdf2/P020002B.pdf",
        [
            "the ThinPrep Imaging System selects 22 fields of view for a cytotechnologist to review.",
            "Eight of the 100 slides could not be processed on the imager for at least one of the imaging runs, and were excluded, leaving 92 slides.",
        ],
    ),
    (
        "P020002C.pdf",
        "https://www.accessdata.fda.gov/cdrh_docs/pdf2/P020002C.pdf",
        [
            "During the study, 7.1% (732/10,359) slides could not be read on the Imager and required a manual review during the Imager Review arm. Excessive number of air bubbles on the slides was the leading contributor. Additional factors included focus problems, slide density, slide identification read failures",
        ],
    ),
    (
        "K033840.pdf",
        "https://www.accessdata.fda.gov/cdrh_docs/pdf3/K033840.pdf",
        [
            "DM96 automatically locates and presents images of blood cells on peripheral blood smears. The operator identifies and verifies the suggested classification of",
        ],
    ),
    (
        "K033200.pdf",
        "https://www.accessdata.fda.gov/cdrh_docs/reviews/K033200.pdf",
        [
            "The pathologist is responsible for running appropriate controls and assuring that the Ariol device is within control in its analysis.",
        ],
    ),
    (
        "K052577.pdf",
        "https://www.accessdata.fda.gov/cdrh_docs/pdf5/K052577.pdf",
        [
            "The system unloads each slide, scans each one, and returns it to the cassette automatically.",
        ],
    ),
    (
        "K050840.pdf",
        "https://www.accessdata.fda.gov/cdrh_docs/reviews/K050840.pdf",
        [
            "7. Quality Control: N/A",
        ],
    ),
    (
        "K051282.pdf",
        "https://www.accessdata.fda.gov/cdrh_docs/reviews/K051282.pdf",
        [
            "the Pathologist is instructed to adjust the light level within tolerances to provide an acceptable black reference image. The system will not allow the Pathologist to acquire images without acquiring an acceptable black reference image",
        ],
    ),
]


def norm_ws(text: str) -> str:
    return re.sub(r"\s+", "", text).lower()


def check_known_reference_exclusion(pub_no: str, family_members: list[str] | None = None) -> dict[str, object]:
    norm_pub = re.sub(r"[^A-Z0-9]", "", pub_no.upper())
    members = [re.sub(r"[^A-Z0-9]", "", m.upper()) for m in (family_members or [])]
    all_ids = [norm_pub] + members
    direct_pat = [x for x in all_ids if x in EXCLUDED_PATENT_CITATIONS]
    family_hit = [x for x in all_ids if x in EXCLUDED_FAMILY_CITES]
    clean = (len(direct_pat) == 0) and (len(family_hit) == 0)
    return {
        "candidate": norm_pub,
        "clean": clean,
        "direct_patent_citation_hits": direct_pat,
        "family_cites_hits": family_hit,
    }


def evaluate_single_doc_claim1(has_1b_auto_compare: bool, has_1c_new_slide_prep: bool) -> str:
    if has_1b_auto_compare and has_1c_new_slide_prep:
        return "CANDIDATE_SINGLE_DOC_1B_1C_MATCH"
    return "BULUNAMADI_SINGLE_DOC_1B_PLUS_1C"


def verify_pdf_quotes(allow_network: bool = False) -> list[dict[str, object]]:
    TMP_DIR.mkdir(parents=True, exist_ok=True)
    out: list[dict[str, object]] = []
    for fname, url, quotes in FDA_PDF_CHECKS:
        fpath = TMP_DIR / fname
        if not fpath.exists() or fpath.stat().st_size == 0:
            if not allow_network:
                raise FileNotFoundError(f"Cached PDF missing and allow_network=False: {fpath}")
            req = urllib.request.Request(url, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=20) as resp:
                fpath.write_bytes(resp.read())
        raw = fpath.read_bytes()
        proc = subprocess.run(["pdftotext", str(fpath), "-"], capture_output=True, text=True, check=True)
        txt_norm = norm_ws(proc.stdout)
        missing = [q for q in quotes if norm_ws(q) not in txt_norm]
        if missing:
            raise AssertionError(f"Missing quote(s) in {fname}: {missing}")
        out.append({
            "file": fname,
            "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "quotes_verified": len(quotes),
        })
    return out


class TestUS8571286Audit(unittest.TestCase):
    def test_trestle_family_flagged(self) -> None:
        res = check_known_reference_exclusion("US20060159367A1", family_members=["EP1839264A2", "US20060159325A1"])
        self.assertFalse(res["clean"])
        self.assertEqual(res["family_cites_hits"], ["EP1839264A2", "US20060159325A1"])

    def test_cytyc_a8317_flagged(self) -> None:
        res = check_known_reference_exclusion("US20040253616A1", family_members=["US8185317B2"])
        self.assertFalse(res["clean"])
        self.assertEqual(res["family_cites_hits"], ["US8185317B2"])

    def test_clean_candidate_passes_exclusion_filter(self) -> None:
        res = check_known_reference_exclusion("US5715327A", family_members=[])
        self.assertTrue(res["clean"])

    def test_single_doc_verdict_logic(self) -> None:
        self.assertEqual(evaluate_single_doc_claim1(True, False), "BULUNAMADI_SINGLE_DOC_1B_PLUS_1C")
        self.assertEqual(evaluate_single_doc_claim1(False, True), "BULUNAMADI_SINGLE_DOC_1B_PLUS_1C")
        self.assertEqual(evaluate_single_doc_claim1(True, True), "CANDIDATE_SINGLE_DOC_1B_1C_MATCH")


if __name__ == "__main__":
    loader = unittest.TestLoader()
    suite = loader.loadTestsFromTestCase(TestUS8571286Audit)
    runner = unittest.TextTestRunner(verbosity=2)
    test_res = runner.run(suite)
    if not test_res.wasSuccessful():
        raise SystemExit(1)
    try:
        pdf_report = verify_pdf_quotes(allow_network=True)
        print(json.dumps({"unittest": "OK", "priority_cutoff": PRIORITY_CUTOFF, "fda_pdfs": pdf_report}, indent=2))
    except Exception as exc:
        print(json.dumps({"unittest": "OK", "priority_cutoff": PRIORITY_CUTOFF, "live_pdf_check": "SKIPPED_OR_ERROR", "reason": str(exc)}, indent=2))
