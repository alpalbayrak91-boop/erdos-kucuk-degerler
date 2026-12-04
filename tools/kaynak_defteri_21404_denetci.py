#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""Deterministic schema, Merkle-root, and triage-completeness verifier for kaynak_defteri (EYLEM-21404)."""
from __future__ import annotations

import hashlib
import json
import pathlib
import re
import sys
from urllib.parse import urlsplit

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
DEFAULT_LEDGER_JSON = REPO_ROOT / "kaynak_defteri" / "dogrulanmis_kaynak_linkleri.json"
DEFAULT_LEDGER_MD = REPO_ROOT / "kaynak_defteri" / "dogrulanmis_kaynak_linkleri.md"
DEFAULT_QUEUE_JSON = REPO_ROOT / "kaynak_defteri" / "dis_yayin_kapisi_adaylari.json"

ALLOWED_STATUSES = frozenset({"TEYIT", "SUPHELI", "RED"})
NON_TEYIT_ROUTES = frozenset(
    {
        "AGY_CMD_CF0A1CBE34",
        "LEAN4_CAPRAZ_DENETIM",
        "DIS_YAYIN_KAPISI",
        "NEGATIF_TEST_KARANTINA",
    }
)
FORBIDDEN_INFLATED_TAGS = ("muhurlendi", "0-sorry", "sifir-carpisma")
ISO_UTC_RE = re.compile(r"\A202\d-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z\Z")

REQUIRED_EYLEM_21404_URLS = frozenset(
    {
        "https://lean-lang.org/lean4/doc/",
        "https://github.com/leanprover-community/mathlib4",
        "https://github.com/zhangir-azerbayev/ProofNet",
        "https://zenodo.org/records/17442727",
        "https://zenodo.org/api/records/17442727",
        "https://zenodo.org/records/21482688",
        "https://zenodo.org/api/records/21482688",
        "https://datatracker.ietf.org/doc/html/rfc6962",
        "https://datatracker.ietf.org/doc/html/rfc8032",
        "https://oeis.org/A080791",
        "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler",
    }
)
REQUIRED_EYLEM_16071_URLS = frozenset(
    {
        "https://www.erdosproblems.com/655",
        "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/655.lean",
        "https://www.ulam.ai/research/erdos655-overview.pdf",
    }
)


def compute_rfc6962_merkle_root(items: list[dict]) -> str:
    """Compute RFC 6962 binary Merkle tree root over canonical JSON leaf payloads."""
    if not items:
        return hashlib.sha256(b"").hexdigest()
    level = [
        hashlib.sha256(
            b"\x00" + json.dumps(it, sort_keys=True, ensure_ascii=False).encode("utf-8")
        ).digest()
        for it in items
    ]
    while len(level) > 1:
        nxt: list[bytes] = []
        for idx in range(0, len(level), 2):
            if idx + 1 < len(level):
                nxt.append(hashlib.sha256(b"\x01" + level[idx] + level[idx + 1]).digest())
            else:
                nxt.append(level[idx])
        level = nxt
    return level[0].hex()


def is_trusted_academic_host(url: str, trusted_domains: tuple[str, ...] = ("arxiv.org", "oeis.org", "zenodo.org", "doi.org")) -> bool:
    """RFC 3986 hostname check preventing query-string host spoofing (e.g., evil.example?utm_source=arxiv.org)."""
    parsed = urlsplit(url.strip())
    if parsed.scheme != "https" or not parsed.hostname:
        return False
    host = parsed.hostname.lower()
    return any(host == dom or host.endswith("." + dom) for dom in trusted_domains)


def validate_ledger_bundle(
    ledger_data: dict,
    md_text: str,
    queue_data: dict,
) -> list[str]:
    """Return a list of validation errors (empty list means full compliance)."""
    errors: list[str] = []

    for label, text_blob in (
        ("dogrulanmis_kaynak_linkleri.json", json.dumps(ledger_data, ensure_ascii=False)),
        ("dogrulanmis_kaynak_linkleri.md", md_text),
        ("dis_yayin_kapisi_adaylari.json", json.dumps(queue_data, ensure_ascii=False)),
    ):
        if chr(36) in text_blob:
            errors.append(f"{label}: forbidden currency glyph chr(36) detected")
        low = text_blob.lower()
        for tag in FORBIDDEN_INFLATED_TAGS:
            if tag in low:
                errors.append(f"{label}: forbidden inflated tag {tag!r} detected")

    records = ledger_data.get("kayitlar", [])
    if not isinstance(records, list) or not records:
        errors.append("kayitlar list is missing or empty")
        return errors

    seen_ids: set[str] = set()
    urls_by_eylem: dict[str, set[str]] = {}
    teyit_count = 0
    queue_map = {q["yayin_id"]: set(q.get("iliskili_kayit_idler", [])) for q in queue_data.get("adaylar", [])}

    for rec in records:
        kid = rec.get("kayit_id", "")
        if not kid or kid in seen_ids:
            errors.append(f"duplicate or empty kayit_id: {kid!r}")
        seen_ids.add(kid)

        url = rec.get("url", "")
        parsed = urlsplit(url)
        if parsed.scheme != "https" or not parsed.hostname:
            errors.append(f"{kid}: invalid https URL {url!r}")

        ts = rec.get("erisim_tarihi", "")
        if not ISO_UTC_RE.match(ts):
            errors.append(f"{kid}: invalid UTC timestamp {ts!r}")

        claim = rec.get("iddia_ozeti", "").strip()
        if len(claim) < 10:
            errors.append(f"{kid}: iddia_ozeti too short")

        status = rec.get("teyit_durumu", "")
        if status not in ALLOWED_STATUSES:
            errors.append(f"{kid}: invalid teyit_durumu {status!r}")

        route = rec.get("triage_hedefi", "")
        if status == "TEYIT":
            teyit_count += 1
            if route != "DOGRUDAN_TEYITLI":
                errors.append(f"{kid}: TEYIT record must use DOGRUDAN_TEYITLI, got {route!r}")
            if rec.get("http_durum_kodu") != 200:
                errors.append(f"{kid}: TEYIT record must have HTTP 200, got {rec.get('http_durum_kodu')}")
        else:
            if route not in NON_TEYIT_ROUTES:
                errors.append(f"{kid}: non-TEYIT record has invalid triage_hedefi {route!r}")
            if route == "DIS_YAYIN_KAPISI":
                qid = rec.get("dis_yayin_kapisi_id", "")
                if qid not in queue_map or kid not in queue_map[qid]:
                    errors.append(f"{kid}: DIS_YAYIN_KAPISI record missing from queue manifest ({qid!r})")

        eylem = rec.get("kaynak_eylem", "")
        urls_by_eylem.setdefault(eylem, set()).add(url)

        if f"| `{kid}` |" not in md_text:
            errors.append(f"{kid}: missing row in dogrulanmis_kaynak_linkleri.md")

    if teyit_count < 5:
        errors.append(f"TEYIT count {teyit_count} is below minimum threshold 5")

    missing_21404 = REQUIRED_EYLEM_21404_URLS - urls_by_eylem.get("EYLEM-21404", set())
    if missing_21404:
        errors.append(f"EYLEM-21404 missing canonical URLs: {sorted(missing_21404)}")

    missing_16071 = REQUIRED_EYLEM_16071_URLS - urls_by_eylem.get("EYLEM-16071", set())
    if missing_16071:
        errors.append(f"EYLEM-16071 missing canonical URLs: {sorted(missing_16071)}")

    expected_merkle = compute_rfc6962_merkle_root(records)
    if ledger_data.get("rfc6962_merkle_kok_sha256") != expected_merkle:
        errors.append(
            f"Merkle root mismatch: header={ledger_data.get('rfc6962_merkle_kok_sha256')} != computed={expected_merkle}"
        )

    summary = ledger_data.get("ozet_sayilar", {})
    if summary.get("toplam_kayit") != len(records):
        errors.append("ozet_sayilar.toplam_kayit mismatch")
    if summary.get("teyit_sayisi") != teyit_count:
        errors.append("ozet_sayilar.teyit_sayisi mismatch")

    return errors


def main() -> int:
    ledger_data = json.loads(DEFAULT_LEDGER_JSON.read_text(encoding="utf-8"))
    md_text = DEFAULT_LEDGER_MD.read_text(encoding="utf-8")
    queue_data = json.loads(DEFAULT_QUEUE_JSON.read_text(encoding="utf-8"))
    errs = validate_ledger_bundle(ledger_data, md_text, queue_data)
    if errs:
        for err in errs:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    s = ledger_data["ozet_sayilar"]
    print(
        f"OK: kaynak_defteri verified | total={s['toplam_kayit']} "
        f"TEYIT={s['teyit_sayisi']} SUPHELI={s['supheli_sayisi']} RED={s['red_sayisi']} "
        f"merkle={ledger_data['rfc6962_merkle_kok_sha256'][:16]}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
