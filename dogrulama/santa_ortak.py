#!/usr/bin/env python3
"""Santa 2026 hattinin ortak parcalari: bulmaca okuma, tablo okuma/yazma, kilit, durum.json, aile tahmini.

ONERI [Claude, 2026-12-01]. Yalniz standart kutuphane. Tablo dosyasi = tek dogruluk kaynagi:
  tablo/<bulmaca_id>.json  {"id","uzunluk","alt_sinir","program","kaynak","yontem","tarih","gecmis":[...]}
  durum.json               bulmaca basina uzunluk / alt sinir / fark / aile tahmini / son denenme; toplam
Yazan her arac tablo/.kilit uzerinde fcntl kilidi alir (ayni anda iki yazici olamaz).
"""
from __future__ import annotations

import contextlib
import csv
import datetime as dt
import fcntl
import itertools
import json
import math
import os
import sys
from collections import Counter
from pathlib import Path

KOK = Path(os.environ.get("SANTA_KOK", str(Path(__file__).resolve().parent)))
sys.path.insert(0, str(KOK))
from dogrula import EN_COK_BAYT, calistir  # noqa: E402

VERI = KOK / "veri"
TABLO = KOK / "tablo"
DURUM = KOK / "durum.json"
KILIT = TABLO / ".kilit"
GUNLUK = KOK / "gunluk"          # kabul/ret kayitlari (jsonl)

csv.field_size_limit(10 ** 9)


def simdi() -> str:
    return dt.datetime.now().astimezone().isoformat(timespec="seconds")


def bulmacalari_oku(yol: Path | None = None) -> dict:
    """{id: (baslangic, hedefler, sinir, yazmac)}"""
    out = {}
    with open(yol or VERI / "puzzles.csv", newline="", encoding="utf-8") as f:
        for s in csv.DictReader(f):
            out[s["id"]] = (json.loads(s["starting_values"]), json.loads(s["targets"]),
                            int(s["value_limit"]), int(s.get("registers") or 48))
    return out


def alt_sinir(b) -> int:
    return len(set(int(t) for t in b[1]) - set(int(v) for v in b[0]))


def _atomik_yaz(yol: Path, metin: str):
    yol.parent.mkdir(parents=True, exist_ok=True)
    gecici = yol.with_name(f".{yol.name}.{os.getpid()}.tmp")
    gecici.write_text(metin, encoding="utf-8")
    os.replace(gecici, yol)


@contextlib.contextmanager
def kilit(zaman_asimi_sn: float = 120.0):
    """tablo/.kilit uzerinde ozel (exclusive) kilit."""
    import time
    TABLO.mkdir(parents=True, exist_ok=True)
    f = open(KILIT, "a+")
    t0 = time.monotonic()
    while True:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            break
        except BlockingIOError:
            if time.monotonic() - t0 > zaman_asimi_sn:
                f.close()
                raise TimeoutError("tablo kilidi alinamadi")
            time.sleep(0.2)
    try:
        yield
    finally:
        fcntl.flock(f, fcntl.LOCK_UN)
        f.close()


def kayit_oku(kimlik: str) -> dict | None:
    yol = TABLO / f"{kimlik}.json"
    return json.loads(yol.read_text(encoding="utf-8")) if yol.exists() else None


def kayit_yaz(kayit: dict):
    _atomik_yaz(TABLO / f"{kayit['id']}.json", json.dumps(kayit, ensure_ascii=False, separators=(",", ":")) + "\n")


def program_coz(p):
    """Program listesi ya da JSON dizgisi -> liste; olmazsa None. Veri olarak cozulur, hicbir sey calistirilmaz."""
    if isinstance(p, str):
        try:
            p = json.loads(p)
        except ValueError:
            return None
    if not isinstance(p, list):
        return None
    return p


def sina(b, program) -> tuple[bool, str, int]:
    """Resmi kurallarla sinama (+ hucre bayt siniri)."""
    if program is None:
        return False, "program cozulemedi", 0
    if len(json.dumps(program, separators=(",", ":")).encode()) > EN_COK_BAYT:
        return False, f"program {EN_COK_BAYT} bayti asiyor", len(program)
    try:
        return calistir(b[0], b[1], b[2], program, b[3])
    except Exception as e:  # bicim bozuklugu
        return False, f"sinama hatasi: {type(e).__name__}", len(program) if isinstance(program, list) else 0


def gunluge_yaz(ad: str, kayit: dict):
    GUNLUK.mkdir(parents=True, exist_ok=True)
    with (GUNLUK / ad).open("a", encoding="utf-8") as f:
        f.write(json.dumps(kayit, ensure_ascii=False) + "\n")


# --------------------------------------------------------------------------- aile tahmini (kNN, practice etiketleri)

def _ozellik(s, t):
    tt = sorted(set(int(x) for x in t))
    n = len(tt)
    ciftler = list(itertools.combinations(tt, 2))
    g = sum(1 for a, b in ciftler if math.gcd(a, b) > 10 ** 3) / max(1, len(ciftler))
    mg = sum(math.log10(math.gcd(a, b)) for a, b in ciftler) / max(1, len(ciftler))

    def puruzsuz(x):
        f = 1
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            while x % p == 0:
                x //= p
                f *= p
        return math.log(f + 1) / math.log(x * f + 1)
    sm = sum(puruzsuz(x) for x in tt) / max(1, n)
    mx = len(str(max(tt))) if tt else 1
    return [sm * 10, g * 20, mg, len(s) / 2, n / 10, mx / 6]


_EGITIM = None


def aile_tahmin(b, k: int = 3) -> str:
    """practice_puzzles.csv etiketleriyle 3-NN (biraksiz-birini-dis dogrulugu ~%75). Tahmindir, etiket degil."""
    global _EGITIM
    if _EGITIM is None:
        _EGITIM = []
        yol = VERI / "practice_puzzles.csv"
        if yol.exists():
            with open(yol, newline="", encoding="utf-8") as f:
                for q in csv.DictReader(f):
                    _EGITIM.append((_ozellik(json.loads(q["starting_values"]), json.loads(q["targets"])), q["family"]))
    if not _EGITIM:
        return "?"
    v = _ozellik(b[0], b[1])
    d = sorted((sum((a - c) ** 2 for a, c in zip(x, v)), y) for x, y in _EGITIM)[:k]
    return Counter(y for _, y in d).most_common(1)[0][0]


# --------------------------------------------------------------------------- durum.json

def durum_yenile(bulmacalar: dict | None = None, denenen: dict | None = None) -> dict:
    """Tablodan durum.json'u yeniden kur. denenen: {id: zaman} (hasattan gelen son denenme zamanlari)."""
    bulmacalar = bulmacalar or bulmacalari_oku()
    eski = json.loads(DURUM.read_text(encoding="utf-8")) if DURUM.exists() else {}
    eski_b = eski.get("bulmacalar", {})
    out, top, top_ab = {}, 0, 0
    eksik = []
    for kimlik in sorted(bulmacalar):
        b = bulmacalar[kimlik]
        ab = alt_sinir(b)
        k = kayit_oku(kimlik)
        e = eski_b.get(kimlik, {})
        aile = e.get("aile_tahmini") or aile_tahmin(b)
        son_den = (denenen or {}).get(kimlik) or e.get("son_denenme")
        if k is None:
            eksik.append(kimlik)
            out[kimlik] = {"uzunluk": None, "alt_sinir": ab, "fark": None, "aile_tahmini": aile,
                           "son_denenme": son_den}
            continue
        top += k["uzunluk"]
        top_ab += ab
        out[kimlik] = {"uzunluk": k["uzunluk"], "alt_sinir": ab, "fark": k["uzunluk"] - ab,
                       "aile_tahmini": aile, "kaynak": k.get("kaynak"), "yontem": k.get("yontem"),
                       "son_iyilestirme": k.get("tarih"), "son_denenme": son_den}
    durum = {"guncelleme": simdi(), "toplam": top, "alt_sinir_toplam": top_ab, "fark_toplam": top - top_ab,
             "eksik": eksik, "bulmacalar": out}
    _atomik_yaz(DURUM, json.dumps(durum, ensure_ascii=False, indent=0) + "\n")
    # ajanlar icin kisa secim sirasi: en eski denenme once (hic denenmemis en once), sonra en buyuk fark
    kapali = json.loads((KOK / "kapali.json").read_text(encoding="utf-8")) if (KOK / "kapali.json").exists() else {}
    sira = sorted((k for k in out if out[k]["fark"] and k not in kapali), key=lambda k: (out[k]["son_denenme"] or "", -out[k]["fark"]))
    satir = ["# id fark aile son_denenme  (ilk 300; ajan ilk 60 icinden rastgele 5 secer)"]
    satir += [f"{k} {out[k]['fark']} {out[k]['aile_tahmini']} {out[k]['son_denenme'] or '-'}" for k in sira[:300]]
    _atomik_yaz(KOK / "secim_sirasi.txt", "\n".join(satir) + "\n")
    return durum
