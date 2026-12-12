#!/usr/bin/env python3
"""Kaggle Santa 2026 (The Elf Calculator) icin yerel dogrulayici.

Kurallar kaggle.com/competitions/santa-2026/data sayfasindan (1 Ara 2026 okumasi):
48 yazmac; komut ["op", i, j, d]; op + - * /; kaynaklar tanimli olmali; sonuc
pozitif tamsayi ve value_limit'i asmamali; cikarma yalniz ilk > ikinci iken;
bolme tam olmali; hedef bir kez herhangi bir yazmacta gorunmesi yeter (baslangic
dahil); her komut 1 puan; program en cok 4096 komut ve 131072 bayt.

Kullanim:
  python3 dogrula.py --sina
  python3 dogrula.py puzzles.csv cozum.csv      # cozum.csv: id,program (resmi bicim)
Cikti: bulmaca basina gecerli/gecersiz ve komut sayisi; toplam puan.
"""
import csv
import json
import sys

YAZMAC = 48
EN_COK_KOMUT = 4096
EN_COK_BAYT = 131072


def calistir(baslangic, hedefler, sinir, program, yazmac=YAZMAC):
    """(gecerli, neden, komut_sayisi) dondurur. Yalniz tamsayi aritmetigi."""
    if len(program) > EN_COK_KOMUT:
        return False, f"komut sayisi {len(program)} > {EN_COK_KOMUT}", len(program)
    r = [None] * yazmac
    for k, v in enumerate(baslangic):
        r[k] = int(v)
    kalan = set(int(t) for t in hedefler) - set(int(v) for v in baslangic)
    for adim, komut in enumerate(program):
        if not (isinstance(komut, list) and len(komut) == 4):
            return False, f"adim {adim}: bicim", len(program)
        op, i, j, d = komut
        for z in (i, j, d):
            if not (isinstance(z, int) and not isinstance(z, bool) and 0 <= z < yazmac):
                return False, f"adim {adim}: yazmac dizini {z!r}", len(program)
        a, b = r[i], r[j]
        if a is None or b is None:
            return False, f"adim {adim}: tanimsiz kaynak", len(program)
        if op == "+":
            c = a + b
        elif op == "-":
            if a <= b:
                return False, f"adim {adim}: {a} - {b} pozitif degil", len(program)
            c = a - b
        elif op == "*":
            c = a * b
        elif op == "/":
            if a % b != 0:
                return False, f"adim {adim}: {a} / {b} tam degil", len(program)
            c = a // b
        else:
            return False, f"adim {adim}: islec {op!r}", len(program)
        if c < 1 or c > sinir:
            return False, f"adim {adim}: sonuc {c} sinir disi (1..{sinir})", len(program)
        r[d] = c
        kalan.discard(c)
    if kalan:
        ornek = sorted(kalan)[:5]
        return False, f"{len(kalan)} hedef uretilmedi, ornek {ornek}", len(program)
    return True, "ok", len(program)


def _kendini_sina():
    p = [["/", 0, 0, 1], ["-", 0, 1, 2], ["+", 0, 2, 3], ["+", 0, 3, 4]]
    assert calistir([3], [1, 2, 5, 8], 9, p) == (True, "ok", 4)
    assert calistir([3], [1, 2, 5, 8], 7, p)[0] is False          # 8 > sinir
    assert calistir([3], [1, 2, 5, 8], 9, p[:3])[0] is False      # 8 eksik
    assert calistir([3], [1], 9, [["-", 0, 0, 1]])[0] is False    # 3 - 3 = 0
    assert calistir([3, 2], [1], 9, [["/", 0, 1, 2]])[0] is False  # 3 / 2 tam degil
    assert calistir([3], [9], 9, [["*", 0, 5, 1]])[0] is False    # tanimsiz kaynak
    assert calistir([3], [3], 9, []) == (True, "ok", 0)           # hedef baslangicta
    assert calistir([3], [9], 9, [["*", 0, 0, 0]]) == (True, "ok", 1)  # kaynak = hedef yazmac
    print("kendini sinama: 8/8 gecti")


def _ana(bulmaca_yolu, cozum_yolu):
    csv.field_size_limit(10 ** 9)
    bulmacalar = {}
    with open(bulmaca_yolu, newline="", encoding="utf-8") as f:
        for s in csv.DictReader(f):
            bulmacalar[s["id"]] = (json.loads(s["starting_values"]), json.loads(s["targets"]),
                                   int(s["value_limit"]), int(s.get("registers") or YAZMAC))
    toplam, gecersiz, gorulen = 0, 0, set()
    with open(cozum_yolu, newline="", encoding="utf-8") as f:
        for s in csv.DictReader(f):
            kimlik = s["id"]
            if kimlik not in bulmacalar:
                print(f"{kimlik}: bilinmeyen kimlik")
                gecersiz += 1
                continue
            gorulen.add(kimlik)
            if len(s["program"].encode("utf-8")) > EN_COK_BAYT:
                print(f"{kimlik}: hucre {EN_COK_BAYT} bayti asiyor")
                gecersiz += 1
                continue
            bas, hed, sinir, yaz = bulmacalar[kimlik]
            ok, neden, uzunluk = calistir(bas, hed, sinir, json.loads(s["program"]), yaz)
            if not ok:
                print(f"{kimlik}: GECERSIZ ({neden})")
                gecersiz += 1
            toplam += uzunluk
    eksik = set(bulmacalar) - gorulen
    print(f"bulmaca {len(bulmacalar)} cozum {len(gorulen)} eksik {len(eksik)} gecersiz {gecersiz} "
          f"toplam_komut {toplam}")
    return 0 if not gecersiz and not eksik else 1


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "--sina":
        _kendini_sina()
    elif len(sys.argv) == 3:
        sys.exit(_ana(sys.argv[1], sys.argv[2]))
    else:
        print(__doc__)
