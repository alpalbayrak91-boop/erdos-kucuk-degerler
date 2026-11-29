#!/usr/bin/env python3
"""Erdos 643 (t = 3) dogrulayicisi: bir uclu ailesi yasak yapilandirmayi iceriyor mu?

Yasak: dort ayri uclu A, B, C, D; A ve B ayrik, C ve D ayrik, A u B = C u D.
Esdegeri: ailedeki ayrik uclu ciftlerinin {A, B} -> A u B eslemesi bire birdir.

Girdi (stdin): her satir bir aile, "n: a b c; a b c; ..." (koseler 0..n-1; '#' ile baslayan satir yok sayilir).
Cikti: her aile icin  "n=<n> uclu=<sayi> gecerli=<0|1>"  ve gecersizse kisa neden.
Bicim hatasi (aralik disi kose, yinelenen kose ya da yinelenen uclu) gecerli=0 verir.
Yalniz standart kutuphane.

Kendini sinama:  python3 dogrula.py --sina
"""
import sys
from itertools import combinations


def coz(satir):
    """'n: a b c; ...' -> (n, [uclu...]) ; bicim hatasinda ValueError."""
    bas, _, govde = satir.partition(":")
    n = int(bas.strip())
    if not 1 <= n <= 200:
        raise ValueError("n aralik disi")
    aile = []
    for parca in govde.replace(",", " ").split(";"):
        if not parca.strip():
            continue
        u = [int(x) for x in parca.split()]
        if len(u) != 3 or len(set(u)) != 3 or not all(0 <= x < n for x in u):
            raise ValueError(f"bozuk uclu: {parca.strip()}")
        aile.append(tuple(sorted(u)))
    if len(set(aile)) != len(aile):
        raise ValueError("yinelenen uclu")
    return n, aile


def denetle(aile):
    """None (gecerli) ya da yasak dortlu (A, B, C, D)."""
    goruldu = {}
    for A, B in combinations(aile, 2):
        if set(A) & set(B):
            continue
        anahtar = tuple(sorted(A + B))
        if anahtar in goruldu:
            C, D = goruldu[anahtar]
            return A, B, C, D
        goruldu[anahtar] = (A, B)
    return None


def isle(satir):
    try:
        n, aile = coz(satir)
    except ValueError as e:
        bas = satir.partition(":")[0].strip()
        return f"n={bas} uclu=? gecerli=0 neden=bicim ({e})"
    k = denetle(aile)
    if k is None:
        return f"n={n} uclu={len(aile)} gecerli=1"
    return f"n={n} uclu={len(aile)} gecerli=0 neden=yasak {k}"


def yildiz_esleme(n):
    """0'i iceren butun uclular + {1..n-1} uzerinde ayrik uclular: C(n-1,2) + taban((n-1)/3)."""
    aile = [(0, a, b) for a, b in combinations(range(1, n), 2)]
    aile += [(1 + 3 * i, 2 + 3 * i, 3 + 3 * i) for i in range((n - 1) // 3)]
    return f"{n}: " + "; ".join(" ".join(map(str, u)) for u in aile)


def sina():
    iyi = yildiz_esleme(9)
    kotu = "6: 0 1 2; 3 4 5; 0 1 3; 2 4 5"
    beklenen = [(iyi, "n=9 uclu=30 gecerli=1"), (kotu, "n=6 uclu=4 gecerli=0"),
                ("6: 0 1 2; 0 1 2", "gecerli=0"), ("5: 0 1 5", "gecerli=0")]
    tamam = True
    for s, b in beklenen:
        c = isle(s)
        ok = c.startswith(b) if b.startswith("n=") else (b in c)
        print(("TAMAM " if ok else "HATA  ") + c)
        tamam &= ok
    return 0 if tamam else 1


def main():
    if "--sina" in sys.argv:
        return sina()
    for satir in sys.stdin:
        satir = satir.strip()
        if satir and not satir.startswith("#") and ":" in satir:
            print(isle(satir))
    return 0


if __name__ == "__main__":
    sys.exit(main())
