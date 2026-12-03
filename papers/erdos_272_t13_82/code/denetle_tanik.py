#!/usr/bin/env python3
"""Saf ve yavas tanik denetleyicisi (cozucuden bagimsiz; bit hilesi yok, tanimdan kontrol).
Kullanim: python3 denetle_tanik.py N T m1,m2,...  [--yildizsiz]
Maske m: bit i (0'dan) <-> oge i+1.  Kontroller:
  1) tam T uye, hepsi farkli, her biri {1..N}'nin bos olmayan altkumesi
  2) her iki farkli uyenin kesisimi bos degil ve aritmetik dizi (sirali listede ardisik farklar esit)
  3) --yildizsiz: tum uyelerin ortak ogesi yok
Cikis kodu 0 = GECERLI."""
import sys


def kume(m, N):
    return sorted(i + 1 for i in range(N) if (m >> i) & 1)


def ap_mi(liste):
    if len(liste) == 0:
        return False
    if len(liste) <= 2:
        return True
    d = liste[1] - liste[0]
    return all(liste[k + 1] - liste[k] == d for k in range(len(liste) - 1))


def denetle(N, T, maskeler, yildizsiz):
    hatalar = []
    if len(maskeler) != T:
        hatalar.append(f"uye sayisi {len(maskeler)} != {T}")
    if len(set(maskeler)) != len(maskeler):
        hatalar.append("tekrarlanan uye")
    kumeler = []
    for m in maskeler:
        if m <= 0 or m >= (1 << N):
            hatalar.append(f"gecersiz maske {m}")
        kumeler.append(set(kume(m, N)))
    for a in range(len(kumeler)):
        for b in range(a + 1, len(kumeler)):
            k = sorted(kumeler[a] & kumeler[b])
            if not ap_mi(k):
                hatalar.append(f"kesisim AP degil: {sorted(kumeler[a])} & {sorted(kumeler[b])} = {k}")
                if len(hatalar) > 5:
                    return hatalar
    if yildizsiz:
        ortak = set(range(1, N + 1))
        for s in kumeler:
            ortak &= s
        if ortak:
            hatalar.append(f"ortak oge var (yildizli): {sorted(ortak)}")
    return hatalar


if __name__ == "__main__":
    N, T = int(sys.argv[1]), int(sys.argv[2])
    maskeler = [int(x) for x in sys.argv[3].split(",") if x]
    h = denetle(N, T, maskeler, "--yildizsiz" in sys.argv)
    print(f"tanik N={N} T={T} yildizsiz={'--yildizsiz' in sys.argv} -> {'GECERLI' if not h else 'GECERSIZ ' + '; '.join(h)}")
    sys.exit(0 if not h else 1)
