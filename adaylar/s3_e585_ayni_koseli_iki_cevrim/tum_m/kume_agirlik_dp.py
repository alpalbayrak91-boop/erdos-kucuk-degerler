#!/usr/bin/python3
"""E585 T(m), Lemma W: kume agirlik tablosu, COZUCUSUZ kesin dinamik programlama (bagimsiz ikinci yontem).

ONERI [Claude, 2026-12-02]. Yazan: Claude. v1.1 (2 Ara 2026): main() L = 0..75 ve m = 5..80 kosturur (hakem duzeltmesi).
Durum = art arda 4 indisin secimi (her indis: bit0 = x secili, bit1 = y secili). Bir indisin agirligi,
kendisi ve iki yanindaki ikiser indisin secimine baglidir (x_j ~ x_{j±1}, y_j; y_j ~ y_{j±2}, x_j).
omega(derece) = 8, 5, 2, 1 (derece 0..3).
  dogrusal W(L): indisler 0..L, uc indisler kullanilir, kullanilan ardisik indisler arasi bosluk <= 2.
  dairesel Wc(m): Z_m, butun dairesel bosluklar <= 2 (kapali yuruyus, m >= 5).
"""
import sys
OMEGA = (8, 5, 2, 1)
BUTCE, BOSLUK = 36, 13
INF = 10**9

def agirlik(a, b, c, d, e):
    w = 0
    if c & 1:
        w += OMEGA[(b & 1) + (d & 1) + ((c >> 1) & 1)]
    if c & 2:
        w += OMEGA[((a >> 1) & 1) + ((e >> 1) & 1) + (c & 1)]
    return w

W5 = {(a, b, c, d, e): agirlik(a, b, c, d, e) for a in range(4) for b in range(4) for c in range(4)
      for d in range(4) for e in range(4)}

def adim(v, bosluk_kisiti, izinli_e=range(4)):
    yeni = {}
    for (a, b, c, d), deger in v.items():
        for e in izinli_e:
            if bosluk_kisiti and d == 0 and e == 0:
                continue
            k = (b, c, d, e)
            t = deger + W5[(a, b, c, d, e)]
            if t < yeni.get(k, INF):
                yeni[k] = t
    return yeni

def dogrusal(L):
    v = {(0, 0, 0, s): 0 for s in (1, 2, 3)}
    for _ in range(L):
        v = adim(v, True)
    v = {k: x for k, x in v.items() if k[3] != 0}      # L indisi kullanilir
    v = adim(v, False, izinli_e=(0,))
    v = adim(v, False, izinli_e=(0,))
    return min(v.values())

def dairesel(en_buyuk_m):
    """Her m icin en kucuk kapali yuruyus agirligi (m = 5..en_buyuk_m)."""
    en_iyi = {m: INF for m in range(5, en_buyuk_m + 1)}
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    bas = (a, b, c, d)
                    v = {bas: 0}
                    for m in range(1, en_buyuk_m + 1):
                        v = adim(v, True)
                        if m >= 5 and bas in v and v[bas] < en_iyi[m]:
                            en_iyi[m] = v[bas]
    return en_iyi

L_EN_BUYUK, M_EN_BUYUK = 75, 80      # Lemma T: L = 0..75, m = 5..80 (v1.1 duzeltmesi: eskiden L = 0..31'de duruyordu)


def main():
    W = {}
    print("# dogrusal W(L)")
    for L in range(0, L_EN_BUYUK + 1):
        W[L] = dogrusal(L)
        print(f"L={L:2d} W={W[L]:2d} W-L={W[L]-L}")
    alt = min(W[L] - L for L in W)
    print(f"# min (W(L) - L) = {alt}  (L = 0..{max(W)})")
    en_iyi = [0] * (BUTCE + 1); iz = [[] for _ in range(BUTCE + 1)]
    for b in range(1, BUTCE + 1):
        for L, w in W.items():
            if w <= b and en_iyi[b - w] + L + BOSLUK > en_iyi[b]:
                en_iyi[b] = en_iyi[b - w] + L + BOSLUK; iz[b] = iz[b - w] + [L]
    m_kume = max(en_iyi); b_y = en_iyi.index(m_kume)
    print(f"# kumeli durum: m <= {m_kume}; ornek aciklik listesi {iz[b_y]}, agirlik {b_y}")
    Wc = dairesel(M_EN_BUYUK)
    m_d = 0
    print("# dairesel Wc(m)")
    for m in sorted(Wc):
        print(f"m={m:2d} Wc={Wc[m]}" + ("  <= 36" if Wc[m] <= BUTCE else ""))
        if Wc[m] <= BUTCE:
            m_d = m
    print(f"# dairesel durum: Wc(m) <= 36 olan en buyuk m = {m_d} (m <= 80 tarandi; Wc(m) >= m/2 oldugundan m > 72 zaten olmaz)")
    M0 = max(m_kume, m_d)
    print(f"# SONUC: butun bosluklar <= 13 ise m <= {M0}; 3 | m icin m <= {M0 - M0 % 3}")
    print(f"# ek: dogrusal W(L), L = 0..{L_EN_BUYUK}; min(W(L) - L) = {alt} ; "
          f"W(L) <= 36 olan en buyuk L = {max(L for L in W if W[L] <= BUTCE)} ; "
          f"L >= {max(L for L in W if W[L] <= BUTCE) + 1} icin min W = "
          f"{min(W[L] for L in W if L > max(L for L in W if W[L] <= BUTCE))}")
    bicim = all(W[L] == (L + 8 if L % 2 == 0 else (10 if L == 1 else L + 11)) for L in W)
    print(f"# bicim denetimi (cift L: L+8; tek L>=3: L+11; W(1)=10): {bicim}")
    print(f"# Lemma T(a): W(L) >= L + 8 her 0 <= L <= {L_EN_BUYUK}: {alt >= 8} ; "
          f"W(L) > 36 her 29 <= L <= {L_EN_BUYUK}: {all(W[L] > BUTCE for L in range(29, L_EN_BUYUK + 1))}")
    print(f"# Lemma T(b): Wc(m) > 36 her 37 <= m <= {M_EN_BUYUK}: "
          f"{all(Wc[m] > BUTCE for m in range(37, M_EN_BUYUK + 1))}")

if __name__ == "__main__":
    main()
