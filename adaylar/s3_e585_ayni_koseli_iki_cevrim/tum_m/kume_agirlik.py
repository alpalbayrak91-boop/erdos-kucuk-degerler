#!/usr/bin/python3
"""E585, T(m): agirlik onsavi (Lemma W) icin kume tablosu ve M0 siniri.

ONERI [Claude Fable, 2026-12-02]. Yazan: Claude. Durum: TASLAK (hakemden gecmedi).

Lemma W (ONSAV_W.md): H, T(m) icinde 4-duzenli; S_B = V(H) ∩ V(B); delta_v = v'nin B[S_B] icindeki derecesi.
omega(0)=8, omega(1)=5, omega(2)=2, omega(3)=1 ise  sum_v omega(delta_v) <= 36.

Bu betik iki kucuk tam sayili programi cozer (CP-SAT, kesin):
  dogrusal L : GP(sonsuz,2)'nin [0, L] indisli parcasinda, 0 ve L indisleri kullanilan, kullanilan ardisik
               indisler arasi bosluk <= 2 olan kumelerin en kucuk agirligi W(L).
  dairesel m : GP(m,2)'de butun dairesel indis bosluklari <= 2 olan kumelerin en kucuk agirligi Wc(m).
Sonra: butun bosluklar <= 13 iken m'nin alabilecegi en buyuk deger (kume basina katki = aciklik + 13).
"""
import sys
from ortools.sat.python import cp_model

OMEGA = [8, 5, 2, 1]
BUTCE = 36
BOSLUK = 13


def komsular(tip, i, n, dairesel):
    """(tip, i) kosesinin GP komsulari; dogrusal kipte aralik disi olanlar atilir."""
    aday = []
    if tip == "x":
        aday = [("x", i - 1), ("x", i + 1), ("y", i)]
    else:
        aday = [("y", i - 2), ("y", i + 2), ("x", i)]
    cikti = []
    for t, j in aday:
        if dairesel:
            cikti.append((t, j % n))
        elif 0 <= j < n:
            cikti.append((t, j))
    return cikti


def en_kucuk_agirlik(n, dairesel, sure=60.0):
    """n indis (0..n-1). Dogrusal kipte aciklik L = n - 1, uc indisler kullanilmak zorunda."""
    mdl = cp_model.CpModel()
    sec = {(t, i): mdl.NewBoolVar(f"{t}{i}") for t in "xy" for i in range(n)}
    kul = [mdl.NewBoolVar(f"k{i}") for i in range(n)]
    for i in range(n):
        mdl.AddMaxEquality(kul[i], [sec[("x", i)], sec[("y", i)]])
    if dairesel:
        for i in range(n):  # ardisik iki indis birden bos olamaz (bosluk <= 2)
            mdl.AddBoolOr([kul[i], kul[(i + 1) % n]])
    else:
        mdl.Add(kul[0] == 1)
        mdl.Add(kul[n - 1] == 1)
        for i in range(n - 1):
            mdl.AddBoolOr([kul[i], kul[i + 1]])
    agirliklar = []
    for (t, i), v in sec.items():
        ks = komsular(t, i, n, dairesel)
        if dairesel and len(set(ks)) != 3:
            raise ValueError("m cok kucuk: komsular cakisiyor")
        # derece (secili komsu sayisi), v secili degilse 0 sayilir
        d = mdl.NewIntVar(0, 3, f"d{t}{i}")
        mdl.Add(d == sum(sec[k] for k in ks)).OnlyEnforceIf(v)
        mdl.Add(d == 0).OnlyEnforceIf(v.Not())
        w = mdl.NewIntVar(0, 8, f"w{t}{i}")
        mdl.AddElement(d, OMEGA, w)
        ww = mdl.NewIntVar(0, 8, f"ww{t}{i}")
        mdl.Add(ww == w).OnlyEnforceIf(v)
        mdl.Add(ww == 0).OnlyEnforceIf(v.Not())
        agirliklar.append(ww)
    mdl.Minimize(sum(agirliklar))
    coz = cp_model.CpSolver()
    coz.parameters.max_time_in_seconds = sure
    coz.parameters.num_workers = 1
    durum = coz.Solve(mdl)
    if durum != cp_model.OPTIMAL:
        return None, coz.StatusName(durum), None
    secili = sorted(k for k, v in sec.items() if coz.Value(v))
    return int(coz.ObjectiveValue()), "OPTIMAL", secili


def main():
    en_buyuk_L = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    W = {}
    print("# dogrusal: aciklik L -> en kucuk agirlik W(L)")
    for L in range(0, en_buyuk_L + 1):
        w, durum, secili = en_kucuk_agirlik(L + 1, dairesel=False)
        W[L] = w
        ornek = " ".join(f"{t}{i}" for t, i in secili) if secili and len(secili) <= 14 else ""
        print(f"L={L:2d} W={w} {durum} {ornek}")
        if w is None:
            print("KESIN DEGIL: tablo burada durdu")
            return 1
        if w > BUTCE:
            break
    # en cok m: kume basina (aciklik + 13), toplam agirlik <= 36. Sinirsiz sirt cantasi (kesin, DP).
    en_iyi = [0] * (BUTCE + 1)
    iz = [[] for _ in range(BUTCE + 1)]
    for b in range(1, BUTCE + 1):
        for L, w in W.items():
            if w is not None and w <= b and en_iyi[b - w] + L + BOSLUK > en_iyi[b]:
                en_iyi[b] = en_iyi[b - w] + L + BOSLUK
                iz[b] = iz[b - w] + [L]
    m_kume = max(en_iyi)
    b_yildiz = en_iyi.index(m_kume)
    print(f"# kumeli durum (en az bir bosluk >= 3): m <= {m_kume}; ornek aciklik listesi {iz[b_yildiz]} (agirlik {b_yildiz})")
    print("# dairesel: butun bosluklar <= 2 -> en kucuk agirlik Wc(m)")
    m_dairesel = 0
    for m in range(5, 2 * BUTCE + 2):
        w, durum, _ = en_kucuk_agirlik(m, dairesel=True)
        if w is None:
            print(f"m={m} KESIN DEGIL ({durum})")
            return 1
        isaret = "<= 36" if w <= BUTCE else ""
        print(f"m={m:2d} Wc={w} {isaret}")
        if w <= BUTCE:
            m_dairesel = m
    print(f"# dairesel durum: Wc(m) <= 36 olan en buyuk m = {m_dairesel}")
    M0 = max(m_kume, m_dairesel)
    print(f"# SONUC: butun bosluklar <= 13 ise m <= {M0}; 3 | m icin m <= {M0 - M0 % 3}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
