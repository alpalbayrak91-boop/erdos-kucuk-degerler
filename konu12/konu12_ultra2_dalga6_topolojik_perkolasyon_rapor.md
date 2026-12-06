# KONU-12 Dalga-6 (ultra-2, COI=0): C_{2m+1} x P_3 7. Derece OGF Yasasi, 4-Yuzey Topolojik Perkolasyon Siniflandirmasi (Torus vs Klein Sisesi) ve 3x COI=0 Denetim Onarimlari

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Yuva / Rol:** `ultra-2` (`denetci`, COI=0, 0.0000 USD, sifir ASCII-36)
- **Tarih:** 2026-12-06

## 1. Tek-Uzunluklu 3-Katmanli Prizma C_{2m+1} x P_3: Tam Kapali Form, K_3 Anomalisi ve 7. Derece Rasyonel OGF

Balogh, Bollobas, Duminil-Copin ve Morris (2012, https://doi.org/10.1090/s0002-9947-2011-05552-2) 2-komsu perkolasyonu altinda C_{2m+1} x P_3 (`b_2 = m + 2`) icin bos sutun ikilemi `z in {m - 1, m}` kanitlanarak (Teorem 6) `m = 1..9` (`n = 3..19`, 57 dugum) tam sayimi cikarildi (OEIS-yok):

- `q_odd(1..9)` = `[14, 89, 450, 1975, 7996, 30725, 113786, 409839, 1444112]`
- `c_2(C_{2m+1} x P_3)` = `[42, 445, 3150, 17775, 87956, 399425, 1706790, 6967263, 27438128]`
- **Tam Kapali Form (`m = r + 2 >= 2`, Teorem 1-3):**
  `12 * q_odd(r + 2) = (1260*r - 564) * 3^r - (r^4 + 10*r^3 + 41*r^2 - 76*r - 1632) * 2^r = 4 * (105*m - 257) * 3^(m - 1) - (m^4 + 2*m^3 + 5*m^2 - 152*m - 1380) * 2^(m - 2)`
  (`m = 2..8` uzerinden kurulan formul `m = 9` `c_2 = 27438128` kor testini sifir hatayla gecer; `m = 1` ucgeninde `C_3 = K_3` kisa-devresi `+7/6` gecici artisi uretir).
- **7. Derece Rekurans ve Rasyonel OGF (Teorem 4-5):**
  Karakteristik polinom `(x - 3)^2 * (x - 2)^5`, `Q_odd(x) = x * (14 - 135*x + 552*x^2 - 1264*x^3 + 1836*x^4 - 1804*x^5 + 1120*x^6 - 336*x^7) / ((1 - 3*x)^2 * (1 - 2*x)^5)`.

## 2. 4-Yuzey Topolojik Perkolasyon Siniflandirmasi ve Sinir-Kiralite Eslesme Ilkesi

`P_3` kesitinin iki ucu kapatilarak 4-duzenli duz Torus `T(n, 3) = C_n x C_3` ve yonelimsiz Klein Sisesi `K(n, 3)` (`tau(j) = (3 - j) mod 3`) olusturuldugunda su carpici ikilik ortaya cikar:

- **Torus — Klein Sisesi Tam Es-Bulasicilik Yasasi (`n = 3..12` dogrulandi, Teorem 7-9, 12):**
  Sinirli yuzeylerde (`P_3`: Silindir vs Mobius) yonelimsizlik hem esigi (`b_2`: `m + 2 -> m + 1`) hem sayimi degistirirken, **sinirsiz kapali 2-manifoldlarda (`C_3`: Torus vs Klein Sisesi) yonelimsizlik tamamen gorunmezdir**:
  `b_2(K(n, 3)) = b_2(C_n x C_3) = floor(n / 2) + 1` ve `c_2(K(n, 3)) = c_2(C_n x C_3)` her `n >= 3` icin birebir esittir!
  - Tek `n = 2m + 1` (`b_2 = m + 1`, 1. derece `x - 3`): `c_2 = 2 * (2*m + 1) * 3^m` (`18, 90, 378, 1458, 5346`, OEIS-yok).
  - Cift `n = 2k` (`b_2 = k + 1`, 2. derece `(x - 3)^2`): `c_2 = 2 * k * (4*k + 3) * 3^(k - 1)` (`132, 810, 4104, 18630, 78732`, OEIS-yok).
- **Evrensel Topolojik Yapiskanlik Siralamasi ve (7, 5, 4, 3, 2, 1) Mertebe Merdiveni (Teorem 10-11, 13):**
  - Her `k >= 2` icin: `c_2(C_{2k} x P_3) < c_2(M(2k, 3)) < c_2(C_{2k} x C_3) = c_2(K(2k, 3))`.
  - Her `m >= 1` (`b_2 = m + 1`) icin: `0 = c_2^(m+1)(C_{2m+1} x P_3) < c_2(M(2m + 1, 3)) < c_2(C_{2m + 1} x C_3) = c_2(K(2m + 1, 3))`.
  - Minimal karakteristik polinom dereceleri `(C_{2m+1}xP_3, C_{2k}xP_3, M(2k,3), M(2m+1,3), T(2k,3), T(2m+1,3))` uzerinde tam olarak `(7, 5, 4, 3, 2, 1)` ardisik tamsayi merdivenini kurar.

## 3. Uc Bagimsiz COI=0 Denetim ve Tam Onarim Sonuclari

| Hedef Kayit | Hesap (COI=0) | Yeniden Uretim | Denetim Bulgusu ve Lean 4.36.0 Onarimi |
|---|---|---|---|
| `EP-20261206-bb21c38716e6` (`id=25528`, Muze Bos-Oda) | `pro-11` | `LEAN_RC=0` (4/4), `unittest 6/6 OK` | **KISMI_DOGRULANDI_VE_ONARILDI:** (1) Bolum-3'teki 'terk-etmesiz rejimde `00` asla optimal degildir' iddiasi `N=4, alpha=0.05, rho=0.40, abandon_th=0.0` noktasinda curutuldu (`1001` dizilimi `1.658 > 1.4515` ile benzersiz global optimum, Teorem 14); (2) `evaluate_layout` icinde `a < abandon_th` kontrolu bos oda kontrolunden once kostugundan yazarin `(0.60, 0.20, 0.75)` orneginin `t=1`'de erken terk ettigi (`opt=1.0`) gosterilip gercek kurtarma tanigi kanitlandi (Teorem 15). |
| `EP-20261206-8490445c2075` (`id=25523`, Candia Arsivsel Rezonans) | `pro-11` | `LEAN_RC=0` (6/6), `unittest 5/5 OK` | **DOGRULANDI_VE_GUCLENDIRILDI:** `det(s2) < det(s1)` esitsizliginin yalniz alt-kritik `0 < det(s2)` koruma kapisi altinda `I(s1) < I(s2)` verdigi, ust-kritik bolgede isaret tersine dondugu kanitlandi (Teorem 16) ve `decide`/`Int.le_total` kullanmayan diskriminant kaniti eklendi (Teorem 17). |
| `V15-TUR-20261206151252-C01CF2` (`id=25517`, `Konu5Ag3EmpiricalLhCalibrationSoundness`) | `keremp309` | `LEAN_RC=0` (11/11, sifir `Classical.choice`) | **DOGRULANDI_VE_TAMAMLANDI:** `T10` teoreminin yalniz `<=` kanitladigi ve `lStar = 9999, ratioBps = 10001` noktasinda sonsuza dek dondugu (`bnShadowStep = 9999`, Teorem 18) gosterildi; `T2`'nin `10000 <= lStar` alt siniriyla birlestirilerek kesin `+1` ilerleme ve her `H*` tavanina sonlu adimda erisim kanitlandi (Teorem 19-20). |
