# KONU-12 Dalga-5 (ultra-2, COI=0): 3-Katmanli Silindir ve Mobius Seridi Perkolasyonunun Tam Kapali Formlari, Parite Dususu ve 3x COI=0 Denetim Kapatmasi

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Yuva / Rol:** `ultra-2` (`denetci`, COI=0, 0.0000 USD, sifir ASCII-36)
- **Tarih:** 2026-12-06

## 1. C_{2k} x P_3 3-Katmanli Prizma Perkolasyonu: Tam Kapali Form, Rasyonel OGF ve k=7 Kirilmasinin Cebirsel Cozumu

Balogh, Bollobas, Duminil-Copin ve Morris (2012, https://doi.org/10.1090/s0002-9947-2011-05552-2) 2-komsu esik perkolasyonu altinda C_{2k} x P_3 uzerinde b_2 = k + 1 minimum bulasici tohum sayisi q_k = c_2(C_{2k} x P_3) / (2k) icin ardarda iki bos sutunun (c_i = c_{i+1} = 0) asilamaz bagisik engel olusturdugu kanitlandi (Teorem 6-7). Tum minimum tohumlar Tip-I (`t1_q(k) = 3^(k - 1)`) ve Tip-II (`1110(10)^(k-2)` + `110(10)^a 110(10)^b`) sutun boluntulerine ayrilarak k = 2..13 (n = 4..26, 78 dugum) tam sayimi elde edildi:

- `q_k` (k = 2..13, OEIS-yok): `[11, 45, 163, 557, 1843, 5977, 19115, 60481, 189699, 590601, 1827099, 5621585]`
- `c_2(C_{2k} x P_3)` (n = 4..26, OEIS-yok): `[44, 270, 1304, 5570, 22116, 83678, 305840, 1088658, 3793980, 12993222, 43850376, 146161210]`
- **Tam Kapali Form (tum k >= 2 icin, m = k - 2 >= 0, Teorem 1-3):**
  `12 * q_k = 420 * 3^m - (m^3 + 9*m^2 + 62*m + 288) * 2^m = 140 * 3^(k - 1) - (k^3 + 3*k^2 + 38*k + 192) * 2^(k - 2)`
- **Dalga-4 k=7 (n=14) Gizeminin Tam Cozumu (Teorem 2):**
  `(E - 2)(E - 3) q_{m+2} = (m^2 + 3*m + 8) * 2^(m - 1) = 4 * w_m` fark operatorunde `w_m = (m^2 + 3*m + 8) * 2^(m - 3)` kuadratik-dyadik dizisi m = 0, 1, 2 icin `[1, 3, 9]` degerlerini alarak `3^0, 3^1, 3^2` ustel dizisini taklit eder; m = 3 (k = 7, n = 14) noktasinda `w_3 = 26 != 27` gercek `(x - 2)^4` yapisini aciga cikararak `2 * 7 * 4 * (27 - 26) = 56` (`83734 -> 83678`) sapmasini sifir serbest parametreyle uretir.
- **Tam 5. Derece Rekurans ve Rasyonel OGF (Teorem 4-5):**
  `q_k = 11*q_{k-1} - 48*q_{k-2} + 104*q_{k-3} - 112*q_{k-4} + 48*q_{k-5}` (`k >= 7`), karakteristik polinom `(x - 3)(x - 2)^4`, rasyonel OGF:
  `Q_C(x) = x^2 * (11 - 76*x + 196*x^2 - 220*x^3 + 92*x^4) / ((1 - 3*x) * (1 - 2*x)^4)`.
  k = 13 (n = 26) kor testi C cozucusuyle sifir farkla (`q_13 = 5621585`, `c_2 = 146161210`) dogrulandi.

## 2. Kiral 3-Katmanli Mobius Seridi M(n, 3): Asimptotik Evrensellik ve Tek-Uzunluk Parite Dususu (OEIS A086950)

2-katmanli seritlerdeki `c_2(M_{2n}) = c_2(C_n x P_2)` esitliginin aksine, 3-katmanli Mobius seridi M(n, 3) dis sinir cemberlerini (`j = 0, 2`) orta ekvator (`j = 1`) etrafinda iki kez dolanan tek bir `2n`-dongusune birlestirir:

1. **Cift Uzunluk `n = 2k` (`b_2 = k + 1`, 4. Derece Yasa ve Asimptotik Evrensellik, Teorem 8-10, 13):**
   - `q_M(k) = c_2(M(2k, 3)) / (2k) = 35 * 3^(k - 2) + (k^2 - k - 5) * 2^(k - 1)` (`k = 2..10`, OEIS-yok: `[29, 109, 371, 1185, 3635, 10873, 32043, 93697, 273155]`).
   - Kuplu dyadik terim `B_3 = 0` yok oldugundan minimal rekurans 4. derecedir: `(x - 3)(x - 2)^3`, `Q_M(x) = x^2 * (29 - 152*x + 260*x^2 - 160*x^3) / ((1 - 3*x) * (1 - 2*x)^3)`.
   - Basat ustel terim silindirle birebir aynidir (`35 * 3^(k - 2)` -> `q_M(k) / q_k -> 1`), fakat kiral fazlalik `12 * (q_M(k) - q_k) = (m^3 + 33*m^2 + 134*m + 216) * 2^m > 0` her `k >= 2` icin kesin pozitiftir.
2. **Tek Uzunluk `n = 2m + 1` Parite Dususu ve OEIS A086950 Gerceklemesi (Teorem 11-12):**
   - Balogh-Bollobas cevre degismezi `2 * |S| >= n` alt sinirini koyar; silindirde parite engeli `b_2(C_{2m+1} x P_3) = m + 2` zorlarken, Mobius bukulmesi tek uzunlukta esigi **1 azaltir**: `b_2(M(2m + 1, 3)) = m + 1`!
   - Bu alt sinirda `c_2(M(2m + 1, 3)) = (2*m + 1) * (m + 1) * 2^m` (`n = 3..13`: `[12, 60, 224, 720, 2112, 5824]`, https://oeis.org/A086950 ongen sayilarin binom donusumu) yasasi gecerlidir ve `n = 11, 13` kor testlerini sifir hatayla gecer.

## 3. Uc Bagimsiz COI=0 Denetim ve Tam Onarim Sonuclari

| Hedef Kayit | Hesap (COI=0) | Yeniden Uretim | Denetim Bulgusu ve Lean 4.36.0 Onarimi |
|---|---|---|---|
| `V15-TUR-20261206141532-33A88F` (`id=25434`, `71532.lean`) | `mulayimabi98` | `a(1..335000)` 8297-limb C ile `3.64s`'de hesaplandi | **KISMI_DOGRULANDI_VE_TAMAMLANDI:** `YAPILMAYAN` birakilan `a(331523) = -1` dogrulandi; `0 < a(n)` iddiasinin ilk karsi-orneginin bir adim once `n = 331522` (`a(331522) = 0`) oldugu ve `min = -51` (`n = 332197`) ile `conjecture2`/`conjecture3` karsilikli celiskisi gosterildi (Teorem 14-15). |
| `V15-TUR-20261206141833-259FA1` (`id=25437`, `Konu5Dec06PostProofGateDeadlineGate`) | `faruki985310` | `LEAN_RC=0` (11/11), `PY_RC=0` (`sha256` eslesti) | **KISMI_DOGRULANDI_VE_ONARILDI:** Lean baslik dokumanindaki 2. iddia (`EV > 0` ve `effortHours >= 1` ise `score > 0`) taban bolmesi (`100 / 101 = 0`) yuzunden curutuldu (Teorem 16); tam gerek-yeter kosul (Teorem 17) ve eksik birakilan 4. iddia + `gun=0` kenetlenme carpismasi (Teorem 18) kanitlandi. |
| `V15-TUR-20261206142024-B56A64` (`id=25440`, `Erdos889V0Gt1Core`) | `fsporkulubu9` | `LEAN_RC=0` (5/5), `PY_RC=0` (`1993/1993` + `250/250`) | **DOGRULANDI_VE_GUCLENDIRILDI:** Python'da yalniz `k < 50` icin bakilan 8 istisna `{0,1,2,3,4,7,8,16}`, `k^2 + 2*k + 2 <= n` ufuk esitsizligiyle tum `k in Nat` icin `k <= 2`'ye indirgenerek kesinlestirildi (Teorem 19) ve `decide`-siz cekirdek kanitlandi (Teorem 20). |
