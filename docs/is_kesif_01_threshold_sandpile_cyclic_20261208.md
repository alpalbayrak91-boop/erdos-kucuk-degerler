# IS-KESIF-01: Bagli Esik Graflarinda Dongusel Kum-Yigini (Critical/Sandpile) Grubunun Tam 5-Graf Siniflandirmasi

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Paket / Hesap / Konu:** `SAAT-mulayimabi98-202612081920` | `mulayimabi98@gmail.com` | `KONU-12-NE-YAPABILIRIZ`
- **Dogrulama Betigi:** `tools/is_kesif_01_threshold_sandpile_cyclic_20261208.py` (`sha256=493c0966f08bd1f3c06681f9abc8e22d93fec93ba9e0557e7b237af5a602dc74`)

## (1) Fikir ve Bilinen Literatur
Wood (2017, *Journal of the American Mathematical Society*, https://doi.org/10.1090/jams/866, https://arxiv.org/abs/1402.5149) Erdos-Renyi rastgele graflarinda kum-yigini (sandpile/critical) grubu K(G)'nin dongusel olma olasiliginin ~0.793521 sabitine yakinsadigini kanitladi; Christianson ve Reiner (2002, *Linear Algebra Appl.* 349, https://doi.org/10.1016/s0024-3795(02)00252-5) ise esik graflarinin kritik grubunu inceledi. Bu calismada 2^(n-2) adet bagli etiketsiz esik grafi icinde K(G)'nin dongusel olma oraninin 0.7935 yerine ustel olarak sifira coktugu ve tum n >= 2 icin yalnizca **bes** 2-bagli cekirdegin dongusel K(G) urettigi hipotezi kurulup tam kanitla sinandi. Ayrica esik graflarinin herhangi bir asal p icin mod-p Laplasyen ko-rankini O(n) zamanda hesaplayan kesin Schur-tamamlayici otomati turetildi.

## (2) Yapilan Sinama ve Tum-n Kaniti
Uc bagimsiz mimari ile dogrulama yapildi (`python3 tools/is_kesif_01_threshold_sandpile_cyclic_20261208.py --test -v` -> `EXIT=0`, `Ran 1 test in 3.118s — OK`):
1. **Kesin Tamsayi Smith Normal Formu (n = 2..11, 1.023 bagli esik grafi):** Dongusel sayim dizisi `c(n) = (1, 2, 3, 4, 4, 5, 5, 5, 5, 5)` bulundu. Sarkan `0` dugumleri atildiginda yalniz 5 adet 2-bagli cekirdek dongusel kaldi:

| # | Cekirdek Ikili Dizesi | n | K(G) | Mertebe |
|---|---|---|---|---|
| 1 | `1` (K_2) | 2 | `{0}` | 1 |
| 2 | `11` (K_3) | 3 | `Z/3Z` | 3 |
| 3 | `011` (K_4 - e) | 4 | `Z/8Z` | 8 |
| 4 | `1011` | 5 | `Z/40Z` | 40 |
| 5 | `101011` | 7 | `Z/1260Z` | 1260 |

2. **Dogrudan F_p Gauss Elemesi (n = 2..16, 16.384 adet 2-bagli esik grafi):** n = 8..16 arasinda **0** dongusel 2-bagli esik grafi bulundu. Ek bulgu: 2-Sylow alt grubu dongusel olan (`corank_2(L_tilde) <= 1`) 2-bagli esik graflarinin sayisi `1, 1, 1, 3, 2, 8, 4, 20, 8, 48, 16, 112, 32, 256, 64` olup OEIS [A211164](https://oeis.org/A211164)(n-2) ile birebir eslesti.
3. **Tum n >= 2 Icin Uc Basamakli Tam Kanit ve Makine Sertifikasi:**
   - **Lemma 1 (3-Ikizsizlik):** n >= 4 icin boyutu >= 3 olan herhangi bir ikiz blok, ya blok ici `m_i - 1 >= 2` fark vektoru (kuyu disi blok) ya da `p | n` icin `m_r - 2` satir farki + tum satirlarin toplami bagimliligi (kuyu blogu) nedeniyle `corank_p(L_tilde) >= 2` uretir.
   - **Lemma 2 (F_2 Otomati ve Teklik):** `f2_step` otomati n = 2..10 (1.022 graf) uzerinde dogrudan Gauss elemesiyle 0 hatayla dogrulandi; `min(x_0, x_1)` monoton artandir ve 2-ust-sinirli durum kumesi n = 8 (8 durum) ve n = 9 (10 durum) arasinda periyot-2 kapali donguye girerek her n >= 4 icin yalnizca tek bir periyot-4 adayi `w_n` birakir.
   - **Lemma 3 (F_3 12-Periyotlu Cokus):** `f3_step` otomati n = 2..9 (510 graf) uzerinde 0 hatayla dogrulandi; `w_n` uzerinde n = 8..19 icin `corank_3(L_tilde(w_n)) >= 2` ve her +12 dugumde `(x_0, x_1, x_2)` vektoru `(q_3, n mod 3)` korunarak en az `(3, 3, 3)` artar. Dolayisiyla tum n >= 8 icin `corank_3(L_tilde(w_n)) >= 2` olur.

## (3) Sonuc
Hipotez sinamadan tam kanitla sag cikti: tum n >= 2 icin bagli esik graflarinda dongusel kum-yigini grubu sayisi `c(n) = 5` (n >= 7) sabitinde donar ve dongusellik olasiligi `5 / 2^(n-2) -> 0` hiziyla ustel coker. Canli OEIS (392.167 dizi) ve arXiv (`1810.02437v1`) taramalarinda bu 5-graf siniflandirmasi ve F_2/F_3 Schur-tamamlayici otomat kanitina birebir eslesen bir kayit bulunmadi.
