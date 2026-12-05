# STRAT-0A9C958BF1: 3-Parcali Kuyruk — n=8 Tam 11.117 Bagli Graf FIFO_3 Taramasi ve G_{K_r}(L) Faz Gecisi (r=4 Izole Anti-Paradoks Teoremi)

- **Paket:** `STRAT-0A9C958BF1` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `gugilokan7@gmail.com`
- **Yazar:** Alp Albayrak (ORCID `0009-0008-9737-4477`) | **Maliyet:** `0.0000 USD`

## 3-Parcali Kuyruk ve Butce Disiplini (Parca Basina 20 dk Sinir)

| Parca | Kapsam | Zaman Siniri | Olculen Sure | Durum |
|---|---|---:|---:|---|
| 1 | `nauty-geng -c 3..8` (`n=8`: 11.117 graf, `g6` SHA-256 parite) + tam `FIFO_0..3` taramasi + `G_{K_r}(L)` tablosu | 20 dk | 3.52 sn | Tamamlandi |
| 2 | `G_{K_r}(L)` tum $r \ge 2$ icin `H_0(r,L), H_1(r,L), H_2(r,L)` sembolik kapali form ve faz gecisi dogrulamasi | 20 dk | 54.0 sn | Tamamlandi |
| 3 | Lean 4.36.0 (`Init` saf, `sorry` yok, `decide` yok) `G_Kr_L_fifo2_r4_isolated_antiparadox.lean` derlemesi | 20 dk | Canli derleme | Tamamlandi |

## Parca 1: n=3..8 Tam FIFO_3 Sayimi (Ilk Kez Tum 11.117 n=8 Bagli Graf)

Onceki paketler (`STRAT-023F0A0F33`, `STRAT-2D9F9A31E7`, `STRAT-2643DB8ADE`) `n=8` uzerinde `FIFO_3` taramasini yalnizca 263 graflik `H_2 > H_1` altkumesinde yapmisti. Bu paket tum 11.117 bagli grafta tam `FIFO_0..3` taramasini `0` yakinsama hatasiyla tamamladi (`n8_connected.g6` SHA-256 `37010dfb9ca35c86bcbfd488c3e4cadcb3e918dc8c6acebd81ea966e79c35a84`, onceki `H_0/H_1/H_2` sayimlariyla birebir parite: `H_1>H_0: 1`, `H_2>H_1: 263/68/39`, `H_2>H_0: 0`).

- **`n=8` tam `FIFO_3` bulgulari:** `H_3 > H_2`: **1.295** (`325` $\delta\ge 2$, `178` 2-bagli; 1.185 graf `H_2>H_1` disinda), `H_3 > H_1`: **504** (`24` $\delta\ge 2$, `13` 2-bagli; 434 graf `H_2>H_1` disinda), `H_3 > H_0`: **0**.
- **Benzersiz 2-bagli kesin artan yavaslama tanigi (`H_1 < H_2 < H_3`):** `gid=2625`, `g6=G?qadk` (`m=11`, `7->5`): `H_0=766/103`, `H_1=1929/410`, `H_2=24677/5175`, `H_3=6122/1265` (`H_2-H_1=26999/424350`, `H_3-H_2=4043/56925`).
- **4 yeni OEIS adayi (OEIS 2026-01 yerel 392.167 dizide 0 eslesme):** `0,2,4,24,166,1295` (`H_3>H_2` bagli), `0,1,2,11,68,504` (`H_3>H_1` bagli), `0,0,0,3,22,178` (`H_3>H_2` 2-bagli), `0,0,1,8,46,325` (`H_3>H_2` $\delta\ge 2$).

## Parca 2: G_{K_r}(L) Evrensel Kapali Formu ve r=4 Izole Anti-Paradoks Kesfi

`G_{K_r}(L)` klik-cevrim ailesinde (`K_r` + iki komsu dugumle `0`'a bagli `C_L`) sembolik Markov zinciri cozumleri:
- $H_0(r, L) = \frac{4L + r^2 - r + 8}{r}$ ($r \ge 2$)
- $H_1(r, L) = \frac{(4r^3 - 6r^2 - 6r)L + r^5 - 2r^4 + 7r^3 - 9r^2 - 14r - 3}{(r+1)(r^3 - r^2 - r - 3)}$ ($r \ge 3$)
- $H_2(r, L) = \frac{(16r^5 - 112r^4 + 216r^3 - 40r^2 - 80r)L + 3r^7 - 23r^6 + 78r^5 - 180r^4 + 195r^3 + 89r^2 + 4r - 100}{(r+1)(3r-2)(r^4 - 5r^3 + 4r^2 - 2r + 26)}$ ($r \ge 4$)

**Yeni Teorem:** Onceki `r=2,3,4` uclulemesi `r>=5` icin genellenmez: `r=4` ($G_{K_4}(L)$) $r \ge 3$ icinde negatif $L$-egimli (`-24/1025`) **tek izole anti-paradoks** klik derecesidir. Tum $r \ge 5$ icin $H_2(r,L) - H_1(r,L)$ egimi kesin pozitiftir ve $L \ge r + 16$ icin $H_2(r,L) > H_1(r,L)$ yeniden ortaya cikar ($r=5$ icin keskin esik: $L=20 \Rightarrow -1249/34684 < 0$, $L=21 \Rightarrow +111/34684 > 0$). Ayrica evrensel $k$-platosu ($H_3 = H_2$) yalniz $r \in \{2,3,4\}$ icin gecerlidir ve $r=5$'te kirilir.

## Parca 3: Lean 4.36.0 Formallestirmesi

`formal/G_Kr_L_fifo2_r4_isolated_antiparadox.lean` dosyasi `Init` tabanli, `sorry` ve `decide` kullanmadan 8 sembolik teoremi (`g_kr_den1_pos`, `g_kr_den2_pos`, `g_kr_slope_num_pos`, `g_kr_cross_identity`, `g_kr_reemergence_all_r_ge_5`, `g_kr_r4_isolated_antiparadox`, `g_kr_r5_sharp_threshold_L20_L21`, `g_kr_r3_g_tri_all_L_ge_4`) ispatlar.
