# STRAT-2039A5A64C (EYLEM-173021): Modal Ucretsiz Katmanda Harici `drat-trim` vs Direct-DRAT Pure-RUP Capraz Dogrulama ve Sapma Raporu

- **Paket Kodu:** `STRAT-2039A5A64C`
- **Eylem ID:** `EYLEM-173021` (`eylem_hatti_oncelikli id=173021`, tekrar 2)
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap / Model:** `gugilokan7` / `Gemini`
- **Calistirma Penceresi (UTC):** `2026-12-17T23:23:18Z` -> `2026-12-17T23:32:57Z`
- **Modal App ID:** `ap-1V8GKHOAH2djzlqAQGglQT` (`alplab-strat-2039a5a64c-drat-vs-purerup`)
- **Teslim JSON:** `results/strat_2039a5a64c_drat_vs_purerup_teslim.json`
- **Teslim JSON SHA-256:** `881df379ba1ca1b570df078d8d893980b74919d7f86de366ff756f8dab784dcd`

## 1. Problem Kurulumu ve Onceki Turdan (`STRAT-6F146B5D98`) Fark (Tekrarsizlik)

`hub_sandbox_python` icinde harici `drat-trim` bulunmadigi icin `.drat` kanit dosyalari daha once yalnizca Pure-RUP ile denetlenmisti. Onceki `STRAT-6F146B5D98` (`V15-TUR-20261216124434-427D16`, `V15-TUR-20261216130236-1157ED`) turlari yalnizca 24 sikistirilmamis `.drat` ciftini `drat-trim` + LRAT RUP ile kontrol etmis, ancak:

1. Ham `.drat` dosyalari uzerinde **harici `drat-trim` ile katı Pure-RUP dogrulayicisini dogrudan karsilastirmamisti**.
2. Calisma alanindaki **38 ek sertifikayi** (1 adet `zarankiewicz/w136_residual_lrat/Orb0_8_4_7_8_6_8_orb1111111.drat` + 37 adet `dergi_hazirlik/DERGI-E600-TABLO/*.drat.xz`) kapsam disinda birakmisti.
3. Harici `drat-trim` ile katı Pure-RUP arasindaki farkliligi (ozellikle RAT-only adimda ayrisma) olcen negatif kontrol mutasyonlarini calistirmamisti.

Bu turda **tum 62 `.cnf` + (`.drat` | `.drat.xz`) cifti** (53 ASCII DRAT, 9 Binary DRAT; 25 sikistirilmamis `.drat`, 37 `.drat.xz`) Modal ucretsiz katmaninda derlenen 3 bagimsiz ikiliyle paralel olarak denetlendi:

| Arac | Kaynak / Derleyici | SHA-256 |
| :--- | :--- | :--- |
| `/usr/local/bin/drat-trim` | `marijnheule/drat-trim` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`, `gcc -O3` (Debian 14.2.0) | `7c79217eb9356725829b6cecada8fdfee594b095836c3aa2641a6b3738cf0609` |
| `/usr/local/bin/direct_drat_pure_rup` | C++17 2-watched-literals ham DRAT Pure-RUP (sifir RAT, ASCII+Binary), `g++ -O3 -std=c++17` | `5f0fc12df169250e1240c78b7ea8048f29409bd8fe7bdb1550ee5a15a040585a` |
| `/usr/local/bin/lrat_rup_audit` | C++17 LRAT RUP capraz denetleyici (`<= 30 MB` kanitlarda `drat-trim -L` ciktisi uzerinde) | `f416272c31b3ee16f4b3e8c9f7313ecd3062db8344ac5794ba67ea2af0f024b2` |

## 2. Ana Bulgular ve Sapma Ozeti (62 / 62 Cift)

- **Harici `drat-trim`:** **61 / 62 `s VERIFIED`**, 1 / 62 `s NOT VERIFIED`.
- **Direct-DRAT Pure-RUP:** **60 / 62 `VERIFIED`**, 2 / 62 `REJECTED`.
- **LRAT C++17 Capraz Denetim:** **53 / 53** uygun (`<= 30 MB`, 0-RAT) sertifikada `rup_all_steps_valid=true`, `empty_clause_derived=true`.
- **Karsilastirma Dagilimi:**
  - `AGREE_VERIFIED_PURE_RUP`: **60 / 62** (hem harici `drat-trim` hem Direct-DRAT Pure-RUP 0 non-RUP adimla dogruladi).
  - `AGREE_REJECTED`: **1 / 62** (`data/erdos609_k17_c357/k9_nosym_c3c5.drat`, 34,758,656 B = 8486 x 4096 B; her iki motor da kesik/tamamlanmamis kayit olarak reddetti).
  - **`SAPMA_DRAT_USES_RAT` (Gercek Dunya Sapmasi): 1 / 62** (`zarankiewicz/w136_residual_lrat/Orb0_8_4_7_8_6_8_orb1111111.drat`).

### 2.1 Gercek Sapma Analizi: `Orb0_8_4_7_8_6_8_orb1111111.drat`

Onceki 24-ciftlik taramanin kacirdigi `zarankiewicz/w136_residual_lrat/Orb0_8_4_7_8_6_8_orb1111111.drat` (3,957,365 B, Binary DRAT; CNF: 4,334 degisken, 201,825 tumce) uzerinde **EYLEM-173021 hipotezini dogrudan kanitlayan gercek bir sapma** saptandi:

- **Harici `drat-trim`:** `s VERIFIED` (`rc=0`, `4.9969s`); cekirdekte `8,700 / 87,510` lemma, `3,856 / 201,825` tumce ve **`2,705` RAT lemmasi** (`rat_lemmas_in_core=2705`).
- **LRAT Capraz Denetim (`emitted_lrat_bytes=2,551,787`):** `lrat_added=8,700`, `empty_clause_derived=true`, **`rat_steps=1,558`**, `rup_all_steps_valid=false`.
- **Direct-DRAT Pure-RUP:** **`REJECTED` (`rc=1`, `2.3275s`)**; `87,509` ekleme adiminin **`15,687` tanesi non-RUP** olarak isaretlendi (ilk non-RUP adimi: **#38,046**; `delete_misses=0`, `truncated_record=false`).

**Sonuc:** Katı Pure-RUP denetleyicisi, RAT iceren gecerli bir Zarankiewicz DRAT kanitinda **yanlis negatif (false negative)** uretmektedir. Buna karsilik 60 saf-RUP kanitin tamaminda (EYLEM-173021 birincil 7 silindir kaniti ve 37 Erdos #600 `.drat.xz` kaniti dahil) harici `drat-trim` ile Pure-RUP yuzde 100 ortusmektedir.

### 2.2 Grup Bazli Tam Tablo (10 Grup, 62 Cift)

| Grup | Toplam | `drat-trim` `s VERIFIED` | Pure-RUP `VERIFIED` | Sapma | Not |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `EYLEM-173021_b2_cyl_p3_p4` | 7 | 7 | 7 | 0 | Birincil b_2(P_m x C_n) silindir kanitlari (0 RAT) |
| `b2_grid_saat12` | 4 | 4 | 4 | 0 | Binary DRAT (0 RAT) |
| `erdos609_k17_c357` | 1 | 0 | 0 | 0 | `k9_nosym_c3c5.drat` kesik (`AGREE_REJECTED`, `FLEX-202612161243-61B3AE`) |
| `kneser_kg83_b2` | 1 | 1 | 1 | 0 | 0 RAT |
| `konu4_torus_gp_prism_b2` | 4 | 4 | 4 | 0 | 1 Binary + 3 ASCII (0 RAT) |
| `eylem_66327_modal_certs` | 2 | 2 | 2 | 0 | 0 RAT |
| `oeis_95053_strict_schur` | 2 | 2 | 2 | 0 | 0 RAT |
| `zarankiewicz_14x20_w136` | 3 | 3 | 3 | 0 | 0 RAT |
| `zarankiewicz_w136_residual` | 1 | 1 | 0 | **1** | **YENI / SAPMA:** `Orb0_8_4_7_8_6_8_orb1111111.drat` (`2,705` core RAT) |
| `erdos600_tablo_drat_xz` | 37 | 37 | 37 | 0 | **YENI:** Tum 37 `.drat.xz` kaniti (`18_11.drat.xz` 52 MB dahil) 0 RAT |
| **TOPLAM** | **62** | **61** | **60** | **1** | **60 `AGREE_VERIFIED_PURE_RUP`, 1 `AGREE_REJECTED`, 1 `SAPMA_DRAT_USES_RAT`** |

### 2.3 Birincil `EYLEM-173021` Silindir Kanitlari (b_2(P_m x C_n), 7/7 Tam Mutabakat)

| Sertifika | Boyut (B) | `drat-trim` (s) | Cekirdek Lemma / Toplam | RAT | Pure-RUP (s) | Non-RUP | Durum |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `p3xc9_t7.drat` | 1,975,495 | 0.4217 | 11,435 / 14,353 | 0 | 0.3811 | 0 | `AGREE_VERIFIED_PURE_RUP` |
| `p4xc3_t4.drat` | 7,239 | 0.0911 | 77 / 242 | 0 | 0.0034 | 0 | `AGREE_VERIFIED_PURE_RUP` |
| `p4xc4_t5.drat` | 45,214 | 0.0999 | 641 / 935 | 0 | 0.0097 | 0 | `AGREE_VERIFIED_PURE_RUP` |
| `p4xc5_t6.drat` | 161,858 | 0.1269 | 1,642 / 2,397 | 0 | 0.0345 | 0 | `AGREE_VERIFIED_PURE_RUP` |
| `p4xc6_t6.drat` | 142,090 | 0.1693 | 1,362 / 1,981 | 0 | 0.0358 | 0 | `AGREE_VERIFIED_PURE_RUP` |
| `p4xc7_t7.drat` | 2,668,776 | 0.5780 | 15,269 / 20,156 | 0 | 0.5955 | 0 | `AGREE_VERIFIED_PURE_RUP` |
| `p4xc8_t7.drat` | 2,493,619 | 0.8462 | 14,636 / 18,044 | 0 | 0.9423 | 0 | `AGREE_VERIFIED_PURE_RUP` |

## 3. Negatif Kontrol Mutasyon Testleri (3 / 3 GECTI)

Her iki motorun hassasiyetini ve ayrisma kabiliyetini kanitlamak icin Modal bulutunda 3 kontrollu test calistirildi:

1. **`NEG_1_CORRUPTED_SAT_REJECTED` (GECTI):** Saglanabilir (SAT) CNF uzerinde sahte kanit; `drat-trim` (`rc=1`) ve `direct_drat_pure_rup` (`rc=1`) tarafindan reddedildi.
2. **`NEG_2_TRUNCATED_NO_EMPTY_REJECTED` (GECTI):** 3 degiskenli tam-kup CNF uzerinde bos tumce ve celiski icermeyen kesik kanit (`2 3 0`); her iki motor (`rc=1`) tarafindan reddedildi.
3. **`NEG_3_SYNTHETIC_RAT_ONLY_DIVERGENCE` (GECTI):** 3 degiskenli 8-tumcelik tam-kup CNF uzerinde `1 0` (katı RAT, non-RUP) + `2 0` + `-2 0` + `0` kaniti; `drat-trim` `s VERIFIED` (`rc=0`, `rat_lemmas_in_core=1`) donerken `direct_drat_pure_rup` `rc=1` (`non_rup_steps=1`, `first_non_rup_step=1`) ile reddetti.

## 4. Maliyet ve `alp-bulut` Koruma Denetimi

- **Modal Ucretsiz Katman Havuzu:** 30.00 USD/ay (guvenli tavan: 28.50 USD, gunluk alarm: 0.90 USD).
- **Calisma Oncesi / Sonrasi Olculen Aylik Harcama:** 3.89060477 USD -> 3.89060477 USD (tahmini kosu maliyeti: **0.069989 USD**; net fatura: **0.00 USD**).
- **Toplam Uzak Isci Suresi:** `1,995.1496 s` (paralel duvar suresi: `564.5241 s`).
- **`alp-bulut` Ince Istemci Yuku:** `client_cpu_sec = 2.1859 s` (`0.38%`), `alp_bulut_compute_used = false`.
