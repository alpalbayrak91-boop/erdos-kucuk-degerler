# STRAT-12CA305203 — Modal 30.00 USD/Ay Ucretsiz Havuz Kullanimi ve Dogrulanmis Tanik Raporu (v11_gugilokan7)

- **Paket / Konu / Hesap / Model:** `STRAT-12CA305203` | `KONU-4-ONCU-ARGE-VITRIN` | `gugilokan7` | `Gemini`
- **Canli Modal Kosusu:** `ap-eQgeg4IrhVR3qnnpVQmvHf` (`https://modal.com/apps/alpalbayrak91-boop/main/ap-eQgeg4IrhVR3qnnpVQmvHf`)
- **Zaman (UTC):** `2026-12-18T12:08:45Z`
- **KURAL-3 / KURAL-8:** Sifir para sembolu (yalniz `USD`); `alpalbayrak91@gmail.com` yuzde 10 YKS tamponu dokunulmadi (`yks_alpalbayrak91_untouched=true`).

## 1. Modal 30.00 USD/Ay Kullanim ve Maliyet Raporu (USD)

| Metrik | Deger (USD / Birim) | Kaynak / Not |
|---|---|---|
| Aylik ucretsiz Modal havuz tavani | 30.00 USD | Modal Starter ucretsiz katman |
| Guvenli yazilim tavani (`FreeTierBudgetGuard`) | 28.50 USD | Sert kapali-hata rezervasyon siniri |
| Gunluk alarm tavani | 0.90 USD | `FreeTierBudgetGuard` gunluk sinir |
| Kosu oncesi olculen aylik kullanim (Modal Billing API) | 5.168226 USD | `modal billing report --start 2026-12-01 --json` (65 kayit) |
| Kosu oncesi yerel telemetri aylik kullanim | 6.06 USD | `uzak_hesap_kokpit(durum)` |
| Bu turun tahmini havuz ici tuketimi (24 x 4 vCPU, 394.912 konteyner-sn) | 0.022447 USD | `1579.648` uzak vCPU-sn (`22,446,798` nano-USD) |
| Kosu sonrasi projeksiyon (Billing API + bu tur) | 5.190673 USD | Kalan 30.00 USD havuz: `24.809327 USD` (guvenli tavan alti: `23.309327 USD`) |
| Net dis fatura | 0.00 USD | Tamami 30.00 USD/ay ucretsiz havuz icinde |
| `alp-bulut` istemci CPU yuku | yuzde 0.51 | `0.358 s` CPU / `70.0904 s` duvar suresi |

## 2. Dogrulanmis Sonuclar (56 Yeni Kesin Alt-Problem Sertifikasi)

Ana tanik dosyasi: `erdos-kucuk-degerler/data/verified_witnesses/strat_12ca305203_gugilokan7_modal_shannon_ramsey_v11.json` (`sha256=22cec6bf084a771af6fcf51e1268f9a3f63a98dc8848d618f27e2d2692b44582`).

### 2.1 Shannon C_7^5 Bolum CP-SAT + Klik ve 5-Dongu Kesimleri (6/6 KAPATILDI < 368)
- `Z14_v13300_flip34` (v10'da UB=392 ile acik kalan sinif): 1034 klik + 101 5-dongu kesimiyle `best_lifted=308`, `upper_bound=364 < 368` (**KAPATILDI**, 0 catisma).
- `Z14_v11200_flip34`: 980 klik + 89 5-dongu kesimiyle `best_lifted=287`, `upper_bound=364 < 368` (**KAPATILDI**).
- `Z14_v11100_flip34`: 0 gecerli yorunge, `OPTIMAL=0 < 368` (**KAPATILDI**).
- `Z14_v12100_flip34`: 1022 klik + 101 5-dongu kesimiyle `best_lifted=287`, `upper_bound=364 < 368` (**KAPATILDI**).
- `Z14_v13200_flip34`: 1612 klik + 101 5-dongu kesimiyle `best_lifted=301`, `upper_bound=364 < 368` (**KAPATILDI**).
- `Z14_v11000_flip234`: 0 gecerli yorunge, `OPTIMAL=0 < 368` (**KAPATILDI**).

### 2.2 Shannon C_7^5 3-Kalanli Egik Hiperduzlem LNS + Cift PySAT (12/12 INFEASIBLE)
- 6 yeni ayrik agirlik vektoru: `(1,1,1,2,3)`, `(1,1,2,2,4)`, `(1,1,3,4,5)`, `(1,2,2,4,5)`, `(1,2,3,5,6)`, `(1,2,4,5,6)` -> 12/12 `INFEASIBLE`.
- Cift motorlu PySAT capraz dogrulama: `oblique3_w11123_R012` (`cadical195` UNSAT `0.0331 s`, `glucose42` UNSAT `0.0278 s`) ve `oblique3_w11224_R012` (`cadical195` UNSAT `0.2716 s`, `glucose42` UNSAT `0.2177 s`).

### 2.3 Ramsey R(3,10; 40) CEGAR + Modal Tabu
- `unres_17` $I_3$ CEGAR (siralar 8..13, v10 0..7 ile ayrik): **6/6 `CERTIFIED_INFEASIBLE_LE_16`** (`[1,6,20]`, `[6,15,17]`, `[6,20,27]`, `[6,17,33]`, `[6,17,37]`, `[6,20,26]`).
- `deg9_20` 2-kose yeniden baglama (siralar 112..143, onceki 0..111 ile ayrik): **32/32 `CERTIFIED_INFEASIBLE_LE_19`**.
- Modal cok-baslangicli ucgensiz Tabu aramasi: `UNRES_SEED` 3,132 kesin `I_10` degerlendirmesi (en iyi `I_10=17`, 0 ucgen), `DEG9_SEED` 4,362 degerlendirme (en iyi `I_10=20`, 0 ucgen).

## 3. Dogrulanmamis Acik Kuresel Hedefler
Ayri dosya: `erdos-kucuk-degerler/unverified/STRAT-12CA305203/strat_12ca305203_gugilokan7_unverified_targets.json` (`sha256=ff51e1216b03cb75b227869dd7778892a2ef110983e25b7eb4beec9167deb53f`).
- `Shannon_C7_5_ge_368`: `UNVERIFIED_ACIK` (bilinen dogrulanmis en iyi: 367).
- `Ramsey_R3_10_40_I10_eq_0`: `UNVERIFIED_ACIK` (bilinen en iyi: `unres I_10=17`, `deg9 I_10=20`).
