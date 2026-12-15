# ZAR14X20-N8EQ3-CEPHESI-01: Zarankiewicz z(14, 20; 3, 3) (w = 134) P2 (8:3,7:10,6:5,5:2) Tam Kapanisi (ORB3[3] 7-Sutun Cift-MBF + 7-Cekirdek + 8-Klik Elemesi) ve c_max = 7 (4 Profil) Venn-MIR/MBF Tanilamasi

- **Yazar:** Alp Albayrak, Bagimsiz arastirmaci, Istanbul, Turkiye (ORCID: `0009-0008-9737-4477`)
- **Tarih / Paket / Hesap:** `2026-12-15` | `FLEX-202612120344-AAB9A6` | `KONU-3-LEAN4-META-DENETIM` | `veira8897` | Maliyet: `0.0000 USD`
- **Ust Temel:** `BLG-OM-9EB3A866` (`V15-TUR-20261212034410-C4B6FE`, kosulsuz `n_8 <= 3`), `ZAR14X20-ZINCIR-BIRLESTIR-01` (`1,827 / 1,857` birlesik zincir), `ZAR14X20_W134_N8EQ3_P1P2_MONOGRAFI_20261214.md` (`P1` tam kapanisi + `P2 ORB3[16]` kapanisi).

## 1. Yonetici Ozeti ve Sayisal Ilerleme

Bu turda iki paralel cephe birlikte yurutulmustur:
1. **`n_8 = 3` Cephesi — `P2 = 8:3,7:10,6:5,5:2` TAMAMEN KAPATILDI (`ORB3[3]`):**
   - `P2`'nin acik kalan tek yorungesi olan `ORB3[3]` (4. sutun WLOG `3277`), yeni **3-Dalgali 6-Sutun + Yinelenen 7-Sutun + 7-Sutun Cift-MBF + 7-Cekirdek + Kesin 8-Klik MBF** boru hatti ve `T5461` (`k in {6, 7, 8}`) + `core3` alt-kume elemesi ile **1,157 kesin tamsayili Farkas + 10 asikar havuz-tukenme = 1,167 sertifika** ile tamamen kapatildi.
   - **Zincir B ilerlemesi:** `1,820 -> 1,821 / 1,857` (`%98.06`, acik `37 -> 36`).
   - **Birlesik Zincir (`open79` + Wave 1/2 + P1 + P2) ilerlemesi:** `1,835 -> 1,836 / 1,857` (`%98.86`, kalan acik profil `22 -> 21`: `4` `c_max=7` + `7` `n_8=1` + `8` `n_8=2` + `2` `n_8=3`).
   - **Kosulsuz yapisal sinir:** `n_8 >= 3, n_7 >= 10` sinifinin **%100'u** kapatilmistir. `n_8 = 3` cephesinde yalniz **2** profil (`P3 = 8:3,7:9,6:7,5:1`, `4` yorunge; `P4 = 8:3,7:8,6:9`, `5` yorunge; toplam `9` yorunge) acik kalmistir.
2. **`c_max = 7` Cephesi (Birlesik Zincirde Kalan 4 Profil) — Nicel Venn-MIR + 3-Sutun MBF + CP-SAT Tanilamasi:**
   - `C1 = 7:16,6:3,4:1`, `C2 = 7:16,6:2,5:2`, `C3 = 7:15,6:4,5:1`, `C4 = 7:14,6:6` uzerinde 2-sutunlu Venn-MIR sabit noktasi `(7,7)` kesisimini tum 4 profilde `[1, 2, 3, 4, 5]` araligina indirgemistir.
   - 3-sutunlu Venn-MIR, `52` adet `(7,7,7)` yorungesini sirasiyla `25` (`C1`), `27` (`C2`), `32` (`C3`), `35` (`C4`) yorungeye dusurmustur.
   - 3-sutunlu MBF, `C1` uzerinde uc (`ov in {1, 5}`) `(7,7,7)` yorungelerinin **`11 / 19`'unu** (ozellikle `s7 = 0, ov = 5` yorungelerinin tamamini) dogrudan elemistir.

## 2. `P2 = 8:3,7:10,6:5,5:2` (`ORB3[3]`) Kanit Mimarisi

`FINAL4` paketinde (`SHA-256 6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220`) bagimsiz dogrulanmis `orb3_typeA_pigeonhole_max4` (`n_A <= 4 < 10`) ve `fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat` (`|T5461| <= 8`) bariyerleri uzerine, `fixed4 = cols3 + [3277]` altinda baslangic `s5` havuzu `13` `canon5_s3` yorungesi ve `548` maskeden olusur:

| Dalga | Hedef `rep5` Yorungeleri | Yontem | Elenen Alt-Yorunge / Cift / Klik | Kalan `s5` Havuzu |
|---|---|---|---|---|
| **Dalga 1** | `4887, 12375, 12629, 12630, 13070, 13077` (`6` yorunge, `207` maske) | 6-sutunlu MBF (`canon6_32box`) + kisitli MBF | `73 + 76 + 103 + 108 + 22 + 31 = 413` alt-6-sutun + `6` final | `7` yorunge, `341` maske |
| **Dalga 2** | `4879, 13063` (`2` yorunge, `18` maske) | 6-sutunlu + yinelenen 7-sutunlu oz-sikistirma (`2` tur) | `4879`: `147 -> 129 -> 64 -> KILLED`; `13063`: `130 -> 128 -> 0 -> KILLED` | `5` yorunge, `323` maske |
| **Dalga 3a** | `1367` (`1` yorunge, `96` maske) | 6-sutun (`60`) -> iter0 (`56`) -> 7-sutun cift-MBF (`348/522` cift yorungesi elendi, `342` cift kaldi) -> 7-cekirdek (`50`) -> **40 / 40** `K_{3,3}`-serbest 8-klik MBF | `60` sub6 + `2` iter0 + `348` pair_orb + `40` 8-klik | `4` yorunge, `227` maske |
| **Dalga 3b** | `4439` (`1` yorunge, `96` maske) | 6-sutun -> iter0 -> 7-sutun cift-MBF (`149` cift yorungesi elendi) -> 7-cekirdek -> **12 / 12** `K_{3,3}`-serbest 8-klik MBF | `54` sub6 + `0` iter0 + `149` pair_orb + `12` 8-klik | `3` yorunge (`T5461` + `core3`) |
| **`T5461` Bolunmesi** | `k in {6, 7, 8}` (`24 + 12 + 6 = 42` klik yorungesi) | `core3 = [3889, 12529, 13069]` uzerinde dogrudan MBF (`40/42`) + `core3` alt-kume MBF (`2/42`) | `42 / 42` dal (`0` sag kalan) | **BOS (TAM KAPANIS)** |

## 3. Bagimsiz Dogrulama ve Pure-Init Lean 4.36.0 Kanitlari

- **Sertifika Paketi (yerel VM'de uretildi ve dogrulandi):**
  - `zar14x20_w134_n8eq3_p2_orb3_certs_20261215.json.xz`: Ham JSON `1,235,827` B | XZ `258,732` B | SHA-256 `e97f71a13c47f13b1762689924a9ed4711188cbbf967b10c000d44a3a0f95785`.
  - `verify_zar14x20_w134_n8eq3_p2_orb3_20261215.py` (`python3 -O`, `%100` stdlib, `0` float, `0 ast.Assert`, `0` ASCII-36): **`VERIFIED_OK`** (`15.415s`, `1,157` kesin tamsayili Farkas + `10` asikar havuz-tukenme = `1,167` sertifika, `42` `T5461` dali).
- **Pure-Init Lean 4.36.0 Modulu (`zarankiewicz/Zar14x20W134N8Eq3P2Closure20261215.lean`):**
  - `hub_sandbox_lean` uzerinde `exit_code = 0`, bos `stderr`, `0 sorry`, `0 native_decide`, sifir dis import.
  - Evrensel teoremler (`decide` kullanmadan, aksiyomlar `[propext, Classical.choice, Quot.sound]`): `farkas_bounded_soundness`, `kcore_step_preserves_clique`, `pair_mbf_kcore_clique_refutation_soundness`, `t5461_core3_split_soundness`.
  - Sonlu muhasebe (`decide` ile acikca denetlenmis): `p2_orb3_accounting_update`.

## 4. Olumsuz Bulgular ve Kalan Cephe

1. **`c_max = 7` 2-sutunlu MBF yetersiz:** Her 4 profilde (`C1..C4`) `(7,7)` cifti uzerinde 2-sutunlu MBF `ov in {1..5}` araligindan `0` deger eledi (`212.7s`); en az 3-sutunlu/4-sutunlu MBF veya simetri-kirmali SAT+LRAT gerekiyor.
2. **CP-SAT 10s sinirinda `14 x 16` tum-agirlik-7:** `14 x 14` (tum agirlik 7) `3.24s`'de `OPTIMAL` (var) dondu; `14 x 16`, `14 x 17`, `14 x 18` `10s` icinde `UNKNOWN` kaldi.
3. **`P2 ORB3[3]` `rep5 = 1367, 4439` uzerinde saf yinelenen 7-sutunlu tek-maske oz-sikistirma sabit noktada durdu (`56 -> 56`)**; kapanis icin 7-sutunlu **cift-MBF** + **7-cekirdek** + kesin **8-klik** MBF gerekti.
