# Zarankiewicz z(14, 20; 3, 3) (w = 134): P2 Tam Kapanisi (ORB3[3] + 3277) ve c_max = 7 On-Indirgeme Monografisi

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Paket / Konu / Hesap:** `FLEX-202612120344-AAB9A6` | `KONU-3-LEAN4-META-DENETIM` | `gugilokan7`
- **Tarih:** 2026-12-15
- **Maliyet:** 0.0000 USD (sifir dis ucretli API)
- **Temel Alinan Yukari Zincir:**
  - `BLG-OM-9EB3A866` (`V15-TUR-20261211202230-CA05C8`, COI=0 dogrulama `V15-TUR-20261212034410-C4B6FE`): Kosulsuz `n_8 <= 3` (`1,805 / 1,857`).
  - `V15-TUR-20261212162735-E6EBDE` (`zar14x20_w134_n8eq3_final4_certs_20261212.json.xz`, SHA-256 `6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220`): `1,819 / 1,857` (`97.95%`), Pure-RUP LRAT engelleri (`orb3_typeA_pigeonhole_max4`, `fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat`, `AP_TIGHT`).
  - `FLEX-202612120224-B7A30B` (`zar14x20_w134_n8eq3_p1p2_certs_20261214.json.xz`, SHA-256 `ff1b4f8d50ae8fe2b56c3885addf68c71c0b7c5f51a34ecdaa31d82ae2ab76ff`): `P1 = 8:3,7:11,6:3,5:3` tam kapanis (`ORB3[16]` + `ORB3[3]`) ve `P2 = 8:3,7:10,6:5,5:2` `ORB3[16]` kapanisi (`1,820 / 1,857`, `98.01%`).

---

## 1. Yonetici Ozeti ve Kuresel Cephe Etkisi

Bu calismada Zarankiewicz `z(14, 20; 3, 3)` probleminin `w = 134` esiginde iki ana cephede tam tamsayi (zero-float) Farkas sertifikalari uretilmis, sifirdan bagimsiz Python 3 stdlib dogrulayicisi (`python3 -O`) ile denetlenmis ve evrensel saglamlik teoremleri Pure-Init Lean 4.36.0 (`--trust=0`, sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom) ile derlenmistir:

1. **Cephe 1 (`n_8 = 3` — `P2 = 8:3,7:10,6:5,5:2` Tam Kapanisi):**
   - `P2` profilinin kalan son acik yorungesi `ORB3[3] + 3277` dort asamali bir zincirle (Dalga 1: 6-sutun MBF; Dalga 2: 6-sutun MBF + yinelemeli 7-sutun oz-sikilastirma; Dalga 3: 1-adim oz-sikilastirma -> `pool56` + 7-sutun cift-kenar MBF + tuketici `K_{3,3}`-serbest 8-klik Farkas; Son Asama: `T5461` `k`-klik (`k in {6,7,8}`) + `core3 = [3889, 12529, 13069]` altkume bolmesi) tam olarak kapatilmistir (`2,254` tam tamsayi Farkas + `10` trivial sertifika).
   - `FLEX-202612120224-B7A30B` ile kapatilan `P2 ORB3[16]` ile birlestiginde **`P2 = 8:3,7:10,6:5,5:2` profili kosulsuz olarak kapanmistir**.
   - KST sertifikali kapanis orani **`1,820 -> 1,821 / 1,857` (`98.06%`)** seviyesine yukselmis, **`n_8 >= 3, n_7 >= 10` alt-rejimi %100 kapatilmistir**.
   - Kalan acik `n_8 = 3` cephesi `3 -> 2` profile (`P3 = 8:3,7:9,6:7,5:1` [4 yorunge: `ORB3[2,3,7,16]`] ve `P4 = 8:3,7:8,6:9` [5 yorunge: `ORB3[2,3,7,8,16]`]) ve `10 -> 9` `(profil, ORB3)` ciftine inmistir. Toplam acik profil sayisi `37 -> 36` (`2 + 13 + 11 + 10`) olmustur.

2. **Cephe 2 (`c_max = 7`, `n_8 = 0`, 10 Acik Profil — 2-Sutun Cakisma Daraltmasi ve 3-Sutun `(7,7,7)` Yorunge Elemesi):**
   - Acik 10 `c_max = 7` profilinin tamami icin 2-sutun `(7,7)` cakisma araligi tam tamsayi Farkas ile daraltilmistir (`37` Farkas sertifikasi).
   - `n_7 = 18` olan 3 profilin tamaminda `(7,7)` cakismasi `{2, 3, 4}` kumesine inmis ve bu kisit altinda 20 adet 3-sutun `(7,7,7)` yorungesinden toplam **`20 / 60`** yorunge tam tamsayi Farkas ile elenmistir (`7:18,6:1,2:1`: `10/20`, `7:18,5:1,3:1`: `5/20`, `7:18,4:2`: `5/20`; toplam `57` Farkas sertifikasi).

---

## 2. Cephe 1: `P2 = 8:3,7:10,6:5,5:2` (`ORB3[3] + 3277`) Kapanis Dokumu

Yukari `FINAL4` Pure-RUP LRAT engelleri (`orb3_typeA_pigeonhole_max4` ve `fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat`) altinda `cols3 = ORB3[3]` ve 4. sutun `3277` sabitlendiginde `cand5` aday havuzunda 11 adet non-`T5461` 5-sutun yorungesi (`548` maske) bulunur.

| Asama | Yontem | Kapatilan 5-Sutun Yorungeleri (`rep5`) | Maske / Klik Indirgemesi | Sertifika Tipi |
| :--- | :--- | :--- | :--- | :--- |
| Dalga 1 | 6-sutun MBF (`cand5` havuzu) | `4887, 12375, 12629, 12630, 13070, 13077` (6/11) | `548 -> 341` (`-207` maske) | Tam tamsayi Farkas + trivial |
| Dalga 2 | 6-sutun MBF + Yinelemeli 7-sutun oz-sikilastirma | `4879` (`147->129->64->Farkas`), `13063` (`130->128->0->TRIVIAL`) (2/11) | `341 -> 323` (`-18` maske) | Tam tamsayi Farkas + trivial |
| Dalga 3a | 6-sutun MBF + 1-adim oz-sikilastirma (`pool56`) + 7-sutun cift-kenar MBF + 8-klik Farkas | `4439` (`96` maske) | `pool56` (`56` maske), `667/987` cift elendi (`320` kaldi), `26/26` `K_{3,3}`-serbest 8-klik elendi | Tam tamsayi Farkas (`{6:5, 5:2}`) |
| Dalga 3b | 6-sutun MBF + 1-adim oz-sikilastirma (`pool56`) + 7-sutun cift-kenar MBF + 8-klik Farkas | `1367` (`96` maske) | `pool56` (`56` maske), `687/1029` cift elendi (`342` kaldi), `40/40` `K_{3,3}`-serbest 8-klik elendi | Tam tamsayi Farkas (`{6:5, 5:2}`) |
| Cekirdek | Kalan tek non-`T5461` yorungesi | `core3 = [3889, 12529, 13069]` (1/11) | `3` maske kaldi | Dogrudan aktarim |
| Son Asama | `T5461` `k`-klik (`k in {6,7,8}`) + `core3` altkume bolmesi | `42` `T5461` yorunge dali (`k=6`: 24, `k=7`: 12, `k=8`: 6) | `k=6`: `24/24` direkt; `k=7`: `11/12` direkt + `3/3` 2-altkume; `k=8`: `5/6` direkt + `3/3` 1-altkume | Tam tamsayi Farkas |

**Toplam Cephe 1 Sertifika Sayisi:** `2,254` tam tamsayi Farkas + `10` trivial (`POOL_LT_W7`).

---

## 3. Cephe 2: `c_max = 7` (`n_8 = 0`, 10 Acik Profil) On-Indirgeme Tablosu

| Profil | Elenen `(7,7)` Cakismalar | Kalan `(7,7)` Cakismalar | 3-Sutun `(7,7,7)` Elenen / Toplam |
| :--- | :--- | :--- | :--- |
| `7:18,6:1,2:1` | `{0, 1, 5, 6, 7}` | `{2, 3, 4}` | `10 / 20` |
| `7:18,5:1,3:1` | `{0, 1, 5, 6, 7}` | `{2, 3, 4}` | `5 / 20` |
| `7:18,4:2` | `{0, 1, 5, 6, 7}` | `{2, 3, 4}` | `5 / 20` |
| `7:17,6:2,3:1` | `{0, 5, 6, 7}` | `{1, 2, 3, 4}` | — |
| `7:17,6:1,5:1,4:1` | `{0, 6, 7}` | `{1, 2, 3, 4, 5}` | — |
| `7:17,5:3` | `{0, 6, 7}` | `{1, 2, 3, 4, 5}` | — |
| `7:16,6:3,4:1` | `{0, 6, 7}` | `{1, 2, 3, 4, 5}` | — |
| `7:16,6:2,5:2` | `{0, 6, 7}` | `{1, 2, 3, 4, 5}` | — |
| `7:15,6:4,5:1` | `{0, 6, 7}` | `{1, 2, 3, 4, 5}` | — |
| `7:14,6:6` | `{0, 6, 7}` | `{1, 2, 3, 4, 5}` | — |

**Toplam Cephe 2 Sertifika Sayisi:** `57` tam tamsayi Farkas (`37` 2-sutun + `20` 3-sutun).

---

## 4. Bagimsiz Dogrulama, Lean 4.36.0 Derleme ve Hijyen Kayitlari

### 4.1 Python 3 Stdlib (`python3 -O`) Bagimsiz Dogrulama
- Komut: `python3 -O verify_zar14x20_w134_p2_and_cmax7_20261215.py zar14x20_w134_p2_and_cmax7_certs_20261215.json.xz`
- Cikti:
  `VERIFIED_OK in 26.06s | XZ=397672 B | SHA256=ff92fc02f6a0d316912cd0d8eba0020b82e5949557726c01046bbcc52c6b3fd1 | P2_ORB3=(farkas=2254, trivial=10) | CMAX7=(farkas=57, trivial=0) | TOTAL=(farkas=2311, trivial=10)`
- Hijyen: Tum Python dosyalarinda `ast.Assert == 0`, tum `.py` / `.lean` / `.md` dosyalarinda `chr(36) == 0`.

### 4.2 Pure-Init Lean 4.36.0 Saglamlik Modulu
- Dosya: `zarankiewicz/Zar14x20W134P2ClosureAndCmax7Soundness20261215.lean` (`12,561 B`, SHA-256 `58debc69442d8bf1dac8117084c88d630d5d2c772bfe196ebff4b6e6ebd4371d`).
- Kapsam beyani:
  - Evrensel (decide olmadan) kanitlanan 7 teorem: `integer_farkas_list_soundness`, `iterated_self_tightening_sieve_soundness`, `pair_edge_clique_refutation_soundness`, `core3_subset_branch_split_soundness`, `cmax7_overlap_domain_narrowing`, `cmax7_3col_orbit_elimination_soundness`, `syntactic_rup_empty_unsat`.
  - Sonlu aritmetik icin acikca etiketlenmis `decide` teoremi (1 adet): `p2_closure_and_cmax7_accounting` (KST muhasebesi ve 10 `c_max=7` profil gecerliligi).
  - Lean cekirdegi `.json.xz` arsivini dogrudan acmaz; somut sonlu sertifikalar `verify_zar14x20_w134_p2_and_cmax7_20261215.py` ile bagimsiz dogrulanir.

### 4.3 Dosya Ozetleri ve SHA-256 Degerleri
| Dosya | Boyut (B) | SHA-256 |
| :--- | ---: | :--- |
| `zarankiewicz/generate_zar14x20_w134_p2_and_cmax7_20261215.py` | 31,828 | `6c2cb4d6bc570ceeb3c09880c9329039ebc30ec63ad3f321abb878f534ef0e7b` |
| `zarankiewicz/verify_zar14x20_w134_p2_and_cmax7_20261215.py` | 22,151 | `c07f646a8d53b0ab0cb2bd1b1e80e4f1bb3d0cca49e2fea8522a4b3d0b618cb1` |
| `zarankiewicz/Zar14x20W134P2ClosureAndCmax7Soundness20261215.lean` | 12,561 | `58debc69442d8bf1dac8117084c88d630d5d2c772bfe196ebff4b6e6ebd4371d` |
| `zar14x20_w134_p2_and_cmax7_certs_20261215.json.xz` (yerel uretim/dogrulama; uretici script ile tekrar uretilebilir) | 397,672 | `ff92fc02f6a0d316912cd0d8eba0020b82e5949557726c01046bbcc52c6b3fd1` |

---

## 5. Olumsuz Bulgular ve Sonraki Cephe

- `P3 = 8:3,7:9,6:7,5:1` (`ORB3[16]`): Dalga 0 4-sutun MBF yalnizca `1/20` yorungeyi eledi (`19` yorunge / `898` maske kaldi); `P3 ORB3[16]` Dalga 0'da `core32_p2`'ye cokmemektedir. 5-sutun MBF + cift-kenar veya SAT+Pure-RUP LRAT gerekir.
- `P2 ORB3[3]` (`rep5 = 4439, 1367`): Tek adimli 7-sutun oz-sikilastirma `pool56` (`56` maske) uzerinde durdu ve sirasiyla `25,250` ve `25,310` ham 8-klik birakti; yalnizca 7-sutun cift-kenar MBF eklenmesiyle 8-klik sayisi `26` ve `40`'a indi.
- `c_max = 7` (`n_7 <= 17`): 2-sutun MBF `(7,7)` cakismasini `{1,2,3,4}` veya `{1,2,3,4,5}` olarak birakir; `n_7 = 18` profillerinde 3-sutun `(7,7,7)` MBF sirasiyla `10/20`, `15/20`, `15/20` yorungeyi acik birakir (4-sutun MBF veya SAT+LRAT gerekir).
