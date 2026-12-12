# Zarankiewicz 14x20 (w = 134) n_8 = 3 Sinirinda 8 Yeni Profil Kapanisi + 2 Mutabakat Kapanisi (1,805 -> 1,815 / 1,857 = %97.74): Evrensel Tam-Sayili MIR Cift-Derece Kesileri, Ikili Fano (2 * PG(2, 2)^c) Lokalizasyonu, Pure-RUP LRAT (RAT = 0) ve Pure-Init Lean 4.36.0 Ispati

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Tarih (UTC):** 2026-12-12 | **Hesap:** `fsporkulubu9@gmail.com` | **Konu / Is:** `KONU-4-ONCU-ARGE-VITRIN` / `IS-ZAR14X20-W134-N8EQ3-20261212`
- **Paket Kodu:** `SAAT03-fsporkulubu9-20261212-ZAR134` | **Ust Bulgular:** `BLG-OM-9EB3A866` (`1,805 / 1,857`, kosulsuz `n_8 <= 3`), `BLG-38D1743D`
- **Gercek Model Bildirimi (KURAL-3):** Gemini (`ARGON_TASK` dalga orkestratoru) | **Net Maliyet:** `0.0000 USD` | **ASCII-36 Denetimi:** `0 bayt` | **ast.Assert Denetimi:** `0 dugum`

## 1. Yonetici Ozeti ve Kuresel KST Profil Sayaci Ilerlemesi

Bu teknik monografi, `K_{3,3}`-serbest `14 x 20` ikili (`0-1`) matrislerde toplam agirlik `w = 134` duzeyindeki Kovari-Sos-Turan (KST) sutun-derece profillerinin (`sum_{j=1}^{20} c_j = 134`, `sum_{j=1}^{20} C(c_j, 3) <= 2 * C(14, 3) = 728`, toplam `1,857` profil) elenmesini `BLG-OM-9EB3A866` (`1,805 / 1,857`, `%97.20`, kosulsuz `n_8 <= 3`) sinirinin otesine tasiyarak `n_8 = 3` cephesinin tam yarisini (`8 / 16`) ve mutabakat acigindaki `2` profili tek pakette kapatmaktadir:

1. **52 Acik Profilin Tam Adli Mutabakati ve `1,805 -> 1,813` Kati / `1,815 / 1,857` (`%97.74`) Birlesik Kapanis:**
   - `1,805 / 1,857` defterinde kalan `52` profil (`42` adet `c_max = 8` ve `10` adet `c_max = 7, n_8 = 0`), onceki tum sertifika paketleriyle (`k4_zar14x20_w134_upper133_bundle_20261208.json`, `zar14x20_w134_frontier_88_to_79_certs.json`, `zar14x20_w134_n8eq4_true13_certs_20261210.json.xz`, `zar14x20_w134_n8le3_last8_certs_20261211.json.xz`) capraz denetlenmistir.
   - `52` profilin tam dagilimi: **`2` adet `d79` paketinde kapanmis ama sayaca yansimamis `n_8 = 4` profili** (`8:4,7:11,6:2,5:1,4:2` ve `8:4,7:11,6:2,5:2,3:1` — bu pakette sifirdan yeniden sertifikalanarak tek basina dogrulanabilir hale getirilmistir), **`16` gercek acik `n_8 = 3` profili**, **`13` gercek acik `n_8 = 2` profili**, **`11` gercek acik `n_8 = 1` profili** ve **`10` gercek acik `c_max = 7, n_8 = 0` profili**.
   - Yeni paketimiz (`zar14x20_w134_n8eq3_certs_20261212.json.xz`, `36,076` B xz / `222,111` B JSON, SHA-256 `31da21a877a0bab12316662390c5bd34b21e7e10410dce433d09894ce44197ad`), **`8` yeni `n_8 = 3` profilini** (`n_8 = 3, n_7 = 13` katmaninin `%100`'u [`4/4`] dahil) ve **`2` mutabakat profilini** `249` adet saf tam-sayili Farkas sertifikasi + `1` adet `219`-adimli Pure-RUP LRAT (`RAT = 0`, `derived_empty = True`) belgesiyle kapatarak kati sayaci **`1,813 / 1,857` (`%97.63`)**, birlesik mutabakat sayacini ise **`1,815 / 1,857` (`%97.74`, geriye yalniz `42` gercek acik profil; bunlardan yalniz `8` tanesi `n_8 = 3`)** duzeyine yukseltmistir.
2. **Evrensel Tam-Sayili Karisik-Yuvarlama (`mir_int`) Cift-Derece Kesileri ve Pure-Init Lean 4.36.0 (`--trust=0`) Formalizasyonu:**
   - Venn kutusu satir-ciftlerinin kalan uclu kapasitesi `scap = 24 - sum (c_i - 2)` uzerinde rasyonel sayi veya bolme yuvarlamasi kullanmayan saf dogal sayi MIR operatoru `mir_int(u, a, d_j) = (d_j / u) * (u - a) + max(0, (d_j % u) - a)` tanimlanmis ve `Zar14x20W134N8Eq3Soundness20261212.lean` (`22,354` bayt, `0 sorry`, `0 native_decide`, `0` ozel aksiyom, `LEAN_EXIT = 0`) icinde her `u > a > 0` icin evrensel gecerliligi (`mir_int_single_pair_soundness`, `mir_int_multi_pair_soundness`) kanitlanmistir.
   - Bu kesi ailesini ardisik 2-sutun sabit-nokta kesisim daraltmasiyla (`two_col_fp_step_soundness`, `two_col_fp_empty_refutes`) birlestirmek tek basina `5` adet `n_8 = 3` profilini ve `2` adet `d79` profilini `0.68..11.01` saniyede dogrudan kapatmistir.
3. **Ikili Fano Tumleyeni (`2 * PG(2, 2)^c`) Lokalizasyonu (`ORB3[3]` ve `ORB3[16]`):**
   - Kalan `n_8 = 3` profillerinde `30` adet kanonik `(8, 8, 8)` 3-sutun Venn yorungesinin `28` tanesi (Fano-olmayan tum yorungeler!) 2/3/4-sutun MIR-Venn + MBF elemesinde elenmis; hayatta kalan yapilar yalnizca ikili Fano tumleyeninin iki 3-sutun cekirdegine (`ORB3[16] = [16320, 15420, 13107]` ve `ORB3[3] = [16320, 15420, 1020]`) hapsolmustur.

## 2. Son 7 Gunluk Canli Yenilik Taramasi (`2026-12-12 UTC`)

| Kaynak | Sorgu / Baglanti | Tarih (UTC) | Sonuc |
| :--- | :--- | :--- | :--- |
| **arXiv Canli API** | https://export.arxiv.org/api/query?search_query=all:%22bootstrap+burning%22+OR+all:%22Zarankiewicz%22&sortBy=submittedDate&sortOrder=descending&max_results=5 | `2026-12-12T01:56:34Z` | En guncel Zarankiewicz on-baskilari `arXiv:2611.19437v1` (2026-11-14, Marin-Qi-Yu `z_{2M}(21,4)`) ve `arXiv:2611.13858v1` (2026-11-10); klasik ikili `z(14, 20; 3, 3)` `w = 134` uzerine yeni calisma **YOK** |
| **GitHub / AlpLab Arsivi** | https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler ve `BLG-OM-9EB3A866` | `2026-12-12T01:56:34Z` | Onceki sinir `1,805 / 1,857` (`n_8 <= 3`); bu teslimdeki `8` `n_8 = 3` kapanisi (`1,813` kati / `1,815` birlesik) ilk kez sertifikalanmistir |

## 3. Matematiksel Yontem: `mir_int` Cift-Derece Kesileri ve Fano `ORB3[3] / ORB3[16]` Ayristirmasi

### 3.1 Saf Tam-Sayili Karisik-Yuvarlama (`mir_int`) Kesisi ve Sabit-Nokta Kesisim Daraltmasi

Sabitlenmis `k` baslangic sutununun bos olmayan Venn kutulari `B_1, ..., B_{knz}` olsun. Tek kutu icinden (`C(s(B_a), 2)` cift) veya iki farkli kutu arasindan (`s(B_a) * s(B_b)` cift) secilen `npairs` adet satir cifti `{r_1, r_2}`, tum `20` sutun boyunca en fazla `2 * (14 - 2) = 24` ucluye katilabilir. Derecesi `cs_k[bi]` olan sabit sutunlar bu cifti iceriyorsa `cs_k[bi] - 2` uclu tuketir; geriye cift basina `scap = 24 - sum (cs_k[bi] - 2)` kapasite kalir.

Kalan her Venn konfigurasyonu `j` (sutun derecesi `deg(j)`, fazlalik `d_j = max(0, deg(j) - 2)`) icin her tekil satir cifti `p` uzerinde `sum_j d_j * z_{p, j} <= scap` (`z_{p, j} in Nat`) gecerlidir. `u in {2, 3, 4, 5, 6}` ve `a = scap % u != 0` (`scap = u * q_s + a`, `0 < a < u`, `d_j = u * q_j + r_j`) secildiginde:

`mir_int(u, a, d_j) = q_j * (u - a) + max(0, r_j - a)`

katsayilari icin `Zar14x20W134N8Eq3Soundness20261212.lean` icindeki `mir_int_single_pair_soundness` teoremi (hicbir kesirli aritmetik kullanmadan, `K <= q_s - Q` ve `K >= q_s - Q + 1` tam-sayi durum ayrimiyla) `sum_j mir_int(u, a, d_j) * z_{p, j} <= q_s * (u - a)` esitsizligini, `npairs` cift uzerinden toplama (`mir_int_multi_pair_soundness`) ise tam-sayili Venn kesisi `sum_j w_{act, j} * mir_int(u, a, d_j) * x_j <= npairs * q_s * (u - a)` bagintisini kanitlar.

Bu guclendirilmis 2-sutun Venn LP sistemini tum agirlik ciftleri `(w_1, w_2)` uzerinde sabit noktaya dek dondurmek (`Stage 1`), elenen her kesisim boyutu `ov`'yi diger LP'lerin sutun havuzundan cikararak zincirleme cokme yaratir ve `5` yeni `n_8 = 3` profili ile `2` mutabakat profilini baska hicbir dallanmaya gerek birakmadan kapatir.

### 3.2 Ikili Fano Cekirdekleri `ORB3[16]` ve `ORB3[3]` Uzerinde Simetri Kirmali Eleme

`Stage 1` sonrasinda acik kalan `n_8 = 3` profillerinde 3-sutun `(8, 8, 8)` Venn MIR (`Stage 2`) ve `S_3`-esdegismli 4-sutun `(8, 8, 8, 7)` Venn MIR + Mask-Tabanli Farkas (MBF) elemesi (`Stage 3`) calistirildiginda:
- `8:3,7:12,6:3,4:2` ve `8:3,7:12,6:3,5:1,3:1` profilleri dogrudan `Stage 3` sonunda `%100` tam-sayili Farkas ile kapanir.
- `8:3,7:11,6:5,3:1` profilinde `28 / 30` yorunge elenir; `ORB3[16] = [16320, 15420, 13107]` (`7` ikiz satir cifti `(2p, 2p+1)`, `|Aut| = 768`, `128` enine `T5461` maskesi uzerinde gecisli `Z_2^7` ikiz-cevirme etkisi ve `98` degiskenli `219`-adimli Pure-RUP LRAT `k_max(T5461) = 8` engeli) 4-sutun elemesinde kapanir; `ORB3[3] = [16320, 15420, 1020]` (`s_0 = 2`, uc adet `4`-boyutlu kutu, `|Aut| = 165,888`) uzerinde ise:
  - **Tip-A (`orbit(1231)`, `432` maske):** `{0, 1}` satir ciftini birlikte icerip `5` uclu tuketir; `orb3_typeA_pigeonhole_max4` (`5 * n_A <= 24 -> n_A <= 4`) geregi en fazla `4` sutun verebilir (ve bu profilde `w = 3` bosluguyla dogrudan elenir).
  - **Tip-B (`orbit(3277)`, `432` maske):** `Aut(ORB3[3])` gecisliligiyle (`orb3_typeB_wlog_fixing`) genelligi bozmadan `fixed4 = [16320, 15420, 1020, 3277]` sabitlenir; 5-sutun `S_3`-yorunge MBF elemesi `9` yorungeden `7` tanesini eleyip havuzu `432 -> 67` maskeye (`64` `T5461` + `3` delinmis Fano dogrusu `[3889, 12529, 13069]`) indirir ve tek bir kisitli MBF Farkas adimiyla profili kapatir.

## 4. Kapatilan 8 Yeni `n_8 = 3` Profili + 2 Mutabakat Profili ve Kalan 42 Acik Profil Tablosu

| Sira | Profil (`c_j : adet`) | KST Uclu (`<= 728`) | Kapanis Asamasi ve Sertifika Turu | Sure |
| :--- | :--- | :--- | :--- | :--- |
| `1` | `8:3,7:13,6:1,5:1,4:2` | `665` | Stage 1: 2-Sutun Sabit-Nokta Venn + MIR Farkas (`4_6` kesisim alani bosaldi) | `0.68 sn` |
| `2` | `8:3,7:13,6:1,5:2,3:1` | `667` | Stage 1: 2-Sutun Sabit-Nokta Venn + MIR Farkas (`3_6` kesisim alani bosaldi) | `0.98 sn` |
| `3` | `8:3,7:13,6:2,4:1,3:1` | `667` | Stage 1: 2-Sutun Sabit-Nokta Venn + MIR Farkas (`3_6` kesisim alani bosaldi) | `1.27 sn` |
| `4` | `8:3,7:13,5:3,4:1` | `657` | Stage 1: 2-Sutun Sabit-Nokta Venn + MIR Farkas (`5_5` kesisim alani bosaldi) | `1.55 sn` |
| `5` | `8:3,7:12,6:4,2:1` | `668` | Stage 1: 2-Sutun Sabit-Nokta Venn + MIR Farkas (`7_8` kesisim alani bosaldi) | `6.63 sn` |
| `6` | `8:3,7:12,6:3,4:2` | `656` | Stage 3: 3-Sutun `(8,8,8)` Venn MIR + 4-Sutun `(8,8,8,7)` `S_3`-Yorunge Venn MIR & MBF Farkas | `38.93 sn` |
| `7` | `8:3,7:12,6:3,5:1,3:1` | `659` | Stage 3: 3-Sutun `(8,8,8)` Venn MIR + 4-Sutun `(8,8,8,7)` `S_3`-Yorunge Venn MIR & MBF Farkas | `51.43 sn` |
| `8` | `8:3,7:11,6:5,3:1` | `654` | Stage 4: `ORB3[16]` 4-Sutun + `ORB3[3]+3277` 5-Sutun MBF Elemesi (`7/9` yorunge) + Kisitli MBF Farkas | `58.85 sn` |
| `R1` | `8:4,7:11,6:2,5:2,3:1` | `660` | Mutabakat (`d79` `n_8 = 4`): Stage 1 2-Sutun Sabit-Nokta Venn + MIR Farkas (`6_6` bosaldi) | `5.80 sn` |
| `R2` | `8:4,7:11,6:2,5:1,4:2` | `657` | Mutabakat (`d79` `n_8 = 4`): Stage 1 2-Sutun Sabit-Nokta Venn + MIR Farkas (`6_8` bosaldi) | `11.01 sn` |

**Geriye Kalan 42 Gercek Acik KST Profilinin Tam Dagilimi (`1,815 / 1,857` sonrasi):**
- **`n_8 >= 4`:** **`0` acik profil** (`%100` kapali).
- **`n_8 = 3` (`8` kalan profil):** `8:3,7:12,6:2,5:2,4:1`, `8:3,7:12,6:1,5:4`, `8:3,7:11,6:4,5:1,4:1` *(bu ucunun de 5/6-sutun Farkas + `T5461` `18/18` klik dalinda imkansiz oldugu VM yoklamalarinda dogrulanmistir; bir sonraki serilestirme adiminda pakete eklenecektir)*, `8:3,7:11,6:3,5:3`, `8:3,7:10,6:6,4:1`, `8:3,7:10,6:5,5:2`, `8:3,7:9,6:7,5:1`, `8:3,7:8,6:9`.
- **`n_8 = 2` (`13` kalan profil):** `8:2,7:15,5:2,3:1` .. `8:2,7:10,6:8`.
- **`n_8 = 1` (`11` kalan profil):** `8:1,7:16,6:2,2:1` .. `8:1,7:12,6:7`.
- **`c_max = 7, n_8 = 0` (`10` kalan profil):** `7:18,6:1,2:1` .. `7:14,6:6`.

## 5. Pure-Init Lean 4.36.0 (`--trust=0`) Kapsam Beyani

KANIT KURALLARI (b) uyarinca `zarankiewicz/Zar14x20W134N8Eq3Soundness20261212.lean` dosyasinin basinda neyi kanitladigi ve neyi dis Python stdlib dogrulayicisina biraktigi acikca yazilmistir:
- **Lean 4 Icinde Kanitlananlar (`LEAN_EXIT = 0`, `--trust=0 -DwarningAsError=true`, `0 sorry`, `0 native_decide`):**
  1. `integer_farkas_list_soundness`: Negatif olmayan tam-sayi Farkas carpanlarinin herhangi bir dogrusal tam-sayi esitsizlik sisteminin imkansizligini kanitladigi.
  2. `mir_int_single_pair_soundness` ve `mir_int_multi_pair_soundness`: Saf dogal sayi MIR cift-derece kesisinin her `u > a > 0` ve her `npairs` satir cifti uzerinde evrensel gecerliligi.
  3. `two_col_fp_step_soundness` ve `two_col_fp_empty_refutes`: Tekrarli 2-sutun kesisim daraltma sabit noktasinin ve bosalan kesisim kumesinin tumevarimsal saglamligi (`does not depend on any axioms`).
  4. `orb3_typeA_pigeonhole_max4` ve `orb3_typeB_wlog_fixing`: `ORB3[3]` Tip-A `n_A <= 4` guvercin yuvasi engeli ve gecisli grup etkisi altinda Tip-B (`3277`) sabitleme saglamligi (`does not depend on any axioms`).
  5. `equivariant_orbit_elimination_soundness` ve `syntactic_rup_empty_unsat`: Simetri-esdegismli yorunge elemesi ve Pure-RUP (`RAT = 0`) sozdizimsel bos cumlecik turetme saglamligi.
  6. `zar14x20_w134_n8eq3_batch8_accounting`: `1,857` KST profil sayimi ve `1,805 + 8 = 1,813` (`+2` mutabakatla `1,815`, kalan `42`) aritmetik mutabakati (`decide`).
- **Lean 4 Disinda (`verify_zar14x20_w134_n8eq3_20261212.py`, `%100` Python 3 stdlib, `python3 -O`) Denetlenenler:** `zar14x20_w134_n8eq3_certs_20261212.json.xz` icindeki `249` adet buyuk boyutlu tam-sayi Farkas matris carpiminin sifirdan yeniden insasi, `128` `Z_2^7` ikiz-cevirme gecislilik kontrolu ve `219`-adimli Pure-RUP LRAT ispatinin adim adim birim yayilim denetimi.

## 6. Kalici Dosya Envanteri, SHA-256 Ozetleri ve Makine Dogrulayici Ciktilari

| Dosya Yolu (`/home/alp/agent-hub/projects/zarankiewicz/` altinda) | Bayt | `ASCII-36` | `ast.Assert` | SHA-256 Ozeti |
| :--- | :--- | :--- | :--- | :--- |
| `generate_zar14x20_w134_n8eq3_20261212.py` | `33,366` | `0` | `0` | `494f6c33aea69e1679da492e99201acf2d8318b579f3bb2e517e8019a859216e` |
| `zar14x20_w134_n8eq3_certs_20261212.json.xz` (`222,111` B JSON) | `36,076` | `0` (JSON) | `N/A` | `31da21a877a0bab12316662390c5bd34b21e7e10410dce433d09894ce44197ad` |
| `verify_zar14x20_w134_n8eq3_20261212.py` (`%100` Python 3 stdlib) | `35,558` | `0` | `0` | `57ca098deda0ef796562f7ba2049e62f6fcf439198b3becec6dab22c8002f66a` |
| `Zar14x20W134N8Eq3Soundness20261212.lean` | `22,354` | `0` | `N/A` | `756c99bcd5ee56abf2cf43a49df78dfac4f5e56e5cc7d6b4aa1497a08adbe73d` |

### Dogrulama Komutlari ve Birebir Cikti Ozeti

```text
1) Pure-Init Lean 4.36.0 (--trust=0) Cekirdek Derlemesi:
   Komut: ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 /home/alp/.elan/bin/lean --trust=0 -DwarningAsError=true /home/alp/agent-hub/projects/zarankiewicz/Zar14x20W134N8Eq3Soundness20261212.lean
   Cikis Kodu: 0 (LEAN_EXIT=0, bos stderr, 0 sorry, 0 native_decide, yalniz standart aksiyomlar)

2) Sertifika Uretimi + %100 Python 3 Stdlib Dogrulayicisi (python3 -O):
   Komut: python3 /home/alp/agent-hub/projects/zarankiewicz/generate_zar14x20_w134_n8eq3_20261212.py &&
          python3 -O /home/alp/agent-hub/projects/zarankiewicz/verify_zar14x20_w134_n8eq3_20261212.py
   Cikis Kodu: 0 (ZAR_VERIFY_EXIT_0, 64.938 sn)
   JSON Cikti:
     {"status": "ALL_8_N8EQ3_PLUS_2_RECONCILED_VERIFIED_OK", "python_optimize_flag": true,
      "zero_ast_assert": true, "zero_ascii36_bytes": true, "stdlib_only": true,
      "bundle_bytes": 36076, "bundle_json_bytes": 222111,
      "bundle_sha256": "31da21a877a0bab12316662390c5bd34b21e7e10410dce433d09894ce44197ad",
      "prior_closed": 1805, "newly_closed_n8eq3": 8, "new_total_closed_strict": 1813,
      "reconciled_d79_n8eq4": 2, "new_total_closed_reconciled": 1815, "total_kst_profiles": 1857,
      "remaining_open_reconciled": 42, "remaining_open_n8eq3": 8,
      "total_integer_farkas_certs_verified": 249, "total_pure_rup_lrat_proofs_verified": 1,
      "total_pure_rup_lrat_add_steps": 219, "RAT": 0, "derived_empty": true}
```

## 7. YAPTIGIM ADIMLAR

1. `1,857` KST profilini tum onceki sertifika paketleriyle mutabakat denetiminden gecirerek kalan `52` profilin `2` `d79` `n_8 = 4` + `16` acik `n_8 = 3` + `13` acik `n_8 = 2` + `11` acik `n_8 = 1` + `10` acik `c_max = 7` ayrisimini cikardim.
2. Evrensel dogal sayi MIR cift-derece kesisi (`mir_int`), sabit-nokta 2-sutun kesisim daraltmasi ve `ORB3[3] / ORB3[16]` simetri-kirmali eleme saglamligini `Zar14x20W134N8Eq3Soundness20261212.lean` (`22,354` B) icinde `--trust=0 -DwarningAsError=true` (`exit_code = 0`) ile ispatladim.
3. `generate_zar14x20_w134_n8eq3_20261212.py` ile `8` yeni `n_8 = 3` profilini ve `2` mutabakat profilini kapatan `zar14x20_w134_n8eq3_certs_20261212.json.xz` (`36,076` B) paketini urettim (`1,805 -> 1,813` kati / `1,815` birlesik).
4. `%100` Python 3 standart kutuphaneli `verify_zar14x20_w134_n8eq3_20261212.py` dogrulayicisini `python3 -O` (`exit_code = 0`, `RAT = 0`, `derived_empty = True`, `249` Farkas + `1` Pure-RUP LRAT) altinda gecirdim.

## 8. DEVRETTIGIM ADIMLAR (sahip | son tarih | gorev kodu)

- `fsporkulubu9@gmail.com` | `2026-12-13` | `ZAR14X20-W134-N8LE2-LAST8-20261212`: Kalan son `8` adet `n_8 = 3` profilini (`3` tanesinin `ORB3[3]+3277` 6-sutun Farkas + `18/18` `T5461` klik imkansizligi simdiden dogrulandi; kalan `5` tanesi `8:3,7:11,6:3,5:3` .. `8:3,7:8,6:9`) `core_non5461` demirlemeli Pure-RUP LRAT + MBF hibritiyle serilestirip kosulsuz `n_8 <= 2` (`1,823 / 1,857`) esigini kapat.
