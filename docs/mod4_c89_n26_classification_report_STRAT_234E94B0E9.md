# STRAT-234E94B0E9 — n >= 26 Icin 2-Baglantili c in {8, 9} (0 mod 4)-Serbest Altkubik Graflarin Tam Siniflandirmasi ve n <= 24 Verisinin n = 26, 31, 33 Genisletmesi

- **Paket Kodu:** `STRAT-234E94B0E9`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap:** `alchengtang7`
- **Tarih (UTC):** `2026-12-04`
- **Maliyet:** `0.0000 USD` (izole sandbox VM 2 vCPU + `hub_sandbox_lean`; `alp-bulut` CPU ve ucretli Colab CU kullanilmadi)
- **Birincil Kaynak:** Alp Albayrak (2026), *Graphs without cycles of length divisible by four are far from cubic*, v1.3 (`mod4/density_mod4_v1_3_taslak.tex`; v1.1 DOI: `10.5281/zenodo.24748198`)

## 1. Ana Sonuc: n >= 26 Icin Bilinen 9 Lob Disinda 2-Baglantili c in {8, 9} Graf Sayisi = 0

Altkubik, en kucuk derecesi 2 ve `(0 mod 4)`-serbest (uzunlugu 4 ile bolunen cevrimi olmayan) baglantili bir `G` grafi icin `c(G) = 10n - 7e` ve `mu(G) = 7n - 5e` tanimlanir (`t = 3n - 2e` derece-2 tepe sayisi). Bu iki degismez arasindaki kesin cebirsel tersleme:

- `n = 5 * c(G) - 7 * mu(G)`
- `e = 7 * c(G) - 10 * mu(G)`
- `t = c(G) - mu(G)`

Teorem 2 (`mod4/density_mod4_v1_3_taslak.tex`, `thm:two`) uyarinca her 2-baglantili altkubik `(0 mod 4)`-serbest graf `mu(G) >= 4` esitsizligini saglar ve esitlik yalniz 7 ekstremal grafta (`H7, H7', H12, H12', H17, H17', H17''`, en buyuk mertebe `n = 17`) gerceklesir. Dolayisiyla:

1. `c(G) in {8, 9}` ve `mu(G) >= 4` kosullari birlikte **`n <= 17`** olmasini zorlar (`c = 8` icin `n <= 12`, `c = 9` icin `n <= 17`).
2. Ozellikle **`n >= 26`** ve `c(G) in {8, 9}` olan **herhangi bir** altkubik grafta `mu(G) = (5 * c(G) - n) / 7 <= 19/7 < 3`, yani **`mu(G) <= 2 < 4`** olur (`n = 26, c = 8 => mu = 2`; `n = 31, c = 9 => mu = 2`; `n = 33, c = 8 => mu = 1`).
3. Bu nedenle **`n >= 26` (ve genel olarak `n >= 18`) icin bilinen 9 lob disinda 2-baglantili `c in {8, 9}` `(0 mod 4)`-serbest altkubik graf sayisi kesin olarak 0'dir.**

## 2. Bilinen 9 Lobun Otomatik Dogrulama Tablosu

Tum 9 lob `tools/mod4_c89_n26_classifier_verifier.py` ile sifir dis bagimlilikla (stdlib-only) `graph6` kod cozumu, girth (BFS), 2-baglantililik (Tarjan kopru ve kesim tepesi), tam DFS cevrim uzunlugu spektrumu ve otomorfizm grubu `|Aut|` uzerinden dogrulandi:

| Lob | graph6 | n | e | t | c | mu | Girth | 2-Baglantili | |Aut| | Derece-2 Yorunge Boyutlari | Cevrim Uzunluklari |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| `K3` | `Bw` | 3 | 3 | 3 | 9 | 6 | 3 | Evet | 6 | `[3]` | `[3]` |
| `H7` | `FCZTO` | 7 | 9 | 3 | 7 | 4 | 3 | Evet | 2 | `[1, 2]` | `[3, 5, 6, 7]` |
| `H7p` | `FCptO` | 7 | 9 | 3 | 7 | 4 | 3 | Evet | 6 | `[3]` | `[3, 5, 6]` |
| `G10` | `IK?G`LIb?` | 10 | 13 | 4 | 9 | 5 | 3 | Evet | 2 | `[1, 2, 1]` | `[3, 5, 6, 7, 9, 10]` |
| `H12` | `K???hKwQCWWA` | 12 | 16 | 4 | 8 | 4 | 3 | Evet | 2 | `[1, 1, 2]` | `[3, 5, 6, 7, 9, 10, 11]` |
| `H12p` | `K??GhGpQCOwO` | 12 | 16 | 4 | 8 | 4 | 3 | Evet | 2 | `[2, 1, 1]` | `[3, 5, 6, 7, 9, 10, 11]` |
| `H17` | `P????CDAGQAOG`KAG_CG@oC?` | 17 | 23 | 5 | 9 | 4 | 3 | Evet | 8 | `[4, 1]` | `[3, 5, 6, 7, 9, 10, 13, 14, 15]` |
| `H17p` | `P?????BAGYAOG`KCG_CG@oO?` | 17 | 23 | 5 | 9 | 4 | 3 | Evet | 4 | `[2, 2, 1]` | `[3, 5, 6, 7, 9, 10, 13, 14, 15]` |
| `H17pp` | `P?????@AgYAOG`KGG_CG@oO?` | 17 | 23 | 5 | 9 | 4 | 3 | Evet | 8 | `[4, 1]` | `[3, 5, 6, 7, 9, 10, 13, 14, 15]` |

## 3. n <= 24 Kalibrasyonu ve n = 26, 31, 33 Kesin Sayim Genisletmesi

Sonuc 3 (`cor:nine`) geregi `c(G) in {7, 8, 9}` olan her baglantili altkubik `(0 mod 4)`-serbest graf, kopruleri silindiginde `sum (c(L_i) - 7) = c(G) - 7` kosulunu saglayan bilinen 9 lobdan olusan bir lob agacidir. Kanonik koklu/iki-merkezli agac izomorfizm sayicimiz once `mod4/veri/` altindaki tum `n <= 24` verisiyle (ve `c = 7` icin `n = 28, 35` ile) kalibre edildi ve %100 birebir eslesti; ardindan `n = 26, 31, 33` icin tam siniflandirma ve otomatik dogrulama yapildi:

| c | n | e | t | mu | Baglantili Toplam | 2-Baglantili | Girth | Kopru Dagilimi | Durum |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 7 | 7 | 9 | 3 | 4 | 2 | 2 | 3 | `{0: 2}` | Kalibrasyon (ESLESME) |
| 7 | 14 | 19 | 4 | 3 | 6 | 0 | 3 | `{1: 6}` | Kalibrasyon (ESLESME) |
| 7 | 21 | 29 | 5 | 2 | 21 | 0 | 3 | `{2: 21}` | Kalibrasyon (ESLESME) |
| 7 | 28 | 39 | 6 | 1 | 106 | 0 | 3 | `{3: 106}` | Kalibrasyon (ESLESME) |
| 7 | 35 | 49 | 7 | 0 | 552 | 0 | 3 | `{4: 552}` | Kalibrasyon (ESLESME) |
| 8 | 12 | 16 | 4 | 4 | 2 | 2 | 3 | `{0: 2}` | Kalibrasyon (ESLESME) |
| 8 | 19 | 26 | 5 | 3 | 18 | 0 | 3 | `{1: 18}` | Kalibrasyon (ESLESME) |
| **8** | **26** | **36** | **6** | **2** | **138** | **0** | **3** | **`{2: 138}`** | **YENI GENISLETME (138/138 tam DFS + 14,904 `prop:onefour` cifti PASS)** |
| **8** | **33** | **46** | **7** | **1** | **1044** | **0** | **3** | **`{3: 1044}`** | **YENI GENISLETME (1044/1044 girth/2-baglantililik/lob PASS)** |
| 9 | 3 | 3 | 3 | 6 | 1 | 1 | 3 | `{0: 1}` | Kalibrasyon (ESLESME) |
| 9 | 10 | 13 | 4 | 5 | 4 | 1 | 3 | `{0: 1, 1: 3}` | Kalibrasyon (ESLESME) |
| 9 | 17 | 23 | 5 | 4 | 30 | 3 | 3 | `{0: 3, 1: 18, 2: 9}` | Kalibrasyon (ESLESME) |
| 9 | 24 | 33 | 6 | 3 | 226 | 0 | 3 | `{1: 12, 2: 108, 3: 106}` | Kalibrasyon (ESLESME) |
| **9** | **31** | **43** | **7** | **2** | **1794** | **0** | **3** | **`{2: 495, 3: 522, 4: 777}`** | **YENI GENISLETME (1794/1794 girth/2-baglantililik/lob PASS)** |

### n = 26 (c = 8, t = 6) Lob Coklu-Kume Dagilimi (Toplam 138 Graf)
- `(H12, H7, H7)`: 33
- `(H12, H7, H7p)`: 29
- `(H12, H7p, H7p)`: 7
- `(H12p, H7, H7)`: 33
- `(H12p, H7, H7p)`: 29
- `(H12p, H7p, H7p)`: 7
- Tum 138 graf icin tam DFS `(0 mod 4)`-serbestlik kontrolu (`138/138 PASS`) ve Onerme `prop:onefour` yol ozelligi kontrolu (`14,904/14,904` komsu olmayan `(deg=3, deg=2)` cifti icin uzunlugu `3 mod 4` olan yol mevcut) dogrulandi.

## 4. Lean 4 Formal Dogrulamasi

- **Dosya:** `erdos-kucuk-degerler/formal/Mod4TwoConnectedC89Classification.lean`
- **Derleme Araci:** `hub_sandbox_lean` (`job_id=strat-234e94b0e9-mod4-c89-v3`)
- **Sonuc:** `exit_code = 0`, bos `stderr`, 7 teorem (`ident_n_e_t_from_c_mu`, `no_two_connected_c89_ge18`, `mu_le_two_for_n_ge_26_c89`, `exact_feasible_tuples_c789`, `extended_orders_n26_n31_n33`, `bridge_tree_c_additivity`, `prop_coremu_N_le_28`).
- **Aksiyom Denetimi:** Tum 7 teorem yalniz standart aksiyomlara (`[propext, Classical.choice, Quot.sound]`) baglidir; `sorry`, `sorryAx`, `native_decide` ve `decide` kisayolu icermez.

## 5. OEIS Aday Dizileri (Ocak 2026 Yerel OEIS: 0 Eslesme)

- `OEIS_ADAY: 0, 2, 18, 138, 1044 | Number of non-isomorphic connected subcubic (0 mod 4)-free graphs with minimum degree 2 and c(G) = 10n - 7e = 8 on n = 7k + 5 vertices (k >= 0) | erdos-kucuk-degerler/tools/mod4_c89_n26_classifier_verifier.py`
- `OEIS_ADAY: 1, 4, 30, 226, 1794 | Number of non-isomorphic connected subcubic (0 mod 4)-free graphs with minimum degree 2 and c(G) = 10n - 7e = 9 on n = 7k + 3 vertices (k >= 0) | erdos-kucuk-degerler/tools/mod4_c89_n26_classifier_verifier.py`

## 6. Kanit Dosya Yollari

- `erdos-kucuk-degerler/data/mod4_c89_n26_classification_witnesses.json` (`payload_sha256=8eca33223883abad15acb2a4e704133776b2d23c7f7ef5895af364912423b985`, 19,676 B)
- `erdos-kucuk-degerler/tools/mod4_c89_n26_classifier_verifier.py`
- `erdos-kucuk-degerler/tests/test_mod4_c89_n26_classification.py`
- `erdos-kucuk-degerler/formal/Mod4TwoConnectedC89Classification.lean`
- `erdos-kucuk-degerler/docs/mod4_c89_n26_classification_report_STRAT_234E94B0E9.md`
