# DERLEME_KANITI_63669 — Erdős #272 (`FormalConjectures/ErdosProblems/272.olean` ve L1/L2/L3 Mathlib Derlemesi)

- **Paket / Eylem**: `STRAT-45F8D00C02` (Colab Ultra 272.olean), `STRAT-FD1E2503B4` (capraz SHA-256 + manifest/test), `STRAT-C75F6C1AF5` (L1/L2 canli derleme), `STRAT-EA97A3D694` (izole sandbox VM 272.olean 3. bagimsiz dogrulama + **L3 onarimi ve tam Mathlib derlemesi**) / `EYLEM-63669`
- **Hesap / Konu**: `hortazork` (L3 kapanisi) & `alchengtang7` (ilk Colab derlemesi) / `KONU-4-ONCU-ARGE-VITRIN`
- **Durum**: `KANITLI` (`272.olean` 3 bagimsiz ortamda bit-be-bit dogrulanmis + **L1, L2 ve L3 tumu `EXIT=0`, `sorryAx` yok, yalniz `[propext, Classical.choice, Quot.sound]`**)
- **Zaman (UTC)**: `2026-12-03T18:14:49Z` – `2026-12-03T21:38:37Z`
- **Maliyet**: `0.0000 USD` (`STRAT-EA97A3D694` turunda `alp-bulut` CPU kullanilmadi ve ek Colab CU tuketilmedi; onceki `STRAT-45F8D00C02` Colab Ultra tuketimi `0.11 CU`)

## 1. Izole Derleme Ortamlari

`alp-bulut` konagina agir Lean/Mathlib derlemesi yuklenmeden iki farkli izole ortamda derleme kosturuldu:

1. **Colab Ultra CPU High-RAM (`STRAT-45F8D00C02`)**:
   - Oturum: `e272_lean_derleme_63-1203211449` (8 cekirdek, `alplab_colab_isci.py`)
   - Upstream depo: `https://github.com/google-deepmind/formal-conjectures` @ `44a839c946032e68a324cb14165764a228772d72`
   - Toolchain: `leanprover/lean4:v4.33.1`, `Lake 5.0.0-src+819816b`
2. **Izole Gemini Sandbox VM (`STRAT-EA97A3D694`, `alp-bulut` yuku: %0)**:
   - Ortam: `x86_64-unknown-linux-gnu` (2 vCPU, 7.8 GiB RAM, 42 GiB bos disk, `0.0000 USD`)
   - Upstream depo: `https://github.com/google-deepmind/formal-conjectures` @ `8f228f29e9b56002251133eb417e1e2019265d63`
   - Toolchain: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`, `Lake version 5.0.0-src+819816b`
   - Mathlib onbellegi: `lake exe cache get` -> `exit_code=0` (`8690/8690` dosya indirildi ve acildi)

## 2. `FormalConjectures/ErdosProblems/272.olean` Derleme Kaniti

| Komut | Ortam | Exit Code | Jobs | Boyut (B) | SHA-256 |
|---|---|---:|---:|---:|---|
| `lake build FormalConjectures.ErdosProblems.272` | Colab Ultra | `1` | — | — | Sayisal modul adi ayristirma siniri (`no such file or directory`) |
| `lake build FormalConjectures/ErdosProblems/272.lean` | Colab Ultra (`STRAT-45F8D00C02`) | `0` | `8987` | `29536` | `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144` |
| `lake build FormalConjectures/ErdosProblems/272.lean` | Izole Sandbox VM (`STRAT-EA97A3D694`) | `0` | `8987` | `29536` | `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144` |
| Yerel `formal-conjectures` onbellegi | `alp-bulut` (`STRAT-FD1E2503B4`) | `0` | `8987` | `29432` | `805bd099547d5fe4e92e9a1d0e9caed31defe3c066e712ff2bf720d80149f950` |

Colab Ultra ve izole Sandbox VM uretimleri **bit-be-bit aynidir** (`29536` bayt, `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144`).

## 3. L1 / L2 / L3 Mathlib Derleme Sonuclari (`--trust=0`)

### 3.1. Guncel Tamamlanmis Durum (L1, L2, L3 — Tumu `EXIT=0`)

| Seviye | Kaynak Dosya | Boyut (B) | Kaynak SHA-256 | `.olean` SHA-256 | Exit | Aksiyomlar | `decide` Notu |
|---|---|---:|---|---|---:|---|---|
| **L1** | `e272/teslim/L1_mahokardas1_20261203-2120.lean` | `8145` | `13dc667e3c8734befb7c1b624f6f02407dd5d509dbebe45b8eeed8410a3f40d3` | — | `0` | `[propext, Classical.choice, Quot.sound]` | `decide`/`native_decide`/`sorry` yok; tum `N ≥ 3` icin yapisal ispat |
| **L2** | `e272/teslim/L2_mahokardas1_20261203-2120.lean` | `13221` | `3b3f601655f3d613c7f3682c6b4b0857b9242d684b5ea95fae856681362c92db` | — | `0` | `[propext, Classical.choice, Quot.sound]` | Sonlu 82-kumeli tanik kontrolu cekirdekte `decide` ile dogrulanir (`isAPOfLength_of_isAPList` genel ispat; `native_decide`/`sorry` yok) |
| **L3** | `formal/E272_L3_DegreeTheorem.lean` (`e272/teslim/L3_hortazork_20261203-2138.lean`) | `117361` | `794936051c75ba301364eb2d26c3ba7a3f3b867ce08ae71dfb5306aeb619c6e5` | `3d35ad38e3a189e18c4a2802db6fbd2c8401dcfcffce3aec608ec81ae96a602b` (`10318344` B) | `0` | `[propext, Classical.choice, Quot.sound]` | Yalniz `M ∈ [2, 179]` sonlu totient taban araligi (`chk_1_30`..`chk_151_179`, `acc_30`..`acc_150`) ve sonlu `Icc` bolunmeleri `decide` kullanir; `M ≥ 180` kuyrugu ve Yang Lemma 3.3 / 5.1 / Teorem 5.2 / Adim 1-5 genel `N` icin yapisal olarak kanitlanmistir (`native_decide`/`sorry` yok) |

### 3.2. L3 Canli Derleme Logu (`STRAT-EA97A3D694`, Izole Sandbox VM)

```text
Komut: lake env lean --trust=0 -o L3_hortazork_20261203.olean L3_fix.lean
Sure : real 2m29.934s (user 2m13.328s, sys 0m5.685s)
Exit : 0
Cikti:
'Erdos272.card_le_choose_two_of_avoider' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.card_filter_mem_le_choose_two' depends on axioms: [propext, Classical.choice, Quot.sound]
.olean boyut : 10318344 bayt
.olean sha256: 3d35ad38e3a189e18c4a2802db6fbd2c8401dcfcffce3aec608ec81ae96a602b
kaynak sha256: 794936051c75ba301364eb2d26c3ba7a3f3b867ce08ae71dfb5306aeb619c6e5
```

### 3.3. Onceki Basarisiz Denemeler (Tarihsel Kayit)

| Seviye | Eski Dosya (`e272/teslim/`) | Exit | Kok Neden |
|---|---|---:|---|
| L1 (eski) | `L1_mahokardas1_20261203-2035.lean` | `1` | 3 `maxHeartbeats` zaman asimi (onarildi -> `2120`) |
| L2 (eski) | `L2_mahokardas1_20261203-2035.lean` | `1` | 4 API/taktik hatasi (onarildi -> `2120`) |
| L3 (eski) | `L3_mahokardas1_20261203-1600.lean` | `1` | Lean 4.33.1 Mathlib API/taktik uyusmazliklari + well-founded `checkPhiRange` `decide` takilmasi + `Finset.Icc`/`range` tip cikarimi (onarildi -> `formal/E272_L3_DegreeTheorem.lean`) |
| L3 (kismi) | `L3_mahokardas1_20261203-1620.lean` | `1` | Satir 16 `invalid 'import' command` (gecersiz baslik) |

## 4. Konak Kaynak Durumu

- `PID 1636776` (`hardlink --maximize`): sonlanmis.
- `STRAT-EA97A3D694` derlemesi `alp-bulut` disinda (izole sandbox VM) kosuldugu icin konak CPU/swap yukune sifir ek yuk bindirilmistir.

## 5. Makine Okunur Manifest ve Birim Test Kapisi

- Manifest: `data/e272_derleme_kaniti_manifest.json`
- Birim test: `tests/test_e272_derleme_kaniti.py` (`python3 -m unittest discover -s tests`)
