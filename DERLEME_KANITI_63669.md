# DERLEME_KANITI_63669 — Erdős #272 (`FormalConjectures/ErdosProblems/272.olean` ve L1/L2/L3 Mathlib Derlemesi)

- **Paket / Eylem**: `STRAT-45F8D00C02` / `EYLEM-63669`
- **Hesap / Konu**: `alchengtang7` / `KONU-4-ONCU-ARGE-VITRIN`
- **Zaman (UTC)**: `2026-12-03T18:14:49Z` – `2026-12-03T18:24:30Z`
- **Maliyet**: `0.0000 USD` (Colab Ultra bakiyesi `1778.07 CU -> 1777.96 CU`, tuketim `0.11 CU`; oturum kapatildi)

---

## 1. Izole Derleme Ortami (Adim 1)

`alp-bulut` konagina agir Lean/Mathlib derlemesi yuklenmeden, izole **Colab Ultra CPU High-RAM** oturumunda derleme kosturuldu:

- **Colab oturumu**: `e272_lean_derleme_63-1203211449` (`CPU`, `High-RAM`, 8 cekirdek, `alplab_colab_isci.py`)
- **Upstream depo**: `https://github.com/google-deepmind/formal-conjectures` @ commit `44a839c946032e68a324cb14165764a228772d72`
- **Toolchain**: `leanprover/lean4:v4.33.1`
- **Surumler**:
  - `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
  - `Lake version 5.0.0-src+819816b (Lean version 4.33.1)`
- **Mathlib onbellegi**: `lake exe cache get` -> `exit_code=0`, sure `86.03s`

---

## 2. `FormalConjectures/ErdosProblems/272.olean` Derleme Kaniti (Adim 2)

### 2.1. Komut ve Cikti Ozeti

| Komut | Exit Code | Sure (sn) | Sonuc |
|---|---:|---:|---|
| `lake build FormalConjectures.ErdosProblems.272` | `1` | `1.31` | BASARISIZ (`Running FormalConjectures.ErdosProblems.272 -> error: no such file or directory (error code: 4294967294)` — Lake 5.0.0 sayisal modul adi `272` ayristirma siniri) |
| `lake build FormalConjectures/ErdosProblems/272.lean` | `0` | `91.71` | **BASARILI** (`✔ [8987/8987] Built FormalConjectures.ErdosProblems.«272» (4.8s)`, `Build completed successfully (8987 jobs).`) |

### 2.2. Diskte Dogrulanan `.olean` Artefakti

- **Colab uretim yolu**: `/content/fc/.lake/build/lib/lean/FormalConjectures/ErdosProblems/272.olean`
- **`alp-bulut` yerel disk yolu** (`alplab_colab_isci.py topla` ile indirildi ve `sha256sum` ile dogrulandi):
  `/home/alp/dunyalab/colab_isleri/e272_lean_derleme_63669/cikti/e272_lean_derleme_63-1203211449/cikti/272.olean`
- **Dosya boyutu**: `29536` bayt
- **SHA-256**: `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144`
- **Tam derleme logu (`alp-bulut`)**:
  `/home/alp/dunyalab/colab_isleri/e272_lean_derleme_63669/cikti/e272_lean_derleme_63-1203211449/cikti/build_272_v2.log`

### 2.3. Derleme Logu Son Satirlari (`build_272_v2.log`)

```text
✔ [8984/8987] Built FormalConjecturesForMathlib.NumberTheory.AutomorphicForm.BorelJacquet (5.6s)
✔ [8985/8987] Built FormalConjecturesForMathlib (3.7s)
✔ [8986/8987] Built FormalConjecturesUtil (4.6s)
✔ [8987/8987] Built FormalConjectures.ErdosProblems.«272» (4.8s)
Build completed successfully (8987 jobs).
```

---

## 3. L1 / L2 / L3 Mathlib Derleme Sonuclari (Adim 3)

Her dosya, `272.olean` uretildikten sonra `/content/fc` icinde `lake env lean --trust=0 <dosya>` komutuyla degistirilmeden ayri ayri derlendi:

| Seviye | Kaynak Dosya (`e272/teslim/`) | Kaynak SHA-256 | Durum | Exit Code | Sure (sn) | Hata Sayisi | Baslica Hata Ozeti |
|---|---|---|---|---:|---:|---:|---|
| **L1** | `L1_mahokardas1_20261203-2035.lean` | `c9c1ee662de6add447e03bee1fd8958b00ef0c6c16ce857742a515145a9fffd6` | **BASARISIZ** | `1` | `42.94` | `3` | Tip hatasi yok; satir `143:25`, `145:10`, `39:0` konumlarinda `(deterministic) timeout at whnf / tactic execution, maximum number of heartbeats (200000)`. |
| **L2** | `L2_mahokardas1_20261203-2035.lean` | `1b4ec4de2879b9087d893ac3cb7915f65ec4b977a0d859fca7f466730848017c` | **BASARISIZ** | `1` | `10.20` | `4` | Satir `151:6` `List.map_congr_left` birlesme hatasi; satir `191:10` `omega` hatasi; satir `275:50/63` uygulama tip uyusmazligi (`.symm` cozumlemesi). |
| **L3 (tam)** | `L3_mahokardas1_20261203-1600.lean` | `ca9d2a4281aed2898d5d9d9a2036d265309d95df59afce4fa7c65e88a6e5b25a` | **BASARISIZ** | `1` | `41.97` | `83` | Lean 4.33.1 / Mathlib API ve taktik uyusmazliklari: satir `86` `rewrite`, `97`/`1349` `omega`, `116`/`118`/`278`/`280` `unsolved goals`, `191`/`217` typeclass stuck, `331` `decide`, `385`/`433` `maxHeartbeats`. |
| **L3 (kismi)** | `L3_mahokardas1_20261203-1620.lean` | `bdba7d7318ba453113504eafd7c68c66e0be40c47de1f0b0234eafd811f927ea` | **BASARISIZ** | `1` | `1.31` | `1` | Satir `16:0` `invalid 'import' command, it must be used in the beginning of the file` (`/-! ... -/` modul belge yorumu `import` satirlarindan once). |

Tam derleme loglari `alp-bulut` diskinde saklanmistir:
- `/home/alp/dunyalab/colab_isleri/e272_lean_derleme_63669/cikti/e272_lean_derleme_63-1203211449/cikti/L1_v2.log`
- `/home/alp/dunyalab/colab_isleri/e272_lean_derleme_63669/cikti/e272_lean_derleme_63-1203211449/cikti/L2_v2.log`
- `/home/alp/dunyalab/colab_isleri/e272_lean_derleme_63669/cikti/e272_lean_derleme_63-1203211449/cikti/L3_1600_v2.log`
- `/home/alp/dunyalab/colab_isleri/e272_lean_derleme_63669/cikti/e272_lean_derleme_63-1203211449/cikti/L3_1620_v2.log`
- `/home/alp/dunyalab/colab_isleri/e272_lean_derleme_63669/cikti/e272_lean_derleme_63-1203211449/cikti/sonuc_63669_v2.json`

---

## 4. PID 1636776 `hardlink` ve Konak Kaynak Durumu (Adim 4)

`alp-bulut` uzerinde canli kontrol (`2026-12-03 21:11 UTC+3` / `18:11 UTC`):

- **`ps -fp 1636776`**: Bos cikti — PID `1636776` (`hardlink --maximize`) artik calismiyor (sonlanmis).
- **`pgrep -af hardlink` / `pgrep -af lake`**: Etkin `hardlink` veya `lake` sureci yok.
- **Konak yuku ve bellek (`uptime`, `free -h`)**:
  - Load average: `7.91, 7.51, 7.36` (onceki `44-68` seviyesinden dusmus).
  - RAM: `23 GiB` kullanilan / `62 GiB` toplam (`38 GiB` musait).
  - Swap: `9.5 GiB` kullanilan / `15 GiB` toplam (`6.5 GiB` bos).
- **Sonuc**: PID `1636776` hardlink sureci artik derlemeyi engellememektedir; buna ragmen gorev kurali geregi tum agir Lean/Mathlib derlemesi izole Colab Ultra oturumunda kosturulmustur.
