# Erdős #272 Google Colab Derleme Logu, SHA-256 Özeti ve BOSLUK-E1 Kaydı (`STRAT-CA6A88A757`)

- **Paket / Konu / Hesap:** `STRAT-CA6A88A757` | `KONU-4-ONCU-ARGE-VITRIN` | `gugilokan7`
- **Colab Oturumu:** `e272_colab_ca6a88a75-1204143746` (Standard CPU, 2 vCPU, 12 GiB RAM, Linux `6.6.159+`; oturum kapatıldı)
- **Zaman (UTC):** `2026-12-04T11:38:01Z` -> `2026-12-04T11:54:31Z` (`989.74s`)
- **Maliyet:** `0.0000 USD` (Colab Ultra bakiye sonrası: `1764.5 CU`; konak `alp-bulut` üzerinde ağır derleme başlatılmadı)
- **Upstream Depo / Toolchain:** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/272.lean) @ `9eff2f0c9a99a20a3509096edee655025c1c44f1`, `leanprover/lean4:v4.33.1`, `Lake 5.0.0-src+819816b`
- **Durum:** `272.olean` **BASARILI** (`rc=0`); L1/L2/L3 Colab adımında **BOSLUK-E1** (`rc=1`, kök dizin kısıtı)

## 1. Hedef Bazında Sonuçlar ve SHA-256 Özeti

| Hedef | Komut | Exit | Süre (sn) | Kaynak SHA-256 | `.olean` Boyut (B) | `.olean` SHA-256 | Durum |
|---|---|---:|---:|---|---:|---|---|
| `272.lean` | `lake build FormalConjectures/ErdosProblems/272.lean` | `0` | `680.70` | `0cb0ce577a44238bf48789de396bba72ce5ffedef6a3572a4a233561a3596418` | `29536` | `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144` | **BASARILI** (önceki Colab/Sandbox ile bit-be-bit aynı) |
| `L1` (`L1_mahokardas1_20261203-2120.lean`) | `lake env lean --trust=0 -o /tmp/L1_ca6a88a757.olean /content/is/L1_mahokardas1_20261203-2120.lean` | `1` | `1.68` | `13dc667e3c8734befb7c1b624f6f02407dd5d509dbebe45b8eeed8410a3f40d3` | — | — | **BOSLUK-E1** |
| `L2` (`L2_mahokardas1_20261203-2120.lean`) | `lake env lean --trust=0 -o /tmp/L2_ca6a88a757.olean /content/is/L2_mahokardas1_20261203-2120.lean` | `1` | `1.18` | `3b3f601655f3d613c7f3682c6b4b0857b9242d684b5ea95fae856681362c92db` | — | — | **BOSLUK-E1** |
| `L3` (`E272_L3_DegreeTheorem.lean`) | `lake env lean --trust=0 -o /tmp/L3_ca6a88a757.olean /content/is/E272_L3_DegreeTheorem.lean` | `1` | `1.21` | `794936051c75ba301364eb2d26c3ba7a3f3b867ce08ae71dfb5306aeb619c6e5` | — | — | **BOSLUK-E1** |

- `272.olean` (`29536` bayt, `sha256=94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144`) daha önceki izole Colab Ultra (`STRAT-45F8D00C02`), izole Sandbox VM (`STRAT-EA97A3D694`), Colab CPU (`STRAT-3016244C81`) ve konak tek-çekirdek (`STRAT-3506CD4FB1`) üretimleriyle bit-be-bit özdeştir.

## 2. `BOSLUK-E1` Kök Nedeni ve Defter Düzeltmesi

L1, L2 ve L3 dosyaları bu Colab koşusunda aşağıdaki birebir Lean 4.33.1 hatasıyla durdu (`rc=1`):

```text
input file '/content/is/L1_mahokardas1_20261203-2120.lean' must be contained in root directory (/content/fc/)
input file '/content/is/L2_mahokardas1_20261203-2120.lean' must be contained in root directory (/content/fc/)
input file '/content/is/E272_L3_DegreeTheorem.lean' must be contained in root directory (/content/fc/)
```

- **Kök neden:** Lean 4.33.1 `lean --trust=0 -o <out.olean> <input.lean>` çağrısı, girdi dosyasının Lake kök dizini (`/content/fc/`) içinde bulunmasını zorunlu kılar; `/content/is/` dış dizin olarak reddedilir.
- **Uygulanan düzeltme:** `notebooks/colab_erdos_272_lean_l1_l2_l3_build.ipynb` ve `colab_isleri/e272_colab_ca6a88a757/calistir.py` güncellenerek L1/L2/L3 dosyaları derleme öncesi `/content/fc/_e272_prereqs/` altına kopyalanacak şekilde düzeltildi.

## 3. Ham Colab Derleme Logu (`colab_e272_build.log`)

```text
[2026-12-04T11:38:01Z] ENV_OK cpus=2
[2026-12-04T11:38:01Z] INSTALLING_ELAN
[2026-12-04T11:38:02Z] ELAN_DONE rc=0 sec=0.74
[2026-12-04T11:38:02Z] CLONING_FC
[2026-12-04T11:38:03Z] CLONE_DONE rc=0 sec=1.33
[2026-12-04T11:38:44Z] FC_META commit=9eff2f0c9a99a20a3509096edee655025c1c44f1 toolchain=leanprover/lean4:v4.33.1
[2026-12-04T11:38:44Z] CACHE_GET_START
[2026-12-04T11:43:06Z] CACHE_GET_DONE rc=0 sec=262.21
[2026-12-04T11:43:06Z] BUILD_272_START
=== BUILD 272.lean ===
... [8986/8987] Built FormalConjecturesUtil (6.7s)
✔ [8987/8987] Built FormalConjectures.ErdosProblems.«272» (7.4s)
Build completed successfully (8987 jobs).
[2026-12-04T11:54:27Z] BUILD_272_DONE rc=0 sec=680.7 olean=True sha=94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144
[2026-12-04T11:54:27Z] BUILD_L1_START
=== BUILD L1 (L1_mahokardas1_20261203-2120.lean) ===
input file '/content/is/L1_mahokardas1_20261203-2120.lean' must be contained in root directory (/content/fc/)
[2026-12-04T11:54:28Z] BUILD_L1_DONE rc=1 sec=1.68 olean=False sha=None sorryAx=False
[2026-12-04T11:54:28Z] BUILD_L2_START
=== BUILD L2 (L2_mahokardas1_20261203-2120.lean) ===
input file '/content/is/L2_mahokardas1_20261203-2120.lean' must be contained in root directory (/content/fc/)
[2026-12-04T11:54:30Z] BUILD_L2_DONE rc=1 sec=1.18 olean=False sha=None sorryAx=False
[2026-12-04T11:54:30Z] BUILD_L3_START
=== BUILD L3 (E272_L3_DegreeTheorem.lean) ===
input file '/content/is/E272_L3_DegreeTheorem.lean' must be contained in root directory (/content/fc/)
[2026-12-04T11:54:31Z] BUILD_L3_DONE rc=1 sec=1.21 olean=False sha=None sorryAx=False
```
