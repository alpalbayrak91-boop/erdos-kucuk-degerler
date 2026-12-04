# PAKET-E63669-L4L6-ISO-BUILD-20261205: Izole Tek-Is-Parcacigi Lean 4 L4 ve L6 Derleme ve Senkron Raporu

- **Paket / Ust Paket / Eylem:** `PAKET-E63669-L4L6-ISO-BUILD-20261205` | `STRAT-37F4894941` | `EYLEM-63669`
- **Konu / Teslim Hesabi:** `KONU-4-ONCU-ARGE-VITRIN` | `mulayimabi98` (izole derleme kosumu: `alpeinstein2018`, canli `--trust=0` import dogrulamasi ve `formal/erdos272/` senkronu: `mulayimabi98`)
- **Maliyet:** `0.0000 USD`
- **Toolchain:** `leanprover/lean4:v4.33.1` (Mathlib ve `FormalConjectures.ErdosProblems.«272»` L0 `.olean` sha256=`805bd099547d5fe4e92e9a1d0e9caed31defe3c066e712ff2bf720d80149f950` uzerinde)
- **Altyapi:** `tools/eylem_63669_izole_lean_kurtarma.py` (`MemoryMax=9G`, `CPUQuota=100%`, `-j 1`, `IOSchedulingClass=best-effort` / `ionice -c 2 -n 6`, QD=16 sayfa onbellegi isitma: `11,530` `.olean` / `2,168.44 MiB` / `7.2713 s`, `st_nlink=1`)

## 1. Katman Derleme ve `.olean` SHA-256 Kayitlari

| Katman | Hedef Dosya | Bayraklar | Cikis | Sure (s) | Tepe RSS (MiB) | Swap Delta (MiB) | `.olean` Boyut (B) | `nlink` | `.olean` SHA-256 |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `L6` | `Erdos272L6Witness17Card134.lean` | `-j 1 -DwarningAsError=true` | `0` | `46.962` | `7146.24` | `8.18` | `959008` | `1` | `975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7` |
| `L4` | `Erdos272L4SharpDegreeTheorem.lean` | `-j 1 -DwarningAsError=true` | `0` | `349.200` | `7444.42` | `1156.21` | `10403240` | `1` | `42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719` |

- **L6 `.olean` yolu:** `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272L6Witness17Card134.olean`
- **L4 `.olean` yolu:** `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272L4SharpDegreeTheorem.olean`
- **Katman kayit dosyalari:** `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L6.json`, `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L4.json`, `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/probe_L4_L6_trust0.json`

## 2. Canli `--trust=0` Cekirdek Import ve Aksiyom Dogrulamasi

`2026-12-04T20:09:09Z` tarihinde her iki uretilen `.olean` dosyasi `systemd-run --user --scope -p CPUQuota=100% -p MemoryMax=9G ionice -c 2 -n 6 lean --trust=0 -j 1 -DwarningAsError=true` ile birlikte ice aktarilarak dogrulandi (`exit_code=0`, `11.269 s`, bos `stderr`):

- `'Erdos272.card_le_choose_two_sub_one_of_avoider_ne_erase' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Erdos272.exists_avoider_family_17_9_card_134' depends on axioms: [propext, Classical.choice, Quot.sound]`

## 3. `decide` Kapsami (Acik Beyan)

- **L4 (`Erdos272L4SharpDegreeTheorem.lean`):** Yang Lemma 3.3 sonlu totient taban araligi `M in [2, 120]` (`checkPhiSteps_120`) ve kucuk sabit fark kumeleri `decide` ile kontrol edilir; `M >= 121` teleskopik kuyrugu ve `Q != [N] \ {z}` altinda tum `N, z` icin `G.card <= N.choose 2 - 1` keskin derece teoremi evrensel ve yapisaldir.
- **L6 (`Erdos272L6Witness17Card134.lean`):** Somut `N = 17, z = 9, Q = {2,3,4,5,6,8,11,12,14,15,16,17}` icin 134 uyeli tanik listesinin benzersizligi, `[1,17]` sinirlari, `9` icerimi, `Q` ile AP kesisimi ve `C(134,2) = 8911` ikili kesisiminin AP ozelligi `decide` ile (`native_decide` olmadan) dogrulanir; `Finset` koprusu yapisaldir.

## 4. `formal/erdos272/` Senkron Tablosu

| Dosya | Boyut (B) | `nlink` | SHA-256 |
|---|---:|---:|---|
| `formal/erdos272/Erdos272L4SharpDegreeTheorem.lean` | `139399` | `1` | `147dddb096d70b2f745e53edee414683e318fcb07ccfebf362ced9ca6c3e0ec7` |
| `formal/erdos272/Erdos272L6Witness17Card134.lean` | `14631` | `1` | `b4d406b6c1cb74df457f1345df3b5e8142e5d4ef400306d42fdad4f7f33b81b1` |

## 5. Bagimsiz `v4.33.1 leanchecker` Cekirdek Tekrar Dogrulamasi (5/5 Katman)

`build_isolated_leanchecker_env` (`tools/eylem_63669_izole_lean_kurtarma.py`) ile `LEAN_SYSROOT`, `ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1` ve `LEAN_PATH` acikca sabitlenerek varsayilan `v4.36.0` `Std/Http/Transport.olean` sizintisi (`NK-K4-LEANCHECKER-FRESH-TRANSITIVE-AND-DBUS-ENV-20261204`) kapatildi ve 5 katmanin tamami bagimsiz `leanchecker` ile dogrulandi (`5/5 EXIT=0`, bos `stderr`, `st_nlink=1`):

| Katman | Modul | `.olean` Boyut (B) | `nlink` | `leanchecker` Cikis | Sure (s) | `.olean` SHA-256 |
|---|---|---:|---:|---:|---:|---|
| `L1` | `Erdos272NonStarredConstruction` | `347328` | `1` | `0` | `23.876` | `aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc` |
| `L2` | `Erdos272LowerBoundThirteen` | `771936` | `1` | `0` | `27.557` | `c95ad57809da13bb99b0f90fb8c9faf74ceab3b6ec3d5dbe126afc039d0b2003` |
| `L3` | `Erdos272DegreeTheorem` | `9872296` | `1` | `0` | `53.043` | `a6706a9c2a5cd3968e0242b99346326bda36cf30ff706be9e42b762899fe09a5` |
| `L4` | `Erdos272L4SharpDegreeTheorem` | `10403240` | `1` | `0` | `45.659` | `42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719` |
| `L6` | `Erdos272L6Witness17Card134` | `959008` | `1` | `0` | `77.209` | `975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7` |
