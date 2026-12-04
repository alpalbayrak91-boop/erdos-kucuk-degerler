# Erdos #272 Hedef L5 (`c >= 4 -> |G| <= C(N,2) - 2`) Izole Lean 4.33.1 Derleme, 6/6 Leanchecker ve `formal/erdos272/` Senkronizasyonu

- **Paket Kodu**: `PAKET-E63669-L5-FOUR-AVOIDERS-20261206` (`EYLEM-63669`)
- **Konu**: `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap**: `alpeinstein2018`
- **Toolchain**: `leanprover/lean4:v4.33.1` (`FormalConjectures.ErdosProblems.«272»` tanimlari degistirilmeden)
- **Maliyet**: `0.0000 USD`

## 1. Izole Tek-Is-Parcacigi (`-j 1`, `MemoryMax=9G`, `QD=16`, `st_nlink=1`) L5 Derleme Sonuclari

- **Kabul Kapisi (`evaluate_admission_gate`)**: `ADMITTED_SINGLE_WORKER_ZERO_SWAP_SPILL`
- **QD=16 `.olean` Onbellek Isitma**: `11,532` dosya (`2179.27 MiB`), `5.0106s`
- **Kaynak (`formal/Erdos272L5FourAvoidersTheorem.lean`)**: `198568` bayt, `st_nlink=1`, `sha256=f29ded118030d5274a6ebb70b566af99c1428a92b99fbaf8feda68077005fb71`
- **Senkron (`formal/erdos272/Erdos272L5FourAvoidersTheorem.lean`)**: `198568` bayt, `st_nlink=1`, `sha256=f29ded118030d5274a6ebb70b566af99c1428a92b99fbaf8feda68077005fb71` (`byte_identical=True`)
- **Derlenen `.olean` (`~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272L5FourAvoidersTheorem.olean`)**: `14798848` bayt, `st_nlink=1`, `sha256=6e103c7b49b8b6061b6f3a93fe7df27edb889b73e8d5de96a2a5e5df8102139c`
- **Derleme Suresi ve Bellek**: `exit_code=0`, `-DwarningAsError=true`, sure `393.681s` (`utime=327.453s`, `stime=13.335s`), tepe RSS `7772.62 MiB`
- **Trust-0 Ice-Aktarma Yoklamasi (`--trust=0 -DwarningAsError=true`)**: `exit_code=0`, `18.879s`, 6/6 teorem yalnizca `[propext, Classical.choice, Quot.sound]` aksiyomlarina baglidir.

## 2. Kanitlanan 6 Teorem ve Acik `decide` Siniri

1. `Erdos272.card_le_choose_two_sub_two_of_avoider_card_ge_four` (`erase z` bicimi)
2. `Erdos272.card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four` (`|(Finset.Icc 1 N \ {z}) \ Q| >= 4` bicimi)
3. `Erdos272.card_filter_mem_le_choose_two_sub_two_of_avoider_mem` (`Q in A` icin derece ust siniri)
4. `Erdos272.card_le_134_of_avoider_17_9` (`N = 17, z = 9, Q_17` icin `G.card <= 134`)
5. `Erdos272.exists_step_extension_avoider_family` (`N -> N + 1` tek-adim acik-koruma uzatmasi, `decide` yok)
6. `Erdos272.exists_avoider_family_preserving_deficit_ge` (`N >= 17` sonsuz kuyruk sikilik tumevarimi, `decide` yok)

- **Acik `decide` siniri**: `decide` yalnizca Yang Lemma 3.3 sonlu totient taban araliginda (`M in [2, 120]`, `checkPhiSteps_120`), iki adet 3-elemanli tamsayi kumesi kardinalitesinde ve `Q_17 subseteq [1, 17]` somut kume kontrolunde kullanilmistir (`Nat.choose 4 2 = 6` kontrolu `rfl` ile degistirilmistir); `M >= 121` sonsuz kuyrugu, evrensel `c >= 4` ust siniri ve `N -> N + 1` uzatma teoremleri tum `N` icin evrensel ve yapisaldir.

## 3. Bagimsiz `v4.33.1` `leanchecker` 6/6 Cekirdek Tekrari

| Katman | Modul | `.olean` Bayt | `st_nlink` | `.olean` SHA-256 | `leanchecker` RC | Sure (s) |
| --- | --- | ---: | ---: | --- | ---: | ---: |
| `L1` | `Erdos272NonStarredConstruction` | 347328 | 1 | `aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc` | 0 | 23.876 |
| `L2` | `Erdos272LowerBoundThirteen` | 771936 | 1 | `c95ad57809da13bb99b0f90fb8c9faf74ceab3b6ec3d5dbe126afc039d0b2003` | 0 | 27.557 |
| `L3` | `Erdos272DegreeTheorem` | 9872296 | 1 | `a6706a9c2a5cd3968e0242b99346326bda36cf30ff706be9e42b762899fe09a5` | 0 | 53.043 |
| `L4` | `Erdos272L4SharpDegreeTheorem` | 10403240 | 1 | `42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719` | 0 | 45.659 |
| `L5` | `Erdos272L5FourAvoidersTheorem` | 14798848 | 1 | `6e103c7b49b8b6061b6f3a93fe7df27edb889b73e8d5de96a2a5e5df8102139c` | 0 | 49.146 |
| `L6` | `Erdos272L6Witness17Card134` | 959008 | 1 | `975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7` | 0 | 77.209 |

## 4. Yeni Yapisal Budama Operatoru (`erdos272_l5_loss_lb_filter`) ve Kesin `M_4(N)` Dizisi (`N = 5..20`)

- `4*d + 1 <= N` (`l5_wide_step_four_mul_bound`) nedeniyle `N <= 16` icin `d <= 3` (`|D_wide| <= 3`) zorunludur.
- `erdos272_l5_loss_lb_filter`, `N = 5..16` uzerindeki `949,653` adet `(z, Q)` (`c >= 4`) ciftini `20` yansima adayina (`CZ in {{-6,-2,2,3}, {-3,-2,2,6}}`) indirger (`47,482.65x` kayipsiz budama); bu 20 adayin tamaminda tam klik boyutu `C(N,2) - 4` olup `N <= 16` icin `M_4(N) <= C(N,2) - 3` kesinlesir.
- Kesin `M_4(N)` dizisi (`N = 5..20`): `0, 9, 17, 24, 33, 42, 52, 63, 75, 88, 102, 117, 134, 151, 169, 188` (`9 <= N <= 16` icin `C(N,2) - 3`, `N >= 17` icin `C(N,2) - 2`; yerel `OEIS 2026-01` ve canli `oeis.org` JSON API eslesmesi `0`).
