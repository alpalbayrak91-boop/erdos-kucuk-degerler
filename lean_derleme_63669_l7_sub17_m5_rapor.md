# Erdos 272 Katman L7: Alt-17 Dort-Kacinici Platosu, Bes-Kacinici Rejimi ve Komsu-Soyma Denetimi

- Paket: `PAKET-E63669-L5-FOUR-AVOIDERS-20261206`
- Konu: `KONU-4-ONCU-ARGE-VITRIN`
- Maliyet: `0.0000 USD`
- Zincir konumu: `L1..L6` ve `L5L6_SHARP` uzerine `FormalConjectures.ErdosProblems.«272»` tanimlarina dokunulmadan insa edilen 8. dogrulanmis katman (`Erdos272L7Sub17AndFiveAvoidersSharpness.lean`).

## 1. Izole Derleme, `--trust=0` ve `leanchecker` Kayitlari (`leanprover/lean4:v4.33.1`)

- Kaynak dosya: `formal/Erdos272L7Sub17AndFiveAvoidersSharpness.lean` (`22770` bayt, `st_nlink = 1`)
  - SHA-256: `2c0d00093e938c73b351b2f244739bc9b3d06a80b4b3159f5eebd0965c11b9c1`
- Senkronize hedef (`sync_verified_layer_to_dir`): `formal/erdos272/Erdos272L7Sub17AndFiveAvoidersSharpness.lean` (`22770` bayt, `st_nlink = 1`, birebir esit)
- Izole `.olean` ciktisi (`MemoryMax=9G`, `CPUQuota=100%`, `-j 1`, `-DwarningAsError=true`, `QD=16` on-isiticili):
  - Boyut: `1041504` bayt, `st_nlink = 1`, sure `37.078` sn, cikis kodu `0`
  - SHA-256: `875dafb314e9102df6c18cd21e90d97f372f87c8bb952f9dc79a437d0571a74a`
- `--trust=0 -j 1 -DwarningAsError=true` ice-aktarma denetimi: cikis kodu `0`, sure `21.247` sn, bos `stderr`
- Bagimsiz `v4.33.1` `leanchecker` yeniden oynatma (`build_isolated_leanchecker_env`): cikis kodu `0`, sure `43.493` sn, bos `stdout`/`stderr`
- `decide` kapsami: Yalniz sonlu ve somut `w33Lists` (`N = 9, z = 5`, 33 altkume) ile `w75Lists` (`N = 13, z = 7`, 75 altkume) uzerindeki siralilik, tekrarsizlik, aralik siniri, `z` uyeligi, `Q`-AP kesisimi, ikili AP kesisimi ve `Q` tumleyen buyuklugu kontrollerinde kullanilmistir; Finset kopruleri ve tum `N >= 9` / `N >= 13` teoremleri yapisaldir.

## 2. Komsu-Ozel Kotu-Cift Soyma Operatoru ve Alt-17 Kayip Filtresi Denetimi

- `erdos272_l5_loss_lb_filter` icinde `gp == 0` oldugunda kosulsuz `+1` eklenmesi, `c - |D_cand| == 2` olan zikzak-disi adaylari klik cozucusune girmeden dusuruyordu (`N = 5..16` araligindaki `750` adet `base_loss_lb <= 2` ciftinin `700` tanesi).
- Yeni `peel_and_solve_avoider_clique_exact` operatoru, komsularinin hicbirinde bulunmayan ozel kotu `Q`-cifti tasiyan `Z`-adaylarini kayipsiz soyarak `N = 5..16` uzerindeki `769212` ham `Z`-adayini `11354` adaya (`67.75x`) indirgemis ve `750` ciftin tamaminda sezgisel arti-puan kullanmadan `|G| <= C(N, 2) - 3` (`min_deficit = 3`) sinirini dogrulamistir.
- Kayipsizlik cekirdegi `formal/Erdos272IsolatedBuildAdmissionSoundness.lean` icinde `private_bad_pair_peel_preserves_net_gain` teoremiyle (`v4.36.0 --trust=0 -DwarningAsError=true`, cikis kodu `0`) kanitlanmistir.

## 3. Bes-Kacinici (`c = 5`) Kesin Dizisi `M_5(N)` (`N = 6..22`) ve Zikzak Karsi Ornegi

- `N = 6..22` icin kesin maksimum aile buyuklukleri (`M_5(N)`):
  `0, 13, 22, 32, 41, 51, 62, 75, 88, 102, 117, 133, 150, 168, 187, 207, 228`
- `C(N, 2) - M_5(N)` aciklari (`N = 6..22`):
  `15, 8, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3`
- Olumsuz bulgu (5-elemanli `-2` zikzak karsi ornegi): `c = 4` icin `N = 17, z = 9, CZ = {-8, -2, 1, 4}` acik `2` verirken, 5-elemanli `-2` zikzak zinciri `CZ = {-8, -2, 1, 4, 16}` `N = 25, z = 9` noktasinda yalniz `295 = C(25, 2) - 5` (acik `5`) ve `N = 33, z = 17` noktasinda yalniz `520 = C(33, 2) - 8` (acik `8`) uretmektedir.
