# Erdos #609 (`K_17`) LRAT ve Lean 4 Bagimsiz Kanit Raporu

- **Paket**: `STRAT-A0ACD06CFF` | **Konu**: `KONU-4-ONCU-ARGE-VITRIN` | **Hesap**: `taylanyaylan78`
- **Tarih (UTC)**: `2026-12-08` | **Maliyet**: `0.0000 USD`
- **Hedef Dal / PR**: `erdos-kucuk-degerler` (`branch: feat/erdos609-lrat`; `hub_github_publish` politikasi `feat/` veya `codex/` oneki zorunlu kildigi icin `erdos609-lrat` yerine `feat/erdos609-lrat` kullanildi)

## 1. Amac ve Ozet Sonuc

Erdos Problem #609 (`K_17` tam grafinin `{C_3, C_5, C_7}`-serbest 4-renklendirilmesi, `f(4) <= 7?`) uzerindeki SAT/UNSAT bulgularinda harici cozucuye (CaDiCaL / Kissat) duyulan guveni kaldirmak icin 5 adimli sertifikasyon hatti uygulandi:

1. **Arsivden CNF ve Cozucu Ciktilarinin Alinmasi**: `data/erdos609_k17_c357/` altindaki arsivlenmis `K_17` CNF ve saf-RUP LRAT dosyalari (`elim_16_0_0_0`, `elim_9_7_0_0`, `elim_9_3_2_2`, `lemma_n16_alpha7_deg_ge4`, `p_4_4_4_4`, `p_6_6_4_0`, `p_6_5_5_0`) denetlendi.
2. **DRAT -> Geri-Kirpilmis Saf-RUP LRAT Uretimi**:
   - `elim_16_0_0_0.cnf` uzerinde `cadical --no-binary` (`rc=20`, `0.730 s`, `39,974` DRAT satiri) yeniden calistirildi; arsivdeki LRAT geri-kirpilip `296` degiskenli, `1,324` cekirdek yantumceli, `3,131` saf-RUP adimli (`RAT=0`) cekirdege indirgendi ve hem C++ `fast_lrat_check2` (`rc=0`) hem sifir-bagimlilik saf Python dogrulayicisiyla onaylandi.
   - `K_17` `(16, 0, 0, 0)` profili + guvercin yuvasi indirgemesi (`15 = c1 + c2 + c3 => max >= 5`) icin 4 renkli tam alt-CNF (`124` degisken, `518` yantumce) uzerinde CaDiCaL 1.9.5 DRAT (`242` satir) -> bagimsiz geri-kirpilmis saf-RUP LRAT (`128` cekirdek yantumce, `66` saf-RUP adimi, `RAT=0`) uretildi.
3. **Lean 4 Formatina Donusum**: Harici `lean-lrat` paketine gerek kalmadan Lean 4'un kendi standart kutuphanesindeki kanitlanmis `Std.Tactic.BVDecide.LRAT.check_sound` + `Std.Sat.CNF` arayuzune (`formal/Erdos609K17LratCert.lean`) donusturuldu.
4. **Lean 4 Derlemesi (`exit_code = 0`)**: `formal/Erdos609K17LratCert.lean` dosyasi Lean `4.37.0-rc1` (`set_option warningAsError true`) ile **`exit_code = 0`**, **0 uyari**, **0 `sorryAx`** olarak derlendi.
5. **SHA-256 Muhurleme**: Tum CNF, LRAT, cekirdek ve Lean dosyalari `results/erdos609_k17_lrat/erdos609_k17_lrat_manifest.json` ve asagidaki tabloda SHA-256 ile muhurlendi.

## 2. Lean 4.37.0-rc1 Derleme ve Aksiyom Denetimi

`formal/Erdos609K17LratCert.lean` (`exit_code = 0`, `stderr = ""`):

| Teorem | Kapsam | Aksiyomlar (`#print axioms`) |
| --- | --- | --- |
| `cnf_subset_unsat` | Cekirdek CNF UNSAT ise tam CNF UNSAT (saf cekirdek, 0 `decide`) | `[propext, Classical.choice, Quot.sound]` |
| `k17_deg16_pigeonhole_ge5` | `c1+c2+c3=15 => 5<=c1 ∨ 5<=c2 ∨ 5<=c3` (saf cekirdek) | `[propext, Classical.choice, Quot.sound]` |
| `k17_d0_ge_9_subclique` | `d0>=9` olan 31 profil icin alt-klik siniri (saf cekirdek) | `[propext, Classical.choice, Quot.sound]` |
| `pureRupCheckSoundness` | Sifir-`native_decide` saf-RUP LRAT saglamlik teoremi | `[propext, Classical.choice, Quot.sound]` |
| `pureRupCheck_nonvacuity_rfl` | Cekirdek `rfl` bos-olmayanlik dogrulamasi | `[propext, Classical.choice, Quot.sound]` |
| `erdos609_k17_deg16_core_unsat` | 128-yantumcelik `K_17 (16,0,0,0)` cekirdeginin 66-adimli LRAT UNSAT kaniti (`Std.Tactic.BVDecide.LRAT.check_sound`) | `[propext, Classical.choice, Quot.sound, ...native_decide.ax_1_1]` |

## 3. SHA-256 Muhur Tablosu

| Dosya | Boyut (B) | RUP / RAT | SHA-256 |
| --- | ---: | --- | --- |
| `formal/Erdos609K17LratCert.lean` | 21,551 | Lean 4 `exit=0` | `0e2b0ef109c3f901e6c03ea60f5b02f6241edf108e0f46c960a3eb69ae41338f` |
| `tools/erdos609_k17_lrat_to_lean.py` | 10,865 | Stdlib verifier | `61173da6945b1dcdb9d147b23297c9cbcc862cfd4572c161f059e4b0a48c239c` |
| `tests/test_erdos609_k17_lrat_to_lean.py` | 3,740 | 5/5 unittest | `2493647ff73c2c161ed3777d92caf4c5f5f50a1374a02caa8e04f94a9675daf5` |
| `results/erdos609_k17_lrat/k17_deg16_core.cnf` | 1,622 | 124v / 128c | `4daa80aeb31b1a06b02ca3ff31955bc6b044b782d040c77c3a518ead46d6cc9a` |
| `results/erdos609_k17_lrat/k17_deg16_core.lrat` | 3,258 | 66 RUP / 0 RAT | `4c80733ec837300ed52d3cacdb3ff3ef6bc0e76fe18e1fa2e4c51ddfefee99bf` |
| `data/erdos609_k17_c357/elim_16_0_0_0.cnf` | 936,358 | 2457v / 52602c | `cf76012853fdeaa8819a47338ab3afc84d745c1e4672a55c60c7c0d8316a2a57` |
| `data/erdos609_k17_c357/elim_16_0_0_0.lrat` | 667,688 | 3217 RUP / 0 RAT | `11e4aab2dfa9dfd4731c1afd69d5e362c3e19bdab5d88a8c0fb95dbedb4ffac0` |
| `elim_16_0_0_0` kirpilmis cekirdek CNF | 26,481 | 296v / 1324c | `cec4ad0e1661af89c68dbf011b73364cb93df4497d6e7962e6af51e26b5791d7` |
| `elim_16_0_0_0` kirpilmis cekirdek LRAT | 557,062 | 3131 RUP / 0 RAT | `40553fd47c08be126772ff6ca2024f947c98de594a27d5b9f23544b4b9ca6770` |
| `data/erdos609_k17_c357/delta456_20261208/lemma_n16_alpha7_deg_ge4.cnf` | 1,290,788 | 526v / 22585c | `266be9a7dc6f06586dead1d01fb19f44473f05b7f7847efbb8ffb7a005541bad` |
| `data/erdos609_k17_c357/delta456_20261208/lemma_n16_alpha7_deg_ge4.lrat` | 1,641,428 | 6040 RUP / 0 RAT | `a2eea3a457554b0ec72b9a54751cd161c046be824086a3deba856a9d4b0dbc73` |
| `data/erdos609_k17_c357/delta456_20261208/p_4_4_4_4.cnf` | 1,002,902 | 8765v / 60653c | `d8c7139980d15f739b0ae6786e4a18ee6eee2ea14e798a79b0fe1b7cea5f0a7b` |
| `data/erdos609_k17_c357/delta456_20261208/p_4_4_4_4.lrat` | 3,388,781 | 10151 RUP / 0 RAT | `d089cb841df6bee7901fd682183c4fd1a46b1f7644ab10567912f5dca1269672` |
| `data/erdos609_k17_c357/delta456_20261208/p_6_6_4_0.cnf` | 938,361 | 6009v / 55778c | `e3cfa7cfd041d72c6beb6f260a7c0332fbb6589e4234852287ed096d33e2ee04` |
| `data/erdos609_k17_c357/delta456_20261208/p_6_6_4_0.lrat` | 4,433,074 | 17575 RUP / 0 RAT | `5c9c449a6125098ff6d47cbe64728814c08df4269f15b4a2ad158e16b6ec240c` |
| `data/erdos609_k17_c357/delta456_20261208/p_6_5_5_0.cnf` | 938,479 | 6013v / 55786c | `8ccedfaca813f6502e1919d221034ac25e6de36690981aa2265e4ef997aeb88a` |
| `data/erdos609_k17_c357/delta456_20261208/p_6_5_5_0.lrat` | 4,354,723 | 17324 RUP / 0 RAT | `fca2d5a718407291e02c4c0440c00d2ec02c4fcfc8d8268c065cdd3ec406de5d` |

## 4. Harici Cozucu Bagimliligi ve Kok Neden Analizi

- **Kalkan Bagimlilik**: Sertifikali profillerde (`k17_deg16_core` Lean 4 icinde; `elim_16_0_0_0`, `elim_9_*`, `lemma_n16_alpha7_deg_ge4`, `p_4_4_4_4`, `p_6_6_4_0`, `p_6_5_5_0` ise `fast_lrat_check2` + saf-Python LRAT dogrulayicisiyla) harici SAT cozucusunun (CaDiCaL/Kissat) dogruluguna guven **tamamen kalkmistir** (`RAT = 0`).
- **Kalkmayan Iki Kok Neden (Tam `K_17` Kapanisi ve Lean Cekirdek Olcegi)**:
  1. **5/64 Acik `K_17` Sinir Profili**: 64 kanonik Tepe-0 profilinden 59'u kapali olup kalan 5 profil (`(6,5,3,2)`, `(6,4,3,3)`, `(5,5,4,2)`, `(5,5,3,3)`, `(5,4,4,3)`) icin henuz `.lrat` dosyasi uretilmemistir (yalniz Kissat UNSAT kosumlari mevcuttur; `monolithic_k17_c357.cnf` tek parca LRAT icin asiri buyuktur).
  2. **Lean 4 Olcek ve `native_decide` Guven Siniri**: Cok yuz MB boyutundaki profiller (`p_5_5_5_1.lrat` = 505 MB / 1.23M RUP adimi; `elim_16_0_0_0_core.lrat` = 557 KB / 3,131 RUP adimi) Lean 4 saf WHNF cekirdeginde (`decide`) dogrudan indirgenemez ve izole `sandbox_lean` kutusu `/workspace` baglamadigi icin `include_str` ile harici 500+ KB dosya okuyamaz. Lean 4 icindeki `Std.Tactic.BVDecide.LRAT.check_sound` cagirisi `native_decide` (`Lean.ofReduceBool` / derleyici guveni, `bv_decide` ile ayni guven tabani) kullanir.
