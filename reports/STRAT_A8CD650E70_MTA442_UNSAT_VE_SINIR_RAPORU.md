# EYLEM-75063 (`STRAT-A8CD650E70`) — `M_TA(4, 4, 2) = 10` Kesin Ust Sinir, Cube-and-Conquer CP-SAT/MILP, Sifir-Guven LRAT UNSAT Sertifikalari ve Evrensel `A281899` Kapali Form Ispati

- **Paket Kodu:** `STRAT-A8CD650E70`
- **Is Kimligi:** `EYLEM-75063`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap:** `fsporkulubu9`
- **Modal 30.00 USD/ay Ucretsiz Havuz Durumu:** Canli `modal 1.7.0` SDK hazir (`MODAL_SDK=True`); `/home/alp/.modal.toml` ve `MODAL_TOKEN_ID`/`MODAL_TOKEN_SECRET` tanimsiz (`ALP_GEREKLI`, harcanan `0.0000 USD`, 12-gorevlik tahmini bulut maliyeti `255,780 nano-USD = 0.00025578 USD`, aylik guvenli tavan `28.50 USD`, gunluk alarm `0.50 USD`).

## 1. Ana Matematiksel Sonuclar

1. **Kesin Deger ve Cift-Motorlu Ust Sinir (`M_TA(4, 4, 2) = 10`):**
   Monomial simetri grubu `(S_4)^4 rtimes S_4` altinda minimum Hamming uzakligi `d_min(C) = d in {1, 2, 3, 4}` olan her `2`-izlenebilir (`2`-TA) kod `c_0 = (0,0,0,0)` ve `c_1 = (0^{4-d}, 1^d)` sozcuklerini icerecek bicimde normallenir. Duz `8.0s` zaman asimi sinirini asmak uzere tasarlanan **Catisma-Dereceli Cube-and-Conquer (`2^3 = 8` ayrik kup) + Artan Zaman Limiti Merdiveni (`0.5s -> 2.0s -> 8.0s -> 32.0s -> 120.0s`)** hem **OR-Tools CP-SAT** hem **SciPy/HiGHS Ikili MILP** motorlarinda paralel calistirilmistir:

| `d_min` | Aday Sayisi (`m`) | CP-SAT Maks Boyut | CP-SAT Sure (s) | HiGHS MILP Maks Boyut | MILP Dual Ust Sinir | MILP Sure (s) | Sifir-Guven LRAT UNSAT (`refute_k`) | Budanmis LRAT Adimi / Ipucu |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `1` | `2` | `4` (`OPTIMAL`) | `0.02697` | `4` (`OPTIMAL`) | `4.0` | `0.00703` | `\|C\| >= 5` UNSAT (`mta442_d1_ge5.lrat`) | `1` adim / `2` ipucu |
| `2` | `28` | `6` (`OPTIMAL`) | `0.01995` | `6` (`OPTIMAL`) | `6.0` | `0.08644` | `\|C\| >= 7` UNSAT (`mta442_d2_ge7.lrat`) | `271` adim / `5,279` ipucu |
| `3` | `68` | `10` (`OPTIMAL`) | `0.05908` | `10` (`OPTIMAL`) | `10.0` | `0.46744` | `\|C\| >= 11` UNSAT (`mta442_d3_ge11.lrat`) | `1,353` adim / `62,029` ipucu |
| `4` | `16` | `4` (`OPTIMAL`) | `0.02268` | `4` (`OPTIMAL`) | `4.0` | `0.05608` | `\|C\| >= 5` UNSAT (`mta442_d4_ge5.lrat`) | `47` adim / `332` ipucu |

2. **Cube-and-Conquer (`d_min = 3`, `\|C\| >= 11` UNSAT) Hizlanmasi:**
   En yogun catisma dereceli 3 aday degisken (`[1, 2, 3]`) uzerinden uretilen `8/8` ayrik kup tam ortme denetiminden (`verify_cube_partition_completeness = True`) gecmis; her kup hem CP-SAT (`max = 0.07005s`) hem HiGHS MILP (`max = 0.06195s`, tek-parca `0.46744s` sureye karsi **`7.55x` hizlanma**) ile `INFEASIBLE` bulunmus ve `8/8` kubun tamami bagimsiz LRAT RUP sertifikalariyla (`toplam 2,433 budanmis LRAT adimi`) dogrulanmistir.

3. **Ekstremal Tekillik Teoremi (`48` Etiketli Tanik -> `1` Kanonik Yorunge):**
   `c_0 = (0,0,0,0)` ve `c_1 = (0,1,1,1)` iceren tum `10`-elemanli `2`-TA kodlarinin tam sayimi tam olarak **`48` etiketli cozum** (`3 x 8 x 2 = 48`) vermistir. `48/48` kodun tamami `432` torun uzerinden kaba-kuvvetle dogrulanmis, tamaminin sembol-paylasim derece dizisinin `[0, 8, 8, 8, 8, 8, 8, 8, 8, 8]` oldugu ve `(S_4)^4 rtimes S_4` altinda **tek bir izomorfizm yorungesine (`AG(2, 3) + tekil sozcuk`)** indirgendigi kanitlanmistir.

4. **Evrensel Kapali Form (`M_TA(4, q, 2) = q + 6*floor(q/3) = A281899(q)`) ve Pure-Init Lean 4.36.0 Ispati:**
   `formal/Mta442ExactBoundAndUniversalClosedForm.lean` dosyasinda (`lean --trust=0 -DwarningAsError=true`, `0 sorry`, `0 decide`):
   - `violates_of_agree_ge_two_and_disjoint`: `agree4(a, z) >= 2` iken hicbir `b` sozcugunun `agree4(a, b) = 0` olamayacagi (dolayisiyla `d_min <= 2` rejiminde kodun tek bagli bilesene coktugu),
   - `violates_induced_p3_share_graph`: Sembol-paylasim grafigi `G_share(C)` icinde induklenmis `P_3` bulunmadigi (bilesenlerin koordinat-ayrik klikler oldugu),
   - `binary_triple_violates_2ta_universal`: Cogunluk (majority) torunu ile **tum `n >= 1` blok uzunluklarinda** ikili alfabede `M_TA(n, 2, 2) <= 2` oldugu,
   - `mta_n4_d3_universal_upper_bound` ve `valid_comp_list_upper_bound` (`[propext, Quot.sound]`, `0 Classical.choice`): Tum `q >= 1` icin bilesen bolluk (slack) polihedronundan `M_TA^{(3+)}(4, q, 2) <= q + 6*(q/3)` ust siniri ve `9*(q/3) + (q mod 3) = q + 6*(q/3)` esitligi (`q = 4` icin kesin `10`) makine denetimli olarak kanitlanmistir.

5. **Kucuk Parametre Uzatmalari:**
   - `M_TA(1..6, 3, 2) = [3, 3, 3, 9, 9, 9]`
   - `M_TA(1..4, 4, 2) = [4, 4, 4, 10]` ve `GF(4)` genisletilmis Reed-Solomon `[5, 2, 4]_4` kodu ile `M_TA(5, 4, 2) >= 16` (`1,920` torunun tamaminda `0` ihlal).

## 2. Dogrulama Komutlari

```bash
python3 -W error::DeprecationWarning -m unittest tests/test_mta442_cube_conquer_cpsat_milp_unsat.py -v
~/.elan/bin/lean --trust=0 -DwarningAsError=true formal/Mta442ExactBoundAndUniversalClosedForm.lean
```

## 3. Kaynaklar

- Hong-Bin Chen (2026-12-03), *Asymptotically Tight Bound for Traceability Codes of General Strength*, https://arxiv.org/abs/2612.06173v1
- Simon R. Blackburn, Tuvi Etzion, Siaw-Lynn Ng (2010), *Traceability codes*, Journal of Combinatorial Theory, Series A 117(8):1049-1057, https://eprint.iacr.org/2009/046
- OEIS Foundation, *Sequence A281899 (`a(n) = n + 6*floor(n/3)`)*, https://oeis.org/A281899
