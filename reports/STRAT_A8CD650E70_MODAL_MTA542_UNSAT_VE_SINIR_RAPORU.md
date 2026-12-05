# `STRAT-A8CD650E70-MODAL-MTA542-20261208` — `M_TA(5, 4, 2) = 16` Kesin Esitlik Ust Siniri, Klik-Secici Sifir-Guven LRAT Sertifikalari, `96`-Tanik `[5, 2, 4]_4` Reed-Solomon Tekilligi ve Pure-Init Lean 4.36.0 Ispati

- **Paket Kodu:** `STRAT-A8CD650E70-MODAL-MTA542-20261208`
- **Ust Paket / Baglanti:** `STRAT-A8CD650E70` (`EYLEM-75063`)
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Modal 30.00 USD/ay Ucretsiz Havuz On-Denetimi:** `modal 1.7.0` SDK hazir (`modal_sdk_installed = True`); `~/.modal.toml` ve `MODAL_TOKEN_ID` / `MODAL_TOKEN_SECRET` henuz tanimli olmadigindan `--mode modal` on-denetimi `ALP_GEREKLI` (`0.0000 USD` tuketim; `M_TA(4,4,2)` 12-gorev tahmini `255,780 nano-USD = 0.00025578 USD`, `M_TA(5,4,2)` 21-gorev tahmini `746,025 nano-USD = 0.00074602 USD`, guvenli aylik tavan `28.50 USD`, gunluk alarm `0.50 USD`) olarak durduruldu.

## 1. Ana Matematiksel ve Algoritmik Bulgular

1. **Kesin Esitlik (`M_TA(5, 4, 2) = 16`) ve 5-Katmanli Tam Spektrum (`[4, 6, 10, 16, 4]`):**
   Monomial simetri grubu `(S_4)^5 rtimes S_5` altinda minimum Hamming uzakligi `d_min(C) = d in {1, 2, 3, 4, 5}` olan her `2`-izlenebilir (`2`-TA) kod `c_0 = (0,0,0,0,0)` ve `c_1 = (0^{5-d}, 1^d)` sozcuklerini icerecek bicimde normallenir. Literaturdeki asimptotik `M_TA(5, q, 2) = q^2 + o(q^2)` sinirlari (Blackburn, Etzion, Ng 2010; Gu, Miao 2017) kucuk `q = 4` degerinde `d_min <= 3` rejimini acik birakirken, gelistirilen **Barg-Kabatiansky Sifir-Uclu Budamasi (`4*d_min > 3*n`) + Klik-Secici Ardisik Sayac (Clique-Selector Sequential Counter) CNF Kodlamasi + Motor-Duyarli CP-SAT / COO-HiGHS MILP Ayrimi** bes katmanin tamamini kapatarak `[5, 2, 4]_4` Reed-Solomon alt siniri `16` ile tam esitligi kanitlar:

| `d_min` | Aday (`m`) | Catisma Kenari / Uclu | Klik Boluntusu (`K`) | CP-SAT Kesin Maks (`s`) | HiGHS MILP `\|C\| >= 17` (`s`) | Sikica LRAT UNSAT (`refute_k`) | Sikica LRAT Adim / Ipucu | `\|C\| >= 17` LRAT Adim / Ipucu |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `1` | `2` | `0` / `0` | `2` | `4` (`OPTIMAL`, `0.00169`) | `INFEASIBLE` (`0.04378`) | `\|C\| >= 5` (`mta542_d1_ge5.lrat`) | `1` / `2` | `1` / `2` |
| `2` | `40` | `400` / `360` | `4` | `6` (`OPTIMAL`, `0.03088`) | `INFEASIBLE` (`0.18492`) | `\|C\| >= 7` (`mta542_d2_ge7.lrat`) | `1` / `2` | `1` / `2` |
| `3` | `200` | `13,116` / `19,008` | `15` | `10` (`OPTIMAL`, `13.64678`) | `INFEASIBLE` (`4.59537`) | `\|C\| >= 11` (`mta542_d3_ge11.lrat`) | `4,029` / `204,989` | `1` / `66` (`mta542_d3_ge17.lrat`) |
| `4` | `400` | `36,448` / `0` | `14` | `16` (`OPTIMAL`, `0.40237`) | `INFEASIBLE` (`0.15738`) | `\|C\| >= 17` (`mta542_d4_ge17.lrat`) | `1` / `2` | `1` / `2` |
| `5` | `32` | `480` / `0` | `2` | `4` (`OPTIMAL`, `0.00350`) | `INFEASIBLE` (`0.01019`) | `\|C\| >= 5` (`mta542_d5_ge5.lrat`) | `1` / `2` | `1` / `2` |

2. **Klik-Secici Ardisik Sayac Kodlamasi ve `928x` DRAT Kucultmesi:**
   Dogrudan aday degiskenleri uzerinde kurulan Sinz ardisik sayaci `d_min = 3, \|C\| >= 17` sorgusunda `247,735` DRAT satiri uretirken, minimum klik boluntusu (`K = 15` DSATUR kligi, boyutlar `[1, 8, 8, 8, 10, 12, 12, 13, 15, 16, 18, 18, 19, 20, 22]`) uzerinden tanimlanan Tseitin klik-secici degiskenleri DRAT ciktisini `267` satira (`928x` kuculme) ve budanmis sifir-guven LRAT kanitini **tek bir RUP adimina (`1` adim, `66` birim-yayilim ipucu)** indirgemistir. `d_min = 4` katmaninda ise `(w_0, w_1)` Singleton izdüsümü `400` adayin tamamini `K = 14 < 15 = 17 - 2` ayrik klige bolerek `\|C\| >= 17` iddiasini `1` RUP adiminda (`2` ipucu) curutur.

3. **Catisma-Dereceli Cube-and-Conquer (`d_min = 3` ve `d_min = 4`, `2^3 = 8` Kup):**
   - `d_min = 3` (`branch_vars = [89, 90, 91]`): `8/8` ayrik kup tam ortme denetiminden gecmis, her kup hem CP-SAT (`max = 3.70454s`) hem HiGHS MILP (`max = 2.88235s`, tek-parca `4.59537s` sureye gore **`1.59x` hizlanma**) ile `INFEASIBLE` bulunmus ve `8/8` kup bagimsiz LRAT kanitlariyla (`toplam 8 RUP adimi`) dogrulanmistir.
   - `d_min = 4` (`branch_vars = [81, 82, 85]`): `8/8` kup hem CP-SAT (`max = 0.17823s`) hem HiGHS MILP (`max = 0.19256s`) ile `INFEASIBLE` ve `8/8` LRAT sertifikalidir.

4. **MDS `d_min = 4` Yapisal Zorlama ve `96`-Tanik `[5, 2, 4]_4` Reed-Solomon Tekilligi:**
   `d_min in {1, 2, 3, 5}` katmanlarinda maksimum boyut `max(4, 6, 10, 4) = 10 < 16` oldugundan, `{0,1,2,3}^5` uzerindeki **her** `16`-elemanli ekstremal `2`-TA kod zorunlu olarak `d_min(C) = 4` kosulunu saglar (yani `OA(16, 5, 4, 2)` ortogonal dizisi / `AG(2, 4)` afin duzlemidir). `c_0 = (0,0,0,0,0)` ve `c_1 = (0,1,1,1,1)` iceren tum `16`-elemanli kodlarin `14` Singleton kovasi uzerindeki tam sayimi tam olarak **`96` etiketli cozum** (`|H| / |Stab_H(AG(2,4))| = 2,304 / 24 = 96`) vermis; `96/96` kodun tamami kaba-kuvvetle (`184,320` torun kontrolu) dogrulanmis ve `(S_4)^5 rtimes S_5` altinda **tek bir monomial yorungeye (`[5, 2, 4]_4` genisletilmis Reed-Solomon)** indirgendigi kanitlanmistir.

5. **Pure-Init Lean 4.36.0 Biimsel Dogrulama (`formal/Mta542ReedSolomonExactAndCliqueCounterSoundness.lean`):**
   `~/.elan/bin/lean --trust=0 -DwarningAsError=true` ile `sorry` ve `decide` kullanilmadan derlenen modul su evrensel sonuclari kanitlar:
   - `barg_kabatiansky_n5_d4_no_violation`: Keyfi alfabe boyutunda `agree5(a, z) <= 1` ve `agree5(b, z) <= 1` ise hicbir `{a, b}` torunu `z` sozcugunu suclayamaz.
   - `mta_n5_d4_singleton_upper_bound` ve `mta_5_4_2_d4_upper_bound_16`: Yapisal Pure-Init guvercin-yuvasi lemmasi (`nodup_length_le_bound`) ile tum `q` icin `M_TA^{(4+)}(5, q, 2) <= q^2` (`q = 4` icin `<= 16`).
   - `rsWord_agree5_le_one` ve `rsWord_triple_2ta_sound`: `GF(4)` dogrusallik indirgemesiyle `[5, 2, 4]_4` Reed-Solomon kodundaki farkli sozcuk ciftlerinin `agree5 <= 1` oldugu ve her uclunun `2`-TA gecerli oldugu (`decide` kullanilmadan).
   - `clique_selector_unsat_implies_bound` ve `mta_5_4_2_stratum_synthesis`: Klik-Secici Ardisik Sayac kodlamasinin UNSAT saglamligi ve `sz = 16 -> d_min = 4` zorlamasi.

6. **Kucuk Parametre Tablosu ve OEIS Durumu:**
   - `M_TA(1..5, 4, 2) = [4, 4, 4, 10, 16]` (hem yerel `392,167`-dizilik OEIS kesitinde hem canli `oeis.org` JSON sorgusunda `0` eslesme) ve koordinat-uzatma tanigi `(w + (w_0,))` ile `M_TA(6, 4, 2) >= 16` (`3,456` torun dogrulamali).

## 2. Dogrulama Komutlari

```bash
python3 -W error::DeprecationWarning -m unittest tests/test_mta442_cube_conquer_cpsat_milp_unsat.py -v
~/.elan/bin/lean --trust=0 -DwarningAsError=true formal/Mta542ReedSolomonExactAndCliqueCounterSoundness.lean
```

## 3. Kaynaklar

- Simon R. Blackburn, Tuvi Etzion, Siaw-Lynn Ng (2010), *Traceability codes*, Journal of Combinatorial Theory, Series A 117(8):1049-1057, https://doi.org/10.1016/j.jcta.2010.02.009
- Yujie Gu, Ying Miao (2017), *Bounds on Traceability Schemes*, IEEE Transactions on Information Theory 64(5):3450-3460, https://doi.org/10.1109/tit.2017.2766659 (arXiv: https://arxiv.org/abs/1609.08336)
- Hong-Bin Chen (2026-12-03), *Asymptotically Tight Bound for Traceability Codes of General Strength*, https://arxiv.org/abs/2612.06173v1
