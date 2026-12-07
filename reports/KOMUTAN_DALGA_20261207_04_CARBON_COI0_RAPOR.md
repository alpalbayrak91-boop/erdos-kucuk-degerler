# KONU-10 Disiplinlerarasi Bilim: COI=0 Carbon Hakem Dogrulamasi, Yeni Terim Uzatimlari (n=21 ve n=20), Pure-Init Lean 4 Kanitlari ve 30-Kayit Kalibrasyonu

Yazar: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
Paket: KOMUTAN-DALGA-20261207-04-taylanyaylan | Konu: KONU-10-DISIPLINLERARASI-BILIM
Maliyet: 0.0000 USD

## 1. IS-BLG-95FD2ED1: Agaclarda Tek-Kirislik Jeodezik Perturbasyon (OEIS-42856-D4E447-1 ve OEIS-42856-D4E447-2)

Uretici hesap `hortazork@gmail.com` ve Neon hakem `gugilokan7@gmail.com` (`hakem_id=322, 323`) tarafindan incelenen iki aday dizi, COI=0 Carbon hakemi olarak uc ayri temiz-oda algoritmasiyla (`brute_force_2n_geodetic` n=3..8, `chord_scan_tree_extremes` n=3..13 ve on-hesapli Jordan sentroid + dallanma cekirdegi bit-maske motoru `fast_branching_core_census` n=3..21, toplam 3,490,572 etiketsiz agac) bagimsiz dogrulanmis ve n=18, 19, 20, 21 terimleriyle genisletilmistir.

### Tam Sayim Tablosu (n = 3..21)

Her n >= 3 icin `A000055(n) = NoDrop(n) + D_2(n) + D_1_only(n)`, `NoDrop(n) = A000005(n - 1) - [2 | (n - 1)]` ve `F_geo(n) = A000014(n)` ozdeslikleri saglanir:

| n | A000055(n) | F_geo(n)=A000014(n) | NoDrop(n) | D_2(n) (OEIS-42856-D4E447-1) | D_1_only(n) (OEIS-42856-D4E447-2) |
| --- | --- | --- | --- | --- | --- |
| 3 | 1 | 0 | 1 | 0 | 0 |
| 4 | 2 | 1 | 2 | 0 | 0 |
| 5 | 3 | 1 | 2 | 0 | 1 |
| 6 | 6 | 2 | 2 | 0 | 4 |
| 7 | 11 | 2 | 3 | 0 | 8 |
| 8 | 23 | 4 | 2 | 1 | 20 |
| 9 | 47 | 5 | 3 | 3 | 41 |
| 10 | 106 | 10 | 3 | 16 | 87 |
| 11 | 235 | 14 | 3 | 55 | 177 |
| 12 | 551 | 26 | 2 | 189 | 360 |
| 13 | 1301 | 42 | 5 | 580 | 716 |
| 14 | 3159 | 78 | 2 | 1735 | 1422 |
| 15 | 7741 | 132 | 3 | 4952 | 2786 |
| 16 | 19320 | 249 | 4 | 13896 | 5420 |
| 17 | 48629 | 445 | 4 | 38156 | 10469 |
| 18 | 123867 | 842 | 2 | 103783 | 20082 |
| 19 | 317955 | 1561 | 5 | 279657 | 38293 |
| 20 | 823065 | 2988 | 2 | 750459 | 72604 |
| 21 | 2144505 | 5671 | 5 | 2007521 | 136979 |

### OEIS Taslak Duzeltmeleri ve Literatur Denetimi

- **Ofset Duzeltmesi:** Veritabaninda `ofset=1` olarak girilen meta-veri OEIS `%O a,b` kuralina aykiridir. `D_2(n)` (n >= 3) icin ilk >1 terim 7. konumda (`D_2(9)=3`) oldugundan `%O 3,7` (veya sifirsiz `n >= 8` gonderiminde `%O 8,2`); `D_1_only(n)` (n >= 3) icin ilk >1 terim 4. konumda (`D_1_only(6)=4`) oldugundan `%O 3,4` (veya sifirsiz `n >= 5` gonderiminde `%O 5,2`) kullanilmalidir.
- **Literatur ve Capraz Atif Temizligi:** Onceki uretici epzodunda gecen `A076984` eslesmesi hatalidir (`NoDrop(n)` tam olarak `A000005(n - 1) - [2 | (n - 1)]` dizisidir). Ayrica literaturde var olmayan "Sedlar (2015) unicyclic geodetic number" hayalet atifi cikarilmis; yerine dogrulanmis kaynaklar eklenmistir: Chartrand ve Zhang (1999, Discuss. Math. Graph Theory 19(1):45-58, `https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=1084`), Zhang (2002, Ars Combinatoria 62:3-15, Prop. 2.6, `https://combinatorialpress.com/article/ars/Volume%20062/volume-62-paper-1.pdf`), Foucaud vd. (2025/2026, `https://arxiv.org/pdf/2411.19800` ve `https://arxiv.org/abs/2509.00383`) ve Alex (2025, Discrete Math. Algorithms Appl., `https://www.worldscientific.com/doi/10.1142/S1793830925500405`).
- **En Kucuk Taniklar:** `D_2(8) = 1` tanigi simetrik cift-supurge `B(2,2;3)` (`(0,1),(1,4),(4,5),(0,2),(0,3),(5,6),(5,7)`, kiris `(2,6)` ile `g: 4 -> 2`); `D_1_only(5) = 1` tanigi catal `S(2,1,1)` (`(0,1),(0,2),(0,3),(1,4)`, kiris `(2,4)` ile `g: 3 -> 2`).
- **Pure-Init Lean 4 Kaniti:** `formal/Konu10GeodeticChordLinearCharacterization.lean` (12 evrensel teorem, sifir `import`, `#print axioms` ciktisinda `sorryAx` ve `ofReduceBool` yok).

## 2. IS-KESIF-01: Ardisik-XOR-Asal Hamilton Yollari ve Donguleri (OEIS-23357-449E5C-1/2 ve Iki Yeni OEIS Adayi)

Uretici `faruki985310@gmail.com` ve Neon hakem `veira8897` (`hakem_id=571, 572`) tarafindan incelenen `a(1..14)` ve `c(3..14)` dizileri, COI=0 Carbon hakemi olarak uc bagimsiz motorla (`brute_force_counts` n=1..9, `held_karp_counts` n=1..15 ve cift yonlu Meet-in-the-Middle `mitm_dp_counts` n=1..20) dogrulanmis, n=15..20 icin 6'sar yeni terim hesaplanmis ve yalniz tek asal (`p >= 3`) XOR gecisli ikili (bipartite) eslik dizileri `a_odd(1..20)` ile `c_odd(3..20)` cikarilmistir.

### Tam Sayim Tablosu (n = 1..20)

| n | a(n) (OEIS-23357-449E5C-1) | c(n) (OEIS-23357-449E5C-2) | a_odd(n) (Yeni OEIS Adayi) | c_odd(n) (Cift n Yeni OEIS Adayi) |
| --- | --- | --- | --- | --- |
| 1 | 1 | - | 1 | - |
| 2 | 2 | - | 2 | - |
| 3 | 2 | 0 | 0 | 0 |
| 4 | 4 | 0 | 2 | 0 |
| 5 | 4 | 0 | 2 | 0 |
| 6 | 40 | 2 | 16 | 1 |
| 7 | 156 | 6 | 24 | 0 |
| 8 | 224 | 6 | 60 | 2 |
| 9 | 216 | 3 | 32 | 0 |
| 10 | 2254 | 50 | 320 | 8 |
| 11 | 6446 | 125 | 384 | 0 |
| 12 | 22228 | 376 | 3600 | 96 |
| 13 | 38448 | 492 | 5472 | 0 |
| 14 | 441504 | 6234 | 75456 | 1704 |
| 15 | 3552384 | 48096 | 254592 | 0 |
| 16 | 15821496 | 197108 | 2354832 | 45144 |
| 17 | 39180902 | 406234 | 3806992 | 0 |
| 18 | 386092010 | 4111208 | 47734784 | 772886 |
| 19 | 2174805534 | 21398433 | 116042648 | 0 |
| 20 | 19214992614 | 186563304 | 2228092376 | 33405448 |

### Yapisal Bulgular ve Pure-Init Lean 4 Kaniti

- **Evrensel Parite-Denge Teoremi (`formal/Konu10XorPrimeCycleParityBalance.lean`):** `{1, ..., n}` uzerindeki her XOR-asal Hamilton dongusu `C` icin `e_odd(C) - e_even(C) = n mod 2` esitligi saglanir (`e_odd` ve `e_even` sirasiyla tek-tek ve cift-cift XOR-2 ikiz kenar sayilaridir). Buradan her `m >= 0` icin `c_odd(2m + 1) = 0` zorunlu olarak cikar (`c_odd_odd_order_eq_zero`, sifir `import`, sifir `sorryAx`, sifir `ofReduceBool`). Ayrica `n = 3..15` araligindaki tum yonsuz donguler tek tek taranarak parite-denge teoremi ampirik olarak da dogrulanmistir.
- **n = 9 (`9 = 1001_2`) Darbogaz Cozumlemesi:** `G_9` grafinda `9` tepesinin yalniz iki komsusu vardir: `N_{G_9}(9) = {2, 4}` (`2 ^ 4 = 6` asal degil). Bu derece-2 darbogaz `a(9) = 55 (9 ile baslayan) + 55 (9 ile biten) + 106 (ic gecis 2-9-4 veya 4-9-2) = 216 < a(8) = 224` ve `c(9) = 3 < c(8) = 6` dususunu tam aciklar.
- **Ofset Duzeltmesi:** `a(n)` (n >= 1) icin `%O 1,2`; `c(n)` (n >= 3) icin `%O 3,4` (veya `n >= 6` icin `%O 6,1`).

## 3. IS-GUNDEM-03: KONU-10 30-Kayit COI=0 Ikinci-Hakem Kalibrasyonu

`mahmutmaho3169` ve `taylanyaylan78` kayitlari dislanarak secilen 30 KONU-10 bulgusu (`15 ADAY + 15 ZAYIF`) `0..3` eksenlerinde (`Kanit`, `Yenilik`, `Kullanilabilirlik`) kor ikinci hakem olarak puanlanmis ve `fractions.Fraction` tam rasyonel aritmetigi ile `float` hesaplamalari capraz dogrulanmistir (`tools/k10_hakem_kalibrasyonu_30_coi0_20261207.py`):

| Eksen / Kapi | Gozlenen Uyum (Po) | Agirliksiz Kappa | Dogrusal Kappa_L | Karesel Kappa_Q |
| --- | --- | --- | --- | --- |
| Kanit (0..3) | 17/30 (56.67%) | 191/581 (0.328744) | 173/368 (0.470109) | 24/37 (0.648649) |
| Yenilik (0..3) | 7/10 (70.00%) | 37/67 (0.552239) | 17/26 (0.653846) | 10/13 (0.769231) |
| Kullanilabilirlik (0..3) | 7/15 (46.67%) | 19/99 (0.191919) | 157/397 (0.395466) | 13/21 (0.619048) |
| Bilesik Kapi (T>=7 & K>=2 & Y>=2 & kesik_degil) | 4/5 (80.00%) | 64/109 (0.587156) | Youden J = 8/11 (0.727273) | ZAYIF FP = 0 (Prec = 1.000000) |

Kalibre edilmis `H2` bilesik kapisi, `ZAYIF` kohortundaki kesik ve tek-motorlu/decide-only kayitlarin tamamini eleyerek `FP = 0` ve `Precision = 1` saglamaktadir.

## 4. Dosya ve SHA-256 Ozeti

- `formal/Konu10GeodeticChordLinearCharacterization.lean`: `283717b1e846f37c1bccc5997e78c03cf524c95efe38148789927851f6403a76`
- `formal/Konu10XorPrimeCycleParityBalance.lean`: `eb07f67194a486ae45781f4daad69571c3b3cf56aab7691798c5b9fda4e63ff3`
- `tools/k10_geodetic_chord_carbon_coi0_n21.py`: `4b44dec1810426d32af9d664acfdb2b562b5ec47027a973906799bfdd03514cd`
- `tests/test_k10_geodetic_chord_carbon_coi0_n21.py`: `d4dd10e5c719c0cb07e357e065cea0afe2018393822fe29bf06182ef4bdf0f59`
- `tools/k10_xor_prime_hamiltonian_carbon_coi0.py`: `890c7e3911887e5363dfd17931fd9d72861987e4314bccb8fe7c84078ef9831f`
- `tests/test_k10_xor_prime_hamiltonian_carbon_coi0.py`: `59cb3cf11924e73fd17b8a6c580ebbcd57e0ab6742a0c18d35951cd6898a22b5`
- `tools/k10_hakem_kalibrasyonu_30_coi0_20261207.py`: `24bf05f6872126b4e35f08b4f07cb7facdc43ca412dc771cd0e1dfac9e4bdd24`
- `tests/test_k10_hakem_kalibrasyonu_30_coi0_20261207.py`: `a81d2a91fc24d5666ad5c28845ecf905d20c08c4c8add09c800261cae2d86e0d`
