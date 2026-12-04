# STRAT-031983D9F1 — n >= 26 Icin 2-Baglantili c in {8, 9} (0 mod 4)-Serbest Altkubik Graflar: Polya/Otter Ureteci (n <= 75), OR-Tools CP-SAT, 2-Kenar-Degisimli Tabu Arama, Colab Defteri ve Lean 4 Kopru Alt Sinirlari

- **Paket Kodu:** `STRAT-031983D9F1` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `hortazork` | **Maliyet:** `0.0000 USD`
- **Onceki Calisma ve Tekrar Onleme:** `STRAT-234E94B0E9` (`feat/STRAT-234E94B0E9 @ d9c156dda3ef`) cebirsel tersleme (`n = 5c - 7mu`) ve kanonik agac sayimiyla `n <= 35` degerlerini hesaplamis ancak CP-SAT/Tabu arama motoru, Colab defteri (`.ipynb`), `n > 35` genisletmesi ve tam depo `unittest` kosusu uretmemisti. Bu paket `STRAT-234E94B0E9`'u tekrar etmeden 5 yeni, bagimsiz katki ekler.
- **Birincil Kaynak:** Alp Albayrak (2026), *Graphs without cycles of length divisible by four are far from cubic*, v1.3 (`mod4/density_mod4_v1_3_taslak.tex`; v1.1 DOI: `10.5281/zenodo.24748198`).

## 1. Bagimsiz Polya/Otter Ureteci ile n <= 24 Tutarliligi ve n <= 75 Genisletmesi

Bilinen 9 lobun (`K3, H7, H7', G10, H12, H12', H17, H17', H17''`) derece-2 tepeleri uzerindeki otomorfizm gruplarinin tam devir indeksleri (`Aut(L)` ve stabilizatorleri) sifirdan hesaplandi ve Otter'in Ayrisiklik Teoremi (`U(x,y) = V(x,y) - (R(x,y)^2 - R(x^2,y^2))/2`) ile `c in {7, 8, 9}` icin `n <= 75` araligindaki tum baglantili altkubik `(0 mod 4)`-serbest graf sayilari tam kesirli aritmetikle uretildi:

- **`c = 7` (`n = 7k`, `k = 1..10`):** `2, 6, 21, 106, 552, 3315, 20827, 137883, 942072, 6618326`
- **`c = 8` (`n = 7k + 5`, `k = 0..10`):** `0, 2, 18, 138, 1044, 7914, 60714, 471102, 3695292, 29263632, 233709372`
- **`c = 9` (`n = 7k + 3`, `k = 0..10`):** `1, 4, 30, 226, 1794, 14904, 125860, 1075611, 9248226, 79872821, 691889640`

`mod4/veri/` altindaki tum ham `n <= 24` `.g6` korpusu (`altkubik_n10_t4.g6` = 4, `altkubik_n12_t4.g6` = 2, `altkubik_n14_t4.g6` = 6, `altkubik_n17_t5.g6` = 30, `altkubik_n19_t5.g6` = 18, `altkubik_n21_t5.g6` = 21, `L24_tum.g6` = 226; toplam 307 graf) ve `STRAT-234E94B0E9`'un `n <= 35` sayimlariyla %100 birebir eslesti. Ocak 2026 yerel OEIS kopyasinda (392,167 dizi) her uc dizi icin **0 eslesme** bulundu.

## 2. OR-Tools CP-SAT (`9.14.6206`) ve 2-Kenar-Degisimli Tabu Arama Sonuclari

| Yontem | n | t | c | mu | Sonuc | Detay / Bulunan Lob | Sure (s) |
|---|---:|---:|---:|---:|---|---|---:|
| CP-SAT | 3 | 3 | 9 | 6 | `SAT_WITNESS` | `Bw` (`K3`) | 0.008 |
| CP-SAT | 5 | 3 | 8 | 5 | `UNSAT` | 15 statik C4 kesimi | 0.004 |
| CP-SAT | 7 | 3 | 7 | 4 | `SAT_WITNESS` | `FB`\O` (`H7`) | 0.008 |
| CP-SAT | 26 | 6 | 8 | 2 | `UNKNOWN` | 60 iter, 1476 cevrim + 2 baglanti kesimi | 1.750 |
| CP-SAT | 31 | 7 | 9 | 2 | `UNKNOWN` | 60 iter, 1489 cevrim + 1 baglanti kesimi | 1.983 |
| CP-SAT | 33 | 7 | 8 | 1 | `UNKNOWN` | 60 iter, 1500 cevrim + 2 baglanti kesimi | 2.139 |
| Tabu | 12 | 4 | 8 | 4 | `WITNESS` | `K?GOOXA`ScKC` (`H12`, 10 adim, 0 cevrim) | 0.016 |
| Tabu | 17 | 5 | 9 | 4 | `WITNESS` | `P?@K__?OCACc?K?Q@AO@AG_C` (`H17`, 2478 adim, 0 cevrim) | 7.542 |
| Tabu | 26 | 6 | 8 | 2 | `NO_WITNESS` | 2400 adim, en az 3 adet <=12 `(0 mod 4)` cevrimi | 17.380 |
| Tabu | 31 | 7 | 9 | 2 | `NO_WITNESS` | 1680 adim, en az 4 adet <=12 `(0 mod 4)` cevrimi | 22.273 |
| Tabu | 33 | 7 | 8 | 1 | `NO_WITNESS` | 1680 adim, en az 3 adet <=12 `(0 mod 4)` cevrimi | 20.413 |

## 3. Lean 4 Formal Dogrulamasi

- **Dosya:** `formal/Mod4C89BridgeBoundsAndPolyaSoundness.lean` (`hub_sandbox_lean`, `job_id=strat-031983d9f1-mod4-bridge-polya-v2`, `exit_code=0`, 0 uyari, bos `stderr`, 7 teorem, yalniz `[propext, Classical.choice, Quot.sound]`, `sorry`/`decide` kisayolu yok).

## 4. Acik BOSLUK Kayitlari

- **BOSLUK-1 (Proposition `prop:coremu`, `N = 22..28`):** Albayrak (2026) v1.3 Teorem 2'nin dayandigi `N = 22` taramasi tek programla, `N = 24, 26, 28` taramalari ise yalniz `N <= 18` icin cift-dogrulanmis yuz testi + tek arama programiyla yapilmistir. `N = 22..28` icin bagimsiz ikinci program dogrulamasi aciktir.
- **BOSLUK-2 (Uzak Colab Pro/Ultra Calistirmasi):** Bu izole sandbox oturumunda Google Colab OAuth erisimi olmadigindan uzak Colab Pro/Ultra oturumu dogrudan acilamamistir; hazirlanan `notebooks/colab_mod4_c89_n26_cpsat_tabu_search.ipynb` defteri AST/sema olarak dogrulanmistir.
