# Erdős Problem #1073 (`eylem_hatti` id=59914): Doğrulanmış Tanıklar, Yapısal Eşitsizlikler ve A(x) <= x^(o(1)) Sayısal Kanıt Taraması

## 1. Problem Tanımı ve Literatür Çerçevesi

`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1073.lean`) içinde tanımlandığı üzere:

    A(x) = #{ u < x : u bileşik ve exists n in N, n! + 1 == 0 (mod u) }

**Açık Soru (Erdős #1073):** `A(x) <= x^(o(1))` doğru mudur?

Bu soru hâlâ **açıktır** (ne kanıtlanmış ne de çürütülmüştür). Aşağıdaki iki yapısal eşitsizlik ise temel bölünebilirlikten kesin olarak çıkar ve önceki Lean 4.36.0 kanıtı (`SAAT-mahokardas1-202612030215-E1073`) ile bu çalışmadaki Python/CP-SAT/Tabu doğrulayıcısı tarafından teyit edilmiştir:

1. **`(n + 1)^2 <= u`:** Bileşik `u | (n! + 1)` için her asal bölen `p | u` zorunlu olarak `p > n` (dolayısıyla `p >= n + 1`) sağlar; `u` en az iki asal çarpandan oluştuğundan `u >= (n + 1)^2` elde edilir. Eşitlik yalnızca `u = p^2` ve `n = p - 1` olduğunda, yani `p` bir **Wilson asalı** (`p^2 | ((p-1)!+1)`) olduğunda sağlanır (`p in {5, 13, 563}`).
2. **`25 <= u`:** `n in {0, 1, 2, 3}` için `n! + 1 in {2, 2, 3, 7}` değerlerinin tamamı asaldır; dolayısıyla `n >= 4` ve `u >= 5^2 = 25` zorunludur.

### Kaynaklar
- **FormalConjectures / Erdős #1073:** https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1073.lean ve https://www.erdosproblems.com/1073
- **Hardy, G. E. & Subbarao, M. V. (2002):** *A modified problem of Pillai and some related questions*, American Mathematical Monthly 109(6), 554–559, https://doi.org/10.2307/2695445 (Wilson ve Pillai asalları çerçevesi; bkz. R. K. Guy, *Unsolved Problems in Number Theory*, 3. baskı, Problem A2, Springer, 2004).
- **OEIS A256519 & A238532:** https://oeis.org/A256519 ve https://oeis.org/A238532 (ayrıca Pillai asalları https://oeis.org/A063980).

## 2. Mevcut 8 Tanığın Yeniden Üretilebilir Doğrulaması (`DOGRULANMIS`)

| u | Çarpanlar | En Küçük n | (n+1)^2 <= u | 25 <= u | Oran u/(n+1)^2 | Wilson Tetikli (n=p_min-1) | Durum |
|---:|---|---:|---|---|---:|---|---|
| 25 | 5^2 | 4 | 25 <= 25 | Evet | 1.0000 | Evet | `DOGRULANMIS` |
| 121 | 11^2 | 5 | 36 <= 121 | Evet | 3.3611 | Hayır (Brocard) | `DOGRULANMIS` |
| 169 | 13^2 | 12 | 169 <= 169 | Evet | 1.0000 | Evet | `DOGRULANMIS` |
| 437 | 19 * 23 | 18 | 361 <= 437 | Evet | 1.2105 | Evet | `DOGRULANMIS` |
| 551 | 19 * 29 | 18 | 361 <= 551 | Evet | 1.5263 | Evet | `DOGRULANMIS` |
| 667 | 23 * 29 | 18 | 361 <= 667 | Evet | 1.8476 | Hayır | `DOGRULANMIS` |
| 721 | 7 * 103 | 6 | 49 <= 721 | Evet | 14.7143 | Evet | `DOGRULANMIS` |
| 1349 | 19 * 71 | 9 | 100 <= 1349 | Evet | 13.4900 | Hayır | `DOGRULANMIS` |

Ek olarak `u < 5200` aralığındaki tüm 24 terim OEIS A256519 ile 24/24 birebir eşleşmiştir.

## 3. Kesin A(x) Taraması (`x <= 2e8`, `n <= 14141`) ve Sezgisel Analiz

`(n+1)^2 <= u < x` sınırı sayesinde her asal `p <= (x-1)/5` için yalnızca `n <= min(p-1, floor((x-1)/p) - 1, floor(sqrt(x-1)) - 1)` taranarak **kesin** `A(x)` değerleri hesaplanmıştır (Python saf tarama `x <= 10^6` ve C hızlandırıcı `x <= 2*10^8` çapraz doğrulandı):

| x | Kesin A(x) | Wilson Tetikli | Omega(u) >= 3 | Asal Kuvvet (p^k) | log A(x) / log x | A(x) / (sqrt(x)/ln^2 x) |
|---:|---:|---:|---:|---:|---:|---:|
| 10^3 | 7 | 5 | 0 | 3 | 0.281699 | 10.563 |
| 5*10^3 | 22 | 12 | 0 | 4 | 0.362918 | 22.570 |
| 10^4 | 28 | 12 | 0 | 5 | 0.361790 | 23.753 |
| 10^5 | 60 | 28 | 9 | 5 | 0.355630 | 25.149 |
| 10^6 | 131 | 66 | 18 | 7 | 0.352879 | 25.004 |
| 10^7 | 290 | 140 | 26 | 7 | 0.351771 | 23.825 |
| 10^8 | 719 | 333 | 30 | 7 | 0.357091 | 24.397 |
| 2*10^8 | 960 | 436 | 31 | 7 | 0.359265 | 24.800 |

**Sezgisel Yorum (Kanıt Değildir):** İki asaldan oluşan her `u = pq < x` (`p < q`) için Wilson teoremi (`n = p - 1`, olasılık `~ 1/q`) ve Wilson-dışı değerler (`n < p - 1`, olasılık `~ (p-2)/(pq) ~ 1/q`) birlikte `~ 2/q` katkı verir. Tüm `pq < x` üzerinden toplandığında `A(x) ~ C * sqrt(x) / (log x)^2` ölçeklenmesi öngörülür. `x = 10^4` ile `2*10^8` arasında `A(x)/(sqrt(x)/ln^2 x)` oranı `23.75–25.15` bandında sabit kalmakta, Wilson payı beklenen ~%50 civarında (%45.4–%50.4) seyretmekte ve `log A(x)/log x` oranı `10^7` sonrasında yeniden yükselmektedir (`0.3518 -> 0.3571 -> 0.3593`). Bu sayısal kanıt, `A(x) <= x^(o(1))` önermesinin **sezgisel olarak yanlış olabileceğine** (`A(x) = x^(1/2 - o(1))` büyümesine) işaret eder; ancak bu bir ispat değildir ve asimptotik soru açık kalmaktadır.

## 4. CP-SAT (`ortools 9.14.6206`, `seed=1073`) ve Tabu (`seed=107302`) Genişletilmiş n Taraması

- **CP-SAT Maksimum Omega(u) Tanıkları (`DOGRULANMIS`):**
  - `u = 51,794,551 = 19 * 23 * 29 * 61 * 67` (`n = 18`, `Omega = 5`)
  - `u = 19,747,591 = 17 * 61 * 137 * 139` (`n = 16`, `Omega = 4`)
  - `u = 174,511 = 47^2 * 79` (`n = 23`, `Omega = 3`)
- **CP-SAT En Sıkı `u/(n+1)^2` Oranları (`DOGRULANMIS`):**
  - Tam eşitlik (`1.000000`): `u = 25 = 5^2` (`n = 4`), `u = 169 = 13^2` (`n = 12`), `u = 316,969 = 563^2` (`n = 562`).
  - En sıkı yarı-asal tanıklar (`n <= 2500`): `u = 3,195,719 = 1753 * 1823` (`n = 1752`, oran `1.039932`), `u = 888,673 = 919 * 967` (`n = 918`, oran `1.052231`).
- **CP-SAT Negatif Kapı (`REDDEDILMIS`):** `u < 25` modeli `INFEASIBLE` döndü; kasıtlı 4 negatif aday (`u=7,n=3`, `u=24,n=4`, `u=15,n=4`, `u=100,n=9`) `REDDEDILMIS` olarak etiketlendi.
- **Tabu Araması (`n in [4, 2500]`, `p <= 50000`, `seed=107302`):** En yüksek bileşik bölen üretimi `n = 18` ve `n = 191` (her biri havuzda 26 bileşik bölen; `n = 191` için en küçük tanık `u = 217,927`, `DOGRULANMIS`).

## 5. Tekrar Üretim Komutu

```bash
python3 tools/erdos_1073_cpsat_tabu_verifier.py
python3 -W error::DeprecationWarning -m unittest tests/test_erdos_1073_cpsat_tabu_verifier.py -v
```
