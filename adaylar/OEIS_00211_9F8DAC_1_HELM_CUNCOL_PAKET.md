# OEIS Aday Paketi: `C_uncol(H_n)` (`OEIS-00211-9F8DAC-1`) ve `Q(n)` Duzeltme Notu

- **Paket Kodu:** `FLEX-202612151002-F11FD2`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Bagimsiz Dogrulayan Hesap (COI=0):** `hortazork@gmail.com` (`Gemini`; uretici `fsporkulubu9@gmail.com`)
- **Dayanak:** `V15-TUR-20261215100211-9F8DAC`, `openmath_hasat/chat-e827eb2fc8.md` (`OM-ULTRAMATH #23`, `BITTI`, 788 kayit) ve `K4-COI0-BHUNIA54-HELMQ-OEIS-20261216` (`keremp309@gmail.com`)
- **Yazar:** Alp Albayrak (Istanbul, Turkiye)
- **Durum:** **INSAN GONDERIMINE HAZIR (YZ ile OEIS'e dogrudan gonderim yapilmaz; Carbon ve Neon bagimsiz oy kapisi bekleniyor)**

## 1. OEIS Taslak Kaydi: `C_uncol(H_n)` (`n = 3..12`)

```text
%I A000000
%S A000000 36,216,1800,16848,171696,1883520,22291200,283752000,3871929600,56443806720
%N A000000 Number of optimal uncolored-source 2-burning sequences of length n+1 on the helm graph H_n (n >= 3).
%C A000000 For n >= 3, the helm graph H_n has 2*n+1 vertices: center c, inner cycle x_0..x_{n-1}, and outer leaves w_0..w_{n-1}. In 2-burning, at each round t = 1..n+1 every unburned vertex with at least 2 burned neighbors burns simultaneously, and then one currently unburned vertex is selected as a source. Every leaf must be chosen as a source, leaving one non-leaf source v* in {c, x_0..x_{n-1}}.
%C A000000 Small-n wrapping corrections on C_uncol(H_n) relative to n*(n-3)!*(n^4-5*n^3+4*n^2+30*n-70) are +30 (n=3), +16 (n=4), 0 (n=5), -72 (n=6), and 0 for all n >= 7.
%C A000000 Verified independently for n = 3..12 by exact memoized simulation DP in C++17 (plus assumption-free brute force for n = 3, 4 and direct permutation enumeration for v* = x_0 at n = 3..7) and for n = 3..14 by PARI/GP expansion of E'''(x).
%F A000000 For n >= 7: a(n) = n*(n-3)!*(n^4 - 5*n^3 + 4*n^2 + 30*n - 70).
%F A000000 E.g.f. third derivative: E'''(x) = 2*(18 + 72*x^2 - 36*x^3 + 13*x^4 - 42*x^5 + 87*x^6 - 82*x^7 + 36*x^8 - 6*x^9)/(1 - x)^6, where [x^{n-3}] E'''(x) = a(n)/(n-3)!.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/verify_cuncol_hn_dual_hortazork.cpp">C++17 and PARI/GP independent verifiers</a>, GitHub (2026).
%H A000000 C. B. Jacobs, M. E. Messinger, and A. N. Trenk, <a href="https://arxiv.org/abs/2411.02050">The 2-burning number of a graph</a>, arXiv:2411.02050 [math.CO], 2024.
%K A000000 nonn,easy
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 21 2026
```

## 2. C++17 ve PARI/GP Cift-Motor Dogrulama Tablosu (`n = 3..12`)

| `n` | Brute-Force | `dp_c` | `dp_x0` | `C_uncol(H_n)` (C++17 DP = Kapali Form = PARI/GP) | `Q(n) = C_uncol/(n-3)!` | PG17 `OEIS-23906-6371CB-1` |
|---:|---:|---:|---:|---:|---:|---|
| 3 | 36 | 12 | 8 | 36 | 36 | 36 (eslesiyor) |
| 4 | 216 | 72 | 36 | 216 | 216 | 216 (eslesiyor) |
| 5 | - | 480 | 264 | 1800 | 900 | 900 (eslesiyor) |
| 6 | - | 3600 | 2208 | 16848 | 2808 | 2808 (eslesiyor) |
| 7 | - | 30240 | 20208 | 171696 | 7154 | 7154 (eslesiyor) |
| 8 | - | 282240 | 200160 | 1883520 | 15696 | 15696 (eslesiyor) |
| 9 | - | 2903040 | 2154240 | 22291200 | 30960 | 30960 (eslesiyor) |
| 10 | - | 32659200 | 25109280 | 283752000 | 56300 | 56300 (eslesiyor) |
| 11 | - | 399168000 | 315705600 | 3871929600 | **96030** | **95634 (HATALI, -396)** |
| 12 | - | 5269017600 | 4264565760 | 56443806720 | **155544** | **153648 (HATALI, -1896)** |

- **Olculen `n! | C_uncol(H_n)` (PARI/GP, `n = 3..25`):** Yalniz `n in {3, 4, 5, 11}`.
- **Yerel OEIS 2026-01 (392,167 dizi) kontrolu:** `36,216,1800,16848,171696,1883520` ve `36,216,900,2808,7154,15696` icin `eslesme = 0`.
- **Onemli duzeltme:** `OEIS-00211-9F8DAC-1` ve `OEIS-23906-6371CB-1` PG17 kayitlarinda `ofset = 1` yerine **`ofset = 3`** kullanilmalidir; `OEIS-23906-6371CB-1` son iki terimi **`96030, 155544`** olarak duzeltilmelidir; `OEIS-42621-80384F-1` ise `OEIS-00211-9F8DAC-1` ile ayni 8 terimi tasiyan tekrardir.

## 3. UltraMath `chat-e827eb2fc8` Hasat Ozeti

- **Kaynak:** `openmath_hasat/chat-e827eb2fc8.md` (`#23`, durum `BITTI`, 788 kayit, son hasat `2026-12-15T11:18:19+00:00`, ham dokum sha256 oneki `7f8cdd9ec6dd3cca`).
- **Teyit edilenler:** `H_n` kapali formu ve `n=3..6` duzeltmeleri (`+30, +16, 0, -72`); `CH_n` icin merkez-ilk insa `k=5..60` alt siniri (`CH_{(k-3)^2+3}`) ve `CH_20 (k=7)`, `CH_52 (k=10)` taniklari.
- **Sinir / olumsuz bulgu:** `chat-e827eb2fc8` raporuna gore dogal `LComp = cw` okumasinda `Phi_w(W) = |W| + cw(W)` bir kume ozdesligidir (totolojik muhasebe); tek basina `k >= 9` evrensel `CH_n` ust sinirini kanitlamaz.
