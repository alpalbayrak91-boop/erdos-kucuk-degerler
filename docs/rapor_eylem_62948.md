# Rapor EYLEM-62948: `N_sym_diff(m)` Kesin Degerleri (`m = 14..18`) ve `A004132(m) <= N_sym_diff(m)` Ters Esitsizlik Taramasi

- **Paket Kodu**: `STRAT-59E5D81C20` | **Eylem**: `EYLEM-62948` (tekrar 2) | **Konu**: `KONU-4-ONCU-ARGE-VITRIN` | **Hesap**: `alchengtang7`
- **Tarih**: `2026-12-03` | **Hesaplama Maliyeti**: `0.0000 USD` (izole sandbox VM 2 vCPU; `alp-bulut` CPU kullanilmadi)
- **Dis Kaynak**: [OEIS A004132](https://oeis.org/A004132) (Modular postage stamp problem, mevcut son terim `a(13) = 67`)
- **JSON Tanik Dosyasi**: `data/eylem_62948_m14_18_bounds_and_witnesses.json`
- **Dogrulayici ve Test**: `tools/eylem_62948_m14_18_verifier.py`, `tests/test_eylem_62948_m14_18.py`

## 1. Ozet Hukumler

1. **`N_sym_diff(m)` (`m = 14..18`) Kesin Degerleri — KANITLI**:
   Onceki `STRAT-1E5A08489A` teslimindeki `m = 14` (`80`) sonucu tekrarlanmadan `m = 15, 16, 17, 18` icin 4 yeni kesin deger 128-bit bitmaske + birim-yorunge simetri indirgemeli + matematiksel olarak saglam `max_gain` ust sinirli tam aramayla kanitlandi:
   - `N_sym_diff(14) = 80` (`N = 81..99` UNSAT, `3,468,515` dugum, `0.225s`)
   - `N_sym_diff(15) = 90` (`N = 91..113` UNSAT, `4,543,694` dugum, `0.306s`) — **YENI**
   - `N_sym_diff(16) = 105` (`N = 106..129` UNSAT, `74,588,805` dugum, `5.943s`) — **YENI**
   - `N_sym_diff(17) = 112` (`N = 113..145` UNSAT, `140,321,884` dugum, `10.660s`) — **YENI**
   - `N_sym_diff(18) = 130` (`N = 131..163` UNSAT, `2,255,189,227` dugum, `106.734s`) — **YENI**
2. **OEIS A004132 Alt Sinirlari (`m = 14..18`) — KANITLI**:
   Yansima-simetrik kumelerde `M = s - M (mod N) => M - M = (M + M) - s (mod N)` evrensel ozdesligi geregi `N_sym_diff(m) <= A004132(m)` her `m >= 1` icin gecerlidir. Dolayisiyla:
   - `A004132(14) >= 80`, `A004132(15) >= 90`, `A004132(16) >= 105`, `A004132(17) >= 112`, `A004132(18) >= 130`.
   - Yerel OEIS 2026-01 anlik goruntusunde `80,90,105,112,130` icin `0` eslesme dondu ve canli [OEIS A004132](https://oeis.org/A004132) `a(13) = 67` noktasinda sonlaniyor.
3. **Ters Esitsizlik `A004132(m) <= N_sym_diff(m)` (`m = 14..18`) — `BOSLUK` (ACIK)**:
   - OR-Tools CP-SAT genel (simetrisiz `M + M = Z_N`) taramasinda her `m in {14..18}` icin `N = N_sym_diff(m) + 1` ve `+ 2` yoklamalari `8s` zaman sinirinda `UNKNOWN` dondu (ne karsi-ornek bulundu ne de UNSAT kanitlandi).
   - Bagimsiz C++ genel Tabu aramasi (`30` baslatma x `3000` adim) `N = N_sym_diff(m) + 1 .. + 4` araliginda hicbir `m in {14..18}` icin cozum bulamadi (`best_miss >= 1`); buna karsin `m = 14, 15, 16, 17` icin `N = N_sym_diff(m)` noktasinda simetri kisiti olmadan kendiliginden yansima-simetrik taniklara yakinsadi.
   - **BOSLUK Gerekcesi**: Genel simetrisiz `M + M = Z_N` problemi eslenik-cift indirgemesine sahip olmadigi icin degisken uzayi `~N/2` ciftten (`k <= 9`) `N` ikili degiskene (`m = 14..18`, `~N^2/2` ikincil carpim degiskeni) buyumektedir. Genel uzayda `N in [N_sym_diff(m)+1, m(m+1)/2]` araligi tam taranmadigi icin `A004132(m) = N_sym_diff(m)` esitligi `m >= 14` icin henuz kanitlanmamistir.

## 2. `m = 14..18` Alt/Ust Sinir ve Cozucu Ozeti

| `m` | `N_sym_diff(m)` (KANITLI) | Simetrik Ust Sinir `floor(m^2/2)+1` | Genel Ust Sinir `m(m+1)/2` | Kesin 128-bit Dugum / Sure | CP-SAT Simetrik (`N*`) | CP-SAT Genel (`N*+1, N*+2`) | C++ Genel Tabu (`N*` / `>N*`) | Ters Esitsizlik |
|---:|---:|---:|---:|---:|---|---|---|---|
| 14 | 80 | 99 | 105 | 3,468,515 / 0.225s | SAT (0.121s) | UNKNOWN (8.1s) | SAT simetrik / miss>=2 | BOSLUK |
| 15 | 90 | 113 | 120 | 4,543,694 / 0.306s | SAT (4.674s) | UNKNOWN (8.1s) | SAT simetrik / miss>=2 | BOSLUK |
| 16 | 105 | 129 | 136 | 74,588,805 / 5.943s | UNKNOWN (8.0s) | UNKNOWN (8.1s) | SAT simetrik / miss>=1 | BOSLUK |
| 17 | 112 | 145 | 153 | 140,321,884 / 10.660s | UNKNOWN (8.1s) | UNKNOWN (8.2s) | SAT simetrik / miss>=1 | BOSLUK |
| 18 | 130 | 163 | 171 | 2,255,189,227 / 106.734s | UNKNOWN (24.3s) | UNKNOWN (8.2s) | miss=2 / miss>=2 | BOSLUK |

## 3. Dogrulanmis Kesin Taniklar (`s = 0`, `M = -M mod N`, `M - M = M + M = Z_N`)

- `m = 14, N = 80`: `[0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79]`
- `m = 15, N = 90`: `[0, 1, 4, 10, 17, 26, 29, 41, 49, 61, 64, 73, 80, 86, 89]`
- `m = 16, N = 105`: `[1, 5, 8, 13, 30, 40, 41, 45, 60, 64, 65, 75, 92, 97, 100, 104]`
- `m = 17, N = 112`: `[0, 1, 4, 10, 17, 29, 36, 45, 52, 60, 67, 76, 83, 95, 102, 108, 111]`
- `m = 18, N = 130`: `[0, 1, 7, 26, 37, 47, 49, 52, 61, 65, 69, 78, 81, 83, 93, 104, 123, 129]`

Tum taniklar `tools/eylem_62948_m14_18_verifier.py` ve `tests/test_eylem_62948_m14_18.py` ile bagimsiz olarak dogrulanmistir.

## 4. OEIS Aday Kaydi

`OEIS_ADAY: 3,5,9,13,19,21,30,35,43,51,63,67,80,90,105,112,130 | N_sym_diff(m): largest modulus N admitting a reflection-symmetric m-subset M of Z_N with M - M = Z_N (exact for m=2..18; verified lower bounds for A004132(14..18)) | tools/eylem_62948_m14_18_verifier.py`
