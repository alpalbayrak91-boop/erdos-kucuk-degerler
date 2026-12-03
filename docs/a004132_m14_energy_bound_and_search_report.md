# OEIS A004132 Universal Energy Upper Bound (`m >= 2`) and `m = 14` Search Space Reduction

- **Paket Kodu**: `STRAT-E969139430` | **Konu**: `KONU-4-ONCU-ARGE-VITRIN` | **Hesap**: `alchengtang7`
- **Tarih**: `2026-12-03` | **Hesaplama Maliyeti**: `0.0000 USD` (izole sandbox VM 2 vCPU + `hub_sandbox_lean`)
- **Birincil Kaynaklar**:
  - [OEIS A004132](https://oeis.org/A004132) (`n = 2..13`: `3, 5, 9, 13, 19, 21, 30, 35, 43, 51, 63, 67`, son guncelleme 4 Ekim 2026)
  - [H. Haanpaa, Minimum Sum and Difference Covers of Abelian Groups, JIS Vol. 7 (2004), Art. 04.2.6](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html)

## 1. Yeni Evrensel Analitik Teorem (Lean 4 Pure-Init, Tum `m >= 2`)

Onceki calismalarda (`STRAT-1E5A08489A`, `STRAT-59E5D81C20`) `N <= floor(m^2/2) + 1` ust siniri yalniz **yansima-simetrik** kumeler icin kanitlanmis, genel (simetrisiz) `A004132(m)` icin yalniz asikar ucgensel sinir `C(m+1, 2) = m(m+1)/2` bilinmekteydi.

Bu turda `formal/A004132UniversalEnergyBound.lean` icinde **toplam enerjisi = fark enerjisi** (`E_+(S) = E_-(S)`) ozdesligi, `d != 0` uzerinde tam sayi Cauchy-Schwarz alt siniri ve `r_{S+S}(x) = 1` kosegen sayisi (`o <= m`) ust siniri birlestirilerek genel (simetrisiz) tum `m >= 2` icin su teorem sifir `sorry`, sifir `decide` ve sifir ozel aksiyomla (`[propext, Classical.choice, Quot.sound]`) kanitlandi:

> **Teorem (`a004132_universal_energy_upper_bound`)**: Her `m >= 2`, `N >= 2` ve her keyfi `m`-elemanli `S ⊆ Z_N` icin eger `S + S = Z_N` ise `N <= floor(m^2 / 2) + 1`.

### Dogrudan Sonuclar

1. **Ters Esitsizlik (`A004132(m) <= N_sym_diff(m)`)**: `m = 2, 3, 4, 5, 6` icin `N_sym_diff(m) = [3, 5, 9, 13, 19] = floor(m^2/2) + 1` oldugundan ters esitsizlik tum bu degerler icin analitik olarak kanitlandi (`a004132_m2_le_3` .. `a004132_m6_le_19`; onceki Lean kaniti yalniz `m = 2, 3` idi).
2. **`m = 14` Arama Uzayi Indirgemesi (`a004132_m14_le_99`)**: `N = 100, 101, 102, 103, 104, 105` modulleri hic arama yapmadan analitik olarak UNSAT kanitlandi. Bu 6 modul, `N in [81, 105]` afin yorunge uzayinin `%59.0`ini (`75,024,534,128,061` / `127,068,496,846,742` yorunge) olusturur.
3. **Genel `m >= 7` Ters Esitsizligi**: Hala **ACIK**tir. C++ Tabu, Iterated Tabu Search ve Focused Simulated Annealing taramalari `m = 14..18` icin `N > N_sym_diff(m)` bolgesinde sifir karsi-ornek buldu (`best_miss >= 1`).

## 2. `m = 14` Arama Uzayi Tablosu ve Colab Pro/Ultra Paralel Plani

- **Analitik Olarak Elenen Aralik**: `N in [100, 105]` -> **UNSAT (KANITLI)** (`75,024,534,128,061` tahmini afin yorunge).
- **Acik Kalan Genel Aralik**: `N in [81, 99]` -> **ACIK** (`52,043,962,718,681` tahmini afin yorunge; `max_dup = 105 - N in [6, 24]`).
- **Kanitli Alt Sinir**: `A004132(14) >= 80` (`N_sym_diff(14) = 80`, tanik `[0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79]`).
- **Colab Pro/Ultra Paralel Tarama**: Bu oturumda canli Colab Pro/Ultra GPU/CPU calisma zamanina dogrudan erisim olmadigindan, `tools/a004132_energy_and_colab_scanner.py --emit-cpp` ile uretilen ve yerelde `g++ -O3 -fopenmp` ile derlenen sharded OpenMP C++ tarayici hazirlanmistir (`./scanner <N> <shard_id> <num_shards>`).
