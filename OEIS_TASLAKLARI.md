# OEIS Aday Taslaklari — erdos-kucuk-degerler (2026-12-02)

## Aday 1: Erdos Problem #954 (Rosen Dizisi, OEIS A390642) Aralik Toplam Asim Alani S(k)
- **OEIS_ADAY**: `0,0,0,1,1,1,5,2,1,1,5,9,26,14,9,18,10,16,9,64,5,53,20,57,35,14,74,1,138,80,6 | Total integral excess S(k) = sum_{x = a(k)}^{a(k+1)-1} (solutionCount(x) - x) on the k-th interval of Rosen's sequence (Erdos Problem 954, OEIS A390642) for k=0..30 | erdos-kucuk-degerler/tools/erdos954_interval_integral_excess_and_311_audit.py`
- **Yerel OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) uzerinde `0,0,0,1,1,1,5,2,1,1,5,9,26,14,9,18,10,16` ve `1,1,1,5,2,1,1,5,9,26,14,9,18,10,16,9,64` aramalari `eslesme = 0` donmustur.
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/Erdos311And954HakemSoundness.lean` (`rosen_interval_integral_excess_0_to_8`, `decide`, 0 aksiyom, 0 sorry).

## Aday 2: Erdos-Szemeredi 3-Sunflower-Free Maksimum Aile Boyutu f(n) (Tao Constant 49a)
- **OEIS_ADAY**: `1,2,3,5,8,12,19 | Maximum cardinality f(n) of a 3-sunflower-free family of subsets of {1,...,n} (Erdos-Szemeredi 1978, Tao Optimization Constant 49a) for n=0..6 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: `hub_oeis_ara` (Ocak 2026) ve canli `site:oeis.org` (2026-12-02) taramasinda sunflower-free tanimli eslesme yok (A236397 agirlikli genislik-n tanimidir).
- **Bagimsiz Dogrulama**: Backtracking = Bitmask BF = OR-Tools CP-SAT = SciPy HiGHS MILP (n=0..6 OPTIMAL).
- **Lean 4 Kaniti**: `erdos-kucuk-degerler/formal/ErdosSzemeredi49aSunflowerProduct.lean` (`f_zero`, `f_one`, `f_two`, `f_not_supermultiplicative`, `antichain_product_threeSunflowerFree`; 0 sorry, 0 native_decide).

## Aday 3: Toplam 3-Sunflower-Free Kume Ailesi Sayisi T_3(n)
- **OEIS_ADAY**: `2,4,14,116,3628 | Total number T_3(n) of 3-sunflower-free families of subsets of {1,...,n} (empty petal allowed) for n=0..4 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: `hub_oeis_ara` `eslesme = 0` (Ocak 2026, 392,167 dizi) ve canli `site:oeis.org` 0 eslesme.

## Aday 4: Toplam 4-Sunflower-Free Kume Ailesi Sayisi T_4(n) ve Maksimum Boyut f_4(n)
- **OEIS_ADAY**: `2,4,16,240,38592 | Total number T_4(n) of 4-sunflower-free families of subsets of {1,...,n} for n=0..4 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **OEIS_ADAY**: `1,2,4,7,12,21 | Maximum cardinality f_4(n) of a 4-sunflower-free family of subsets of {1,...,n} for n=0..5 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: `T_4(n)` icin `hub_oeis_ara` `eslesme = 0`; `f_4(n)` icin sunflower tanimli eslesme yok.

## Aday 5: Antichain (Sperner) 3-Sunflower-Free Maksimum Aile Boyutu f_anti(n)
- **OEIS_ADAY**: `1,1,2,3,4,7,11 | Maximum cardinality f_anti(n) of a 3-sunflower-free antichain (Sperner family) of subsets of {1,...,n} for n=0..6 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: Sunflower tanimli eslesme yok.
