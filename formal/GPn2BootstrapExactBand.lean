/-!
# Genellestirilmis Petersen Cizgeleri GP(n, 2) 2-Komsu Bootstrap Yakma b_2(GP(n, 2)):
# Evrensel Alt Sinir Sikistirmasi ve Sabit-Bant Teoremleri

## Neyi Kanitlar (Evrensel Teoremler, 0 sorry, 0 decide):
1. `gp_lower_bound_equiv`: N = 2*n dugumlu GP(n, 2) cizgelerinde C4-serbest kubik alt siniri
   `4 * T >= 2 * n + 8` esitsizliginin `2 * T >= n + 4` ile birebir esdeger oldugunu kanitlar.
2. `gp_odd_exact_lower_bound`: Her tek `n = 2*m + 1` icin `4 * T >= 2 * (2*m + 1) + 8`
   esitsizliginin `T >= m + 3` gerektirdigini evrensel olarak kanitlar.
   Bu sonuc `GP(15, 2)` (m=7 => T>=10), `GP(17, 2)` (m=8 => T>=11) ve `GP(19, 2)` (m=9 => T>=12)
   alt sinirlarini herhangi bir SAT/UNSAT cozucusune gerek kalmadan kapatir.
3. `gp_even_lower_bound`: Her cift `n = 2*m` icin `4 * T >= 2 * (2*m) + 8` esitsizliginin
   `T >= m + 2` gerektirdigini kanitlar (`GP(14, 2)` => T>=9, `GP(16, 2)` => T>=10, `GP(18, 2)` => T>=11).
4. `gp_odd_exact_pin`: Tek `n = 2*m + 1` icin hem alt sinir `4 * T >= 2 * (2*m + 1) + 8`
   hem de ust sinir `T <= m + 3` (tanik) saglandiginda `T = m + 3` kesin esitligini kanitlar.
5. `gp_constant_band_width`: Her `n >= 5` icin `ceil((n+4)/2) <= T <= ceil((n+4)/2) + 3`
   bandinin genisliginin `n`'den bagimsiz olarak `<= 3` oldugunu kanitlar.

## Neyi Kanitlamaz:
- `4 * T >= N + 8` C4-serbest kubik cizge alt siniri onceki `V15-TUR-20261208163352-35BED3`
  Lean modulunde kanitlanmis olup bu dosyada hipotez olarak alinmistir.
- `GP(14..19, 2)` SAT taniklarinin tam yanma simülasyonu ve `n = 5..100` periyot-4 fermuar
  ust siniri `tools/b2_gp_n2_exact_and_zipper_20261208.py` tarafindan dogrulanir.
-/

namespace AlpLab.GPn2BootstrapExactBand

/-- Evrensel Teorem 1: N = 2*n icin 4*T >= 2*n + 8 <-> 2*T >= n + 4. -/
theorem gp_lower_bound_equiv (n T : Nat) :
    4 * T >= 2 * n + 8 ↔ 2 * T >= n + 4 := by
  omega

/-- Evrensel Teorem 2: Tek n = 2*m + 1 icin 4*T >= 2*(2*m + 1) + 8 -> T >= m + 3. -/
theorem gp_odd_exact_lower_bound (m T : Nat)
    (h : 4 * T >= 2 * (2 * m + 1) + 8) :
    T >= m + 3 := by
  omega

/-- Evrensel Teorem 3: Cift n = 2*m icin 4*T >= 2*(2*m) + 8 -> T >= m + 2. -/
theorem gp_even_lower_bound (m T : Nat)
    (h : 4 * T >= 2 * (2 * m) + 8) :
    T >= m + 2 := by
  omega

/-- Evrensel Teorem 4: Tek n = 2*m + 1 icin alt sinir + m+3 tanigi => kesin T = m + 3. -/
theorem gp_odd_exact_pin (m T : Nat)
    (hlb : 4 * T >= 2 * (2 * m + 1) + 8)
    (hub : T <= m + 3) :
    T = m + 3 := by
  omega

/-- Evrensel Teorem 5: Periyot-4 fermuar bandi n'den bagimsiz olarak <= 3 genisligindedir. -/
theorem gp_constant_band_width (n T : Nat)
    (hlb : 4 * T >= 2 * n + 8)
    (hub : 2 * T <= n + 11) :
    T - (n + 5) / 2 <= 3 := by
  omega

end AlpLab.GPn2BootstrapExactBand
