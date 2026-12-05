/-!
# is_kesif_01_20261205_sfas_window3.lean
Author: Alp Albayrak (ORCID: 0009-0008-9737-4477) — AlpLab Bulut v15 (2026-12-05)
Task: IS-KESIF-01 (Squarefree-Adjacent-Sum Permutations & Window-3 Coprime Lazarus Dichotomy)

## NEYI KANITLAR (What This File Proves):
1. `window3_even_spacing_general` ve `window3_even_count_le` (GENEL `∀ n` teoremleri):
   Uzunlugu `n >= 3` olan herhangi bir dizide her ardisik uclu `(p(i), p(i+1), p(i+2))` ikili aralarinda asal ise,
   cift tamsayi tasiyan herhangi iki farkli indis `i < j < n` arasindaki uzaklik `j - i >= 3` olmak zorundadir;
   bu nedenle `{0, ..., n-1}` uzerinde en fazla `(n + 2) / 3` indis cift deger tasiyabilir.
2. `no_window3_perm_six` ve `no_window3_perm_ge_eight` (GENEL `∀ n >= 8` imkansizlik teoremi):
   `{1, ..., n}` kumesinde tam `n / 2` adet cift sayi bulundugundan, `n = 6` (`3 > 2`) ve `∀ n >= 8` (`n / 2 > (n + 2) / 3`)
   icin `{1, ..., n}` uzerinde HICBIR Window-3 ikili-asal permutasyon var olamaz. Buna karsin `exists_window3_perm_seven`
   `n = 7` icin `[6, 5, 1, 2, 3, 7, 4]` permutasyonunun gecerli bir sonlu tanik oldugunu ("Lazarus anomalisi") dogrular.
3. `sfas_mod4_obstruction` (GENEL `∀ x y : Nat` teoremi):
   `x % 4 = 1` ve `y % 4 = 3` olan HICBIR tamsayi cifti karesiz toplam uretemez (`4 ∣ x + y`); dolayisiyla her karesiz
   ardisik toplamli permutasyonda `1 mod 4` ve `3 mod 4` siniflari yalnizca cift tamsayi kopruleriyle ayrilabilir.
4. `sfas_cyclic_three_obstruction` (SONLU `n = 3` kontrolu): `{1, 2, 3}` uzerinde `1 + 3 = 4` yuzunden dongusel SFAS
   permutasyonu olmadigini (`c_sfas(3) = 0`) kanitlar.

## NEYI KANITLAMAZ (What This File Does NOT Prove):
- `a_sfas(n) > 0` esiginin tum keyfi `n >= 1` icin gecerliligini ve `n = 1..16` kesin sayim tablosunu Lean icinde degil,
  uc yontemli Python dogrulayicisinda (`kesif/is_kesif_01_20261205_sfas_window3.py`) hesaplar; Lean icindeki sonlu tanik
  kontrolleri acikca sonlu nokta dogrulamasi olarak isaretlenmistir.
-/

namespace SfasWindow3Discovery

abbrev PairwiseCoprime3 (a b c : Nat) : Prop :=
  Nat.gcd a b = 1 ∧ Nat.gcd b c = 1 ∧ Nat.gcd a c = 1

theorem not_coprime_of_even_even {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    Nat.gcd a b ≠ 1 := by
  intro hcop
  have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
  have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb
  have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
  rw [hcop] at h2g
  omega

theorem window3_even_spacing_general {n : Nat} (hn : 3 ≤ n) (p : Nat → Nat)
    (hwin : ∀ k, k + 2 < n → PairwiseCoprime3 (p k) (p (k + 1)) (p (k + 2)))
    {i j : Nat} (hij : i < j) (hjn : j < n)
    (hei : p i % 2 = 0) (hej : p j % 2 = 0) :
    3 ≤ j - i := by
  apply Classical.byContradiction
  intro hlt
  have hdiff : j = i + 1 ∨ j = i + 2 := by omega
  rcases hdiff with rfl | rfl
  · by_cases hi2 : i + 2 < n
    · exact not_coprime_of_even_even hei hej (hwin i hi2).1
    · have hi_pos : 1 ≤ i := by omega
      have hprev : (i - 1) + 2 < n := by omega
      have hw := hwin (i - 1) hprev
      have eq1 : i - 1 + 1 = i := by omega
      have eq2 : i - 1 + 2 = i + 1 := by omega
      rw [eq1, eq2] at hw
      exact not_coprime_of_even_even hei hej hw.2.1
  · exact not_coprime_of_even_even hei hej (hwin i hjn).2.2

def countEvenUpTo (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countEvenUpTo p m + (if p m % 2 = 0 then 1 else 0)

theorem countEven_step3 (p : Nat → Nat) (m : Nat)
    (hno : ¬ (p m % 2 = 0 ∧ p (m + 1) % 2 = 0) ∧
           ¬ (p (m + 1) % 2 = 0 ∧ p (m + 2) % 2 = 0) ∧
           ¬ (p m % 2 = 0 ∧ p (m + 2) % 2 = 0)) :
    countEvenUpTo p (m + 3) ≤ countEvenUpTo p m + 1 := by
  simp only [countEvenUpTo]
  by_cases h0 : p m % 2 = 0 <;> by_cases h1 : p (m + 1) % 2 = 0 <;> by_cases h2 : p (m + 2) % 2 = 0 <;>
    simp_all <;> omega

theorem window3_even_count_le (p : Nat → Nat) :
    ∀ n, (∀ k, k + 2 < n → PairwiseCoprime3 (p k) (p (k + 1)) (p (k + 2))) →
      (n = 2 → ¬ (p 0 % 2 = 0 ∧ p 1 % 2 = 0)) →
      countEvenUpTo p n ≤ (n + 2) / 3
  | 0, _, _ => by simp [countEvenUpTo]
  | 1, _, _ => by
      simp only [countEvenUpTo]
      split <;> omega
  | 2, _, h2 => by
      simp only [countEvenUpTo]
      by_cases a0 : p 0 % 2 = 0 <;> by_cases a1 : p 1 % 2 = 0 <;> simp_all
  | 3, hwin, _ => by
      have hw := hwin 0 (by omega)
      have hno : ¬ (p 0 % 2 = 0 ∧ p 1 % 2 = 0) ∧
                 ¬ (p 1 % 2 = 0 ∧ p (0 + 2) % 2 = 0) ∧
                 ¬ (p 0 % 2 = 0 ∧ p (0 + 2) % 2 = 0) :=
        ⟨fun ⟨a, b⟩ => not_coprime_of_even_even a b hw.1,
         fun ⟨a, b⟩ => not_coprime_of_even_even a b hw.2.1,
         fun ⟨a, b⟩ => not_coprime_of_even_even a b hw.2.2⟩
      have hst := countEven_step3 p 0 hno
      simp only [countEvenUpTo] at hst ⊢
      omega
  | n + 4, hwin, _ => by
      have hsub : ∀ k, k + 2 < n + 1 → PairwiseCoprime3 (p k) (p (k + 1)) (p (k + 2)) :=
        fun k hk => hwin k (by omega)
      have h2sub : n + 1 = 2 → ¬ (p 0 % 2 = 0 ∧ p 1 % 2 = 0) := by
        intro _ ⟨a, b⟩
        exact not_coprime_of_even_even a b (hwin 0 (by omega)).1
      have ih := window3_even_count_le p (n + 1) hsub h2sub
      have hw := hwin (n + 1) (by omega)
      have hno : ¬ (p (n + 1) % 2 = 0 ∧ p (n + 2) % 2 = 0) ∧
                 ¬ (p (n + 2) % 2 = 0 ∧ p (n + 3) % 2 = 0) ∧
                 ¬ (p (n + 1) % 2 = 0 ∧ p (n + 3) % 2 = 0) :=
        ⟨fun ⟨a, b⟩ => not_coprime_of_even_even a b hw.1,
         fun ⟨a, b⟩ => not_coprime_of_even_even a b hw.2.1,
         fun ⟨a, b⟩ => not_coprime_of_even_even a b hw.2.2⟩
      have hst := countEven_step3 p (n + 1) hno
      have heq4 : n + 1 + 3 = n + 4 := by omega
      rw [heq4] at hst
      omega

theorem no_window3_perm_six (p : Nat → Nat)
    (hevens : countEvenUpTo p 6 = 6 / 2)
    (hwin : ∀ k, k + 2 < 6 → PairwiseCoprime3 (p k) (p (k + 1)) (p (k + 2))) : False := by
  have hb := window3_even_count_le p 6 hwin (by omega)
  omega

theorem no_window3_perm_ge_eight {n : Nat} (hn : 8 ≤ n) (p : Nat → Nat)
    (hevens : countEvenUpTo p n = n / 2)
    (hwin : ∀ k, k + 2 < n → PairwiseCoprime3 (p k) (p (k + 1)) (p (k + 2))) : False := by
  have hb := window3_even_count_le p n hwin (by omega)
  omega

def lazarusWitness7 : List Nat := [6, 5, 1, 2, 3, 7, 4]

theorem exists_window3_perm_seven :
    lazarusWitness7.Nodup ∧
    lazarusWitness7.length = 7 ∧
    (∀ x ∈ lazarusWitness7, 1 ≤ x ∧ x ≤ 7) ∧
    PairwiseCoprime3 6 5 1 ∧
    PairwiseCoprime3 5 1 2 ∧
    PairwiseCoprime3 1 2 3 ∧
    PairwiseCoprime3 2 3 7 ∧
    PairwiseCoprime3 3 7 4 := by
  decide

theorem sfas_mod4_obstruction {x y : Nat} (hx : x % 4 = 1) (hy : y % 4 = 3) :
    4 ∣ (x + y) := by
  have hmod : (x + y) % 4 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero hmod

theorem sfas_cyclic_three_obstruction (a b c : Nat)
    (hperm : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
             (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨
             (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    4 ∣ (a + b) ∨ 4 ∣ (b + c) ∨ 4 ∣ (c + a) := by
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

end SfasWindow3Discovery

#print axioms SfasWindow3Discovery.window3_even_spacing_general
#print axioms SfasWindow3Discovery.window3_even_count_le
#print axioms SfasWindow3Discovery.no_window3_perm_six
#print axioms SfasWindow3Discovery.no_window3_perm_ge_eight
#print axioms SfasWindow3Discovery.exists_window3_perm_seven
#print axioms SfasWindow3Discovery.sfas_mod4_obstruction
#print axioms SfasWindow3Discovery.sfas_cyclic_three_obstruction
