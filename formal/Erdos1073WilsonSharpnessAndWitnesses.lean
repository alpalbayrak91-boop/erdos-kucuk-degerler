/-
  Erdos Problem #1073 (EYLEM-59914 / STRAT-D7192EB9B3 / OEIS A256519)
  Pure Lean 4 (Init-only, zero sorry, zero native_decide, zero custom axioms).
-/

namespace Erdos1073

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def prodRange : Nat -> Nat -> Nat
  | _, 0 => 1
  | lo, len + 1 => lo * prodRange (lo + 1) len

def prodRangeModFuel (u : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, lo, len => if len = 0 then 1 % u else lo % u
  | _ + 1, _, 0 => 1 % u
  | _ + 1, lo, 1 => lo % u
  | fuel + 1, lo, len =>
    let half := len / 2
    (prodRangeModFuel u fuel lo half * prodRangeModFuel u fuel (lo + half) (len - half)) % u

def IsCompositeNat (u : Nat) : Prop :=
  exists a b : Nat, 2 <= a /\ 2 <= b /\ a * b = u

def IsPrimeNat (p : Nat) : Prop :=
  2 <= p /\ forall d : Nat, d ∣ p -> d = 1 \/ d = p

theorem dvd_fact_of_pos_le : forall {n k : Nat}, 1 <= k -> k <= n -> k ∣ fact n
  | 0, k, hk1, hkn => by omega
  | n + 1, k, hk1, hkn => by
    by_cases h : k = n + 1
    · subst h
      exact ⟨fact n, rfl⟩
    · have hle : k <= n := by omega
      have ih : k ∣ fact n := dvd_fact_of_pos_le hk1 hle
      rcases ih with ⟨m, hm⟩
      refine ⟨(n + 1) * m, ?_⟩
      simp only [fact, hm]
      rw [Nat.mul_left_comm]

theorem div_fact_add_one_gt {n p : Nat} (hp : 2 <= p) (hdvd : p ∣ fact n + 1) : n + 1 <= p := by
  by_cases h : p <= n
  · have h1 : p ∣ fact n := dvd_fact_of_pos_le (by omega) h
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
    have hle1 : p <= 1 := Nat.le_of_dvd (by decide) h2
    omega
  · omega

theorem erdos1073_composite_sq_bound {n u : Nat}
    (hcomp : IsCompositeNat u) (hdvd : u ∣ fact n + 1) :
    (n + 1) * (n + 1) <= u := by
  rcases hcomp with ⟨a, b, ha, hb, hab⟩
  have ha_dvd : a ∣ fact n + 1 := Nat.dvd_trans ⟨b, hab.symm⟩ hdvd
  have hb_dvd : b ∣ fact n + 1 := Nat.dvd_trans ⟨a, by rw [← hab, Nat.mul_comm]⟩ hdvd
  have hna : n + 1 <= a := div_fact_add_one_gt ha ha_dvd
  have hnb : n + 1 <= b := div_fact_add_one_gt hb hb_dvd
  rw [← hab]
  exact Nat.mul_le_mul hna hnb

theorem erdos1073_triple_factor_cube_bound {n u a b c : Nat}
    (ha : 2 <= a) (hb : 2 <= b) (hc : 2 <= c)
    (hprod : a * b * c = u) (hdvd : u ∣ fact n + 1) :
    (n + 1) * (n + 1) * (n + 1) <= u := by
  have ha_dvd : a ∣ fact n + 1 := Nat.dvd_trans ⟨b * c, by rw [← Nat.mul_assoc, hprod]⟩ hdvd
  have hb_dvd : b ∣ fact n + 1 := Nat.dvd_trans ⟨a * c, by
    have : b * (a * c) = a * b * c := by rw [← Nat.mul_assoc, Nat.mul_comm b a]
    rw [this, hprod]⟩ hdvd
  have hc_dvd : c ∣ fact n + 1 := Nat.dvd_trans ⟨a * b, by rw [Nat.mul_comm, hprod]⟩ hdvd
  have hna : n + 1 <= a := div_fact_add_one_gt ha ha_dvd
  have hnb : n + 1 <= b := div_fact_add_one_gt hb hb_dvd
  have hnc : n + 1 <= c := div_fact_add_one_gt hc hc_dvd
  rw [← hprod]
  exact Nat.mul_le_mul (Nat.mul_le_mul hna hnb) hnc

private theorem not_composite_dvd_7 {a b : Nat} (ha : 2 <= a) (hb : 2 <= b)
    (hdvd : a * b ∣ 7) : False := by
  have hle : a * b <= 7 := Nat.le_of_dvd (by decide) hdvd
  have ha_le : a <= 3 := by
    by_cases h : 4 <= a
    · have : 8 <= a * b := Nat.mul_le_mul h hb
      omega
    · omega
  match a with
  | 2 =>
    have hb_le : b <= 3 := by omega
    match b with
    | 2 => exact absurd hdvd (by decide)
    | 3 => exact absurd hdvd (by decide)
    | 0 | 1 | _ + 4 => omega
  | 3 =>
    have hb_le : b <= 2 := by omega
    match b with
    | 2 => exact absurd hdvd (by decide)
    | 0 | 1 | _ + 3 => omega
  | 0 | 1 | _ + 4 => omega

theorem erdos1073_min_composite_ge_25 {n u : Nat}
    (hcomp : IsCompositeNat u) (hdvd : u ∣ fact n + 1) :
    25 <= u := by
  by_cases hn : 4 <= n
  · have hsq := erdos1073_composite_sq_bound hcomp hdvd
    have h5 : 5 <= n + 1 := by omega
    have h25 : 25 <= (n + 1) * (n + 1) := Nat.mul_le_mul h5 h5
    exact Nat.le_trans h25 hsq
  · rcases hcomp with ⟨a, b, ha, hb, hab⟩
    have hu4 : 4 <= u := by
      rw [← hab]
      exact Nat.mul_le_mul ha hb
    have hu_le : u <= fact n + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    match n with
    | 0 => simp only [fact] at hu_le; omega
    | 1 => simp only [fact] at hu_le; omega
    | 2 => simp only [fact] at hu_le; omega
    | 3 =>
      have h7 : fact 3 + 1 = 7 := rfl
      rw [h7, ← hab] at hdvd
      exact False.elim (not_composite_dvd_7 ha hb hdvd)
    | _ + 4 => omega

theorem erdos1073_sq_equality_forces_wilson_prime {n : Nat}
    (hn : 1 <= n) (hdvd : (n + 1) * (n + 1) ∣ fact n + 1) :
    IsPrimeNat (n + 1) := by
  refine ⟨by omega, ?_⟩
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0
    rcases hd with ⟨k, hk⟩
    simp at hk
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · have hd2 : 2 <= d := by omega
      have hd_sq : d ∣ (n + 1) * (n + 1) := Nat.dvd_trans hd ⟨n + 1, rfl⟩
      have hd_fact : d ∣ fact n + 1 := Nat.dvd_trans hd_sq hdvd
      have hge : n + 1 <= d := div_fact_add_one_gt hd2 hd_fact
      have hle : d <= n + 1 := Nat.le_of_dvd (by omega) hd
      exact Or.inr (by omega)

theorem erdos1073_sq_equality_unique_factors {n a b : Nat}
    (ha : 2 <= a) (hb : 2 <= b)
    (hab : a * b = (n + 1) * (n + 1))
    (hdvd : (n + 1) * (n + 1) ∣ fact n + 1) :
    a = n + 1 /\ b = n + 1 := by
  have ha_dvd : a ∣ fact n + 1 := Nat.dvd_trans ⟨b, hab.symm⟩ hdvd
  have hb_dvd : b ∣ fact n + 1 := Nat.dvd_trans ⟨a, by rw [← hab, Nat.mul_comm]⟩ hdvd
  have hna : n + 1 <= a := div_fact_add_one_gt ha ha_dvd
  have hnb : n + 1 <= b := div_fact_add_one_gt hb hb_dvd
  have ha_eq : a = n + 1 := by
    by_cases hgt : n + 1 < a
    · have h1 : (n + 1) * (n + 1) < a * (n + 1) := Nat.mul_lt_mul_of_pos_right hgt (by omega)
      have h2 : a * (n + 1) <= a * b := Nat.mul_le_mul_left a hnb
      omega
    · omega
  have hb_eq : b = n + 1 := by
    by_cases hgt : n + 1 < b
    · have h1 : (n + 1) * (n + 1) < (n + 1) * b := Nat.mul_lt_mul_of_pos_left hgt (by omega)
      have h2 : (n + 1) * b <= a * b := Nat.mul_le_mul_right b hna
      omega
    · omega
  exact ⟨ha_eq, hb_eq⟩

theorem prodRange_add (lo a b : Nat) :
    prodRange lo (a + b) = prodRange lo a * prodRange (lo + a) b := by
  induction a generalizing lo with
  | zero =>
    simp [prodRange]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1, prodRange, prodRange]
    rw [ih (lo + 1)]
    have h2 : lo + 1 + k = lo + (k + 1) := by omega
    rw [h2, Nat.mul_assoc]

theorem prodRange_one_eq_fact (n : Nat) : prodRange 1 n = fact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [prodRange_add 1 k 1, ih]
    simp [prodRange, fact, Nat.mul_comm, Nat.add_comm]

theorem prodRangeModFuel_eq (u fuel lo len : Nat) (h : len <= 2 ^ fuel) :
    prodRangeModFuel u fuel lo len = prodRange lo len % u := by
  induction fuel generalizing lo len with
  | zero =>
    match len with
    | 0 => rfl
    | 1 => simp [prodRangeModFuel, prodRange]
    | _ + 2 => omega
  | succ f ih =>
    match len with
    | 0 => rfl
    | 1 => simp [prodRangeModFuel, prodRange]
    | m + 2 =>
      simp only [prodRangeModFuel]
      have hhalf_le : (m + 2) / 2 <= 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hrem_le : (m + 2) - (m + 2) / 2 <= 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [ih lo ((m + 2) / 2) hhalf_le]
      rw [ih (lo + (m + 2) / 2) ((m + 2) - (m + 2) / 2) hrem_le]
      rw [← Nat.mul_mod]
      rw [← prodRange_add]
      have hsum : (m + 2) / 2 + ((m + 2) - (m + 2) / 2) = m + 2 := by omega
      rw [hsum]

theorem dvd_fact_add_one_of_prodRangeModFuel {n u fuel : Nat}
    (hlen : n <= 2 ^ fuel) (h : (prodRangeModFuel u fuel 1 n + 1) % u = 0) :
    u ∣ fact n + 1 := by
  rw [prodRangeModFuel_eq u fuel 1 n hlen, prodRange_one_eq_fact] at h
  have hmod : (fact n + 1) % u = 0 := by
    rw [Nat.add_mod]
    rw [Nat.add_mod, Nat.mod_mod] at h
    exact h
  exact Nat.dvd_of_mod_eq_zero hmod

theorem witness_new_01_u1037_n16 :
    IsCompositeNat 1037 /\ 1037 ∣ fact 16 + 1 /\ (16 + 1) * (16 + 1) <= 1037 /\ 25 <= 1037 :=
  ⟨⟨17, 61, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 5) (by decide) rfl,
   by decide, by decide⟩

theorem witness_new_02_u1159_n18 :
    IsCompositeNat 1159 /\ 1159 ∣ fact 18 + 1 /\ (18 + 1) * (18 + 1) <= 1159 /\ 25 <= 1159 :=
  ⟨⟨19, 61, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 5) (by decide) rfl,
   by decide, by decide⟩

theorem witness_new_03_u1273_n18 :
    IsCompositeNat 1273 /\ 1273 ∣ fact 18 + 1 /\ (18 + 1) * (18 + 1) <= 1273 /\ 25 <= 1273 :=
  ⟨⟨19, 67, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 5) (by decide) rfl,
   by decide, by decide⟩

theorem witness_new_04_u2209_n23 :
    IsCompositeNat 2209 /\ 2209 ∣ fact 23 + 1 /\ (23 + 1) * (23 + 1) <= 2209 /\ 25 <= 2209 :=
  ⟨⟨47, 47, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 5) (by decide) rfl,
   by decide, by decide⟩

theorem witness_new_05_u5041_n7 :
    IsCompositeNat 5041 /\ 5041 ∣ fact 7 + 1 /\ (7 + 1) * (7 + 1) <= 5041 /\ 25 <= 5041 :=
  ⟨⟨71, 71, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 4) (by decide) rfl,
   by decide, by decide⟩

theorem witness_new_06_u26657_n18 :
    IsCompositeNat 26657 /\ 26657 ∣ fact 18 + 1 /\ (18 + 1) * (18 + 1) * (18 + 1) <= 26657 :=
  ⟨⟨19, 1403, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 5) (by decide) rfl,
   by decide⟩

theorem witness_new_07_u362881_n9 :
    IsCompositeNat 362881 /\ 362881 ∣ fact 9 + 1 /\ (9 + 1) * (9 + 1) * (9 + 1) <= 362881 :=
  ⟨⟨19, 19099, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 4) (by decide) rfl,
   by decide⟩

theorem witness_new_08_u316969_n562_wilson_sharp :
    IsCompositeNat 316969 /\ 316969 ∣ fact 562 + 1 /\ (562 + 1) * (562 + 1) = 316969 :=
  ⟨⟨563, 563, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 10) (by decide) rfl,
   rfl⟩

theorem witness_new_09_u375769_n229 :
    IsCompositeNat 375769 /\ 375769 ∣ fact 229 + 1 /\ (229 + 1) * (229 + 1) <= 375769 :=
  ⟨⟨613, 613, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 8) (by decide) rfl,
   by decide⟩

theorem witness_new_10_u51794551_n18 :
    IsCompositeNat 51794551 /\ 51794551 ∣ fact 18 + 1 /\ (18 + 1) * (18 + 1) <= 51794551 :=
  ⟨⟨437, 118523, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 5) (by decide) rfl,
   by decide⟩

theorem witness_new_11_u6402373705728001_n18_omega6 :
    IsCompositeNat 6402373705728001 /\ 6402373705728001 ∣ fact 18 + 1 :=
  ⟨⟨51794551, 123610951, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 5) (by decide) rfl⟩

theorem witness_new_12_u8265569903697378699772183_n1662_omega6 :
    IsCompositeNat 8265569903697378699772183 /\ 8265569903697378699772183 ∣ fact 1662 + 1 :=
  ⟨⟨1663, 4970276550629812808041, by decide, by decide, rfl⟩,
   dvd_fact_add_one_of_prodRangeModFuel (fuel := 11) (by decide) rfl⟩

#print axioms erdos1073_composite_sq_bound
#print axioms erdos1073_triple_factor_cube_bound
#print axioms erdos1073_min_composite_ge_25
#print axioms erdos1073_sq_equality_forces_wilson_prime
#print axioms erdos1073_sq_equality_unique_factors
#print axioms dvd_fact_add_one_of_prodRangeModFuel
#print axioms witness_new_08_u316969_n562_wilson_sharp
#print axioms witness_new_12_u8265569903697378699772183_n1662_omega6

end Erdos1073
