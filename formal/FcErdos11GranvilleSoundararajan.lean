import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Filter Topology Finset

namespace Erdos11

/-! ### Part 1: Wieferich lifting and order bounds -/

private lemma one_add_mul_pow_modEq (c p q : ℕ) :
    (1 + c * p) ^ q ≡ 1 + q * c * p [MOD p ^ 2] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    calc (1 + c * p) ^ (q + 1)
        = (1 + c * p) ^ q * (1 + c * p) := by ring
      _ ≡ (1 + q * c * p) * (1 + c * p) [MOD p ^ 2] := ih.mul_right _
      _ = 1 + (q + 1) * c * p + q * c ^ 2 * p ^ 2 := by ring
      _ ≡ 1 + (q + 1) * c * p [MOD p ^ 2] := by
          rw [Nat.ModEq, Nat.add_mul_mod_self_right]

private lemma wieferich_pow_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : 2 ^ p ≡ 2 [MOD p ^ 2]) : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hcop : Nat.Coprime 2 (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
  have h1 : 2 ^ (p - 1) * 2 ≡ 1 * 2 [MOD p ^ 2] := by
    have hpos : 1 ≤ p := hp.one_le
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hpos]
    exact hw
  exact Nat.ModEq.cancel_right_of_coprime hcop.symm h1

private lemma wieferich_lift {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : 2 ^ p ≡ 2 [MOD p ^ 2]) (hd : 2 ^ d ≡ 1 [MOD p]) :
    2 ^ d ≡ 1 [MOD p ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  have hw1 : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := wieferich_pow_sub_one hp hp2 hw
  set e := orderOf (2 : ZMod p)
  have he_dvd_p1 : e ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne)
  have he_dvd_d : e ∣ d := by
    apply orderOf_dvd_of_pow_eq_one
    have := (ZMod.natCast_eq_natCast_iff (2 ^ d) 1 p).mpr hd
    simpa using this
  obtain ⟨q, hq⟩ := he_dvd_p1
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hq_pos : 0 < q := by
    by_contra h
    push Not at h
    have hq0 : q = 0 := Nat.le_zero.mp h
    rw [hq0, mul_zero] at hq
    omega
  have he_pos : 0 < e := by
    by_contra h
    push Not at h
    have he0 : e = 0 := Nat.le_zero.mp h
    rw [he0, zero_mul] at hq
    omega
  have hq_lt : q < p := by
    have : q ≤ e * q := Nat.le_mul_of_pos_left q he_pos
    omega
  have hndvd_q : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt hq_pos hq_lt
  have he_mod : 2 ^ e ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact pow_orderOf_eq_one (2 : ZMod p)
  have hdvd_e : p ∣ 2 ^ e - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp he_mod.symm
  obtain ⟨c, hc⟩ := hdvd_e
  have h2e : 2 ^ e = 1 + c * p := by
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h2 : 2 ^ e = 1 + p * c := by omega
    linarith
  have hcong : 1 ≡ 1 + q * c * p [MOD p ^ 2] := by
    calc 1 ≡ 2 ^ (p - 1) [MOD p ^ 2] := hw1.symm
      _ = (2 ^ e) ^ q := by rw [hq, pow_mul]
      _ = (1 + c * p) ^ q := by rw [h2e]
      _ ≡ 1 + q * c * p [MOD p ^ 2] := one_add_mul_pow_modEq c p q
  have hdvd_p2 : p ^ 2 ∣ q * c * p := by
    have h := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 (q * c * p))).mp hcong
    simpa [Nat.add_sub_cancel_left] using h
  have hdvd_qc : p ∣ q * c := by
    rw [sq] at hdvd_p2
    exact (mul_dvd_mul_iff_right hp.ne_zero).mp (by simpa [mul_assoc] using hdvd_p2)
  have hdvd_c : p ∣ c := (hp.dvd_mul.mp hdvd_qc).resolve_left hndvd_q
  obtain ⟨k, rfl⟩ := hdvd_c
  have h2e_mod : 2 ^ e ≡ 1 [MOD p ^ 2] := by
    rw [h2e]
    have : 1 + p * k * p = 1 + k * p ^ 2 := by ring
    rw [this, Nat.ModEq, Nat.add_mul_mod_self_right]
  obtain ⟨t, rfl⟩ := he_dvd_d
  rw [pow_mul]
  simpa using h2e_mod.pow t

private noncomputable def ord2 (p : ℕ) : ℕ := orderOf (2 : ZMod (p ^ 2))

private lemma ord2_pos_and_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : 2 ^ p ≡ 2 [MOD p ^ 2]) : 0 < ord2 p ∧ ord2 p ≤ p - 1 := by
  have hw1 : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := wieferich_pow_sub_one hp hp2 hw
  have hpow : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (2 ^ (p - 1)) 1 (p ^ 2)).mpr hw1
    simpa using this
  have hdvd : ord2 p ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hp1_pos : 0 < p - 1 := by
    have := hp.two_le
    omega
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hp1_pos, Nat.le_of_dvd hp1_pos hdvd⟩

private lemma ord2_le_half_of_mod8 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : 2 ^ p ≡ 2 [MOD p ^ 2]) (h8 : p % 8 = 1) : ord2 p ≤ (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h8)
  have hndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  have ha_ne : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at ha
    exact h2_ne ha
  have h2half_zmod : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [ha, ← sq, ← pow_mul]
    have hmul : 2 * ((p - 1) / 2) = p - 1 := by omega
    rw [hmul]
    exact ZMod.pow_card_sub_one_eq_one ha_ne
  have h2half_mod : 2 ^ ((p - 1) / 2) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using h2half_zmod
  have h2half_mod2 : 2 ^ ((p - 1) / 2) ≡ 1 [MOD p ^ 2] :=
    wieferich_lift hp hp2 hw h2half_mod
  have hpow : (2 : ZMod (p ^ 2)) ^ ((p - 1) / 2) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (2 ^ ((p - 1) / 2)) 1 (p ^ 2)).mpr h2half_mod2
    simpa using this
  have hdvd : ord2 p ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < (p - 1) / 2 := by
    have := hp.two_le
    omega
  exact Nat.le_of_dvd hpos hdvd

private lemma pow_modEq_of_modEq_ord2 {p a b : ℕ} (h : a ≡ b [MOD ord2 p]) :
    2 ^ a ≡ 2 ^ b [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mod_orderOf (2 : ZMod (p ^ 2)) a, ← pow_mod_orderOf (2 : ZMod (p ^ 2)) b]
  change (2 : ZMod (p ^ 2)) ^ (a % ord2 p) = (2 : ZMod (p ^ 2)) ^ (b % ord2 p)
  rw [h]

/-! ### Part 2: Divergence of ∑_{p ≡ 1 (mod 8)} 1/p -/

private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  have h1 : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
  linarith

private lemma sum_dyadic_mul_exp_neg_le (u : ℝ) (hu : 0 < u) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u)) ≤ 6 := by
  let A := (Finset.Icc 1 K).filter (fun k => (1 / 2 : ℝ) ^ k * u ≤ 1)
  let B := (Finset.Icc 1 K).filter (fun k => ¬ (1 / 2 : ℝ) ^ k * u ≤ 1)
  have hsplit : ∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u)) =
      (∑ k ∈ A, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u))) +
      (∑ k ∈ B, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u))) := by
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hA_le : ∑ k ∈ A, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u)) ≤ 2 := by
    by_cases hA : A.Nonempty
    · let k₀ := A.min' hA
      have hk₀_mem : k₀ ∈ A := A.min'_mem hA
      have hk₀_le : (1 / 2 : ℝ) ^ k₀ * u ≤ 1 := (Finset.mem_filter.mp hk₀_mem).2
      calc ∑ k ∈ A, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u))
          ≤ ∑ k ∈ A, (1 / 2 : ℝ) ^ (k - k₀) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_ge : k₀ ≤ k := A.min'_le k hk
            have hexp : Real.exp (-((1 / 2 : ℝ) ^ k * u)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ (1 / 2 : ℝ) ^ k * u := by positivity
              linarith
            have hpow : (1 / 2 : ℝ) ^ k * u = ((1 / 2 : ℝ) ^ k₀ * u) * (1 / 2 : ℝ) ^ (k - k₀) := by
              rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hk_ge]
            calc ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u))
                ≤ ((1 / 2 : ℝ) ^ k * u) * 1 := by gcongr
              _ = ((1 / 2 : ℝ) ^ k₀ * u) * (1 / 2 : ℝ) ^ (k - k₀) := by rw [mul_one, hpow]
              _ ≤ 1 * (1 / 2 : ℝ) ^ (k - k₀) := by gcongr
              _ = (1 / 2 : ℝ) ^ (k - k₀) := one_mul _
        _ = ∑ j ∈ A.image (· - k₀), (1 / 2 : ℝ) ^ j := by
            symm
            refine Finset.sum_image fun x hx y hy hxy => ?_
            have hx' : k₀ ≤ x := A.min'_le x hx
            have hy' : k₀ ≤ y := A.min'_le y hy
            omega
        _ ≤ ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            have hkK : k ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
            rw [Finset.mem_range]
            omega
        _ ≤ 2 := sum_half_pow_le_two (K + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
      norm_num
  have hB_le : ∑ k ∈ B, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u)) ≤ 4 := by
    by_cases hB : B.Nonempty
    · let k₁ := B.max' hB
      have hk₁_mem : k₁ ∈ B := B.max'_mem hB
      have hk₁_gt : 1 < (1 / 2 : ℝ) ^ k₁ * u := not_le.mp (Finset.mem_filter.mp hk₁_mem).2
      calc ∑ k ∈ B, ((1 / 2 : ℝ) ^ k * u) * Real.exp (-((1 / 2 : ℝ) ^ k * u))
          ≤ ∑ k ∈ B, 2 * (1 / 2 : ℝ) ^ (k₁ - k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : k ≤ k₁ := B.le_max' k hk
            set t := (1 / 2 : ℝ) ^ k * u
            have ht_pos : 0 < t := by positivity
            have hexp_ge : t ^ 2 / 2 ≤ Real.exp t := by
              have h := Real.sum_le_exp_of_nonneg ht_pos.le 3
              simp [Finset.sum_range_succ, Nat.factorial] at h
              linarith
            have ht_exp : t * Real.exp (-t) ≤ 2 / t := by
              rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos t) ht_pos]
              linarith
            have ht_ge : (2 : ℝ) ^ (k₁ - k) ≤ t := by
              have hpow : t = ((1 / 2 : ℝ) ^ k₁ * u) * (2 : ℝ) ^ (k₁ - k) := by
                have h2 : (1 / 2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₁ - k) = (1 / 2 : ℝ) ^ k := by
                  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
                  field_simp
                  rw [← pow_add, Nat.sub_add_cancel hk_le]
                calc t = (1 / 2 : ℝ) ^ k * u := rfl
                  _ = ((1 / 2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₁ - k)) * u := by rw [h2]
                  _ = ((1 / 2 : ℝ) ^ k₁ * u) * (2 : ℝ) ^ (k₁ - k) := by ring
              calc (2 : ℝ) ^ (k₁ - k) = 1 * (2 : ℝ) ^ (k₁ - k) := (one_mul _).symm
                _ ≤ ((1 / 2 : ℝ) ^ k₁ * u) * (2 : ℝ) ^ (k₁ - k) := by gcongr
                _ = t := hpow.symm
            calc t * Real.exp (-t) ≤ 2 / t := ht_exp
              _ ≤ 2 / (2 : ℝ) ^ (k₁ - k) := by gcongr
              _ = 2 * (1 / 2 : ℝ) ^ (k₁ - k) := by
                  rw [div_eq_mul_inv, one_div, inv_pow]
        _ = 2 * ∑ k ∈ B, (1 / 2 : ℝ) ^ (k₁ - k) := by rw [Finset.mul_sum]
        _ = 2 * ∑ j ∈ B.image (fun k => k₁ - k), (1 / 2 : ℝ) ^ j := by
            congr 1
            symm
            refine Finset.sum_image fun x hx y hy hxy => ?_
            have hx' : x ≤ k₁ := B.le_max' x hx
            have hy' : y ≤ k₁ := B.le_max' y hy
            omega
        _ ≤ 2 * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by norm_num)
            intro j hj
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
            have hk₁K : k₁ ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁_mem).1).2
            rw [Finset.mem_range]
            omega
        _ ≤ 2 * 2 := by gcongr; exact sum_half_pow_le_two (K + 1)
        _ = 4 := by norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty]
      norm_num
  linarith

private lemma not_summable_inv_primes_mod8 :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ p % 8 = 1 then (1 : ℝ) / p else 0) := by
  intro hsum
  let a : ZMod 8 := 1
  have ha : IsUnit a := isUnit_one
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound (q := 8) ha
  have hnonprime := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 8) a
  let S₁ := ∑' p : ℕ, if p.Prime ∧ p % 8 = 1 then (1 : ℝ) / p else 0
  let S₂ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n
  have hbound : ∀ K : ℕ, (K : ℝ) / 4 - |C| ≤ 6 * S₁ + S₂ := by
    intro K
    have hsum_k : ∀ k ∈ Finset.Icc 1 K,
        Summable (fun n : ℕ => (1 / 2 : ℝ) ^ k *
          (ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k))) := by
      intro k _
      have h1lt : (1 : ℝ) < 1 + (1 / 2 : ℝ) ^ k := by
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        linarith
      have hs : Summable (fun n : ℕ =>
          ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k)) := by
        exact LSeries.summable_real_of_abscissaOfAbsConv_lt <|
          (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt <|
            mod_cast h1lt
      exact hs.mul_left _
    have hlhs : (K : ℝ) / 4 - |C| ≤
        ∑ k ∈ Finset.Icc 1 K,
          (1 / 2 : ℝ) ^ k * ∑' n : ℕ,
            ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k) := by
      have h1 : ∀ k ∈ Finset.Icc 1 K,
          (1 / 4 : ℝ) - |C| * (1 / 2 : ℝ) ^ k ≤
          (1 / 2 : ℝ) ^ k * ∑' n : ℕ,
            ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k) := by
        intro k hk
        have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        have hhalf_le : (1 / 2 : ℝ) ^ k ≤ 1 := by
          calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le k)
            _ = 1 := by norm_num
        have hx : 1 + (1 / 2 : ℝ) ^ k ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
        have hCk := hC hx
        have htot : (Nat.totient 8 : ℝ) = 4 := by
          rw [show Nat.totient 8 = 4 by decide]
          norm_num
        rw [htot, add_sub_cancel_left] at hCk
        have hmul := mul_le_mul_of_nonneg_left hCk hhalf_pos.le
        have hsimp : (1 / 2 : ℝ) ^ k * ((4 : ℝ)⁻¹ / (1 / 2 : ℝ) ^ k - C) =
            1 / 4 - C * (1 / 2 : ℝ) ^ k := by
          field_simp
        rw [hsimp] at hmul
        have hCabs : C ≤ |C| := le_abs_self C
        nlinarith
      calc (K : ℝ) / 4 - |C|
          ≤ ∑ k ∈ Finset.Icc 1 K, ((1 / 4 : ℝ) - |C| * (1 / 2 : ℝ) ^ k) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
                show K + 1 - 1 = K by omega, nsmul_eq_mul, ← Finset.mul_sum]
            have hgeom : ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k ≤ 1 := by
              calc ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k
                  = (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
                    rw [Finset.mul_sum]
                    symm
                    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
                    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
                    · intro j₁ _ j₂ _ h; omega
                    · intro k hk; rw [Finset.mem_Icc] at hk
                      exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
                    · intro j _; rw [pow_succ']
                _ ≤ (1 / 2 : ℝ) * 2 := by gcongr; exact sum_half_pow_le_two K
                _ = 1 := by norm_num
            have hC0 : 0 ≤ |C| := abs_nonneg C
            nlinarith
        _ ≤ ∑ k ∈ Finset.Icc 1 K,
              (1 / 2 : ℝ) ^ k * ∑' n : ℕ,
                ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum h1
    have hrhs :
        ∑ k ∈ Finset.Icc 1 K,
          (1 / 2 : ℝ) ^ k * ∑' n : ℕ,
            ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k)
        ≤ 6 * S₁ + S₂ := by
      have hswap :
          ∑ k ∈ Finset.Icc 1 K,
            (1 / 2 : ℝ) ^ k * ∑' n : ℕ,
              ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k) =
          ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 K,
            (1 / 2 : ℝ) ^ k *
              (ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k)) := by
        simp_rw [← tsum_mul_left]
        exact (Summable.tsum_finsetSum hsum_k).symm
      rw [hswap]
      have hmaj : Summable (fun n : ℕ =>
          6 * (if n.Prime ∧ n % 8 = 1 then (1 : ℝ) / n else 0) +
          (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n) :=
        (hsum.mul_left 6).add hnonprime
      have htsum_maj : (∑' n : ℕ,
          (6 * (if n.Prime ∧ n % 8 = 1 then (1 : ℝ) / n else 0) +
           (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n)) =
          6 * S₁ + S₂ := by
        rw [Summable.tsum_add (hsum.mul_left 6) hnonprime, tsum_mul_left]
      rw [← htsum_maj]
      refine Summable.tsum_le_tsum ?_ (summable_sum hsum_k) hmaj
      intro n
      by_cases hnp : n.Prime
      · simp only [hnp, ↓reduceIte, zero_div, add_zero, true_and]
        by_cases h8 : n % 8 = 1
        · simp only [h8, ↓reduceIte]
          have hcast : (n : ZMod 8) = a := by
            change (n : ZMod 8) = (1 : ZMod 8)
            rw [← ZMod.natCast_mod n 8, h8]
            simp
          have hres : ArithmeticFunction.vonMangoldt.residueClass a n = Real.log n := by
            simp [ArithmeticFunction.vonMangoldt.residueClass, hcast,
              ArithmeticFunction.vonMangoldt_apply_prime hnp]
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hnp.pos
          have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hnp.one_lt)
          have hterm : ∀ k ∈ Finset.Icc 1 K,
              (1 / 2 : ℝ) ^ k * (Real.log n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k)) =
              ((1 : ℝ) / n) * (((1 / 2 : ℝ) ^ k * Real.log n) * Real.exp (-((1 / 2 : ℝ) ^ k * Real.log n))) := by
            intro k _
            rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_def_of_pos hn_pos,
                Real.exp_neg, mul_comm (Real.log n) ((1 / 2 : ℝ) ^ k)]
            field_simp
          calc ∑ k ∈ Finset.Icc 1 K,
                (1 / 2 : ℝ) ^ k * (ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k))
              = ∑ k ∈ Finset.Icc 1 K,
                ((1 : ℝ) / n) * (((1 / 2 : ℝ) ^ k * Real.log n) * Real.exp (-((1 / 2 : ℝ) ^ k * Real.log n))) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [hres, hterm k hk]
            _ = ((1 : ℝ) / n) * ∑ k ∈ Finset.Icc 1 K,
                ((1 / 2 : ℝ) ^ k * Real.log n) * Real.exp (-((1 / 2 : ℝ) ^ k * Real.log n)) := by
                rw [← Finset.mul_sum]
            _ ≤ ((1 : ℝ) / n) * 6 := by
                gcongr
                exact sum_dyadic_mul_exp_neg_le (Real.log n) hlog_pos K
            _ = 6 * (1 / n) := by ring
        · simp only [h8, ↓reduceIte, mul_zero]
          have hcast : (n : ZMod 8) ≠ a := by
            intro hc
            apply h8
            have := congrArg ZMod.val hc
            simp only [ZMod.val_natCast, a] at this
            exact this
          have hres : ArithmeticFunction.vonMangoldt.residueClass a n = 0 := by
            simp [ArithmeticFunction.vonMangoldt.residueClass, hcast]
          simp [hres]
      · simp only [hnp, false_and, ↓reduceIte, mul_zero, zero_add]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [ArithmeticFunction.vonMangoldt.residueClass_apply_zero]
        · have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hres_nn : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass a n :=
            ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
          have hstep : ∀ k ∈ Finset.Icc 1 K,
              (1 / 2 : ℝ) ^ k * (ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k)) ≤
              (1 / 2 : ℝ) ^ k * (ArithmeticFunction.vonMangoldt.residueClass a n / n) := by
            intro k _
            gcongr
            calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k) :=
                  Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity])
          calc ∑ k ∈ Finset.Icc 1 K,
                (1 / 2 : ℝ) ^ k * (ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + (1 / 2 : ℝ) ^ k))
              ≤ ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k * (ArithmeticFunction.vonMangoldt.residueClass a n / n) :=
                Finset.sum_le_sum hstep
            _ = (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) * (ArithmeticFunction.vonMangoldt.residueClass a n / n) := by
                rw [← Finset.sum_mul]
            _ ≤ 1 * (ArithmeticFunction.vonMangoldt.residueClass a n / n) := by
                have hgeom : ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k ≤ 1 := by
                  calc ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k
                      = (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
                        rw [Finset.mul_sum]
                        symm
                        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
                        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
                        · intro j₁ _ j₂ _ h; omega
                        · intro k hk; rw [Finset.mem_Icc] at hk
                          exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
                        · intro j _; rw [pow_succ']
                    _ ≤ (1 / 2 : ℝ) * 2 := by gcongr; exact sum_half_pow_le_two K
                    _ = 1 := by norm_num
                gcongr
            _ = ArithmeticFunction.vonMangoldt.residueClass a n / n := one_mul _
    exact hlhs.trans hrhs
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * (6 * S₁ + S₂ + |C|))
  have := hbound K
  linarith

private lemma tendsto_prod_one_sub_inv_primes_mod8 (B : ℕ) :
    Tendsto (fun y : ℕ =>
      ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p))
      atTop (nhds 0) := by
  have hsum_tendsto : Tendsto (fun y : ℕ =>
      ∑ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 : ℝ) / p)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    by_contra h
    push Not at h
    have hle : ∀ y : ℕ, ∑ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 : ℝ) / p ≤ M := by
      intro y
      obtain ⟨y', hy', hlt⟩ := h y
      have hsub : (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1) ⊆
          (Nat.primesLE y').filter (fun p => B < p ∧ p % 8 = 1) := by
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
        exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hlt.le
    apply not_summable_inv_primes_mod8
    let C₀ := ∑ p ∈ Finset.range (B + 1), if p.Prime ∧ p % 8 = 1 then (1 : ℝ) / p else 0
    refine summable_of_sum_range_le (c := C₀ + max M 0) (fun n => by split_ifs <;> positivity) fun N => ?_
    have hsplit : ∑ p ∈ Finset.range N, (if p.Prime ∧ p % 8 = 1 then (1 : ℝ) / p else 0) ≤
        C₀ + ∑ p ∈ (Nat.primesLE N).filter (fun p => B < p ∧ p % 8 = 1), (1 : ℝ) / p := by
      let S₁ := (Finset.range (B + 1)).filter (fun p => p.Prime ∧ p % 8 = 1)
      let S₂ := (Nat.primesLE N).filter (fun p => B < p ∧ p % 8 = 1)
      have hsub : (Finset.range N).filter (fun p => p.Prime ∧ p % 8 = 1) ⊆ S₁ ∪ S₂ := by
        intro p hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Nat.mem_primesLE] at hp ⊢
        by_cases hB : p ≤ B
        · left; exact ⟨by omega, hp.2⟩
        · right; exact ⟨⟨by omega, hp.2.1⟩, by omega, hp.2.2⟩
      rw [← Finset.sum_filter, show C₀ = ∑ p ∈ S₁, (1 : ℝ) / p by rw [Finset.sum_filter]]
      have hunion : ∑ p ∈ S₁ ∪ S₂, (1 : ℝ) / p ≤ (∑ p ∈ S₁, (1 : ℝ) / p) + (∑ p ∈ S₂, (1 : ℝ) / p) := by
        have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun p : ℕ => (1 : ℝ) / p)
        have hinter_nn : 0 ≤ ∑ p ∈ S₁ ∩ S₂, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hunion
    linarith [hle N, le_max_left M 0]
  have hexp_tendsto : Tendsto (fun y : ℕ =>
      Real.exp (- ∑ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 : ℝ) / p))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_tendsto)
  refine squeeze_zero (fun y => ?_) (fun y => ?_) hexp_tendsto
  · refine Finset.prod_nonneg fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have h1 : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp_prime.one_le) (by positivity)
    linarith
  · have hsum_neg : - ∑ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 : ℝ) / p =
        ∑ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), -((1 : ℝ) / p) := by
      rw [Finset.sum_neg_distrib]
    rw [hsum_neg, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
    · have hp_prime : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have h1 : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp_prime.one_le) (by positivity)
      linarith
    · linarith [Real.add_one_le_exp (-((1 : ℝ) / p))]

/-! ### Part 3: Euler product bound ∏_{p ≤ y} (1 - 1/p) ≤ 1 / log(y + 1) -/

private lemma prod_one_sub_inv_le_inv_log (y : ℕ) (hy : 1 ≤ y) :
    ∏ p ∈ Nat.primesLE y, (1 - (1 : ℝ) / p) ≤ 1 / Real.log (y + 1) := by
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE y, (1 - (1 : ℝ) / p) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have : (1 : ℝ) / p < 1 := (div_lt_one (by exact_mod_cast hp_prime.pos)).mpr (by exact_mod_cast hp_prime.one_lt)
    linarith
  have hlog_pos : 0 < Real.log (y + 1 : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  rw [le_div_iff₀ hlog_pos, mul_comm, ← le_div_iff₀ hprod_pos, one_div, ← Finset.prod_inv_distrib]
  have hharm : Real.log (y + 1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic y
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  refine hharm.trans ?_
  have hgeom : ∏ p ∈ Nat.primesLE y, ∑ k ∈ Finset.range (y + 1), ((1 : ℝ) / p) ^ k ≤
      ∏ p ∈ Nat.primesLE y, (1 - (1 : ℝ) / p)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlt1 : (1 : ℝ) / p < 1 := (div_lt_one (by exact_mod_cast hp_prime.pos)).mpr (by exact_mod_cast hp_prime.one_lt)
    rw [← tsum_geometric_of_lt_one (by positivity) hlt1]
    exact Summable.sum_le_tsum _ (fun _ _ => by positivity) (summable_geometric_of_lt_one (by positivity) hlt1)
  refine le_trans ?_ hgeom
  rw [Finset.prod_sum]
  let φ : ℕ → ∀ p ∈ Nat.primesLE y, ℕ := fun n p _ => n.factorization p
  have hφ_mem : ∀ n ∈ Finset.Icc 1 y, φ n ∈ (Nat.primesLE y).pi (fun _ => Finset.range (y + 1)) := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    dsimp only [φ]
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hny : n ≤ y := (Finset.mem_Icc.mp hn).2
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hpow : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have h2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    have h2p : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp_prime.two_le _
    omega
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 y : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hn₁_pos : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp hn₁).1; omega
    have hn₂_pos : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp hn₂).1; omega
    have hfac : n₁.factorization = n₂.factorization := by
      ext p
      by_cases hp : p ∈ Nat.primesLE y
      · exact congrFun (congrFun heq p) hp
      · have h1 : n₁.factorization p = 0 := by
          by_contra h0
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0)
          have hp_le : p ≤ n₁ := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0))
          have hny : n₁ ≤ y := (Finset.mem_Icc.mp hn₁).2
          exact hp (Nat.mem_primesLE.mpr ⟨by omega, hp_pr⟩)
        have h2 : n₂.factorization p = 0 := by
          by_contra h0
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0)
          have hp_le : p ≤ n₂ := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0))
          have hny : n₂ ≤ y := (Finset.mem_Icc.mp hn₂).2
          exact hp (Nat.mem_primesLE.mpr ⟨by omega, hp_pr⟩)
        rw [h1, h2]
    rw [← Nat.prod_factorization_pow_eq_self hn₁_pos, ← Nat.prod_factorization_pow_eq_self hn₂_pos, hfac]
  have hφ_val : ∀ n ∈ Finset.Icc 1 y,
      (n : ℝ)⁻¹ = ∏ p ∈ (Nat.primesLE y).attach, ((1 : ℝ) / p.1) ^ (φ n p.1 p.2) := by
    intro n hn
    have hn_pos : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hny : n ≤ y := (Finset.mem_Icc.mp hn).2
    have hprod_eq : ∏ p ∈ Nat.primesLE y, p ^ (n.factorization p) = n := by
      have hsub : n.factorization.support ⊆ Nat.primesLE y := by
        intro p hp
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_le : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.mem_primesLE.mpr ⟨by omega, hp_pr⟩
      rw [← Finset.prod_subset hsub (fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      exact Nat.prod_factorization_pow_eq_self hn_pos
    calc (n : ℝ)⁻¹
        = ((∏ p ∈ Nat.primesLE y, p ^ (n.factorization p) : ℕ) : ℝ)⁻¹ := by rw [hprod_eq]
      _ = ∏ p ∈ Nat.primesLE y, ((p : ℝ) ^ (n.factorization p))⁻¹ := by
          push_cast
          rw [Finset.prod_inv_distrib]
      _ = ∏ p ∈ Nat.primesLE y, ((1 : ℝ) / p) ^ (n.factorization p) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [one_div, inv_pow]
      _ = ∏ p ∈ (Nat.primesLE y).attach, ((1 : ℝ) / p.1) ^ (φ n p.1 p.2) := by
          rw [← Finset.prod_attach (Nat.primesLE y) (fun p => ((1 : ℝ) / p) ^ (n.factorization p))]
  calc ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹
      = ∑ n ∈ Finset.Icc 1 y, ∏ p ∈ (Nat.primesLE y).attach, ((1 : ℝ) / p.1) ^ (φ n p.1 p.2) :=
        Finset.sum_congr rfl hφ_val
    _ = ∑ f ∈ (Finset.Icc 1 y).image φ, ∏ p ∈ (Nat.primesLE y).attach, ((1 : ℝ) / p.1) ^ (f p.1 p.2) := by
        symm
        exact Finset.sum_image hφ_inj
    _ ≤ ∑ f ∈ (Nat.primesLE y).pi (fun _ => Finset.range (y + 1)),
          ∏ p ∈ (Nat.primesLE y).attach, ((1 : ℝ) / p.1) ^ (f p.1 p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        intro f hf
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
        exact hφ_mem n hn

/-! ### Part 4: Greedy Erdős–Rankin sieve and iterated CRT -/

private lemma erdos_rankin_greedy_sieve (S P : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ p ∈ P, 0 < m p) :
    ∃ a : ℕ → ℕ,
      ((S.filter (fun l => ∀ p ∈ P, ¬ l ≡ a p [MOD m p])).card : ℝ) ≤
        (S.card : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / m p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | insert p P hpP ih =>
    have hmP : ∀ q ∈ P, 0 < m q := fun q hq => hm q (Finset.mem_insert_of_mem hq)
    have hmp : 0 < m p := hm p (Finset.mem_insert_self p P)
    obtain ⟨a₀, ha₀⟩ := ih hmP
    let U := S.filter (fun l => ∀ q ∈ P, ¬ l ≡ a₀ q [MOD m q])
    have hsum_part : ∑ r ∈ Finset.range (m p), (U.filter (fun l => l % m p = r)).card = U.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext l
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hl, _⟩; exact hl
        · intro hl; exact ⟨l % m p, Nat.mod_lt l hmp, hl, rfl⟩
      · intro r₁ _ r₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl₁ hl₂
        exact hne ((Finset.mem_filter.mp hl₁).2.symm.trans (Finset.mem_filter.mp hl₂).2)
    have hne_range : (Finset.range (m p)).Nonempty := Finset.nonempty_range_iff.mpr hmp.ne'
    obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
      Finset.exists_max_image (Finset.range (m p)) (fun r => (U.filter (fun l => l % m p = r)).card) hne_range
    have hr₀_ge : U.card ≤ m p * (U.filter (fun l => l % m p = r₀)).card := by
      calc U.card = ∑ r ∈ Finset.range (m p), (U.filter (fun l => l % m p = r)).card := hsum_part.symm
        _ ≤ ∑ _r ∈ Finset.range (m p), (U.filter (fun l => l % m p = r₀)).card :=
            Finset.sum_le_sum fun r hr => hr₀_max r hr
        _ = m p * (U.filter (fun l => l % m p = r₀)).card := by simp
    let a : ℕ → ℕ := Function.update a₀ p r₀
    refine ⟨a, ?_⟩
    have hU_eq : S.filter (fun l => ∀ q ∈ insert p P, ¬ l ≡ a q [MOD m q]) =
        U.filter (fun l => ¬ l % m p = r₀) := by
      ext l
      simp only [U, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, a]
      have hr₀_lt : r₀ < m p := Finset.mem_range.mp hr₀_mem
      have hmod_iff : l ≡ Function.update a₀ p r₀ p [MOD m p] ↔ l % m p = r₀ := by
        rw [Function.update_self, Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt]
      have hrest : (∀ q ∈ P, ¬ l ≡ Function.update a₀ p r₀ q [MOD m q]) ↔
          (∀ q ∈ P, ¬ l ≡ a₀ q [MOD m q]) := by
        refine forall₂_congr fun q hq => ?_
        have hqp : q ≠ p := fun h => hpP (h ▸ hq)
        rw [Function.update_of_ne hqp]
      rw [hmod_iff, hrest]
      tauto
    rw [hU_eq, Finset.prod_insert hpP]
    have hcard_add : (U.filter (fun l => l % m p = r₀)).card +
        (U.filter (fun l => ¬ l % m p = r₀)).card = U.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not U U (fun l => l % m p = r₀))]
      congr 1
      exact Finset.filter_union_filter_not_eq (fun l => l % m p = r₀) U
    have hmp_pos : (0 : ℝ) < m p := by exact_mod_cast hmp
    have hcard_le : ((U.filter (fun l => ¬ l % m p = r₀)).card : ℝ) ≤
        (U.card : ℝ) * (1 - (1 : ℝ) / m p) := by
      have h1 : (U.card : ℝ) ≤ (m p : ℝ) * ((U.filter (fun l => l % m p = r₀)).card : ℝ) := by
        exact_mod_cast hr₀_ge
      have h2 : ((U.filter (fun l => l % m p = r₀)).card : ℝ) +
          ((U.filter (fun l => ¬ l % m p = r₀)).card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hcard_add
      have h3 : (U.card : ℝ) / (m p : ℝ) ≤ ((U.filter (fun l => l % m p = r₀)).card : ℝ) :=
        (div_le_iff₀ hmp_pos).mpr (by linarith)
      have h4 : (U.card : ℝ) * (1 - (1 : ℝ) / m p) = (U.card : ℝ) - (U.card : ℝ) / (m p : ℝ) := by
        ring
      linarith
    have h1sub_nn : 0 ≤ 1 - (1 : ℝ) / m p := by
      have : (1 : ℝ) / m p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hmp) hmp_pos.le
      linarith
    calc ((U.filter (fun l => ¬ l % m p = r₀)).card : ℝ)
        ≤ (U.card : ℝ) * (1 - (1 : ℝ) / m p) := hcard_le
      _ ≤ ((S.card : ℝ) * ∏ q ∈ P, (1 - (1 : ℝ) / m q)) * (1 - (1 : ℝ) / m p) := by
          exact mul_le_mul_of_nonneg_right ha₀ h1sub_nn
      _ = (S.card : ℝ) * ((1 - (1 : ℝ) / m p) * ∏ q ∈ P, (1 - (1 : ℝ) / m q)) := by ring

private lemma exists_modEq_finset (S : Finset ℕ) (m r : ℕ → ℕ)
    (hm_pos : ∀ a ∈ S, 0 < m a)
    (hcop : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (m a) (m b)) :
    ∃ x : ℕ, x < ∏ a ∈ S, m a ∧ ∀ a ∈ S, x ≡ r a [MOD m a] := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | insert a s has ih =>
    have hm_s : ∀ b ∈ s, 0 < m b := fun b hb => hm_pos b (Finset.mem_insert_of_mem hb)
    have hcop_s : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Nat.Coprime (m b) (m c) :=
      fun b hb c hc hbc => hcop b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
    obtain ⟨x₀, _, hx₀⟩ := ih hm_s hcop_s
    have hcop_a : Nat.Coprime (m a) (∏ b ∈ s, m b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => has (h ▸ hb))
    let res := Nat.chineseRemainder hcop_a (r a) x₀
    let M := m a * ∏ b ∈ s, m b
    have hM_pos : 0 < M :=
      Nat.mul_pos (hm_pos a (Finset.mem_insert_self a s)) (Finset.prod_pos hm_s)
    refine ⟨res.val % M, ?_, ?_⟩
    · rw [Finset.prod_insert has]
      exact Nat.mod_lt _ hM_pos
    · intro b hb
      rw [Finset.mem_insert] at hb
      rcases hb with hba | hbs
      · rw [hba]
        have h1 : res.val % M ≡ res.val [MOD m a] :=
          (Nat.mod_modEq res.val M).of_dvd (dvd_mul_right (m a) _)
        exact h1.trans res.property.1
      · have hdvd : m b ∣ M := (Finset.dvd_prod_of_mem m hbs).trans (dvd_mul_left _ _)
        have h1 : res.val % M ≡ res.val [MOD m b] := (Nat.mod_modEq res.val M).of_dvd hdvd
        have h2 : res.val ≡ x₀ [MOD m b] := res.property.2.of_dvd (Finset.dvd_prod_of_mem m hbs)
        exact (h1.trans h2).trans (hx₀ b hbs)

/-! ### Part 5: Asymptotic comparison of uncovered exponents vs primes in (y, 8y] -/

private lemma card_primes_Ioc_ge :
    ∀ᶠ y : ℕ in atTop,
      (y : ℝ) / Real.log (y + 1) ≤ (((Nat.primesLE (8 * y)).filter (fun p => y < p)).card : ℝ) := by
  have h1 : Tendsto (fun y : ℕ =>
      (((8 * y : ℕ) : ℝ) * Real.log 2 - Real.log ((8 * y : ℕ) + 1)) / Real.log (8 * y : ℕ) *
        (Real.log (y + 1) / y)) atTop (nhds (8 * Real.log 2)) := by
    have hlog_ratio : Tendsto (fun y : ℕ => Real.log ((y : ℝ) + 1) / Real.log (8 * (y : ℝ))) atTop (nhds 1) := by
      have hsub : Tendsto (fun y : ℕ => (Real.log ((y : ℝ) + 1) - Real.log (8 * (y : ℝ))) / Real.log (8 * (y : ℝ)))
          atTop (nhds 0) := by
        have hnum : Tendsto (fun y : ℕ => Real.log (((y : ℝ) + 1) / (8 * (y : ℝ)))) atTop (nhds (Real.log (1 / 8))) := by
          refine (Real.continuousAt_log (by norm_num)).tendsto.comp ?_
          have hdiv : Tendsto (fun y : ℕ => (1 : ℝ) / 8 + (1 : ℝ) / (8 * y)) atTop (nhds (1 / 8 + 0)) := by
            refine tendsto_const_nhds.add ?_
            exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
          rw [add_zero] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          have hy' : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
          field_simp
        have hden : Tendsto (fun y : ℕ => Real.log (8 * (y : ℝ))) atTop atTop :=
          Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
        refine (hnum.div_atTop hden).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with y hy
        have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
        rw [Real.log_div (by positivity) (by positivity)]
      have hadd := hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with y hy
      have hlog_ne : Real.log (8 * (y : ℝ)) ≠ 0 := by
        apply ne_of_gt
        apply Real.log_pos
        have : (1 : ℝ) < y := by exact_mod_cast hy
        linarith
      rw [div_add_one hlog_ne, sub_add_cancel]
    have hsmall : Tendsto (fun y : ℕ =>
        Real.log (8 * (y : ℝ) + 1) / Real.log (8 * (y : ℝ)) * (Real.log ((y : ℝ) + 1) / y))
        atTop (nhds 0) := by
      have hlog8 : Tendsto (fun y : ℕ => Real.log (8 * (y : ℝ) + 1) / Real.log (8 * (y : ℝ))) atTop (nhds 1) := by
        have hsub : Tendsto (fun y : ℕ => (Real.log (8 * (y : ℝ) + 1) - Real.log (8 * (y : ℝ))) / Real.log (8 * (y : ℝ)))
            atTop (nhds 0) := by
          have hnum : Tendsto (fun y : ℕ => Real.log ((8 * (y : ℝ) + 1) / (8 * (y : ℝ)))) atTop (nhds (Real.log 1)) := by
            refine (Real.continuousAt_log (by norm_num)).tendsto.comp ?_
            have hdiv : Tendsto (fun y : ℕ => (1 : ℝ) + (1 : ℝ) / (8 * y)) atTop (nhds (1 + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
            rw [add_zero] at hdiv
            refine hdiv.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with y hy
            have hy' : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
            field_simp
          have hden : Tendsto (fun y : ℕ => Real.log (8 * (y : ℝ))) atTop atTop :=
            Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
          refine (hnum.div_atTop hden).congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
          rw [Real.log_div (by positivity) (by positivity)]
        have hadd := hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
        rw [zero_add] at hadd
        refine hadd.congr' ?_
        filter_upwards [eventually_gt_atTop 1] with y hy
        have hlog_ne : Real.log (8 * (y : ℝ)) ≠ 0 := by
          apply ne_of_gt
          apply Real.log_pos
          have : (1 : ℝ) < y := by exact_mod_cast hy
          linarith
        field_simp
        ring
      have hlogy : Tendsto (fun y : ℕ => Real.log ((y : ℝ) + 1) / y) atTop (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
          simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
        have h1' : Tendsto (fun y : ℕ => Real.log ((y : ℝ) + 1) / ((y : ℝ) + 1)) atTop (nhds 0) :=
          h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2' : Tendsto (fun y : ℕ => ((y : ℝ) + 1) / y) atTop (nhds 1) := by
          have hdiv : Tendsto (fun y : ℕ => (1 : ℝ) + 1 / (y : ℝ)) atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          have hy' : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
          field_simp
        have hmul := h1'.mul h2'
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with y hy
        have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      simpa using hlog8.mul hlogy
    have hmain := (hlog_ratio.const_mul (8 * Real.log 2)).sub hsmall
    rw [mul_one, sub_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hy' : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    push_cast
    field_simp
  have h2 : Tendsto (fun y : ℕ =>
      (Real.log 4 * y / Real.log √y + √y) * (Real.log (y + 1) / y)) atTop (nhds (4 * Real.log 2)) := by
    have hlog_ratio : Tendsto (fun y : ℕ => Real.log ((y : ℝ) + 1) / Real.log (y : ℝ)) atTop (nhds 1) := by
      have hsub : Tendsto (fun y : ℕ => (Real.log ((y : ℝ) + 1) - Real.log (y : ℝ)) / Real.log (y : ℝ))
          atTop (nhds 0) := by
        have hnum : Tendsto (fun y : ℕ => Real.log (((y : ℝ) + 1) / (y : ℝ))) atTop (nhds (Real.log 1)) := by
          refine (Real.continuousAt_log (by norm_num)).tendsto.comp ?_
          have hdiv : Tendsto (fun y : ℕ => (1 : ℝ) + 1 / (y : ℝ)) atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          have hy' : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
          field_simp
        have hden : Tendsto (fun y : ℕ => Real.log (y : ℝ)) atTop atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        refine (hnum.div_atTop hden).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with y hy
        have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
        rw [Real.log_div (by positivity) hy'.ne']
      have hadd := hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with y hy
      have hlog_ne : Real.log (y : ℝ) ≠ 0 := by
        apply ne_of_gt; apply Real.log_pos; exact_mod_cast hy
      field_simp
      ring
    have hsqrt : Tendsto (fun y : ℕ => √(y : ℝ) * (Real.log ((y : ℝ) + 1) / y)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h1' : Tendsto (fun y : ℕ => Real.log ((y : ℝ) + 1) / ((y : ℝ) + 1) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
        h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2' : Tendsto (fun y : ℕ => √(((y : ℝ) + 1) / y)) atTop (nhds 1) := by
        have hdiv : Tendsto (fun y : ℕ => (1 : ℝ) + 1 / (y : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at hdiv
        have hdiv' : Tendsto (fun y : ℕ => ((y : ℝ) + 1) / y) atTop (nhds 1) := by
          refine hdiv.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          have hy' : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
          field_simp
        have h := (Real.continuous_sqrt.tendsto 1).comp hdiv'
        rw [Real.sqrt_one] at h
        exact h
      have hmul := h1'.mul h2'
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity)]
      have hsy : √(y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy').ne'
      have hsy1 : √((y : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
      rw [Real.sq_sqrt hy'.le, mul_comm]
    have hmain := (hlog_ratio.const_mul (4 * Real.log 2)).add hsqrt
    rw [mul_one, add_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with y hy
    have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4, Real.log_sqrt hy'.le]
    have hlog_ne : Real.log (y : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hy)).ne'
    field_simp
    ring
  have hdiff := h1.sub h2
  have h4log2 : (1 : ℝ) < 8 * Real.log 2 - 4 * Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  filter_upwards [eventually_gt_atTop 1, hdiff.eventually (Ioi_mem_nhds h4log2)] with y hy hgt
  have hcard_eq : (((Nat.primesLE (8 * y)).filter (fun p => y < p)).card : ℝ) =
      ((8 * y).primeCounting : ℝ) - (y.primeCounting : ℝ) := by
    have hsub : Nat.primesLE y ⊆ Nat.primesLE (8 * y) := by
      intro p hp
      simp only [Nat.mem_primesLE] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hfilt : (Nat.primesLE (8 * y)).filter (fun p => y < p) =
        Nat.primesLE (8 * y) \ Nat.primesLE y := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      by_cases hp : p.Prime
      · simp [hp]
      · simp [hp]
    have hpc : ∀ n : ℕ, n.primeCounting = (Nat.primesLE n).card := by
      intro n
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rfl
    rw [hfilt, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hpc, hpc]
  rw [hcard_eq]
  have hpi8 := Chebyshev.pi_ge (8 * y)
  have hpiy := Chebyshev.pi_le_log4_mul_div (x := (y : ℝ)) (by exact_mod_cast hy)
  rw [Nat.floor_natCast] at hpiy
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
  have hratio_pos : 0 < Real.log ((y : ℝ) + 1) / y := div_pos hlog_pos hy_pos
  have hsub_le :
      (((8 * y : ℕ) : ℝ) * Real.log 2 - Real.log ((8 * y : ℕ) + 1)) / Real.log (8 * y : ℕ) -
      (Real.log 4 * y / Real.log √y + √y) ≤
      ((8 * y).primeCounting : ℝ) - (y.primeCounting : ℝ) := by linarith
  have hmul : 1 < (((8 * y).primeCounting : ℝ) - (y.primeCounting : ℝ)) * (Real.log ((y : ℝ) + 1) / y) := by
    calc (1 : ℝ) < (((8 * y : ℕ) : ℝ) * Real.log 2 - Real.log ((8 * y : ℕ) + 1)) / Real.log (8 * y : ℕ) *
            (Real.log (y + 1) / y) -
          (Real.log 4 * y / Real.log √y + √y) * (Real.log (y + 1) / y) := hgt
      _ = ((((8 * y : ℕ) : ℝ) * Real.log 2 - Real.log ((8 * y : ℕ) + 1)) / Real.log (8 * y : ℕ) -
            (Real.log 4 * y / Real.log √y + √y)) * (Real.log (y + 1) / y) := by ring
      _ ≤ (((8 * y).primeCounting : ℝ) - (y.primeCounting : ℝ)) * (Real.log (y + 1) / y) :=
          mul_le_mul_of_nonneg_right hsub_le hratio_pos.le
  rw [div_le_iff₀ hlog_pos]
  have hmul2 := mul_lt_mul_of_pos_right hmul hy_pos
  rw [one_mul, mul_assoc, div_mul_cancel₀ _ hy_pos.ne'] at hmul2
  exact hmul2.le

/-! ### Part 6: Main Theorem (Granville–Soundararajan 1998, Theorem 1) -/

theorem erdos_11.variants.granville_soundararajan
    (H : ∀ n : ℕ, Odd n → 1 < n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l) :
    {p : ℕ | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S_fin : Finset ℕ := hfin.toFinset
  let B : ℕ := max 2 (S_fin.sup id)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hWief : ∀ p : ℕ, p.Prime → B < p → 2 ^ p ≡ 2 [MOD p ^ 2] := by
    intro p hp hpB
    by_contra hnw
    have hmem : p ∈ S_fin := hfin.mem_toFinset.mpr ⟨hp, hnw⟩
    have hle : p ≤ S_fin.sup id := Finset.le_sup (f := id) hmem
    have : p ≤ B := hle.trans (le_max_right _ _)
    omega
  let cB : ℝ := ∏ p ∈ Nat.primesLE B, (1 - (1 : ℝ) / p)
  have hcB_pos : 0 < cB := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have : (1 : ℝ) / p < 1 := (div_lt_one (by exact_mod_cast hp_pr.pos)).mpr (by exact_mod_cast hp_pr.one_lt)
    linarith
  have hprod_bound : ∀ y : ℕ, B ≤ y →
      ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / ord2 p) ≤
        (1 / (cB * Real.log (y + 1))) *
        ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p) := by
    intro y hyB
    have hsplit_le :
        ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / ord2 p) ≤
        (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / p)) *
        (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p)) := by
      have hfactor :
          (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / p)) *
          (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p)) =
          ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p),
            (if p % 8 = 1 then (1 - (1 : ℝ) / p) ^ 2 else (1 - (1 : ℝ) / p)) := by
        have hfilt : (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1) =
            ((Nat.primesLE y).filter (fun p => B < p)).filter (fun p => p % 8 = 1) := by
          ext p; simp [and_assoc]
        rw [hfilt, ← Finset.prod_filter_mul_prod_filter_not ((Nat.primesLE y).filter (fun p => B < p)) (fun p => p % 8 = 1)]
        conv_rhs =>
          rw [← Finset.prod_filter_mul_prod_filter_not ((Nat.primesLE y).filter (fun p => B < p)) (fun p => p % 8 = 1)]
        have h1 : ∏ p ∈ ((Nat.primesLE y).filter (fun p => B < p)).filter (fun p => p % 8 = 1),
              (if p % 8 = 1 then (1 - (1 : ℝ) / p) ^ 2 else 1 - (1 : ℝ) / p) =
            (∏ p ∈ ((Nat.primesLE y).filter (fun p => B < p)).filter (fun p => p % 8 = 1), (1 - (1 : ℝ) / p)) *
            (∏ p ∈ ((Nat.primesLE y).filter (fun p => B < p)).filter (fun p => p % 8 = 1), (1 - (1 : ℝ) / p)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [ite_eq_left (Finset.mem_filter.mp hp).2, sq]
        have h2 : ∏ p ∈ ((Nat.primesLE y).filter (fun p => B < p)).filter (fun p => ¬ p % 8 = 1),
              (if p % 8 = 1 then (1 - (1 : ℝ) / p) ^ 2 else 1 - (1 : ℝ) / p) =
            ∏ p ∈ ((Nat.primesLE y).filter (fun p => B < p)).filter (fun p => ¬ p % 8 = 1), (1 - (1 : ℝ) / p) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [ite_eq_right (Finset.mem_filter.mp hp).2]
        rw [h1, h2]
        ring
      rw [hfactor]
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
        have hpB : B < p := (Finset.mem_filter.mp hp).2
        have hp2 : p ≠ 2 := by omega
        have hord := (ord2_pos_and_le hp_pr hp2 (hWief p hp_pr hpB)).1
        have : (1 : ℝ) / ord2 p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hord) (by positivity)
        linarith
      · have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
        have hpB : B < p := (Finset.mem_filter.mp hp).2
        have hp2 : p ≠ 2 := by omega
        have hw := hWief p hp_pr hpB
        have ⟨hord_pos, hord_le⟩ := ord2_pos_and_le hp_pr hp2 hw
        split_ifs with h8
        · have hhalf := ord2_le_half_of_mod8 hp_pr hp2 hw h8
          have h2ord : 2 * ord2 p ≤ p := by omega
          have hinv : (2 : ℝ) / p ≤ 1 / ord2 p := by
            rw [div_le_div_iff₀ (by exact_mod_cast hp_pr.pos) (by exact_mod_cast hord_pos)]
            have : (2 : ℝ) * ord2 p ≤ p := by exact_mod_cast h2ord
            linarith
          have hsq : (1 - (1 : ℝ) / p) ^ 2 = 1 - 2 / p + (1 / p) ^ 2 := by ring
          have hpos2 : (0 : ℝ) ≤ (1 / p) ^ 2 := by positivity
          linarith
        · have hord_le_p : (ord2 p : ℝ) ≤ p := by exact_mod_cast (hord_le.trans (Nat.sub_le p 1))
          have hinv : (1 : ℝ) / p ≤ 1 / ord2 p :=
            one_div_le_one_div_of_le (by exact_mod_cast hord_pos) hord_le_p
          linarith
    have htail : ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / p) ≤
        1 / (cB * Real.log (y + 1)) := by
      have hdisj : cB * ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / p) =
          ∏ p ∈ Nat.primesLE y, (1 - (1 : ℝ) / p) := by
        have hle_eq : Nat.primesLE B = (Nat.primesLE y).filter (fun p => ¬ B < p) := by
          ext p
          simp only [Nat.mem_primesLE, Finset.mem_filter]
          by_cases hp : p.Prime
          · simp [hp]; omega
          · simp [hp]
        rw [show cB = ∏ p ∈ (Nat.primesLE y).filter (fun p => ¬ B < p), (1 - (1 : ℝ) / p) by
          rw [← hle_eq]]
        rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
      have hlog_bound := prod_one_sub_inv_le_inv_log y (by omega)
      have hlog_pos : 0 < Real.log (y + 1 : ℝ) := by
        apply Real.log_pos
        have h2y : (2 : ℝ) ≤ y := by exact_mod_cast (hB2.trans hyB)
        linarith
      rw [le_div_iff₀ (mul_pos hcB_pos hlog_pos)]
      calc (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / p)) * (cB * Real.log (y + 1))
          = (cB * ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / p)) * Real.log (y + 1) := by ring
        _ = (∏ p ∈ Nat.primesLE y, (1 - (1 : ℝ) / p)) * Real.log (y + 1) := by rw [hdisj]
        _ ≤ (1 / Real.log (y + 1)) * Real.log (y + 1) := mul_le_mul_of_nonneg_right hlog_bound hlog_pos.le
        _ = 1 := div_mul_cancel₀ 1 hlog_pos.ne'
    calc ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / ord2 p)
        ≤ (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p), (1 - (1 : ℝ) / p)) *
          (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p)) := hsplit_le
      _ ≤ (1 / (cB * Real.log (y + 1))) *
          ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p) := by
          refine mul_le_mul_of_nonneg_right htail (Finset.prod_nonneg fun p hp => ?_)
          have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
          have : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp_pr.one_le) (by positivity)
          linarith
  have hev_small : ∀ᶠ y : ℕ in atTop,
      (35 / cB) * (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p)) < 1 := by
    have h0 := (tendsto_prod_one_sub_inv_primes_mod8 B).const_mul (35 / cB)
    rw [mul_zero] at h0
    exact h0.eventually (Iio_mem_nhds zero_lt_one)
  have hev_all : ∀ᶠ y : ℕ in atTop,
      B < y ∧
      (y : ℝ) / Real.log (y + 1) ≤ (((Nat.primesLE (8 * y)).filter (fun p => y < p)).card : ℝ) ∧
      (35 / cB) * (∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p)) < 1 :=
    (eventually_gt_atTop B).and (card_primes_Ioc_ge.and hev_small)
  obtain ⟨y, hyB, hQ_ge, hsmall⟩ := hev_all.exists
  have hy2 : 2 ≤ y := by omega
  let P₁ : Finset ℕ := (Nat.primesLE y).filter (fun p => B < p)
  let Q : Finset ℕ := (Nat.primesLE (8 * y)).filter (fun p => y < p)
  let R : ℕ := 32 * y + 3
  have hord_pos : ∀ p ∈ P₁, 0 < ord2 p := by
    intro p hp
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hpB : B < p := (Finset.mem_filter.mp hp).2
    exact (ord2_pos_and_le hp_pr (by omega) (hWief p hp_pr hpB)).1
  obtain ⟨a, ha⟩ := erdos_rankin_greedy_sieve (Finset.range R) P₁ ord2 hord_pos
  let U : Finset ℕ := (Finset.range R).filter (fun l => ∀ p ∈ P₁, ¬ l ≡ a p [MOD ord2 p])
  have hU_le_Q : U.card ≤ Q.card := by
    have hreal : (U.card : ℝ) ≤ (Q.card : ℝ) := by
      have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
      have hR_le : (R : ℝ) ≤ 35 * y := by
        have : (2 : ℝ) ≤ y := by exact_mod_cast hy2
        have hR : (R : ℝ) = 32 * y + 3 := by push_cast [R]; ring
        linarith
      calc (U.card : ℝ)
          ≤ ((Finset.range R).card : ℝ) * ∏ p ∈ P₁, (1 - (1 : ℝ) / ord2 p) := ha
        _ = (R : ℝ) * ∏ p ∈ P₁, (1 - (1 : ℝ) / ord2 p) := by rw [Finset.card_range]
        _ ≤ (35 * y) * ((1 / (cB * Real.log (y + 1))) *
              ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p)) := by
            refine mul_le_mul hR_le (hprod_bound y hyB.le) ?_ (by positivity)
            refine Finset.prod_nonneg fun p hp => ?_
            have h1 : (1 : ℝ) / ord2 p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hord_pos p hp) (by positivity)
            linarith
        _ = ((35 / cB) * ∏ p ∈ (Nat.primesLE y).filter (fun p => B < p ∧ p % 8 = 1), (1 - (1 : ℝ) / p)) *
              ((y : ℝ) / Real.log (y + 1)) := by ring
        _ ≤ 1 * ((y : ℝ) / Real.log (y + 1)) :=
            mul_le_mul_of_nonneg_right hsmall.le (div_nonneg hy_pos.le hlog_pos.le)
        _ = (y : ℝ) / Real.log (y + 1) := one_mul _
        _ ≤ (Q.card : ℝ) := hQ_ge
    exact_mod_cast hreal
  have hU_le_Q' : Fintype.card U ≤ Fintype.card Q := by simpa using hU_le_Q
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hU_le_Q'
  let Q_used : Finset ℕ := U.attach.image (fun e => (f e).1)
  have hQ_used_sub : Q_used ⊆ Q := by
    intro q hq
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
    exact (f e).2
  let M_set : Finset ℕ := insert 2 (P₁ ∪ Q_used)
  let mod_fn : ℕ → ℕ := fun p => if p = 2 then 2 else p ^ 2
  let target_fn : ℕ → ℕ := fun p =>
    if p = 2 then 1
    else if p ∈ P₁ then 2 ^ (a p)
    else if hq : ∃ e : U, (f e).1 = p then 2 ^ (Classical.choose hq).1
    else 0
  have hM_primes : ∀ p ∈ M_set, p.Prime := by
    intro p hp
    simp only [M_set, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | hp₁ | hq
    · exact Nat.prime_two
    · exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₁).1).2
    · exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp (hQ_used_sub hq)).1).2
  have hmod_pos : ∀ p ∈ M_set, 0 < mod_fn p := by
    intro p hp
    dsimp only [mod_fn]
    split_ifs
    · norm_num
    · exact pow_pos (hM_primes p hp).pos 2
  have hmod_cop : ∀ p ∈ M_set, ∀ q ∈ M_set, p ≠ q → Nat.Coprime (mod_fn p) (mod_fn q) := by
    intro p hp q hq hpq
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes (hM_primes p hp) (hM_primes q hq)).mpr hpq
    dsimp only [mod_fn]
    split_ifs with hp2 hq2 hq2'
    · exact absurd (hp2.trans hq2.symm) hpq
    · subst hp2; exact hcop_pq.pow_right 2
    · subst hq2'; exact hcop_pq.pow_left 2
    · exact (hcop_pq.pow_left 2).pow_right 2
  obtain ⟨n₀, hn₀_lt, hn₀_mod⟩ := exists_modEq_finset M_set mod_fn target_fn hmod_pos hmod_cop
  let M_prod : ℕ := ∏ p ∈ M_set, mod_fn p
  have hM_prod_le : M_prod ≤ 2 ^ (32 * y + 1) := by
    have h2_notin : 2 ∉ P₁ ∪ Q_used := by
      simp only [Finset.mem_union, P₁, Q_used, Finset.mem_filter]
      rintro (⟨_, hB⟩ | hq)
      · omega
      · have := (Finset.mem_filter.mp (hQ_used_sub hq)).2; omega
    have hsub_prim : P₁ ∪ Q_used ⊆ Nat.primesLE (8 * y) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp₁ | hq
      · have h := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₁).1
        exact Nat.mem_primesLE.mpr ⟨by omega, h.2⟩
      · exact (Finset.mem_filter.mp (hQ_used_sub hq)).1
    have hprod_eq : M_prod = 2 * (∏ p ∈ P₁ ∪ Q_used, p) ^ 2 := by
      dsimp only [M_prod, M_set]
      rw [Finset.prod_insert h2_notin]
      have hmod2 : mod_fn 2 = 2 := by simp [mod_fn]
      rw [hmod2, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : p ≠ 2 := fun h => h2_notin (h ▸ hp)
      simp [mod_fn, hp2]
    have hprod_le : ∏ p ∈ P₁ ∪ Q_used, p ≤ primorial (8 * y) := by
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub_prim (fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_le)
    have hprim4 : primorial (8 * y) ≤ 4 ^ (8 * y) := primorial_le_four_pow (8 * y)
    calc M_prod = 2 * (∏ p ∈ P₁ ∪ Q_used, p) ^ 2 := hprod_eq
      _ ≤ 2 * (4 ^ (8 * y)) ^ 2 := by gcongr; exact hprod_le.trans hprim4
      _ = 2 ^ (32 * y + 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_succ']
          congr 1
          ring
  let n : ℕ := n₀ + M_prod
  have h2_mem : 2 ∈ M_set := Finset.mem_insert_self 2 _
  have h2_dvd_M : 2 ∣ M_prod := by
    have : mod_fn 2 ∣ M_prod := Finset.dvd_prod_of_mem mod_fn h2_mem
    simpa [mod_fn] using this
  have hn_odd : Odd n := by
    have hmod2 : n₀ ≡ 1 [MOD 2] := by
      have := hn₀_mod 2 h2_mem
      simpa [mod_fn, target_fn] using this
    obtain ⟨t, ht⟩ := h2_dvd_M
    rw [Nat.odd_iff]
    dsimp only [n]
    rw [ht, Nat.add_mul_mod_self_left]
    exact hmod2
  have hn_gt1 : 1 < n := by
    have hM_ge2 : 2 ≤ M_prod := Nat.le_of_dvd (Finset.prod_pos hmod_pos) h2_dvd_M
    omega
  have hn_lt : n < 2 ^ R := by
    have h2 : n < 2 * M_prod := by omega
    calc n < 2 * M_prod := h2
      _ ≤ 2 * 2 ^ (32 * y + 1) := Nat.mul_le_mul_left 2 hM_prod_le
      _ = 2 ^ (32 * y + 2) := by rw [← pow_succ']
      _ < 2 ^ R := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨k, l, hk_sqf, hn_eq⟩ := H n hn_odd hn_gt1
  have hl_lt : l < R := by
    by_contra hge
    push Not at hge
    have : 2 ^ R ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hge
    omega
  have hl_mem : l ∈ Finset.range R := Finset.mem_range.mpr hl_lt
  by_cases hlU : l ∈ U
  · let e : U := ⟨l, hlU⟩
    let q : ℕ := (f e).1
    have hq_Q : q ∈ Q := (f e).2
    have hq_Qused : q ∈ Q_used := Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩
    have hq_M : q ∈ M_set := Finset.mem_insert_of_mem (Finset.mem_union_right _ hq_Qused)
    have hq_pr : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq_Q).1).2
    have hq_gt_y : y < q := (Finset.mem_filter.mp hq_Q).2
    have hq_ne2 : q ≠ 2 := by omega
    have hq_notP₁ : q ∉ P₁ := by
      intro h
      have := (Nat.mem_primesLE.mp (Finset.mem_filter.mp h).1).1
      omega
    have hex : ∃ e' : U, (f e').1 = q := ⟨e, rfl⟩
    have hchoose : Classical.choose hex = e := by
      apply f.injective
      exact Subtype.ext (Classical.choose_spec hex)
    have hmod_q : n ≡ 2 ^ l [MOD q ^ 2] := by
      have h1 : n₀ ≡ target_fn q [MOD mod_fn q] := hn₀_mod q hq_M
      have h2 : mod_fn q = q ^ 2 := by simp [mod_fn, hq_ne2]
      have h3 : target_fn q = 2 ^ l := by
        dsimp only [target_fn]
        rw [ite_eq_right hq_ne2, ite_eq_right hq_notP₁, dite_eq_left hex, hchoose]
      rw [h2, h3] at h1
      have hdvd : q ^ 2 ∣ M_prod := by
        rw [← h2]; exact Finset.dvd_prod_of_mem mod_fn hq_M
      obtain ⟨t, ht⟩ := hdvd
      dsimp only [n]
      rw [ht, Nat.ModEq, Nat.add_mul_mod_self_left]
      exact h1
    have hdvd_k : q ^ 2 ∣ k := by
      rw [hn_eq] at hmod_q
      have hsub : k + 2 ^ l ≡ 0 + 2 ^ l [MOD q ^ 2] := by simpa using hmod_q
      have h0 : k ≡ 0 [MOD q ^ 2] := Nat.ModEq.add_right_cancel' (2 ^ l) hsub
      exact Nat.dvd_of_mod_eq_zero h0
    have hunit : IsUnit q := hk_sqf q (by simpa [sq] using hdvd_k)
    exact hq_pr.ne_one (Nat.isUnit_iff.mp hunit)
  · have hnot : ¬ ∀ p ∈ P₁, ¬ l ≡ a p [MOD ord2 p] := fun h => hlU (Finset.mem_filter.mpr ⟨hl_mem, h⟩)
    push Not at hnot
    obtain ⟨p, hp_P₁, hl_mod⟩ := hnot
    have hp_M : p ∈ M_set := Finset.mem_insert_of_mem (Finset.mem_union_left _ hp_P₁)
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp_P₁).1).2
    have hpB : B < p := (Finset.mem_filter.mp hp_P₁).2
    have hp_ne2 : p ≠ 2 := by omega
    have hmod_p : n ≡ 2 ^ (a p) [MOD p ^ 2] := by
      have h1 : n₀ ≡ target_fn p [MOD mod_fn p] := hn₀_mod p hp_M
      have h2 : mod_fn p = p ^ 2 := by simp [mod_fn, hp_ne2]
      have h3 : target_fn p = 2 ^ (a p) := by
        dsimp only [target_fn]
        rw [ite_eq_right hp_ne2, ite_eq_left hp_P₁]
      rw [h2, h3] at h1
      have hdvd : p ^ 2 ∣ M_prod := by
        rw [← h2]; exact Finset.dvd_prod_of_mem mod_fn hp_M
      obtain ⟨t, ht⟩ := hdvd
      dsimp only [n]
      rw [ht, Nat.ModEq, Nat.add_mul_mod_self_left]
      exact h1
    have h2l_mod : 2 ^ l ≡ 2 ^ (a p) [MOD p ^ 2] := pow_modEq_of_modEq_ord2 hl_mod
    have hmod_l : n ≡ 2 ^ l [MOD p ^ 2] := hmod_p.trans h2l_mod.symm
    have hdvd_k : p ^ 2 ∣ k := by
      rw [hn_eq] at hmod_l
      have hsub : k + 2 ^ l ≡ 0 + 2 ^ l [MOD p ^ 2] := by simpa using hmod_l
      have h0 : k ≡ 0 [MOD p ^ 2] := Nat.ModEq.add_right_cancel' (2 ^ l) hsub
      exact Nat.dvd_of_mod_eq_zero h0
    have hunit : IsUnit p := hk_sqf p (by simpa [sq] using hdvd_k)
    exact hp_pr.ne_one (Nat.isUnit_iff.mp hunit)

end Erdos11

#print axioms Erdos11.erdos_11.variants.granville_soundararajan
