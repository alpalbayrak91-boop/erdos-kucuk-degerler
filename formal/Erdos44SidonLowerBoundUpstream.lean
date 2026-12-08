/-
Erdos44.sidon_set_lower_bound (google-deepmind/formal-conjectures: FormalConjectures/ErdosProblems/44.lean)

NEYI KANITLAR:
- Dogrudan upstream `FormalConjecturesForMathlib.Combinatorics.Basic` icindeki kanonik `IsSidon` tanimini
  kullanarak, her dogal sayi N >= 1 icin {1, ..., N} icinde |A| >= Real.sqrt N / 2 kosulunu saglayan bir
  Sidon kumesi A varligini (q = 2^m uzerinde GF(q^2)/GF(q) Bose-Chowla insasiyla, Bertrand postulatina
  veya PNT'ye gerek kalmadan) evrensel olarak kanitlar.
- Sifir sorry, sifir custom axiom, sifir decide/native_decide; yalniz standart cekirdek aksiyomlari
  (propext, Classical.choice, Quot.sound) ile --trust=0 -DwarningAsError=true altinda dogrulanir.

NEYI KANITLAMAZ:
- Ana acik problem `Erdos44.erdos_44` (keyfi sonlu Sidon kumesinin (1 - eps) * sqrt(M) yogunluguna
  genisletilmesi) veya `Erdos44.erdos_44.variants.empty_start` (asimptotik 1 - eps sabiti; PR #8281)
  teoremlerini kanitlamaz.
- Yazar: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
-/
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Function Set Finset

namespace Erdos44

/-- Bose-Chowla construction in GF(q^2) / GF(q) for q = 2^m (m >= 1):
produces a Sidon subset of {1, ..., q^2 - 1} of cardinality q. -/
private lemma bose_chowla_sidon (m : ℕ) (hm : 1 ≤ m) :
    ∃ A ⊆ Finset.Icc 1 ((2 ^ m) ^ 2 - 1), IsSidon (A : Set ℕ) ∧ A.card = 2 ^ m := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  set q : ℕ := 2 ^ m with hq_def
  have hq_ge : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simpa [hq_def] using this
  let F := GaloisField 2 m
  let K := GaloisField 2 (2 * m)
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (2 * m) h2m0, hq_def, ← pow_mul,
      Nat.mul_comm]
  have hdvd : Module.finrank (ZMod 2) F ∣ Module.finrank (ZMod 2) K := by
    rw [GaloisField.finrank 2 hm0, GaloisField.finrank 2 h2m0]
    exact dvd_mul_left m 2
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  have hf_inj : Function.Injective f := f.toRingHom.injective
  have hθ_exists : ∃ θ : K, ∀ c : F, f c ≠ θ := by
    by_contra h
    push Not at h
    have hle : Fintype.card K ≤ Fintype.card F := Fintype.card_le_of_surjective f h
    rw [hcardF, hcardK] at hle
    nlinarith
  obtain ⟨θ, hθ⟩ := hθ_exists
  have hne : ∀ c : F, θ + f c ≠ 0 := by
    intro c hc
    apply hθ (-c)
    rw [map_neg]
    calc
      -(f c) = -(f c) + (θ + f c) := by rw [hc, add_zero]
      _ = θ := by ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hord_le : orderOf g ≤ q ^ 2 - 1 := by
    have hdvd_card : orderOf g ∣ Fintype.card Kˣ := orderOf_dvd_card
    have hcard_units : Fintype.card Kˣ = q ^ 2 - 1 := by
      rw [Fintype.card_units, hcardK]
    rw [hcard_units] at hdvd_card
    have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
    exact Nat.le_of_dvd (by omega) hdvd_card
  have hpow_exists : ∀ c : F, ∃ t : ℕ, 1 ≤ t ∧ t ≤ q ^ 2 - 1 ∧ (g : K) ^ t = θ + f c := by
    intro c
    let u : Kˣ := Units.mk0 (θ + f c) (hne c)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    set n : ℕ := orderOf g with hn_def
    have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hord_pos
    have hmod_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_pos)
    have hmod_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_pos
    set r : ℕ := (k % (n : ℤ)).toNat with hr_def
    have hr_cast : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hr_lt : r < n := by omega
    have hgr : g ^ r = u := by
      rw [← zpow_natCast, hr_cast, hn_def, zpow_mod_orderOf, hk]
    by_cases hr0 : r = 0
    · refine ⟨n, hord_pos, hord_le, ?_⟩
      have hgn : g ^ n = u := by
        rw [hr0, pow_zero] at hgr
        rw [hn_def, pow_orderOf_eq_one, hgr]
      have hval := congrArg (Units.val : Kˣ → K) hgn
      simpa [u] using hval
    · refine ⟨r, Nat.pos_of_ne_zero hr0, le_trans (le_of_lt hr_lt) hord_le, ?_⟩
      have hval := congrArg (Units.val : Kˣ → K) hgr
      simpa [u] using hval
  let a : F → ℕ := fun c => (hpow_exists c).choose
  have ha_ge : ∀ c : F, 1 ≤ a c := fun c => (hpow_exists c).choose_spec.1
  have ha_le : ∀ c : F, a c ≤ q ^ 2 - 1 := fun c => (hpow_exists c).choose_spec.2.1
  have ha_pow : ∀ c : F, (g : K) ^ a c = θ + f c := fun c => (hpow_exists c).choose_spec.2.2
  have ha_inj : Function.Injective a := by
    intro c₁ c₂ h
    have hpow : θ + f c₁ = θ + f c₂ := by
      rw [← ha_pow c₁, ← ha_pow c₂, h]
    exact hf_inj (add_left_cancel hpow)
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨ha_ge c, ha_le c⟩
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rw [Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
    rcases hi₁ with ⟨c₁, _, rfl⟩
    rcases hj₁ with ⟨d₁, _, rfl⟩
    rcases hi₂ with ⟨c₂, _, rfl⟩
    rcases hj₂ with ⟨d₂, _, rfl⟩
    have hprod : (θ + f c₁) * (θ + f c₂) = (θ + f d₁) * (θ + f d₂) := by
      rw [← ha_pow c₁, ← ha_pow c₂, ← ha_pow d₁, ← ha_pow d₂, ← pow_add, ← pow_add, hsum]
    have hlin : f (c₁ + c₂ - (d₁ + d₂)) * θ = f (d₁ * d₂ - c₁ * c₂) := by
      simp only [map_sub, map_add, map_mul]
      linear_combination hprod
    have hsumF : c₁ + c₂ = d₁ + d₂ := by
      by_contra hne_sum
      have hsub_ne : c₁ + c₂ - (d₁ + d₂) ≠ 0 := sub_ne_zero.mpr hne_sum
      have hf_ne : f (c₁ + c₂ - (d₁ + d₂)) ≠ 0 := by
        intro h0
        exact hsub_ne (hf_inj (by rw [h0, map_zero]))
      apply hθ ((c₁ + c₂ - (d₁ + d₂))⁻¹ * (d₁ * d₂ - c₁ * c₂))
      rw [map_mul, map_inv₀, ← hlin, inv_mul_cancel_left₀ hf_ne]
    have hmulF : c₁ * c₂ = d₁ * d₂ := by
      have h0 : f (d₁ * d₂ - c₁ * c₂) = 0 := by
        rw [← hlin, hsumF, sub_self, map_zero, zero_mul]
      have hsub0 : d₁ * d₂ - c₁ * c₂ = 0 := hf_inj (by rw [h0, map_zero])
      exact (sub_eq_zero.mp hsub0).symm
    have hquad : (c₁ - d₁) * (c₁ - d₂) = 0 := by
      linear_combination c₁ * hsumF - hmulF
    rcases mul_eq_zero.mp hquad with h1 | h2
    · have hc₁ : c₁ = d₁ := sub_eq_zero.mp h1
      have hc₂ : c₂ = d₂ := by linear_combination hsumF - hc₁
      left
      exact ⟨congrArg a hc₁, congrArg a hc₂⟩
    · have hc₁ : c₁ = d₂ := sub_eq_zero.mp h2
      have hc₂ : c₂ = d₁ := by linear_combination hsumF - hc₁
      right
      exact ⟨congrArg a hc₁, congrArg a hc₂⟩
  · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, hcardF]

/-- Exact upstream statement of `Erdos44.sidon_set_lower_bound` from
`FormalConjectures/ErdosProblems/44.lean`. -/
theorem sidon_set_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ Real.sqrt N / 2 ≤ A.card := by
  by_cases hN2 : N ≤ 2
  · refine ⟨{1}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
      left
      exact ⟨hi₁.trans hj₁.symm, hi₂.trans hj₂.symm⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      have hsqrt : Real.sqrt (N : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have hN4 : (N : ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
        linarith
      linarith
  · push Not at hN2
    set m : ℕ := Nat.log 4 (N + 1) with hm_def
    have hm : 1 ≤ m := by
      rw [hm_def]
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h4eq : (2 ^ m) ^ 2 = 4 ^ m := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hpow_le : (2 ^ m) ^ 2 - 1 ≤ N := by
      have h4 : 4 ^ m ≤ N + 1 := Nat.pow_log_le_self 4 (by omega)
      omega
    have hlt_pow : N + 1 < 4 * (2 ^ m) ^ 2 := by
      have h4 : N + 1 < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N + 1)
      rw [pow_succ', ← h4eq] at h4
      exact h4
    obtain ⟨A, hA_sub, hA_sidon, hA_card⟩ := bose_chowla_sidon m hm
    refine ⟨A, ?_, hA_sidon, ?_⟩
    · exact hA_sub.trans (Finset.Icc_subset_Icc_right hpow_le)
    · rw [hA_card]
      have hsqrt : Real.sqrt (N : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hN_le : (N : ℝ) ≤ ((4 * (2 ^ m) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (show N ≤ 4 * (2 ^ m) ^ 2 by omega)
        have hsq : (2 * ((2 ^ m : ℕ) : ℝ)) ^ 2 = ((4 * (2 ^ m) ^ 2 : ℕ) : ℝ) := by
          push_cast
          ring
        linarith
      linarith


end Erdos44
