import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Erdos Problem 44: Sidon Set Lower Bound (Ruzsa Construction + Bertrand's Postulate)

Proves `Erdos44.sidon_set_lower_bound` matching the exact statement in
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/44.lean`:
For every `N >= 1`, there exists a Sidon set `A ⊆ Finset.Icc 1 N` with `Real.sqrt N / 2 <= A.card`.

What this file proves:
- Universal lower bound `∀ N ≥ 1, ∃ A ⊆ Finset.Icc 1 N, IsSidon (A : Set ℕ) ∧ Real.sqrt N / 2 ≤ A.card`.
- Ruzsa's modular Sidon set construction in `ZMod (p * (p - 1))` for any prime `p ≥ 3`.

What this file does NOT prove:
- The open conjecture `erdos_44` (extending an arbitrary Sidon set to density `(1 - ε) √M`).
- The asymptotic `(1 - o(1)) √M` empty-start variant `erdos_44.variants.empty_start`.
-/

namespace Erdos44

def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- Ruzsa's Sidon set in `ZMod (p * (p - 1))` of cardinality `p - 1` for any prime `p ≥ 3`. -/
private lemma exists_ruzsa_sidon_zmod (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ R : Finset (ZMod (p * (p - 1))),
      R.card = p - 1 ∧ IsSidon (R : Set (ZMod (p * (p - 1)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime p (p - 1) := by
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ p)]
    exact Nat.coprime_one_right p
  let e : ZMod (p * (p - 1)) ≃+* ZMod p × ZMod (p - 1) := ZMod.chineseRemainder hcop
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  let f : ZMod (p - 1) → ZMod (p * (p - 1)) :=
    fun k => e.symm (((g ^ k.val : (ZMod p)ˣ) : ZMod p), k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h' := congrArg e h
    simp only [f, RingEquiv.apply_symm_apply, Prod.mk.injEq] at h'
    exact h'.2
  have hpow_inj : Function.Injective (fun k : ZMod (p - 1) => ((g ^ k.val : (ZMod p)ˣ) : ZMod p)) := by
    intro k₁ k₂ h
    have hu : g ^ k₁.val = g ^ k₂.val := Units.ext h
    have hmod' : k₁.val ≡ k₂.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hu
    have hmod : k₁.val ≡ k₂.val [MOD p - 1] := by
      simpa only [hord] using hmod'
    have hval : k₁.val = k₂.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.val_lt, Nat.mod_eq_of_lt k₂.val_lt] at hmod
      exact hmod
    exact ZMod.val_injective (p - 1) hval
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]
  · intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨k₁, rfl⟩ := hx₁
    obtain ⟨j₁, rfl⟩ := hy₁
    obtain ⟨k₂, rfl⟩ := hx₂
    obtain ⟨j₂, rfl⟩ := hy₂
    have he := congrArg e hsum
    simp only [map_add, f, RingEquiv.apply_symm_apply, Prod.mk_add_mk, Prod.mk.injEq] at he
    obtain ⟨hadd_p, hadd_pm1⟩ := he
    have hmod_sum : k₁.val + k₂.val ≡ j₁.val + j₂.val [MOD p - 1] := by
      rw [Nat.ModEq, ← ZMod.val_add, ← ZMod.val_add, hadd_pm1]
    have hpow_mul : g ^ (k₁.val + k₂.val) = g ^ (j₁.val + j₂.val) := by
      rw [pow_eq_pow_iff_modEq, hord]
      exact hmod_sum
    have hmul_p :
        ((g ^ k₁.val : (ZMod p)ˣ) : ZMod p) * ((g ^ k₂.val : (ZMod p)ˣ) : ZMod p) =
        ((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) * ((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) := by
      have h1 : g ^ k₁.val * g ^ k₂.val = g ^ j₁.val * g ^ j₂.val := by
        simpa [pow_add] using hpow_mul
      simpa [Units.val_mul] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h1
    set a₁ : ZMod p := ((g ^ k₁.val : (ZMod p)ˣ) : ZMod p)
    set a₂ : ZMod p := ((g ^ k₂.val : (ZMod p)ˣ) : ZMod p)
    set b₁ : ZMod p := ((g ^ j₁.val : (ZMod p)ˣ) : ZMod p)
    set b₂ : ZMod p := ((g ^ j₂.val : (ZMod p)ˣ) : ZMod p)
    have hquad : (a₁ - b₁) * (a₁ - b₂) = 0 := by
      calc (a₁ - b₁) * (a₁ - b₂)
          = a₁ * a₁ - (b₁ + b₂) * a₁ + b₁ * b₂ := by ring
        _ = a₁ * a₁ - (a₁ + a₂) * a₁ + a₁ * a₂ := by rw [← hadd_p, ← hmul_p]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hquad with h1 | h2
    · have hab : a₁ = b₁ := sub_eq_zero.mp h1
      have hk1 : k₁ = j₁ := hpow_inj hab
      have hk2 : k₂ = j₂ := by
        subst hk1
        exact add_left_cancel hadd_pm1
      left
      exact ⟨congrArg f hk1, congrArg f hk2⟩
    · have hab : a₁ = b₂ := sub_eq_zero.mp h2
      have hk1 : k₁ = j₂ := hpow_inj hab
      have hk2 : k₂ = j₁ := by
        subst hk1
        rw [add_comm j₁ k₁] at hadd_pm1
        exact add_left_cancel hadd_pm1
      right
      exact ⟨congrArg f hk1, congrArg f hk2⟩

/-- For any `N ≥ 1`, there exists a Sidon set `A ⊆ {1, ..., N}` of size at least `√N / 2`. -/
theorem sidon_set_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 N, IsSidon (A : Set ℕ) ∧ Real.sqrt N / 2 ≤ A.card := by
  by_cases h1 : N ≤ 3
  · refine ⟨{1}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      simp [hN]
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
      subst hi₁; subst hj₁; subst hi₂; subst hj₂
      exact Or.inl ⟨rfl, rfl⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      have hsq : Real.sqrt (N : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
        exact_mod_cast (by omega : N ≤ 4)
      linarith
  by_cases h2 : N ≤ 15
  · refine ⟨{1, 2}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp <;> omega
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
      omega
    · have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
      rw [hcard]
      push_cast
      have hsq : Real.sqrt (N : ℝ) ≤ 4 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
        exact_mod_cast (by omega : N ≤ 16)
      linarith
  have hN16 : 16 ≤ N := by omega
  set m := Nat.sqrt N
  have hm4 : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_sq : m ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
  have hN_lt : N < (m + 1) * (m + 1) := Nat.lt_succ_sqrt N
  obtain ⟨p, hp_prime, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp3 : 3 ≤ p := by omega
  set M := p * (p - 1)
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have : NeZero M := ⟨by omega⟩
  obtain ⟨R, hR_card, hR_sidon⟩ := exists_ruzsa_sidon_zmod p hp_prime hp3
  by_cases hMN : M ≤ N
  · let lift : ZMod M → ℕ := fun x => x.val + 1
    have hlift_inj : Function.Injective lift := by
      intro x y h
      have hv : x.val = y.val := by simp only [lift] at h; omega
      exact ZMod.val_injective M hv
    refine ⟨R.image lift, ?_, ?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_image] at ha
      obtain ⟨x, _, rfl⟩ := ha
      simp only [Finset.mem_Icc, lift]
      have hxlt : x.val < M := x.val_lt
      omega
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
      simp only [Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
      obtain ⟨x₁, hx₁, rfl⟩ := hi₁
      obtain ⟨y₁, hy₁, rfl⟩ := hj₁
      obtain ⟨x₂, hx₂, rfl⟩ := hi₂
      obtain ⟨y₂, hy₂, rfl⟩ := hj₂
      have hval_sum : x₁.val + x₂.val = y₁.val + y₂.val := by
        simp only [lift] at hsum; omega
      have hz_sum : x₁ + x₂ = y₁ + y₂ := by
        have hc := congrArg (fun k : ℕ => (k : ZMod M)) hval_sum
        simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hc
      rcases hR_sidon x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hz_sum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rw [Finset.card_image_of_injective _ hlift_inj, hR_card]
      have hle_m : m ≤ p - 1 := by omega
      have hsq : Real.sqrt (N : ℝ) ≤ 2 * (m : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hnat : N ≤ 4 * (m * m) := by nlinarith
        have hreal : (N : ℝ) ≤ 4 * ((m : ℝ) * (m : ℝ)) := by exact_mod_cast hnat
        nlinarith
      have hm_le : (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hle_m
      linarith
  · have hNM : N < M := by omega
    let A : ZMod M → Finset ℕ := fun t =>
      (Finset.Icc 1 N).filter (fun n => (n : ZMod M) - t ∈ R)
    have hA_sidon : ∀ t : ZMod M, IsSidon (A t : Set ℕ) := by
      intro t i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi₁ hj₁ hi₂ hj₂
      have hz : ((i₁ : ZMod M) - t) + ((i₂ : ZMod M) - t) =
                ((j₁ : ZMod M) - t) + ((j₂ : ZMod M) - t) := by
        have hc : ((i₁ + i₂ : ℕ) : ZMod M) = ((j₁ + j₂ : ℕ) : ZMod M) := congrArg _ hsum
        push_cast at hc
        have h2 : (i₁ : ZMod M) + (i₂ : ZMod M) = (j₁ : ZMod M) + (j₂ : ZMod M) := hc
        calc ((i₁ : ZMod M) - t) + ((i₂ : ZMod M) - t)
            = ((i₁ : ZMod M) + (i₂ : ZMod M)) - (t + t) := by ring
          _ = ((j₁ : ZMod M) + (j₂ : ZMod M)) - (t + t) := by rw [h2]
          _ = ((j₁ : ZMod M) - t) + ((j₂ : ZMod M) - t) := by ring
      have hlt_eq : ∀ a b : ℕ, a < M → b < M → (a : ZMod M) = (b : ZMod M) → a = b := by
        intro a b ha hb hab
        have hv := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      rcases hR_sidon _ hi₁.2 _ hj₁.2 _ hi₂.2 _ hj₂.2 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨hlt_eq i₁ j₁ (by omega) (by omega) (sub_left_inj.mp h1),
               hlt_eq i₂ j₂ (by omega) (by omega) (sub_left_inj.mp h2)⟩
      · right
        exact ⟨hlt_eq i₁ j₂ (by omega) (by omega) (sub_left_inj.mp h1),
               hlt_eq i₂ j₁ (by omega) (by omega) (sub_left_inj.mp h2)⟩
    have hsum_card : ∑ t : ZMod M, (A t).card = N * (p - 1) := by
      calc ∑ t : ZMod M, (A t).card
          = ∑ t : ZMod M, ∑ n ∈ Finset.Icc 1 N, if (n : ZMod M) - t ∈ R then 1 else 0 := by
              congr 1; ext t; exact Finset.card_filter _ _
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ t : ZMod M, if (n : ZMod M) - t ∈ R then 1 else 0 := by
              rw [Finset.sum_comm]
        _ = ∑ n ∈ Finset.Icc 1 N, R.card := by
              congr 1; ext n
              have hbij : ∑ t : ZMod M, (if (n : ZMod M) - t ∈ R then 1 else 0) =
                          ∑ u : ZMod M, (if u ∈ R then 1 else 0) := by
                refine Equiv.sum_comp (Equiv.subLeft (n : ZMod M)) (fun u => if u ∈ R then 1 else 0)
              rw [hbij, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = N * (p - 1) := by
              simp [hR_card]
    have hex : ∃ t : ZMod M, Real.sqrt (N : ℝ) / 2 ≤ ((A t).card : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hsum_lt : ∑ t : ZMod M, ((A t).card : ℝ) < ∑ _t : ZMod M, (Real.sqrt (N : ℝ) / 2) := by
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hlt t)
      have hlhs : ∑ t : ZMod M, ((A t).card : ℝ) = (N : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsum_card
      have hrhs : ∑ _t : ZMod M, (Real.sqrt (N : ℝ) / 2) = (M : ℝ) * (Real.sqrt (N : ℝ) / 2) := by
        simp [ZMod.card]
      rw [hlhs, hrhs] at hsum_lt
      have hm_le_sq : (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact_mod_cast hm_sq
      have hp_le_sq : (p : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have hp2m : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp_le_2m
        linarith
      have hM_real : (M : ℝ) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        simp only [M, Nat.cast_mul]
      have hN_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := by
        exact Real.mul_self_sqrt (by positivity)
      have hbound : (M : ℝ) * (Real.sqrt (N : ℝ) / 2) ≤ (N : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        rw [hM_real]
        have hpm1_nn : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by positivity
        have h1 : (p : ℝ) * (Real.sqrt (N : ℝ) / 2) ≤ (N : ℝ) := by
          have hsq_nn : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
          nlinarith
        nlinarith
      linarith
    obtain ⟨t, ht⟩ := hex
    exact ⟨A t, Finset.filter_subset _ _, hA_sidon t, ht⟩

#print axioms sidon_set_lower_bound

end Erdos44
