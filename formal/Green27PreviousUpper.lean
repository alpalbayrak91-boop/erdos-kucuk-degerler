/-
Upstream target:
  google-deepmind/formal-conjectures
  File: FormalConjectures/GreensOpenProblems/27.lean
  Theorem: Green27.green_27.variants.previous_upper
  Reference: Ben Green, "100 open problems" (Problem 27);
             B. Bedert, "On unique sums in Abelian groups", Combinatorica 44.2 (2024), 269-298.

What is proved in this file:
  Using the exact definitions of `allUniqueSums`, `HasNoUniqueRepresentation`
  (from FormalConjecturesForMathlib/Combinatorics/Basic.lean) and `Green27.m`,
  `Green27.primesAtTop` (from FormalConjectures/GreensOpenProblems/27.lean),
  we prove `Green27.green_27.variants.previous_upper`:
    `m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ))`.
  Specifically, for every prime `p ≥ 11`, with `k = Nat.sqrt p`, the explicit
  subset `A = {0, ..., k-1} ∪ {0, k, ..., (3k+6)k} ⊆ ZMod p` satisfies
  `2 ≤ A.card`, `A.card ≤ 4 * k + 7 ≤ 7 * √p`, and `HasNoUniqueRepresentation A`.

What is NOT proved in this file:
  This file does not prove the stronger upper bound `m(p) ≪ (log p)^2`,
  any lower bound on `m(p)`, or the open asymptotic order `green_27.equivalent`.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

open Asymptotics Filter

section UpstreamCombinatorics

def allUniqueSums {α : Type*} [AddCommMonoid α] (A : Set α) : Set α :=
  { n | ∃ p : α × α, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ + a₂ = n → (a₁ = p.1 ∧ a₂ = p.2) ∨ (a₁ = p.2 ∧ a₂ = p.1) }

def HasNoUniqueRepresentation {α : Type*} [AddCommMonoid α] (A : Finset α) : Prop :=
  allUniqueSums (A : Set α) = ∅

end UpstreamCombinatorics

namespace Green27

/--
This is $m(p)$ in [Be23]: the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with
at least two elements) for which no element in the sumset $A + A$ has a unique representation.
-/
noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

/-- `atTop` restricted to prime numbers. -/
def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

private def witnessSet (p : ℕ) : Finset (ZMod p) :=
  let k := Nat.sqrt p
  (Finset.range k).image (fun r : ℕ => (r : ZMod p)) ∪
    (Finset.range (3 * k + 7)).image (fun j : ℕ => ((j * k : ℕ) : ZMod p))

private lemma witnessSet_card_le (p : ℕ) :
    (witnessSet p).card ≤ 4 * Nat.sqrt p + 7 := by
  unfold witnessSet
  calc
    ((Finset.range (Nat.sqrt p)).image (fun r : ℕ => (r : ZMod p)) ∪
        (Finset.range (3 * Nat.sqrt p + 7)).image (fun j : ℕ => ((j * Nat.sqrt p : ℕ) : ZMod p))).card
      ≤ ((Finset.range (Nat.sqrt p)).image (fun r : ℕ => (r : ZMod p))).card +
        ((Finset.range (3 * Nat.sqrt p + 7)).image (fun j : ℕ => ((j * Nat.sqrt p : ℕ) : ZMod p))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.range (Nat.sqrt p)).card + (Finset.range (3 * Nat.sqrt p + 7)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = Nat.sqrt p + (3 * Nat.sqrt p + 7) := by simp
    _ = 4 * Nat.sqrt p + 7 := by omega

private lemma two_le_witnessSet_card {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    2 ≤ (witnessSet p).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hk3 : 3 ≤ Nat.sqrt p := by
    rw [Nat.le_sqrt]
    omega
  have h0 : (0 : ZMod p) ∈ witnessSet p := by
    unfold witnessSet
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have h1 : (1 : ZMod p) ∈ witnessSet p := by
    unfold witnessSet
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  have hne : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hsub : ({0, 1} : Finset (ZMod p)) ⊆ witnessSet p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc
    2 = ({0, 1} : Finset (ZMod p)).card := (Finset.card_pair hne).symm
    _ ≤ (witnessSet p).card := Finset.card_le_card hsub

private lemma mod_eq_of_cast_eq {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hmod : a ≡ b [MOD p] := (ZMod.natCast_eq_natCast_iff a b p).mp h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

private lemma witnessSet_hasNoUniqueRepresentation {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    HasNoUniqueRepresentation (witnessSet p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set k := Nat.sqrt p with hk_def
  have hk3 : 3 ≤ k := by
    rw [hk_def, Nat.le_sqrt]
    omega
  have hkp : k < p := by
    have hsq : k * k ≤ p := Nat.sqrt_le p
    nlinarith
  have hp_lt : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  have hdiv_lt : ∀ i < 3, ∀ s < p, (s + i * p) / k < 3 * k + 7 := by
    intro i hi s hs
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k)]
    have hp_le : p ≤ k * k + 2 * k := by nlinarith
    have hsi : s + i * p < 3 * p := by nlinarith
    nlinarith
  have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr fun hdiv => by
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hdiv
    omega).symm
  have hnot_dvd_p : ¬ k ∣ p := by
    intro hdiv
    have h1 : k ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl k) hdiv
      rwa [hcop.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)
  have hnot_dvd_2p : ¬ k ∣ 2 * p := by
    intro hdiv
    have h2 : k ∣ 2 := hcop.dvd_of_dvd_mul_right hdiv
    exact absurd (Nat.le_of_dvd (by decide : 0 < 2) h2) (by omega)
  unfold HasNoUniqueRepresentation
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hn
  rcases hn with ⟨q, _, _, _, huniq⟩
  set s := n.val
  have hs : s < p := ZMod.val_lt n
  have hcast_s : (s : ZMod p) = n := ZMod.natCast_zmod_val n
  have hrep : ∀ i < 3,
      (((s + i * p) % k : ℕ) : ZMod p) = q.1 ∨ (((s + i * p) % k : ℕ) : ZMod p) = q.2 := by
    intro i hi
    have hr_lt : (s + i * p) % k < k := Nat.mod_lt _ (by omega)
    have hq_lt : (s + i * p) / k < 3 * k + 7 := hdiv_lt i hi s hs
    have hr_mem : (((s + i * p) % k : ℕ) : ZMod p) ∈ (witnessSet p : Set (ZMod p)) := by
      rw [Finset.mem_coe]
      unfold witnessSet
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(s + i * p) % k, Finset.mem_range.mpr hr_lt, rfl⟩
    have hq_mem : ((((s + i * p) / k * k : ℕ)) : ZMod p) ∈ (witnessSet p : Set (ZMod p)) := by
      rw [Finset.mem_coe]
      unfold witnessSet
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(s + i * p) / k, Finset.mem_range.mpr hq_lt, rfl⟩
    have hsum : (((s + i * p) % k : ℕ) : ZMod p) + ((((s + i * p) / k * k : ℕ)) : ZMod p) = n := by
      rw [← Nat.cast_add]
      have hdm : (s + i * p) % k + (s + i * p) / k * k = s + i * p := by
        rw [Nat.mul_comm ((s + i * p) / k) k, Nat.mod_add_div]
      rw [hdm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hcast_s]
    have hcase := huniq _ hr_mem _ hq_mem hsum
    rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have h0 := hrep 0 (by omega)
  have h1 := hrep 1 (by omega)
  have h2 := hrep 2 (by omega)
  have hmod_eq_contradiction_1 : ∀ a, a % k = (a + p) % k → False := by
    intro a heq
    have hdvd : k ∣ p := by
      have hme : a ≡ a + p [MOD k] := heq
      have h0p : 0 + a ≡ p + a [MOD k] := by simpa [Nat.add_comm] using hme
      have : 0 ≡ p [MOD k] := Nat.ModEq.add_right_cancel' a h0p
      exact Nat.dvd_of_mod_eq_zero this.symm
    exact hnot_dvd_p hdvd
  have hmod_eq_contradiction_2 : s % k = (s + 2 * p) % k → False := by
    intro heq
    have hdvd : k ∣ 2 * p := by
      have hme : s ≡ s + 2 * p [MOD k] := heq
      have h0p : 0 + s ≡ 2 * p + s [MOD k] := by simpa [Nat.add_comm] using hme
      have : 0 ≡ 2 * p [MOD k] := Nat.ModEq.add_right_cancel' s h0p
      exact Nat.dvd_of_mod_eq_zero this.symm
    exact hnot_dvd_2p hdvd
  have hlt0 : (s + 0 * p) % k < p := lt_trans (Nat.mod_lt _ (by omega)) hkp
  have hlt1 : (s + 1 * p) % k < p := lt_trans (Nat.mod_lt _ (by omega)) hkp
  have hlt2 : (s + 2 * p) % k < p := lt_trans (Nat.mod_lt _ (by omega)) hkp
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hmod_eq_contradiction_1 s (by
      simpa using mod_eq_of_cast_eq hlt0 hlt1 (h0.trans h1.symm))
  · exact hmod_eq_contradiction_1 s (by
      simpa using mod_eq_of_cast_eq hlt0 hlt1 (h0.trans h1.symm))
  · exact hmod_eq_contradiction_2 (by
      simpa using mod_eq_of_cast_eq hlt0 hlt2 (h0.trans h2.symm))
  · exact hmod_eq_contradiction_1 (s + p) (by
      have := mod_eq_of_cast_eq hlt1 hlt2 (h1.trans h2.symm)
      have h2p : s + 2 * p = s + p + p := by omega
      simpa [h2p] using this)
  · exact hmod_eq_contradiction_1 (s + p) (by
      have := mod_eq_of_cast_eq hlt1 hlt2 (h1.trans h2.symm)
      have h2p : s + 2 * p = s + p + p := by omega
      simpa [h2p] using this)
  · exact hmod_eq_contradiction_2 (by
      simpa using mod_eq_of_cast_eq hlt0 hlt2 (h0.trans h2.symm))
  · exact hmod_eq_contradiction_1 s (by
      simpa using mod_eq_of_cast_eq hlt0 hlt1 (h0.trans h1.symm))
  · exact hmod_eq_contradiction_1 s (by
      simpa using mod_eq_of_cast_eq hlt0 hlt1 (h0.trans h1.symm))

private lemma m_nonneg (p : ℕ) : 0 ≤ m p := by
  unfold m
  apply Real.sInf_nonneg
  rintro x ⟨A, _, _, rfl⟩
  exact Nat.cast_nonneg _

private lemma m_le_seven_sqrt {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    m p ≤ 7 * Real.sqrt (p : ℝ) := by
  have hbdd : BddBelow
      { (A.card : ℝ) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } := by
    refine ⟨0, ?_⟩
    rintro x ⟨A, _, _, rfl⟩
    exact Nat.cast_nonneg _
  have hmem : ((witnessSet p).card : ℝ) ∈
      { (A.card : ℝ) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } :=
    ⟨witnessSet p, two_le_witnessSet_card hp hp11, witnessSet_hasNoUniqueRepresentation hp hp11, rfl⟩
  have hle_card : m p ≤ ((witnessSet p).card : ℝ) := csInf_le hbdd hmem
  have hcard : ((witnessSet p).card : ℝ) ≤ (4 * Nat.sqrt p + 7 : ℝ) := by
    exact_mod_cast witnessSet_card_le p
  have hsqrt_nat : (Nat.sqrt p : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le p
  have h3_le : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 9 ≤ p)
    linarith
  linarith

/-- Previous best-known upper bound $m(p) \ll \sqrt{p}$ from [Be23]. -/
theorem green_27.variants.previous_upper :
    m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, ?_⟩
  rw [primesAtTop, Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop 11] with p hp11 hp
  have hm_nonneg : 0 ≤ m p := m_nonneg p
  have hsqrt_nonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hm_nonneg, Real.norm_of_nonneg hsqrt_nonneg]
  exact m_le_seven_sqrt hp hp11

#print axioms green_27.variants.previous_upper

end Green27
