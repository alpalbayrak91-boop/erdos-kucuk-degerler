import FormalConjecturesForMathlib.Geometry.Euclidean
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Erdos Problem 670 — Separated Distances Diameter Lower Bound C(n, 2)

Complete zero-sorry Lean 4 formalization of `Erdos670.erdos_670.variants.choose_two`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/670.lean`):
for any finite set `A ⊆ EuclideanSpace ℝ (Fin d)` with `A.card ≠ 2` whose pairwise
distances differ by at least `1` (`HasSeparatedDistances A`), the diameter of `A`
is at least `(A.card.choose 2 : ℝ)`.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace Erdos670

def HasSeparatedDistances {X : Type*} [MetricSpace X] (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) →
    1 ≤ |dist a b - dist c e|

lemma diam_pair {X : Type*} [MetricSpace X] (a b : X) :
    Metric.diam ({a, b} : Set X) = dist a b := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [dist_self]; exact dist_nonneg
    · exact le_rfl
    · rw [dist_comm]
    · rw [dist_self]; exact dist_nonneg
  · have h_bdd : Bornology.IsBounded ({a, b} : Set X) :=
      (Set.toFinite ({a, b} : Set X)).isBounded
    exact Metric.dist_le_diam_of_mem h_bdd (by simp) (by simp)

lemma diam_finset_pair {X : Type*} [MetricSpace X] [DecidableEq X] (a b : X) :
    Metric.diam (({a, b} : Finset X) : Set X) = dist a b := by
  have h_coe : (({a, b} : Finset X) : Set X) = ({a, b} : Set X) := by simp
  rw [h_coe, diam_pair]

lemma exists_ge_card_of_one_separated {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ (n : ℕ) (Q : Finset α), Q.card = n → 1 ≤ n →
      (∀ x ∈ Q, 1 ≤ f x) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 1 ≤ |f x - f y|) →
      ∃ x ∈ Q, (n : ℝ) ≤ f x
  | 0, _, _, hn, _, _ => by omega
  | 1, Q, hcard, _, h1, _ => by
      have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      exact ⟨x, hx, by simpa using h1 x hx⟩
  | n + 2, Q, hcard, _, h1, hsep => by
      have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
      have himg_ne : (Q.image f).Nonempty := hQ_ne.image f
      let M := (Q.image f).max' himg_ne
      have hM_mem : M ∈ Q.image f := Finset.max'_mem (Q.image f) himg_ne
      rcases Finset.mem_image.mp hM_mem with ⟨xmax, hxmax, hfxmax⟩
      have hmax_le : ∀ z ∈ Q, f z ≤ f xmax := by
        intro z hz
        rw [hfxmax]
        exact Finset.le_max' (Q.image f) (f z) (Finset.mem_image_of_mem f hz)
      let Q' := Q.erase xmax
      have hQ'_card : Q'.card = n + 1 := by
        dsimp [Q']
        rw [Finset.card_erase_of_mem hxmax, hcard]
        rfl
      have hQ'_1 : ∀ x ∈ Q', 1 ≤ f x := fun x hx => h1 x (Finset.mem_of_mem_erase hx)
      have hQ'_sep : ∀ x ∈ Q', ∀ y ∈ Q', x ≠ y → 1 ≤ |f x - f y| :=
        fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      rcases exists_ge_card_of_one_separated f (n + 1) Q' hQ'_card (by omega) hQ'_1 hQ'_sep with
        ⟨y, hyQ', hfy⟩
      have hyQ : y ∈ Q := Finset.mem_of_mem_erase hyQ'
      have hy_ne : xmax ≠ y := (Finset.ne_of_mem_erase hyQ').symm
      have h_diff : 1 ≤ |f xmax - f y| := hsep xmax hxmax y hyQ hy_ne
      have h_le : f y ≤ f xmax := hmax_le y hyQ
      rw [abs_of_nonneg (sub_nonneg.mpr h_le)] at h_diff
      refine ⟨xmax, hxmax, ?_⟩
      push_cast at hfy ⊢
      linarith

lemma exists_not_mem_of_card_lt {α : Type*} [DecidableEq α] {S A : Finset α}
    (h : S.card < A.card) : ∃ c ∈ A, c ∉ S := by
  by_contra h_all
  push_neg at h_all
  have h_le : A.card ≤ S.card := Finset.card_le_card h_all
  omega

lemma sym2_ne_of_finset_pair_ne {α : Type*} [DecidableEq α] {a b c e : α}
    (hne : ({a, b} : Finset α) ≠ {c, e}) : s(a, b) ≠ s(c, e) := by
  intro hsym
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne rfl
  · exact hne (Finset.pair_comm a b)

noncomputable def pairDiam {X : Type*} [MetricSpace X] (S : Finset X) : ℝ :=
  Metric.diam (S : Set X)

lemma pairDiam_ge_one {X : Type*} [MetricSpace X] [DecidableEq X]
    {A : Finset X} (hA : HasSeparatedDistances A) (hcard : 3 ≤ A.card)
    {S : Finset X} (hS : S ∈ A.powersetCard 2) : 1 ≤ pairDiam S := by
  rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
  rcases Finset.card_eq_two.mp hScard with ⟨a, b, hab, rfl⟩
  have haA : a ∈ A := hSA (by simp)
  have hbA : b ∈ A := hSA (by simp)
  have h_lt : ({a, b} : Finset X).card < A.card := by omega
  rcases exists_not_mem_of_card_lt h_lt with ⟨c, hcA, hcS⟩
  have hca : a ≠ c := fun h => hcS (by simp [h])
  have hcb : b ≠ c := fun h => hcS (by simp [h])
  have hsym : s(a, c) ≠ s(b, c) := by
    intro hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1
    · exact hcb h2.symm
  have h_sep : 1 ≤ |dist a c - dist b c| := hA a haA c hcA b hbA c hcA hca hcb hsym
  have h_tri : |dist a c - dist b c| ≤ dist a b := abs_dist_sub_le a b c
  unfold pairDiam
  rw [diam_finset_pair]
  linarith

lemma pairDiam_separated {X : Type*} [MetricSpace X] [DecidableEq X]
    {A : Finset X} (hA : HasSeparatedDistances A)
    {S T : Finset X} (hS : S ∈ A.powersetCard 2) (hT : T ∈ A.powersetCard 2)
    (hST : S ≠ T) : 1 ≤ |pairDiam S - pairDiam T| := by
  rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
  rcases Finset.mem_powersetCard.mp hT with ⟨hTA, hTcard⟩
  rcases Finset.card_eq_two.mp hScard with ⟨a, b, hab, rfl⟩
  rcases Finset.card_eq_two.mp hTcard with ⟨c, e, hce, rfl⟩
  have haA : a ∈ A := hSA (by simp)
  have hbA : b ∈ A := hSA (by simp)
  have hcA : c ∈ A := hTA (by simp)
  have heA : e ∈ A := hTA (by simp)
  have hsym : s(a, b) ≠ s(c, e) := sym2_ne_of_finset_pair_ne hST
  unfold pairDiam
  rw [diam_finset_pair, diam_finset_pair]
  exact hA a haA b hbA c hcA e heA hab hce hsym

theorem erdos_670.variants.choose_two (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : HasSeparatedDistances A) (hn : A.card ≠ 2) :
    (A.card.choose 2 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  by_cases hle1 : A.card ≤ 1
  · have h_zero : A.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h_zero, Nat.cast_zero]
    exact Metric.diam_nonneg
  · have hge3 : 3 ≤ A.card := by omega
    let P := A.powersetCard 2
    have hP_card : P.card = A.card.choose 2 := Finset.card_powersetCard 2 A
    have h_choose_pos : 1 ≤ A.card.choose 2 := Nat.choose_pos (by omega)
    rcases exists_ge_card_of_one_separated pairDiam (A.card.choose 2) P hP_card h_choose_pos
        (fun S hS => pairDiam_ge_one hA hge3 hS)
        (fun S hS T hT hST => pairDiam_separated hA hS hT hST) with
      ⟨S, hSP, hS_ge⟩
    have hSA : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ (A : Set (EuclideanSpace ℝ (Fin d))) :=
      Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hSP).1
    have h_bdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin d))) :=
      A.finite_toSet.isBounded
    have h_mono : pairDiam S ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) :=
      Metric.diam_mono hSA h_bdd
    linarith

end Erdos670
