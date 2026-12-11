import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Basic

/-!
# Dean's Conjecture (Seymour's Second Neighborhood Conjecture for Tournaments)

Standalone Lean 4 + Mathlib universal symbolic proof of
`SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture.variants.tournament`
from `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/SeymourSecondNeighborhoodConjecture.lean`),
following Havet and Thomassé (2000), *Median orders of tournaments: a tool for the second
neighborhood problem and Sumner's conjecture*, J. Graph Theory 35(4):244-256.
-/

namespace Digraph

/-- A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge. Matches `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`. -/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

open Finset

namespace SeymourSecondNeighborhoodConjecture

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The (first) out-neighbourhood `N⁺(v)` of `v`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => D.Adj v w

/-- The **second out-neighbourhood** `N⁺⁺(v)` of `v`. -/
def secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w

end Definitions

section HavetThomasse

/-- Tournament predicate on `Fin n`. -/
private def IsTourn (n : ℕ) (R : Fin n → Fin n → Prop) : Prop :=
  (∀ x, ¬ R x x) ∧ (∀ x y, x ≠ y → (R x y ↔ ¬ R y x))

/-- Right-sided feedback property of a local median order on `Fin n`. -/
private def HasFeedback (n : ℕ) (R : Fin n → Fin n → Prop) [DecidableRel R] : Prop :=
  ∀ i j : Fin n, i ≤ j →
    (univ.filter fun k : Fin n => i ≤ k ∧ k < j ∧ R j k).card ≤
    (univ.filter fun k : Fin n => i ≤ k ∧ k < j ∧ R k j).card

/-- Forward-arc count of a vertex ordering `σ : Equiv.Perm (Fin n)`. -/
private def fwdCount {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ R (σ p.1) (σ p.2)).card

/-- Cyclic shift on `[i, j]` sending `i ↦ j` and `k ↦ k - 1` for `i < k ≤ j`. -/
private def cycleShift {n : ℕ} (i j : Fin n) (hij : i ≤ j) : Equiv.Perm (Fin n) where
  toFun k :=
    if h1 : k = i then j
    else if h2 : i < k ∧ k ≤ j then ⟨k.val - 1, by omega⟩
    else k
  invFun k :=
    if h1 : k = j then i
    else if h2 : i ≤ k ∧ k < j then ⟨k.val + 1, by omega⟩
    else k
  left_inv k := by
    dsimp only
    have hij' : i.val ≤ j.val := hij
    by_cases h1 : k = i
    · subst h1; simp
    · by_cases h2 : i < k ∧ k ≤ j
      · have hval : (if h : k = i then j else if h' : i < k ∧ k ≤ j then ⟨k.val - 1, by omega⟩ else k) =
            ⟨k.val - 1, by omega⟩ := by simp [h1, h2]
        rw [hval]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, not_and_or, not_lt, not_le] at * <;> omega
      · have hval : (if h : k = i then j else if h' : i < k ∧ k ≤ j then ⟨k.val - 1, by omega⟩ else k) =
            k := by simp [h1, h2]
        rw [hval]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, not_and_or, not_lt, not_le] at * <;> omega
  right_inv k := by
    dsimp only
    have hij' : i.val ≤ j.val := hij
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : i ≤ k ∧ k < j
      · have hval : (if h : k = j then i else if h' : i ≤ k ∧ k < j then ⟨k.val + 1, by omega⟩ else k) =
            ⟨k.val + 1, by omega⟩ := by simp [h1, h2]
        rw [hval]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, not_and_or, not_lt, not_le] at * <;> omega
      · have hval : (if h : k = j then i else if h' : i ≤ k ∧ k < j then ⟨k.val + 1, by omega⟩ else k) =
            k := by simp [h1, h2]
        rw [hval]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, not_and_or, not_lt, not_le] at * <;> omega

/-- Every median order satisfies `HasFeedback`. -/
private lemma hasFeedback_of_max_fwd {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (σ : Equiv.Perm (Fin n)) (hmax : ∀ τ : Equiv.Perm (Fin n), fwdCount R τ ≤ fwdCount R σ) :
    HasFeedback n (fun a b => R (σ a) (σ b)) := by
  intro i j hij
  let τ := cycleShift i j hij
  let R' : Fin n → Fin n → Prop := fun a b => R (σ a) (σ b)
  have hle : fwdCount R (τ.trans σ) ≤ fwdCount R σ := hmax (τ.trans σ)
  let S1 := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ R' p.1 p.2
  let S2 := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ R' (τ p.1) (τ p.2)
  have hS : S2.card ≤ S1.card := hle
  let F1 := S1.filter fun p => p.2 = j ∧ i ≤ p.1 ∧ p.1 < j
  let P1 := S1.filter fun p => ¬ (p.2 = j ∧ i ≤ p.1 ∧ p.1 < j)
  let F2 := S2.filter fun p => p.1 = i ∧ i < p.2 ∧ p.2 ≤ j
  let P2 := S2.filter fun p => ¬ (p.1 = i ∧ i < p.2 ∧ p.2 ≤ j)
  have hcard1 : S1.card = F1.card + P1.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hcard2 : S2.card = F2.card + P2.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hP : P2.card = P1.card := by
    refine Finset.card_bij (fun p _ => (τ p.1, τ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [P2, S2, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨⟨hlt, hR⟩, hnot⟩
      simp only [P1, S1, mem_filter, mem_univ, true_and]
      have hτ_lt : τ p.1 < τ p.2 := by
        dsimp only [τ, cycleShift, Equiv.coe_fn_mk]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
      have hnot' : ¬ (τ p.2 = j ∧ i ≤ τ p.1 ∧ τ p.1 < j) := by
        rintro ⟨h2j, h1i, _⟩
        have hp2 : p.2 = i := by
          have := congrArg τ.symm h2j
          simp only [Equiv.symm_apply_apply] at this
          rw [this]; dsimp [τ, cycleShift]; simp
        have hlt_i : p.1 < i := lt_of_lt_of_eq hlt hp2
        have hτ1 : τ p.1 = p.1 := by
          dsimp only [τ, cycleShift, Equiv.coe_fn_mk]
          split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
        rw [hτ1] at h1i
        exact not_le_of_gt hlt_i h1i
      exact ⟨⟨hτ_lt, hR⟩, hnot'⟩
    · intro p1 _ p2 _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext (τ.injective h1) (τ.injective h2)
    · intro q hq
      simp only [P1, S1, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨⟨hlt, hR⟩, hnot⟩
      refine ⟨(τ.symm q.1, τ.symm q.2), ?_, by simp⟩
      simp only [P2, S2, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      have hsymm_lt : τ.symm q.1 < τ.symm q.2 := by
        dsimp only [τ, cycleShift, Equiv.coe_fn_symm_mk]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
      have hnot2 : ¬ (τ.symm q.1 = i ∧ i < τ.symm q.2 ∧ τ.symm q.2 ≤ j) := by
        rintro ⟨h1i, _, h2j⟩
        have hq1 : q.1 = j := by
          have := congrArg τ h1i
          simp only [Equiv.apply_symm_apply] at this
          rw [this]; dsimp [τ, cycleShift]; simp
        have hlt2 : j < q.2 := lt_of_eq_of_lt hq1.symm hlt
        have hτ2 : τ.symm q.2 = q.2 := by
          dsimp only [τ, cycleShift, Equiv.coe_fn_symm_mk]
          split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
        rw [hτ2] at h2j
        exact not_le_of_gt hlt2 h2j
      exact ⟨⟨hsymm_lt, hR⟩, hnot2⟩
  have hF : F2.card ≤ F1.card := by omega
  have hF1 : F1.card = (univ.filter fun k : Fin n => i ≤ k ∧ k < j ∧ R' k j).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [F1, S1, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨⟨_, hR⟩, rfl, h1, h2⟩
      simp [h1, h2, hR]
    · intro p1 hp1 p2 hp2 heq
      simp only [F1, mem_filter] at hp1 hp2
      exact Prod.ext heq (hp1.2.1.trans hp2.2.1.symm)
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      refine ⟨(k, j), ?_, rfl⟩
      simp [F1, S1, hk.1, hk.2.1, hk.2.2]
  have hF2 : F2.card = (univ.filter fun k : Fin n => i ≤ k ∧ k < j ∧ R' j k).card := by
    refine Finset.card_bij (fun p _ => τ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [F2, S2, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨⟨_, hR⟩, h1, h2, h3⟩
      have hτ1 : τ p.1 = j := by rw [h1]; dsimp [τ, cycleShift]; simp
      rw [hτ1] at hR
      have hτ2 : i ≤ τ p.2 ∧ τ p.2 < j := by
        dsimp only [τ, cycleShift, Equiv.coe_fn_mk]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
      simp [hτ2.1, hτ2.2, hR]
    · intro p1 hp1 p2 hp2 heq
      simp only [F2, mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (τ.injective heq)
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      refine ⟨(i, τ.symm k), ?_, by simp⟩
      have hsymm : i < τ.symm k ∧ τ.symm k ≤ j := by
        dsimp only [τ, cycleShift, Equiv.coe_fn_symm_mk]
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
      have hτi : τ i = j := by dsimp [τ, cycleShift]; simp
      simp [F2, S2, hsymm.1, hsymm.2, hτi, hk.2.2]
  rw [← hF1, ← hF2]
  exact hF

/-- Existence of a median order on `Fin n`. -/
private lemma exists_median_order (n : ℕ) (R : Fin n → Fin n → Prop) [DecidableRel R] :
    ∃ σ : Equiv.Perm (Fin n), HasFeedback n (fun a b => R (σ a) (σ b)) := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fwdCount R) hne
  exact ⟨σ, hasFeedback_of_max_fwd R σ fun τ => hmax τ (Finset.mem_univ τ)⟩

/-- Havet-Thomassé (2000), Theorem 1: In any local median order of a nonempty tournament on `Fin n`,
the feed vertex `last` has at least as many good vertices as out-neighbors. -/
private lemma havet_thomasse_feed (n : ℕ) :
    ∀ (hn : 0 < n) (R : Fin n → Fin n → Prop) [DecidableRel R],
      IsTourn n R → HasFeedback n R →
      let last : Fin n := ⟨n - 1, by omega⟩
      (univ.filter fun k : Fin n => R last k).card ≤
      (univ.filter fun k : Fin n => R k last ∧ ∃ a : Fin n, a < k ∧ R last a ∧ R a k).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn R _ hT hFB
    dsimp only
    let last : Fin n := ⟨n - 1, by omega⟩
    let A := univ.filter fun k : Fin n => R last k
    let Good := univ.filter fun k : Fin n => R k last ∧ ∃ a : Fin n, a < k ∧ R last a ∧ R a k
    let Bad := univ.filter fun k : Fin n => R k last ∧ ¬ ∃ a : Fin n, a < k ∧ R last a ∧ R a k
    by_cases hBad : Bad.Nonempty
    · let m : Fin n := Bad.min' hBad
      have hm_mem : m ∈ Bad := Bad.min'_mem hBad
      have hm_in : R m last := (mem_filter.mp hm_mem).2.1
      have hm_nobad : ∀ a : Fin n, a < m → R last a → ¬ R a m := by
        intro a ham ha hRam
        exact (mem_filter.mp hm_mem).2.2 ⟨a, ham, ha, hRam⟩
      have hm_lt_last : m < last := by
        have hne : m ≠ last := by intro h; rw [h] at hm_in; exact hT.1 last hm_in
        have hval : m.val ≠ n - 1 := fun h => hne (Fin.ext h)
        show m.val < n - 1; omega
      have hm_notA : m ∉ A := by
        simp only [A, mem_filter, mem_univ, true_and]
        exact (hT.2 m last (ne_of_lt hm_lt_last)).mp hm_in
      let Ad := A.filter fun k => k < m
      let Au := A.filter fun k => m < k
      have hA_split : A.card = Ad.card + Au.card := by
        have hdisj : Disjoint Ad Au := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          exact not_lt_of_gt (mem_filter.mp hk1).2 (mem_filter.mp hk2).2
        have hunion : A = Ad ∪ Au := by
          ext k
          simp only [Ad, Au, mem_union, mem_filter]
          constructor
          · intro hk
            rcases lt_trichotomy k m with hlt | rfl | hgt
            · exact Or.inl ⟨hk, hlt⟩
            · exact absurd hk hm_notA
            · exact Or.inr ⟨hk, hgt⟩
          · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      let Gd := Good.filter fun k => k < m
      let Gu := Good.filter fun k => m < k
      have hG_split : Gd.card + Gu.card ≤ Good.card := by
        have hdisj : Disjoint Gd Gu := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          exact not_lt_of_gt (mem_filter.mp hk1).2 (mem_filter.mp hk2).2
        rw [← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_le_card ?_
        intro k hk
        simp only [Gd, Gu, mem_union, mem_filter] at hk
        rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have h_down : Ad.card ≤ Gd.card := by
        let z : Fin n := ⟨0, hn⟩
        have hsub1 : Ad ⊆ univ.filter fun k : Fin n => z ≤ k ∧ k < m ∧ R m k := by
          intro k hk
          simp only [Ad, A, mem_filter, mem_univ, true_and] at hk ⊢
          refine ⟨show z.val ≤ k.val from Nat.zero_le _, hk.2, ?_⟩
          exact (hT.2 m k (ne_of_gt hk.2)).mpr (hm_nobad k hk.2 hk.1)
        have hsub2 : (univ.filter fun k : Fin n => z ≤ k ∧ k < m ∧ R k m) ⊆ Gd := by
          intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk
          simp only [Gd, Good, mem_filter, mem_univ, true_and]
          have hne_last : k ≠ last := ne_of_lt (lt_trans hk.2.1 hm_lt_last)
          have hk_in : R k last := by
            rw [hT.2 k last hne_last]
            intro hlk
            exact hm_nobad k hk.2.1 hlk hk.2.2
          have hk_good : ∃ a : Fin n, a < k ∧ R last a ∧ R a k := by
            by_contra hnob
            have hk_bad : k ∈ Bad := mem_filter.mpr ⟨mem_univ k, hk_in, hnob⟩
            exact not_le_of_gt hk.2.1 (Bad.min'_le k hk_bad)
          exact ⟨⟨hk_in, hk_good⟩, hk.2.1⟩
        exact (Finset.card_le_card hsub1).trans ((hFB z m (show z.val ≤ m.val from Nat.zero_le _)).trans (Finset.card_le_card hsub2))
      have h_up : Au.card ≤ Gu.card := by
        let n' := n - (m.val + 1)
        have hn'_pos : 0 < n' := by have : m.val < n - 1 := hm_lt_last; omega
        have hn'_lt : n' < n := by omega
        let emb : Fin n' → Fin n := fun x => ⟨m.val + 1 + x.val, by omega⟩
        let Ru : Fin n' → Fin n' → Prop := fun x y => R (emb x) (emb y)
        have hTu : IsTourn n' Ru := by
          refine ⟨fun x => hT.1 (emb x), fun x y hxy => ?_⟩
          have hemb : emb x ≠ emb y := by
            intro h; apply hxy; ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
          exact hT.2 (emb x) (emb y) hemb
        have hFBu : HasFeedback n' Ru := by
          intro i' j' hij'
          have hij : emb i' ≤ emb j' := by show m.val + 1 + _ ≤ m.val + 1 + _; omega
          have hfb := hFB (emb i') (emb j') hij
          have hL : (univ.filter fun k : Fin n' => i' ≤ k ∧ k < j' ∧ Ru j' k).card =
              (univ.filter fun k : Fin n => emb i' ≤ k ∧ k < emb j' ∧ R (emb j') k).card := by
            refine Finset.card_bij (fun k _ => emb k) ?_ ?_ ?_
            · intro k hk
              simp only [mem_filter, mem_univ, true_and] at hk ⊢
              exact ⟨by show m.val + 1 + _ ≤ m.val + 1 + _; omega, by show m.val + 1 + _ < m.val + 1 + _; omega, hk.2.2⟩
            · intro k1 _ k2 _ h
              ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
            · intro k hk
              simp only [mem_filter, mem_univ, true_and] at hk
              have hk_ge : m.val + 1 ≤ k.val := by
                have : m.val + 1 + i'.val ≤ k.val := hk.1; omega
              refine ⟨⟨k.val - (m.val + 1), by omega⟩, ?_, by ext; dsimp [emb]; omega⟩
              simp only [mem_filter, mem_univ, true_and, Ru]
              refine ⟨?_, ?_, ?_⟩
              · simp [Fin.le_def]; have : m.val + 1 + i'.val ≤ k.val := hk.1; omega
              · have : k.val < m.val + 1 + j'.val := hk.2.1; show k.val - (m.val + 1) < j'.val; omega
              · convert hk.2.2 using 2; ext; dsimp [emb]; omega
          have hR : (univ.filter fun k : Fin n' => i' ≤ k ∧ k < j' ∧ Ru k j').card =
              (univ.filter fun k : Fin n => emb i' ≤ k ∧ k < emb j' ∧ R k (emb j')).card := by
            refine Finset.card_bij (fun k _ => emb k) ?_ ?_ ?_
            · intro k hk
              simp only [mem_filter, mem_univ, true_and] at hk ⊢
              exact ⟨by show m.val + 1 + _ ≤ m.val + 1 + _; omega, by show m.val + 1 + _ < m.val + 1 + _; omega, hk.2.2⟩
            · intro k1 _ k2 _ h
              ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
            · intro k hk
              simp only [mem_filter, mem_univ, true_and] at hk
              have hk_ge : m.val + 1 ≤ k.val := by
                have : m.val + 1 + i'.val ≤ k.val := hk.1; omega
              refine ⟨⟨k.val - (m.val + 1), by omega⟩, ?_, by ext; dsimp [emb]; omega⟩
              simp only [mem_filter, mem_univ, true_and, Ru]
              refine ⟨?_, ?_, ?_⟩
              · simp [Fin.le_def]; have : m.val + 1 + i'.val ≤ k.val := hk.1; omega
              · have : k.val < m.val + 1 + j'.val := hk.2.1; show k.val - (m.val + 1) < j'.val; omega
              · convert hk.2.2 using 2; ext; dsimp [emb]; omega
          rw [hL, hR]; exact hfb
        have hih := ih n' hn'_lt hn'_pos Ru hTu hFBu
        dsimp only at hih
        let last' : Fin n' := ⟨n' - 1, by omega⟩
        have hlast_eq : emb last' = last := by ext; dsimp [emb, last', last, n']; omega
        have hAu_eq : Au.card = (univ.filter fun k : Fin n' => Ru last' k).card := by
          refine Finset.card_bij (fun k hk => ⟨k.val - (m.val + 1), by omega⟩) ?_ ?_ ?_
          · intro k hk
            simp only [Au, A, mem_filter, mem_univ, true_and] at hk ⊢
            simp only [Ru, hlast_eq]
            convert hk.1 using 2
            ext; dsimp [emb]; have : m.val < k.val := hk.2; omega
          · intro k1 hk1 k2 hk2 h
            have h1 := (mem_filter.mp hk1).2
            have h2 := (mem_filter.mp hk2).2
            have hv := congrArg Fin.val h; dsimp at hv
            have h1v : m.val < k1.val := h1; have h2v : m.val < k2.val := h2; ext; omega
          · intro x hx
            simp only [mem_filter, mem_univ, true_and, Ru, hlast_eq] at hx
            refine ⟨emb x, ?_, by ext; dsimp [emb]; omega⟩
            simp only [Au, A, mem_filter, mem_univ, true_and]
            exact ⟨hx, by show m.val < m.val + 1 + _; omega⟩
        have hGu_le : (univ.filter fun k : Fin n' =>
            Ru k last' ∧ ∃ a : Fin n', a < k ∧ Ru last' a ∧ Ru a k).card ≤ Gu.card := by
          refine Finset.card_le_card_of_injOn emb ?_ ?_
          · intro x hx
            simp only [mem_coe, mem_filter, mem_univ, true_and, Ru, hlast_eq] at hx
            rcases hx with ⟨hxin, a, hax, ha1, ha2⟩
            simp only [mem_coe, Gu, Good, mem_filter, mem_univ, true_and]
            refine ⟨⟨hxin, emb a, ?_, ha1, ha2⟩, by show m.val < m.val + 1 + _; omega⟩
            show m.val + 1 + a.val < m.val + 1 + x.val; have : a.val < x.val := hax; omega
          · intro x1 _ x2 _ h
            ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
        rw [hAu_eq]
        exact hih.trans hGu_le
      change A.card ≤ Good.card
      omega
    · let z : Fin n := ⟨0, hn⟩
      have hA_eq : A = univ.filter fun k : Fin n => z ≤ k ∧ k < last ∧ R last k := by
        ext k
        simp only [A, mem_filter, mem_univ, true_and]
        constructor
        · intro hk
          have hne : k ≠ last := by intro h; rw [h] at hk; exact hT.1 last hk
          exact ⟨show z.val ≤ k.val from Nat.zero_le _, by have : k.val ≠ n - 1 := fun h => hne (Fin.ext h); show k.val < n - 1; omega, hk⟩
        · exact fun h => h.2.2
      have hG_sub : (univ.filter fun k : Fin n => z ≤ k ∧ k < last ∧ R k last) ⊆ Good := by
        intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        simp only [Good, mem_filter, mem_univ, true_and]
        refine ⟨hk.2.2, ?_⟩
        by_contra hnob
        exact hBad ⟨k, mem_filter.mpr ⟨mem_univ k, hk.2.2, hnob⟩⟩
      change A.card ≤ Good.card
      rw [hA_eq]
      exact (hFB z last (show z.val ≤ last.val from Nat.zero_le _)).trans (Finset.card_le_card hG_sub)

end HavetThomasse

/--
**Tournaments (Dean's conjecture; proved by Fisher 1996, and again by Havet–Thomassé 2000).**

Every tournament has a vertex whose second out-neighbourhood is at least as large as its first.
-/
theorem seymour_second_neighborhood_conjecture.variants.tournament
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsTournament) :
    ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let R₀ : Fin n → Fin n → Prop := fun a b => D.Adj (e a) (e b)
  obtain ⟨σ, hFB⟩ := exists_median_order n R₀
  let φ : Fin n ≃ V := σ.trans e
  let R : Fin n → Fin n → Prop := fun a b => D.Adj (φ a) (φ b)
  have hT : IsTourn n R := by
    refine ⟨fun a => hD.1 (φ a), fun a b hab => ?_⟩
    exact hD.2 (φ a) (φ b) (fun h => hab (φ.injective h))
  have hmain := havet_thomasse_feed n hn R hT hFB
  dsimp only at hmain
  let last : Fin n := ⟨n - 1, by omega⟩
  refine ⟨φ last, ?_⟩
  have hOut : (outNeighbors D (φ last)).card = (univ.filter fun k : Fin n => R last k).card := by
    refine Finset.card_bij (fun w _ => φ.symm w) ?_ ?_ ?_
    · intro w hw
      simp only [outNeighbors, mem_filter, mem_univ, true_and] at hw ⊢
      simpa [R] using hw
    · intro w1 _ w2 _ h; exact φ.symm.injective h
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      exact ⟨φ k, by simpa [outNeighbors, R] using hk, by simp⟩
  have hSec : (univ.filter fun k : Fin n =>
      R k last ∧ ∃ a : Fin n, a < k ∧ R last a ∧ R a k).card ≤
      (secondOutNeighbors D (φ last)).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro k hk
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hk
      rcases hk with ⟨hk_in, a, _, ha1, ha2⟩
      have hne : φ k ≠ φ last := by
        intro h; exact hD.1 (φ last) (by simpa [R, h] using hk_in)
      have hnot : ¬ D.Adj (φ last) (φ k) :=
        (hD.2 (φ k) (φ last) hne).mp hk_in
      simp only [mem_coe, secondOutNeighbors, mem_filter, mem_univ, true_and]
      exact ⟨hne, hnot, φ a, ha1, ha2⟩
    · intro k1 _ k2 _ h; exact φ.injective h
  rw [hOut]
  exact hmain.trans hSec

#print axioms seymour_second_neighborhood_conjecture.variants.tournament

end SeymourSecondNeighborhoodConjecture
