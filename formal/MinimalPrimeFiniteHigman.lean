/-
Copyright (c) 2026 AlpLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Formal proof of `MinimalPrime.minimal_primes_finite_in_every_base` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/MinimalPrime.lean`).

Scope:
- Proves that for every natural number base `b`, the set of base-`b` minimal primes
  `{p : ℕ | IsMinimalPrimeInBase b p}` is finite, via Higman's Lemma
  (`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`) applied to
  base-`b` digit lists over the finite alphabet `{d : ℕ | d < b}`.
- Does NOT classify the explicit 26 base-10 minimal primes or resolve the open
  base-17 `F1{9}` question.
-/
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFoundedSet

namespace MinimalPrime

def IsMinimalPrimeInBase (b p : ℕ) : Prop :=
  2 ≤ b ∧ p.Prime ∧ ¬∃ q : ℕ, q.Prime ∧ q ≠ p ∧ (Nat.digits b q).Sublist (Nat.digits b p)

private lemma sublistForall₂_eq_iff {α : Type*} {l₁ l₂ : List α} :
    List.SublistForall₂ (· = ·) l₁ l₂ ↔ l₁.Sublist l₂ := by
  simp [List.sublistForall₂_iff, List.forall₂_eq_eq_eq]

theorem minimal_primes_finite_in_every_base (b : ℕ) :
    {p : ℕ | IsMinimalPrimeInBase b p}.Finite := by
  by_cases hb : 2 ≤ b
  · have hb1 : 1 < b := Nat.lt_of_lt_of_le Nat.one_lt_two hb
    let S : Set ℕ := {p : ℕ | IsMinimalPrimeInBase b p}
    let T : Set (List ℕ) := (Nat.digits b) '' S
    have h_alpha : ({d : ℕ | d < b}).PartiallyWellOrderedOn (· = ·) :=
      (Set.finite_lt_nat b).partiallyWellOrderedOn
    have h_lists :
        {l : List ℕ | ∀ d, d ∈ l → d ∈ ({d : ℕ | d < b} : Set ℕ)}.PartiallyWellOrderedOn
          (List.SublistForall₂ (· = ·)) :=
      h_alpha.partiallyWellOrderedOn_sublistForall₂ (· = ·)
    have h_sub : T ⊆ {l : List ℕ | ∀ d, d ∈ l → d ∈ ({d : ℕ | d < b} : Set ℕ)} := by
      rintro l ⟨p, -, rfl⟩ d hd
      exact Nat.digits_lt_base hb1 hd
    have h_pwo : T.PartiallyWellOrderedOn (List.SublistForall₂ (· = ·)) :=
      h_lists.mono h_sub
    have h_anti : IsAntichain (List.SublistForall₂ (· = ·)) T := by
      rintro l₁ ⟨q, hq, rfl⟩ l₂ ⟨p, hp, rfl⟩ hne hrel
      have hqp : q ≠ p := fun h => hne (by rw [h])
      have hsublist : (Nat.digits b q).Sublist (Nat.digits b p) :=
        sublistForall₂_eq_iff.mp hrel
      exact hp.2.2 ⟨q, hq.2.1, hqp, hsublist⟩
    have hT_fin : T.Finite := h_anti.finite_of_partiallyWellOrderedOn h_pwo
    have hinj : Set.InjOn (Nat.digits b) S := by
      intro x _ y _ hxy
      have hx := Nat.ofDigits_digits b x
      have hy := Nat.ofDigits_digits b y
      rw [← hx, ← hy, hxy]
    exact hT_fin.of_finite_image hinj
  · have h_empty : {p : ℕ | IsMinimalPrimeInBase b p} = ∅ := by
      ext p
      simp [IsMinimalPrimeInBase, hb]
    rw [h_empty]
    exact Set.finite_empty

end MinimalPrime
