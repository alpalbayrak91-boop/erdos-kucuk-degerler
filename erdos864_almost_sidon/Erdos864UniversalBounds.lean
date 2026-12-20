import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem #864: Universal Structural, Counting, and Reflection Theorems

## What this file proves (universal, quantified over all `A : Finset ℕ` and all `N : ℕ`, zero `decide`):
1. `hasAtMostOneRepeatedSum_of_subset`: subset heredity of `HasAtMostOneRepeatedSum`.
2. `hasAtMostOneRepeatedSum_image_add_iff`: exact translation invariance under `x ↦ x + c`.
3. `hasAtMostOneRepeatedSum_of_sidon`: every Sidon set satisfies `HasAtMostOneRepeatedSum`.
4. `card_sq_le_universal_bound` & `card_le_two_sqrt_universal`: universal pair-counting upper bound
   `#A * #A ≤ 4 * N` and `(#A : ℝ) ≤ 2 * Real.sqrt N` for every `A ⊆ Finset.Icc 1 N`.
5. `reflection_hasAtMostOneRepeatedSum`, `reflection_hasAtMostOneRepeatedSum_of_three_mul_lt`,
   and `reflection_card_eq_two_mul`: exact algebraic sufficiency and cardinality `2 * #S`
   for the Erdős–Freud reflection construction `S ∪ S.image (C - ·)`.

## What this file does NOT prove:
- Does NOT prove the open conjecture `erdos_864` (`#A ≤ (1 + ε) * (2 / √3) * √N`).
- Does NOT prove the asymptotic density theorem `erdos_864.variants.lower_bound` (which additionally
  requires constructing Sidon sets of size `(1 - ε) √M` in `[1, M]` via prime-power Singer sets).
- Definitions `sumRepresentations` and `HasAtMostOneRepeatedSum` match
  `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/864.lean`.
-/

open scoped Finset

namespace Erdos864

def sumRepresentations (A : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ A ×ˢ A | p.1 ≤ p.2 ∧ p.1 + p.2 = n}

def HasAtMostOneRepeatedSum (A : Finset ℕ) : Prop :=
  ∀ n m : ℕ, 1 < #(sumRepresentations A n) → 1 < #(sumRepresentations A m) → n = m

def IsSidonSet (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)

lemma sumRepresentations_subset {A B : Finset ℕ} (hBA : B ⊆ A) (n : ℕ) :
    sumRepresentations B n ⊆ sumRepresentations A n :=
  Finset.filter_subset_filter _ (Finset.product_subset_product hBA hBA)

theorem hasAtMostOneRepeatedSum_of_subset {A B : Finset ℕ}
    (hBA : B ⊆ A) (hA : HasAtMostOneRepeatedSum A) :
    HasAtMostOneRepeatedSum B := by
  intro n m hn hm
  exact hA n m
    (lt_of_lt_of_le hn (Finset.card_le_card (sumRepresentations_subset hBA n)))
    (lt_of_lt_of_le hm (Finset.card_le_card (sumRepresentations_subset hBA m)))

lemma card_sumRepresentations_image_add (A : Finset ℕ) (c n : ℕ) :
    #(sumRepresentations (A.image (· + c)) (n + 2 * c)) =
    #(sumRepresentations A n) := by
  symm
  refine Finset.card_bij (fun p _ => (p.1 + c, p.2 + c)) ?_ ?_ ?_
  · intro p hp
    simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hp ⊢
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, by omega, by omega⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨q1, q2⟩ hq
    simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hq
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hle, hsum⟩ := hq
    refine ⟨(a, b), ?_, rfl⟩
    simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, hb⟩, by omega, by omega⟩

theorem hasAtMostOneRepeatedSum_image_add (A : Finset ℕ) (c : ℕ)
    (hA : HasAtMostOneRepeatedSum A) :
    HasAtMostOneRepeatedSum (A.image (· + c)) := by
  intro n m hn hm
  have hge : ∀ k, 1 < #(sumRepresentations (A.image (· + c)) k) → 2 * c ≤ k := by
    intro k hk
    obtain ⟨⟨p1, p2⟩, hp⟩ := Finset.card_pos.1 (lt_trans Nat.zero_lt_one hk)
    simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hp
    obtain ⟨⟨⟨a, _, rfl⟩, ⟨b, _, rfl⟩⟩, _, hsum⟩ := hp
    omega
  have hn' : n = (n - 2 * c) + 2 * c := by have := hge n hn; omega
  have hm' : m = (m - 2 * c) + 2 * c := by have := hge m hm; omega
  rw [hn'] at hn; rw [hm'] at hm
  rw [card_sumRepresentations_image_add] at hn hm
  have := hA (n - 2 * c) (m - 2 * c) hn hm
  omega

theorem hasAtMostOneRepeatedSum_image_add_iff (A : Finset ℕ) (c : ℕ) :
    HasAtMostOneRepeatedSum (A.image (· + c)) ↔ HasAtMostOneRepeatedSum A := by
  refine ⟨fun h n m hn hm => ?_, hasAtMostOneRepeatedSum_image_add A c⟩
  rw [← card_sumRepresentations_image_add A c n] at hn
  rw [← card_sumRepresentations_image_add A c m] at hm
  have := h (n + 2 * c) (m + 2 * c) hn hm
  omega

theorem hasAtMostOneRepeatedSum_of_sidon {A : Finset ℕ} (hA : IsSidonSet (A : Set ℕ)) :
    HasAtMostOneRepeatedSum A := by
  intro n _ hn _
  exfalso
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hn
  simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product] at hp hq
  rcases hA p.1 (Finset.mem_coe.2 hp.1.1) q.1 (Finset.mem_coe.2 hq.1.1)
    p.2 (Finset.mem_coe.2 hp.1.2) q.2 (Finset.mem_coe.2 hq.1.2) (by omega)
    with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hpq (Prod.ext h1 h2)
  · exact hpq (Prod.ext (by omega) (by omega))

private lemma two_mul_card_unorderedPairs (A : Finset ℕ) :
    2 * #{p ∈ A ×ˢ A | p.1 ≤ p.2} = #A * (#A + 1) := by
  set P := {p ∈ A ×ˢ A | p.1 ≤ p.2}
  set D := {p ∈ A ×ˢ A | p.1 = p.2}
  set L := {p ∈ A ×ˢ A | p.1 < p.2}
  set U := {p ∈ A ×ˢ A | p.2 < p.1}
  have hD : #D = #A := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [D, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext heq (by omega)
    · intro a ha
      exact ⟨(a, a), by simp [D, ha], rfl⟩
  have hLU : #L = #U := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [L, U, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.swap_injective heq
    · intro q hq
      simp only [U, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨q.swap, by simp [L, hq.1.2, hq.1.1, hq.2], Prod.swap_swap q⟩
  have hPL : P = D ∪ L := by
    ext p; simp only [P, D, L, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro ⟨hmem, hle⟩
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr ⟨hmem, h⟩
      · exact Or.inl ⟨hmem, h⟩
    · rintro (⟨hmem, h⟩ | ⟨hmem, h⟩)
      · exact ⟨hmem, le_of_eq h⟩
      · exact ⟨hmem, le_of_lt h⟩
  have hdisj_DL : Disjoint D L := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [D, L, Finset.mem_filter] at hp₁ hp₂; omega
  have hcardP : #P = #D + #L := by rw [hPL, Finset.card_union_of_disjoint hdisj_DL]
  have hPU : A ×ˢ A = P ∪ U := by
    ext p; simp only [P, U, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hmem
      rcases le_or_gt p.1 p.2 with h | h
      · exact Or.inl ⟨hmem, h⟩
      · exact Or.inr ⟨hmem, h⟩
    · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
  have hdisj_PU : Disjoint P U := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P, U, Finset.mem_filter] at hp₁ hp₂; omega
  have hprod : #A * #A = #P + #U := by
    rw [← Finset.card_product, hPU, Finset.card_union_of_disjoint hdisj_PU]
  linarith [hD, hLU, hcardP, hprod]

private lemma two_mul_card_sumRepresentations_le (A : Finset ℕ) (s : ℕ) :
    2 * #(sumRepresentations A s) ≤ #A + 1 := by
  set R := sumRepresentations A s
  set D := {p ∈ R | p.1 = p.2}
  set L := {p ∈ R | p.1 ≠ p.2}
  have hsplit : #D + #L = #R := Finset.card_filter_add_card_filter_not _
  have hD : #D ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
    simp only [D, R, sumRepresentations, Finset.mem_filter] at hp hq
    exact Prod.ext (by omega) (by omega)
  set X := R.image Prod.fst
  set Y := L.image Prod.snd
  have hX_sub : X ⊆ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    simp only [R, sumRepresentations, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.1
  have hY_sub : Y ⊆ A := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    simp only [L, R, sumRepresentations, Finset.mem_filter, Finset.mem_product] at hq
    exact hq.1.1.2
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, hqx⟩ := Finset.mem_image.1 hy
    simp only [R, sumRepresentations, Finset.mem_filter] at hp
    simp only [L, R, sumRepresentations, Finset.mem_filter] at hq
    omega
  have hcardX : #X = #R := Finset.card_image_of_injOn fun p hp q hq heq => by
    simp only [Finset.mem_coe, R, sumRepresentations, Finset.mem_filter] at hp hq
    exact Prod.ext heq (by omega)
  have hcardY : #Y = #L := Finset.card_image_of_injOn fun p hp q hq heq => by
    simp only [Finset.mem_coe, L, R, sumRepresentations, Finset.mem_filter] at hp hq
    exact Prod.ext (by omega) heq
  have hXY_le : #R + #L ≤ #A := by
    calc #R + #L = #X + #Y := by rw [hcardX, hcardY]
      _ = #(X ∪ Y) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #A := Finset.card_le_card (Finset.union_subset hX_sub hY_sub)
  omega

theorem card_sq_le_universal_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : HasAtMostOneRepeatedSum A) :
    #A * #A ≤ 4 * N := by
  set P := {p ∈ A ×ˢ A | p.1 ≤ p.2}
  have h2P : 2 * #P = #A * (#A + 1) := two_mul_card_unorderedPairs A
  have hmul : #A * (#A + 1) = #A * #A + #A := by rw [Nat.mul_add, Nat.mul_one]
  have hsum_mem : ∀ p ∈ P, p.1 + p.2 ∈ Finset.Icc 2 (2 * N) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have h1 := Finset.mem_Icc.1 (hsub hp.1.1)
    have h2 := Finset.mem_Icc.1 (hsub hp.1.2)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hIcc : #(Finset.Icc 2 (2 * N)) = 2 * N - 1 := by
    rw [Nat.card_Icc]; omega
  by_cases hrep : ∃ s, 1 < #(sumRepresentations A s)
  · obtain ⟨s, hs⟩ := hrep
    have hs_mem : s ∈ Finset.Icc 2 (2 * N) := by
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (lt_trans Nat.zero_lt_one hs)
      simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product] at hp
      have := hsum_mem p (by simp [P, hp.1, hp.2.1])
      rwa [hp.2.2] at this
    have hN1 : 1 ≤ N := by
      have := Finset.mem_Icc.1 hs_mem; omega
    set P_eq := {p ∈ P | p.1 + p.2 = s}
    set P_ne := {p ∈ P | p.1 + p.2 ≠ s}
    have hP_eq : P_eq = sumRepresentations A s := by
      ext p; simp [P_eq, P, sumRepresentations, and_assoc]
    have hsplit : #P_eq + #P_ne = #P := Finset.card_filter_add_card_filter_not _
    have hbound_eq : 2 * #P_eq ≤ #A + 1 := by
      rw [hP_eq]; exact two_mul_card_sumRepresentations_le A s
    have hbound_ne : #P_ne ≤ 2 * N - 2 := by
      have hcard : #P_ne ≤ #((Finset.Icc 2 (2 * N)).erase s) :=
        Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
          (fun p hp => by
            simp only [Finset.mem_coe, P_ne, Finset.mem_filter] at hp
            exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hp.2, hsum_mem p hp.1⟩))
          (fun p hp q hq heq => by
            simp only [Finset.mem_coe, P_ne, P, Finset.mem_filter, Finset.mem_product] at hp hq
            have hle1 : #(sumRepresentations A (p.1 + p.2)) ≤ 1 := by
              by_contra hgt
              exact hp.2 (hA (p.1 + p.2) s (by omega) hs)
            exact Finset.card_le_one.1 hle1 p
              (Finset.mem_filter.2 ⟨Finset.mem_product.2 hp.1.1, hp.1.2, rfl⟩) q
              (Finset.mem_filter.2 ⟨Finset.mem_product.2 hq.1.1, hq.1.2, heq.symm⟩))
      rw [Finset.card_erase_of_mem hs_mem, hIcc] at hcard
      omega
    omega
  · push Not at hrep
    have hbound : #P ≤ 2 * N - 1 := by
      have hcard : #P ≤ #(Finset.Icc 2 (2 * N)) :=
        Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
          (fun p hp => Finset.mem_coe.2 (hsum_mem p (Finset.mem_coe.1 hp)))
          (fun p hp q hq heq => by
            simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp hq
            exact Finset.card_le_one.1 (hrep (p.1 + p.2)) p
              (Finset.mem_filter.2 ⟨Finset.mem_product.2 hp.1, hp.2, rfl⟩) q
              (Finset.mem_filter.2 ⟨Finset.mem_product.2 hq.1, hq.2, heq.symm⟩))
      rwa [hIcc] at hcard
    omega

theorem card_le_two_sqrt_universal {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : HasAtMostOneRepeatedSum A) :
    (#A : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hsq : (#A : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
    have h := card_sq_le_universal_bound hsub hA
    have : (#A : ℝ) * (#A : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast h
    linarith
  have hnonneg : 0 ≤ 2 * Real.sqrt (N : ℝ) := by positivity
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]

theorem reflection_hasAtMostOneRepeatedSum {S : Finset ℕ} {C : ℕ}
    (hS : IsSidonSet (S : Set ℕ))
    (hhalf : ∀ s ∈ S, 2 * s < C)
    (hcross : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b ≠ c + (C - d)) :
    HasAtMostOneRepeatedSum (S ∪ S.image (C - ·)) := by
  have key : ∀ n, 1 < #(sumRepresentations (S ∪ S.image (C - ·)) n) → n = C := by
    intro n hn
    obtain ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, hpq⟩ := Finset.one_lt_card.1 hn
    simp only [sumRepresentations, Finset.mem_filter, Finset.mem_product,
      Finset.mem_union, Finset.mem_image] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hp_le, hp_sum⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hq_le, hq_sum⟩ := hq
    rcases hp1 with hp1 | ⟨a, ha, rfl⟩ <;>
    rcases hp2 with hp2 | ⟨b, hb, rfl⟩ <;>
    rcases hq1 with hq1 | ⟨c, hc, rfl⟩ <;>
    rcases hq2 with hq2 | ⟨d, hd, rfl⟩
    · rcases hS _ hp1 _ hq1 _ hp2 _ hq2 (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hpq (Prod.ext h1 h2)).elim
      · exact (hpq (Prod.ext (by omega) (by omega))).elim
    · exact (hcross _ hp1 _ hp2 _ hq1 _ hd (by omega)).elim
    · have := hhalf _ hc; have := hhalf _ hq2; omega
    · have := hhalf _ hp1; have := hhalf _ hp2
      have := hhalf _ hc; have := hhalf _ hd; omega
    · exact (hcross _ hq1 _ hq2 _ hp1 _ hb (by omega)).elim
    · have := hhalf _ hb; have := hhalf _ hd
      rcases hS _ hp1 _ hq1 _ hd _ hb (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hpq (Prod.ext h1 (by omega))).elim
      · omega
    · have := hhalf _ hc; have := hhalf _ hq2; omega
    · have := hhalf _ hb; have := hhalf _ hc; have := hhalf _ hd
      exact (hcross _ hc _ hd _ hb _ hp1 (by omega)).elim
    · have := hhalf _ ha; have := hhalf _ hp2; omega
    · have := hhalf _ ha; have := hhalf _ hp2; omega
    · have := hhalf _ ha; have := hhalf _ hp2; omega
    · have := hhalf _ ha; have := hhalf _ hp2; omega
    · have := hhalf _ ha; have := hhalf _ hb
      have := hhalf _ hq1; have := hhalf _ hq2; omega
    · have := hhalf _ ha; have := hhalf _ hb; have := hhalf _ hd
      exact (hcross _ ha _ hb _ hd _ hq1 (by omega)).elim
    · have := hhalf _ hc; have := hhalf _ hq2; omega
    · have := hhalf _ ha; have := hhalf _ hb
      have := hhalf _ hc; have := hhalf _ hd
      rcases hS _ ha _ hc _ hb _ hd (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hpq (Prod.ext (by omega) (by omega))).elim
      · exact (hpq (Prod.ext (by omega) (by omega))).elim
  intro n m hn hm
  rw [key n hn, key m hm]

theorem reflection_hasAtMostOneRepeatedSum_of_three_mul_lt {S : Finset ℕ} {C : ℕ}
    (hS : IsSidonSet (S : Set ℕ)) (hbound : ∀ s ∈ S, 3 * s < C) :
    HasAtMostOneRepeatedSum (S ∪ S.image (C - ·)) :=
  reflection_hasAtMostOneRepeatedSum hS
    (fun s hs => by have := hbound s hs; omega)
    (fun a ha b hb _ _ d hd => by
      have := hbound a ha; have := hbound b hb; have := hbound d hd; omega)

theorem reflection_card_eq_two_mul {S : Finset ℕ} {C : ℕ}
    (hhalf : ∀ s ∈ S, 2 * s < C) :
    #(S ∪ S.image (C - ·)) = 2 * #S := by
  have hdisj : Disjoint S (S.image (C - ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y, hyS, hy_eq⟩ := Finset.mem_image.1 hy
    have := hhalf x hx; have := hhalf y hyS; omega
  have hinj : #(S.image (C - ·)) = #S := by
    refine Finset.card_image_of_injOn fun a ha b hb heq => ?_
    have := hhalf a ha; have := hhalf b hb; omega
  rw [Finset.card_union_of_disjoint hdisj, hinj]; omega

end Erdos864
