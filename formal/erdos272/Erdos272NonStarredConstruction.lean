import FormalConjectures.ErdosProblems.«272»

/-!
# Erdős 272: a family with no common element and C(N,2)+1 members

For every `N ≥ 3` this file proves, structurally (no `decide` over finite ranges in `N`, no
`native_decide`, no `sorry`, no extra axioms), that there is a family `A` of subsets of
`{1, ..., N}` with `IsArithInterSet N A`, `¬ IsStarred A` (no element lies in all members) and
`A.card = N.choose 2 + 1`
(`Erdos272.exists_nonStarred_card_choose_two_add_one`).

It does not prove the upper bound `t_ns(N) ≤ C(N,2) + 1`, the bound `t(13) ≥ 82`, the degree
theorem, or Erdős Problem 272 itself. `IsArithInterSet` and `maxArithInterCard` are those of
`FormalConjectures.ErdosProblems.«272»`; `IsStarred` is defined here.
-/
open Finset

namespace Erdos272

/-- A family is starred if some element lies in all of its members. -/
def IsStarred (A : Finset (Finset ℕ)) : Prop := ∃ x, ∀ S ∈ A, x ∈ S

private lemma isAPOfLength_of_card_one_or_two_L1 {I : Finset ℕ}
    (h1 : 1 ≤ I.card) (h2 : I.card ≤ 2) :
    ∃ l > 0, (SetLike.coe I).IsAPOfLength l := by
  have hcases : I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨2, by norm_num, by simpa using Nat.isAPOfLength_pair hlt⟩
    · refine ⟨2, by norm_num, ?_⟩
      rw [Finset.pair_comm]
      simpa using Nat.isAPOfLength_pair hgt

/-- For every `N ≥ 3` there is an AP-intersecting family with `C(N,2)+1` members and no common element
(construction: with `Q = {1..N} ∖ {z}`, all 2- and 3-element subsets containing `z`). -/
theorem exists_nonStarred_card_choose_two_add_one (N : ℕ) (hN : 3 ≤ N) :
    ∃ A : Finset (Finset ℕ), IsArithInterSet N A ∧ ¬ IsStarred A ∧ A.card = N.choose 2 + 1 := by
  classical
  let U : Finset ℕ := Finset.Icc 2 N
  have hUcard : U.card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  have h1notU : 1 ∉ U := by
    intro h
    have := mem_Icc.mp h
    omega
  let B : Finset (Finset ℕ) := U.powersetCard 1 ∪ U.powersetCard 2
  have hsubU : ∀ {X : Finset ℕ}, X ∈ B → X ⊆ U := by
    intro X hX
    simp only [B, mem_union, mem_powersetCard] at hX
    rcases hX with ⟨hXU, _⟩ | ⟨hXU, _⟩ <;> exact hXU
  have hnot1 : ∀ {X : Finset ℕ}, X ∈ B → 1 ∉ X := fun hX h1X ↦ h1notU (hsubU hX h1X)
  have hcard_ge1 : ∀ {X : Finset ℕ}, X ∈ B → 1 ≤ X.card := by
    intro X hX
    simp only [B, mem_union, mem_powersetCard] at hX
    rcases hX with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
  have hcard_le2 : ∀ {X : Finset ℕ}, X ∈ B → X.card ≤ 2 := by
    intro X hX
    simp only [B, mem_union, mem_powersetCard] at hX
    rcases hX with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
  have hd12 : Disjoint (U.powersetCard 1) (U.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    have hc1 := (mem_powersetCard.mp hX1).2
    have hc2 := (mem_powersetCard.mp hX2).2
    omega
  have hB_card : B.card = N.choose 2 := by
    rw [show B = U.powersetCard 1 ∪ U.powersetCard 2 from rfl,
      card_union_of_disjoint hd12, card_powersetCard, card_powersetCard,
      hUcard, Nat.choose_one_right]
    have hN1 : (N - 1) + 1 = N := by omega
    have hchoose : N.choose 2 = (N - 1).choose 2 + (N - 1) := by
      conv_lhs => rw [← hN1, Nat.choose_succ_succ', Nat.choose_one_right]
      simp only [Nat.reduceAdd]
      omega
    omega
  let A₁ : Finset (Finset ℕ) := B.image (insert 1)
  have hinj : Set.InjOn (insert 1) (B : Set (Finset ℕ)) := by
    intro X hX Y hY hXY
    have h1 := congrArg (fun S : Finset ℕ ↦ S.erase 1) hXY
    simpa [Finset.erase_insert (hnot1 hX), Finset.erase_insert (hnot1 hY)] using h1
  have hA₁_card : A₁.card = N.choose 2 := by
    rw [Finset.card_image_of_injOn hinj, hB_card]
  have hU_notMem_A₁ : U ∉ A₁ := by
    intro hU
    obtain ⟨X, _, hXU⟩ := mem_image.mp hU
    have h1in : 1 ∈ U := by
      rw [← hXU]
      exact mem_insert_self 1 X
    exact h1notU h1in
  let A : Finset (Finset ℕ) := insert U A₁
  refine ⟨A, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro S hS
      rw [mem_powerset]
      intro z hz
      rcases mem_insert.mp hS with rfl | hSA₁
      · have := mem_Icc.mp hz
        exact mem_Icc.mpr ⟨by omega, this.2⟩
      · obtain ⟨X, hX, rfl⟩ := mem_image.mp hSA₁
        rcases mem_insert.mp hz with rfl | hzX
        · exact mem_Icc.mpr ⟨le_rfl, by omega⟩
        · have := mem_Icc.mp (hsubU hX hzX)
          exact mem_Icc.mpr ⟨by omega, this.2⟩
    · intro S hS T hT hne
      rcases mem_insert.mp hS with rfl | hSA₁
      · rcases mem_insert.mp hT with rfl | hTA₁
        · exact (hne rfl).elim
        · obtain ⟨X, hX, rfl⟩ := mem_image.mp hTA₁
          have hinter : U ∩ insert 1 X = X := by
            ext z
            simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨hzU, rfl | hzX⟩
              · exact (h1notU hzU).elim
              · exact hzX
            · intro hzX
              exact ⟨hsubU hX hzX, Or.inr hzX⟩
          rw [hinter]
          exact isAPOfLength_of_card_one_or_two_L1 (hcard_ge1 hX) (hcard_le2 hX)
      · rcases mem_insert.mp hT with rfl | hTA₁
        · obtain ⟨X, hX, rfl⟩ := mem_image.mp hSA₁
          have hinter : insert 1 X ∩ U = X := by
            ext z
            simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨rfl | hzX, hzU⟩
              · exact (h1notU hzU).elim
              · exact hzX
            · intro hzX
              exact ⟨Or.inr hzX, hsubU hX hzX⟩
          rw [hinter]
          exact isAPOfLength_of_card_one_or_two_L1 (hcard_ge1 hX) (hcard_le2 hX)
        · obtain ⟨X, hX, rfl⟩ := mem_image.mp hSA₁
          obtain ⟨Y, hY, rfl⟩ := mem_image.mp hTA₁
          have hXYne : X ≠ Y := fun h ↦ hne (h ▸ rfl)
          have hinter : insert 1 X ∩ insert 1 Y = insert 1 (X ∩ Y) := by
            ext z; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun hx ↦ h2.elim Or.inl (fun hy ↦ Or.inr ⟨hx, hy⟩)),
              fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, Or.inl h1⟩) (fun ⟨hx, hy⟩ ↦ ⟨Or.inr hx, Or.inr hy⟩)⟩
          rw [hinter]
          have h1notXY : 1 ∉ X ∩ Y := fun h ↦ hnot1 hX (mem_inter.mp h).1
          have hcard_inter : (insert 1 (X ∩ Y)).card = (X ∩ Y).card + 1 :=
            card_insert_of_notMem h1notXY
          have hXY_le1 : (X ∩ Y).card ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ (X ∩ Y).card := by omega
            have hXeq : X ∩ Y = X :=
              eq_of_subset_of_card_le inter_subset_left ((hcard_le2 hX).trans h2)
            have hYeq : X ∩ Y = Y :=
              eq_of_subset_of_card_le inter_subset_right ((hcard_le2 hY).trans h2)
            exact hXYne (hXeq.symm.trans hYeq)
          exact isAPOfLength_of_card_one_or_two_L1 (by omega) (by omega)
  · rintro ⟨x, hx⟩
    have hxU : x ∈ U := hx U (mem_insert_self U A₁)
    have hx_bounds := mem_Icc.mp hxU
    let u : ℕ := if x = 2 then 3 else 2
    have huU : u ∈ U := by
      dsimp only [u]
      split_ifs <;> exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hxu : x ≠ u := by
      dsimp only [u]
      split_ifs with h <;> omega
    have hsingB : ({u} : Finset ℕ) ∈ B := by
      simp only [B, mem_union, mem_powersetCard]
      left
      exact ⟨singleton_subset_iff.mpr huU, card_singleton u⟩
    have hmemA : insert 1 ({u} : Finset ℕ) ∈ A :=
      mem_insert_of_mem (mem_image.mpr ⟨{u}, hsingB, rfl⟩)
    have hx_in := hx _ hmemA
    simp only [mem_insert, mem_singleton] at hx_in
    rcases hx_in with hx1 | hxu_eq
    · omega
    · exact hxu hxu_eq
  · rw [card_insert_of_notMem hU_notMem_A₁, hA₁_card]

#print axioms Erdos272.exists_nonStarred_card_choose_two_add_one

end Erdos272
