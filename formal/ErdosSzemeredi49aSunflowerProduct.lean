import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat

/-!
# Erdos-Szemeredi 3-Sunflower-Free Families (FormalConjectures/OptimizationConstants/49a, PR #9071)

## What this file proves:
1. **Antichain-Product Theorem** (`antichain_product_threeSunflowerFree` and finite
   `antichain_product_threeSunflowerFreeFinset`, `card_disjointProdFinset`): For any types
   `alpha`, `beta`, if `F` is an antichain and 3-sunflower-free and `G` is 3-sunflower-free,
   then `F x_sqcup G` is 3-sunflower-free (and in the finite case `|F x_sqcup G| = |F| * |G|`).
2. **Counterexample to PR #9071 docstring claim** (`counterexample_F1_prod_F1`,
   `not_threeSunflowerFree_F1_prod_F1`): `F1 = {empty, {0}}` on `Fin 1` is 3-sunflower-free
   of size 2, yet `F1 x_sqcup F1` (size 4) contains the 3-sunflower `{empty, {inl 0}, {inr 0}}`
   with kernel `empty`.
3. **Exact small values and failure of naive supermultiplicativity** (`f_zero`, `f_one`,
   `f_two`, `f_not_supermultiplicative`): `f 0 = 1`, `f 1 = 2`, `f 2 = 3`, hence
   `f (1 + 1) = 3 < 4 = f 1 * f 1`.

## What this file does NOT prove:
- Exact values `f n` for `n >= 3` (verified computationally for `n = 3..6` as `5, 8, 12, 19`
  in `tools/erdos_szemeredi_49a_sunflower_exact.py`).
- Asymptotic capacity bounds `1.5678015 <= C49 <= 3 / 2^(2/3)`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace ErdosSzemeredi49a

def IsThreeSunflower {α : Type*} (X Y Z : Set α) : Prop :=
  X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ X ∩ Y = X ∩ Z ∧ X ∩ Y = Y ∩ Z

def IsThreeSunflowerFree {α : Type*} (F : Set (Set α)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, ∀ Z ∈ F, ¬ IsThreeSunflower X Y Z

def IsAntichainFamily {α : Type*} (F : Set (Set α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

def disjointUnionSet {α β : Type*} (A : Set α) (B : Set β) : Set (α ⊕ β) :=
  Sum.inl '' A ∪ Sum.inr '' B

def disjointProd {α β : Type*} (F : Set (Set α)) (G : Set (Set β)) : Set (Set (α ⊕ β)) :=
  { S | ∃ A ∈ F, ∃ B ∈ G, S = disjointUnionSet A B }

lemma mem_disjointUnionSet_inl {α β : Type*} {A : Set α} {B : Set β} {x : α} :
    Sum.inl x ∈ disjointUnionSet A B ↔ x ∈ A := by
  simp [disjointUnionSet]

lemma mem_disjointUnionSet_inr {α β : Type*} {A : Set α} {B : Set β} {y : β} :
    Sum.inr y ∈ disjointUnionSet A B ↔ y ∈ B := by
  simp [disjointUnionSet]

lemma disjointUnionSet_inj {α β : Type*} {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (h : disjointUnionSet A₁ B₁ = disjointUnionSet A₂ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · ext x
    have hx := congrArg (fun S => Sum.inl x ∈ S) h
    simpa [mem_disjointUnionSet_inl] using hx
  · ext y
    have hy := congrArg (fun S => Sum.inr y ∈ S) h
    simpa [mem_disjointUnionSet_inr] using hy

lemma disjointUnionSet_inter {α β : Type*} (A₁ A₂ : Set α) (B₁ B₂ : Set β) :
    disjointUnionSet A₁ B₁ ∩ disjointUnionSet A₂ B₂ =
      disjointUnionSet (A₁ ∩ A₂) (B₁ ∩ B₂) := by
  ext z
  cases z with
  | inl x => simp [mem_disjointUnionSet_inl]
  | inr y => simp [mem_disjointUnionSet_inr]

theorem antichain_product_threeSunflowerFree {α β : Type*}
    {F : Set (Set α)} {G : Set (Set β)}
    (hF_anti : IsAntichainFamily F)
    (hF_sf : IsThreeSunflowerFree F)
    (hG_sf : IsThreeSunflowerFree G) :
    IsThreeSunflowerFree (disjointProd F G) := by
  rintro X ⟨A₁, hA₁, B₁, hB₁, rfl⟩
         Y ⟨A₂, hA₂, B₂, hB₂, rfl⟩
         Z ⟨A₃, hA₃, B₃, hB₃, rfl⟩
         ⟨hXY, hXZ, hYZ, hXY_XZ, hXY_YZ⟩
  rw [disjointUnionSet_inter, disjointUnionSet_inter] at hXY_XZ
  rw [disjointUnionSet_inter, disjointUnionSet_inter] at hXY_YZ
  obtain ⟨hA12_13, hB12_13⟩ := disjointUnionSet_inj hXY_XZ
  obtain ⟨hA12_23, hB12_23⟩ := disjointUnionSet_inj hXY_YZ
  have h_all_eq : A₁ = A₂ → A₁ = A₃ → False := by
    intro h12 h13
    have hB12 : B₁ ≠ B₂ := fun h => hXY (by rw [h12, h])
    have hB13 : B₁ ≠ B₃ := fun h => hXZ (by rw [h13, h])
    have hB23 : B₂ ≠ B₃ := fun h => hYZ (by rw [← h12, h13, h])
    exact hG_sf B₁ hB₁ B₂ hB₂ B₃ hB₃ ⟨hB12, hB13, hB23, hB12_13, hB12_23⟩
  by_cases h12 : A₁ = A₂
  · have hsub : A₁ ⊆ A₃ := by
      intro x hx
      have hx' : x ∈ A₁ ∩ A₂ := ⟨hx, h12 ▸ hx⟩
      rw [hA12_13] at hx'
      exact hx'.2
    exact h_all_eq h12 (hF_anti A₁ hA₁ A₃ hA₃ hsub)
  · by_cases h13 : A₁ = A₃
    · have hsub : A₁ ⊆ A₂ := by
        intro x hx
        have hx' : x ∈ A₁ ∩ A₃ := ⟨hx, h13 ▸ hx⟩
        rw [← hA12_13] at hx'
        exact hx'.2
      exact h12 (hF_anti A₁ hA₁ A₂ hA₂ hsub)
    · by_cases h23 : A₂ = A₃
      · have hsub : A₂ ⊆ A₁ := by
          intro x hx
          have hx' : x ∈ A₂ ∩ A₃ := ⟨hx, h23 ▸ hx⟩
          rw [← hA12_23] at hx'
          exact hx'.1
        exact h12 (hF_anti A₂ hA₂ A₁ hA₁ hsub).symm
      · exact hF_sf A₁ hA₁ A₂ hA₂ A₃ hA₃ ⟨h12, h13, h23, hA12_13, hA12_23⟩

def IsThreeSunflowerFinset {α : Type*} [DecidableEq α] (X Y Z : Finset α) : Prop :=
  X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ X ∩ Y = X ∩ Z ∧ X ∩ Y = Y ∩ Z

def IsThreeSunflowerFreeFinset {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, ∀ Z ∈ F, ¬ IsThreeSunflowerFinset X Y Z

def IsAntichainFinset {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

def disjointUnionFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) : Finset (α ⊕ β) :=
  A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩

def disjointProdFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset α)) (G : Finset (Finset β)) : Finset (Finset (α ⊕ β)) :=
  (F ×ˢ G).image (fun p => disjointUnionFinset p.1 p.2)

lemma disjointUnionFinset_coe {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) :
    ((disjointUnionFinset A B : Finset (α ⊕ β)) : Set (α ⊕ β)) =
      disjointUnionSet (A : Set α) (B : Set β) := by
  ext z
  cases z with
  | inl x => simp [disjointUnionFinset, disjointUnionSet]
  | inr y => simp [disjointUnionFinset, disjointUnionSet]

lemma disjointUnionFinset_injective {α β : Type*} [DecidableEq α] [DecidableEq β] :
    Function.Injective (fun p : Finset α × Finset β => disjointUnionFinset p.1 p.2) := by
  rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
  dsimp only at h
  have hset : disjointUnionSet (A₁ : Set α) (B₁ : Set β) =
      disjointUnionSet (A₂ : Set α) (B₂ : Set β) := by
    rw [← disjointUnionFinset_coe, ← disjointUnionFinset_coe, h]
  obtain ⟨hA, hB⟩ := disjointUnionSet_inj hset
  exact Prod.ext (Finset.coe_injective hA) (Finset.coe_injective hB)

theorem card_disjointProdFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset α)) (G : Finset (Finset β)) :
    (disjointProdFinset F G).card = F.card * G.card := by
  rw [disjointProdFinset, Finset.card_image_of_injective _ disjointUnionFinset_injective,
    Finset.card_product]

theorem antichain_product_threeSunflowerFreeFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset α)} {G : Finset (Finset β)}
    (hF_anti : IsAntichainFinset F)
    (hF_sf : IsThreeSunflowerFreeFinset F)
    (hG_sf : IsThreeSunflowerFreeFinset G) :
    IsThreeSunflowerFreeFinset (disjointProdFinset F G) := by
  let Fset : Set (Set α) := (fun A : Finset α => (A : Set α)) '' (F : Set (Finset α))
  let Gset : Set (Set β) := (fun B : Finset β => (B : Set β)) '' (G : Set (Finset β))
  have hFset_anti : IsAntichainFamily Fset := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hsub
    have hAB : A = B := hF_anti A hA B hB (Finset.coe_subset.mp hsub)
    rw [hAB]
  have hFset_sf : IsThreeSunflowerFree Fset := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _ ⟨A₃, hA₃, rfl⟩ ⟨h12, h13, h23, hi1, hi2⟩
    refine hF_sf A₁ hA₁ A₂ hA₂ A₃ hA₃ ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact h12 (congrArg _ h)
    · intro h; exact h13 (congrArg _ h)
    · intro h; exact h23 (congrArg _ h)
    · exact Finset.coe_injective (by simpa [Finset.coe_inter] using hi1)
    · exact Finset.coe_injective (by simpa [Finset.coe_inter] using hi2)
  have hGset_sf : IsThreeSunflowerFree Gset := by
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ _ ⟨B₃, hB₃, rfl⟩ ⟨h12, h13, h23, hi1, hi2⟩
    refine hG_sf B₁ hB₁ B₂ hB₂ B₃ hB₃ ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact h12 (congrArg _ h)
    · intro h; exact h13 (congrArg _ h)
    · intro h; exact h23 (congrArg _ h)
    · exact Finset.coe_injective (by simpa [Finset.coe_inter] using hi1)
    · exact Finset.coe_injective (by simpa [Finset.coe_inter] using hi2)
  have hProd := antichain_product_threeSunflowerFree hFset_anti hFset_sf hGset_sf
  intro X hX Y hY Z hZ ⟨hXY, hXZ, hYZ, hi1, hi2⟩
  have to_mem : ∀ S ∈ disjointProdFinset F G, (S : Set (α ⊕ β)) ∈ disjointProd Fset Gset := by
    intro S hS
    rw [disjointProdFinset, Finset.mem_image] at hS
    rcases hS with ⟨⟨A, B⟩, hAB, rfl⟩
    rw [Finset.mem_product] at hAB
    exact ⟨(A : Set α), ⟨A, hAB.1, rfl⟩, (B : Set β), ⟨B, hAB.2, rfl⟩, disjointUnionFinset_coe A B⟩
  refine hProd (X : Set (α ⊕ β)) (to_mem X hX) (Y : Set (α ⊕ β)) (to_mem Y hY)
    (Z : Set (α ⊕ β)) (to_mem Z hZ) ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => hXY (Finset.coe_injective h)
  · exact fun h => hXZ (Finset.coe_injective h)
  · exact fun h => hYZ (Finset.coe_injective h)
  · simpa [Finset.coe_inter] using congrArg (fun S : Finset (α ⊕ β) => (S : Set (α ⊕ β))) hi1
  · simpa [Finset.coe_inter] using congrArg (fun S : Finset (α ⊕ β) => (S : Set (α ⊕ β))) hi2

def F1 : Finset (Finset (Fin 1)) := {∅, {(0 : Fin 1)}}

lemma card_F1 : F1.card = 2 := by
  rw [F1, Finset.card_pair]
  intro h
  have : (0 : Fin 1) ∈ (∅ : Finset (Fin 1)) := h ▸ Finset.mem_singleton_self 0
  exact Finset.notMem_empty 0 this

lemma F1_threeSunflowerFree : IsThreeSunflowerFreeFinset F1 := by
  intro X hX Y hY Z hZ ⟨hXY, hXZ, hYZ, _, _⟩
  simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hX hY hZ
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> rcases hZ with rfl | rfl <;>
    first | exact hXY rfl | exact hXZ rfl | exact hYZ rfl

lemma F1_prod_F1_eq :
    disjointProdFinset F1 F1 =
      {∅, {Sum.inl (0 : Fin 1)}, {Sum.inr (0 : Fin 1)}, {Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)}} := by
  ext S
  simp only [disjointProdFinset, Finset.mem_image, Finset.mem_product, Prod.exists,
    F1, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨A, B, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩
    · left; ext z; cases z <;> simp [disjointUnionFinset]
    · right; right; left; ext z; cases z <;> simp [disjointUnionFinset]
    · right; left; ext z; cases z <;> simp [disjointUnionFinset]
    · right; right; right; ext z; cases z <;> simp [disjointUnionFinset]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅, ∅, ⟨Or.inl rfl, Or.inl rfl⟩, by ext z; cases z <;> simp [disjointUnionFinset]⟩
    · exact ⟨{0}, ∅, ⟨Or.inr rfl, Or.inl rfl⟩, by ext z; cases z <;> simp [disjointUnionFinset]⟩
    · exact ⟨∅, {0}, ⟨Or.inl rfl, Or.inr rfl⟩, by ext z; cases z <;> simp [disjointUnionFinset]⟩
    · exact ⟨{0}, {0}, ⟨Or.inr rfl, Or.inr rfl⟩, by ext z; cases z <;> simp [disjointUnionFinset]⟩

lemma card_F1_prod_F1 : (disjointProdFinset F1 F1).card = 4 := by
  rw [card_disjointProdFinset, card_F1]

theorem counterexample_F1_prod_F1 :
    let X : Finset (Fin 1 ⊕ Fin 1) := ∅
    let Y : Finset (Fin 1 ⊕ Fin 1) := {Sum.inl 0}
    let Z : Finset (Fin 1 ⊕ Fin 1) := {Sum.inr 0}
    X ∈ disjointProdFinset F1 F1 ∧
    Y ∈ disjointProdFinset F1 F1 ∧
    Z ∈ disjointProdFinset F1 F1 ∧
    IsThreeSunflowerFinset X Y Z ∧
    X ∩ Y = ∅ ∧ X ∩ Z = ∅ ∧ Y ∩ Z = ∅ := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [F1_prod_F1_eq]; simp
  · rw [F1_prod_F1_eq]; simp
  · rw [F1_prod_F1_eq]; simp
  · intro h
    have : Sum.inl (0 : Fin 1) ∈ (∅ : Finset (Fin 1 ⊕ Fin 1)) :=
      h ▸ Finset.mem_singleton_self (Sum.inl 0)
    exact Finset.notMem_empty _ this
  · intro h
    have : Sum.inr (0 : Fin 1) ∈ (∅ : Finset (Fin 1 ⊕ Fin 1)) :=
      h ▸ Finset.mem_singleton_self (Sum.inr 0)
    exact Finset.notMem_empty _ this
  · intro h
    have : Sum.inl (0 : Fin 1) ∈ ({Sum.inr (0 : Fin 1)} : Finset (Fin 1 ⊕ Fin 1)) :=
      h ▸ Finset.mem_singleton_self (Sum.inl 0)
    simp at this
  · ext z; cases z <;> simp
  · ext z; cases z <;> simp
  · ext z; cases z <;> simp
  · ext z; cases z <;> simp
  · ext z; cases z <;> simp

theorem not_threeSunflowerFree_F1_prod_F1 :
    ¬ IsThreeSunflowerFreeFinset (disjointProdFinset F1 F1) := by
  intro hfree
  obtain ⟨hX, hY, hZ, hsf, _, _, _⟩ := counterexample_F1_prod_F1
  exact hfree _ hX _ hY _ hZ hsf

noncomputable def f (n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ F : Finset (Finset (Fin n)), IsThreeSunflowerFreeFinset F ∧ F.card = k }

lemma bddAbove_f_set (n : ℕ) :
    BddAbove { k : ℕ | ∃ F : Finset (Finset (Fin n)), IsThreeSunflowerFreeFinset F ∧ F.card = k } := by
  refine ⟨2 ^ n, ?_⟩
  rintro k ⟨F, _, rfl⟩
  calc F.card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ F
    _ = 2 ^ n := by simp

lemma f_eq_of_bounds {n k : ℕ}
    (hlo : ∃ F : Finset (Finset (Fin n)), IsThreeSunflowerFreeFinset F ∧ F.card = k)
    (hhi : ∀ F : Finset (Finset (Fin n)), IsThreeSunflowerFreeFinset F → F.card ≤ k) :
    f n = k := by
  apply le_antisymm
  · apply csSup_le ⟨k, hlo⟩
    rintro m ⟨F, hF, rfl⟩
    exact hhi F hF
  · exact le_csSup (bddAbove_f_set n) hlo

theorem f_zero : f 0 = 1 := by
  apply f_eq_of_bounds
  · refine ⟨{∅}, ?_, Finset.card_singleton ∅⟩
    intro X hX Y hY Z _ ⟨hXY, _, _, _, _⟩
    rw [Finset.mem_singleton] at hX hY
    exact hXY (hX.trans hY.symm)
  · intro F _
    calc F.card ≤ Fintype.card (Finset (Fin 0)) := Finset.card_le_univ F
      _ = 1 := by simp

theorem f_one : f 1 = 2 := by
  apply f_eq_of_bounds
  · exact ⟨F1, F1_threeSunflowerFree, card_F1⟩
  · intro F _
    calc F.card ≤ Fintype.card (Finset (Fin 1)) := Finset.card_le_univ F
      _ = 2 := by simp

theorem f_two : f 2 = 3 := by
  apply f_eq_of_bounds
  · let A : Finset (Fin 2) := ∅
    let B : Finset (Fin 2) := {0}
    let C : Finset (Fin 2) := {0, 1}
    have hAB : A ≠ B := by
      intro h
      have : (0 : Fin 2) ∈ A := h ▸ Finset.mem_singleton_self 0
      exact Finset.notMem_empty 0 this
    have hAC : A ≠ C := by
      intro h
      have : (0 : Fin 2) ∈ A := h ▸ (by simp [C])
      exact Finset.notMem_empty 0 this
    have hBC : B ≠ C := by
      intro h
      have : (1 : Fin 2) ∈ B := h ▸ (by simp [C])
      simp [B] at this
    have hAB_ne_BC : A ∩ B ≠ B ∩ C := by
      intro h
      have h0 : (0 : Fin 2) ∈ B ∩ C := by simp [B, C]
      rw [← h] at h0
      simp [A] at h0
    refine ⟨{A, B, C}, ?_, ?_⟩
    · intro X hX Y hY Z hZ ⟨hXY, hXZ, hYZ, hi1, hi2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY hZ
      rcases hX with rfl | rfl | rfl <;>
        rcases hY with rfl | rfl | rfl <;>
        rcases hZ with rfl | rfl | rfl <;>
        first
        | exact hXY rfl
        | exact hXZ rfl
        | exact hYZ rfl
        | exact hAB_ne_BC (by simpa [Finset.inter_comm] using hi1)
        | exact hAB_ne_BC (by simpa [Finset.inter_comm] using hi2)
        | exact hAB_ne_BC (by simpa [Finset.inter_comm] using hi1.symm)
        | exact hAB_ne_BC (by simpa [Finset.inter_comm] using hi2.symm)
        | exact hAB_ne_BC (by simpa [Finset.inter_comm] using hi1.symm.trans hi2)
        | exact hAB_ne_BC (by simpa [Finset.inter_comm] using hi2.symm.trans hi1)
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hBC]
      simp [hAB, hAC]
  · intro F hF
    by_contra hlt
    have hge : 4 ≤ F.card := Nat.lt_of_not_ge hlt
    have huniv_card : (Finset.univ : Finset (Finset (Fin 2))).card = 4 := by
      rw [Finset.card_univ]
      simp
    have hEq : F = Finset.univ :=
      Finset.eq_univ_of_card F (le_antisymm (by simpa [huniv_card] using Finset.card_le_univ F)
        (by simpa [huniv_card] using hge))
    have h0_mem : (∅ : Finset (Fin 2)) ∈ F := hEq ▸ Finset.mem_univ _
    have h1_mem : ({0} : Finset (Fin 2)) ∈ F := hEq ▸ Finset.mem_univ _
    have h2_mem : ({1} : Finset (Fin 2)) ∈ F := hEq ▸ Finset.mem_univ _
    refine hF ∅ h0_mem {0} h1_mem {1} h2_mem ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have : (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) := h ▸ Finset.mem_singleton_self 0
      exact Finset.notMem_empty 0 this
    · intro h
      have : (1 : Fin 2) ∈ (∅ : Finset (Fin 2)) := h ▸ Finset.mem_singleton_self 1
      exact Finset.notMem_empty 1 this
    · intro h
      have : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h ▸ Finset.mem_singleton_self 0
      simp at this
    · ext x; simp
    · ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, false_and, Finset.mem_singleton,
        false_iff, not_and]
      rintro rfl
      simp

theorem f_not_supermultiplicative : f (1 + 1) < f 1 * f 1 := by
  rw [show (1 + 1 : ℕ) = 2 from rfl, f_two, f_one]
  omega

#print axioms antichain_product_threeSunflowerFree
#print axioms card_disjointProdFinset
#print axioms antichain_product_threeSunflowerFreeFinset
#print axioms counterexample_F1_prod_F1
#print axioms not_threeSunflowerFree_F1_prod_F1
#print axioms f_zero
#print axioms f_one
#print axioms f_two
#print axioms f_not_supermultiplicative

end ErdosSzemeredi49a
