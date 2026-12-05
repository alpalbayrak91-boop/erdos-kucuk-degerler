import FormalConjectures.ErdosProblems.«272»
import Erdos272L5FourAvoidersTheorem

/-!
# Erdős Problem 272: Sub-17 Four-Avoiders Plateau (`N ≥ 9`) and Five-Avoiders Regime (`N ≥ 13`)

Extends the verified `Erdos272` chain on top of `FormalConjectures.ErdosProblems.«272»` and
`Erdos272L5FourAvoidersTheorem` without modifying upstream definitions:

1. `exists_avoider_family_9_5_card_33`: explicit `N = 9, z = 5, Q = {3, 6, 8, 9}` (`c = 4`)
   AP-intersecting witness of cardinality `33 = C(9, 2) - 3`.
2. `exists_four_avoider_family_card_choose_two_sub_three_all_ge_9`: inductive `c = 4` family
   achieving `G.card = N.choose 2 - 3` for every `N ≥ 9` (constructively witnessing the sub-17
   plateau `33, 42, 52, 63, 75, 88, 102, 117` on `9 ≤ N ≤ 16`).
3. `exists_avoider_family_13_7_card_75`: explicit `N = 13, z = 7, Q = {1, 2, 5, 8, 11, 12, 13}`
   (`c = 5`) AP-intersecting witness of cardinality `75 = C(13, 2) - 3`.
4. `exists_five_avoider_family_card_choose_two_sub_three_all_ge_13`: inductive `c = 5` family
   achieving `G.card = N.choose 2 - 3` for every `N ≥ 13`.
5. `five_avoider_bounds_all_ge_13`: unified `c ≥ 5` / `c = 5` bracket for all `N ≥ 13` pairing
   `G.card ≤ N.choose 2 - 2` with the constructive `G.card = N.choose 2 - 3` witness family.

Scope of `decide`: `decide` is used strictly on finite concrete list checks (`Nodup`, strict
sortedness, interval bounds, membership of `z`, `Q`-intersection AP checks, pairwise list
intersections, and concrete `Q ⊆ [1, N]` / complement-cardinality checks at `N = 9` and `N = 13`).
All Finset bridges and universal `N ≥ 9` / `N ≥ 13` theorems are structural.
-/

open Finset

namespace Erdos272

private def interListL7 : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => if ys.contains x then x :: interListL7 xs ys else interListL7 xs ys

private lemma mem_interListL7 {xs ys : List ℕ} {z : ℕ} :
    z ∈ interListL7 xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  induction xs with
  | nil => simp [interListL7]
  | cons x xs ih =>
    simp only [interListL7]
    split_ifs with h
    · have hx : x ∈ ys := by simpa using h
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hzxs, hzys⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hzxs, hzys⟩
      · rintro ⟨rfl | hzxs, hzys⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzxs, hzys⟩
    · have hx : x ∉ ys := by simpa using h
      simp only [List.mem_cons, ih]
      constructor
      · rintro ⟨hzxs, hzys⟩
        exact ⟨Or.inr hzxs, hzys⟩
      · rintro ⟨rfl | hzxs, hzys⟩
        · exact (hx hzys).elim
        · exact ⟨hzxs, hzys⟩

private lemma toFinset_interListL7 (xs ys : List ℕ) :
    (interListL7 xs ys).toFinset = xs.toFinset ∩ ys.toFinset := by
  ext z
  simp [mem_interListL7]

private def isStrictSortedL7 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSortedL7 (b :: rest)

private lemma strictSortedL7_lt_mem {a : ℕ} {xs : List ℕ}
    (h : isStrictSortedL7 (a :: xs) = true) : ∀ z ∈ xs, a < z := by
  induction xs generalizing a with
  | nil => intro z hz; cases hz
  | cons b rest ih =>
    simp only [isStrictSortedL7, Bool.and_eq_true, decide_eq_true_eq] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzrest
    · exact h.1
    · exact lt_trans h.1 (ih h.2 z hzrest)

private lemma strictSortedL7_tail {a : ℕ} {xs : List ℕ}
    (h : isStrictSortedL7 (a :: xs) = true) : isStrictSortedL7 xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    simp only [isStrictSortedL7, Bool.and_eq_true] at h
    exact h.2

private lemma eq_of_strictSortedL7_iff {L₁ L₂ : List ℕ}
    (h₁ : isStrictSortedL7 L₁ = true) (h₂ : isStrictSortedL7 L₂ = true)
    (hiff : ∀ z, z ∈ L₁ ↔ z ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List ℕ) := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    cases L₂ with
    | nil =>
      have : x ∈ ([] : List ℕ) := (hiff x).mp (List.mem_cons_self ..)
      cases this
    | cons y ys =>
      have hx : x ∈ y :: ys := (hiff x).mp (List.mem_cons_self ..)
      have hy : y ∈ x :: xs := (hiff y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        rcases List.mem_cons.mp hx with rfl | hxys
        · rfl
        · rcases List.mem_cons.mp hy with h' | hyxs
          · exact h'.symm
          · have h1 := strictSortedL7_lt_mem h₂ x hxys
            have h2 := strictSortedL7_lt_mem h₁ y hyxs
            omega
      subst hxy
      congr 1
      apply ih (strictSortedL7_tail h₁) (strictSortedL7_tail h₂)
      intro z
      constructor
      · intro hz
        have hz_ne : x ≠ z := ne_of_lt (strictSortedL7_lt_mem h₁ z hz)
        have hmem := (hiff z).mp (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hmem with rfl | hzys
        · exact (hz_ne rfl).elim
        · exact hzys
      · intro hz
        have hz_ne : x ≠ z := ne_of_lt (strictSortedL7_lt_mem h₂ z hz)
        have hmem := (hiff z).mpr (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hmem with rfl | hzxs
        · exact (hz_ne rfl).elim
        · exact hzxs

private def isAPGoL7 (d prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x == prev + d) && isAPGoL7 d x xs

private lemma isAPGoL7_eq_map (d prev : ℕ) (xs : List ℕ) (h : isAPGoL7 d prev xs = true) :
    xs = (List.range xs.length).map (fun k ↦ prev + (k + 1) * d) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [isAPGoL7, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · conv_lhs => rw [ih (prev + d) hrest]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring

private def isAPListL7 : List ℕ → Bool
  | [] => false
  | [_] => true
  | [a, b] => decide (a < b)
  | a :: b :: c :: rest => decide (a < b) && isAPGoL7 (b - a) b (c :: rest)

private lemma isAPOfLength_of_isAPListL7 {L : List ℕ} (h : isAPListL7 L = true) :
    ∃ l > 0, (SetLike.coe L.toFinset).IsAPOfLength l := by
  match L with
  | [] => simp [isAPListL7] at h
  | [a] => exact ⟨1, zero_lt_one, by simp⟩
  | [a, b] =>
    simp only [isAPListL7, decide_eq_true_eq] at h
    exact ⟨2, by norm_num, by simpa using Nat.isAPOfLength_pair h⟩
  | a :: b :: c :: rest =>
    simp only [isAPListL7, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hab, hgo⟩
    let d : ℕ := b - a
    have hd : 1 ≤ d := by omega
    have had : a + d = b := by omega
    have htail := isAPGoL7_eq_map d b (c :: rest) hgo
    let l : ℕ := rest.length + 3
    have hLeq : a :: b :: c :: rest = (List.range l).map (fun k ↦ a + k * d) := by
      change a :: b :: c :: rest = (List.range (rest.length + 1 + 1 + 1)).map (fun k ↦ a + k * d)
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · simp [had]
        · conv_lhs => rw [htail]
          simp only [List.length_cons]
          apply List.map_congr_left
          intro k _
          simp only [Function.comp_apply, Nat.succ_eq_add_one]
          rw [← had]; ring
    have hFinEq : (a :: b :: c :: rest).toFinset = (Finset.range l).image (fun k ↦ a + k * d) := by
      rw [hLeq]
      ext i
      simp
    have hinj : Function.Injective (fun k : ℕ ↦ a + k * d) := by
      intro k₁ k₂ heq
      have hmul : k₁ * d = k₂ * d := Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_right hd hmul
    have hcard : (a :: b :: c :: rest).toFinset.card = l := by
      rw [hFinEq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    refine ⟨(l : ℕ∞), by exact_mod_cast (by omega : 0 < l), a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
    · ext i
      simp only [Finset.mem_coe, hFinEq, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by exact_mod_cast hk, by simp [smul_eq_mul]⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by exact_mod_cast hk, by simp [smul_eq_mul]⟩

private def allPairsAPL7 : List (List ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (fun y ↦ isAPListL7 (interListL7 x y)) && allPairsAPL7 xs

private lemma pairwise_isAPListL7_of_allPairsAPL7 {LL : List (List ℕ)} (h : allPairsAPL7 LL = true) :
    LL.Pairwise (fun x y ↦ isAPListL7 (interListL7 x y) = true) := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [allPairsAPL7, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (ih h.2)

private lemma exists_avoider_family_of_verified_lists
    (N z m : ℕ) (Q : Finset ℕ) (qList : List ℕ) (wLists : List (List ℕ))
    (hlen : wLists.length = m)
    (hnodup : wLists.Nodup)
    (hsorted_all : wLists.all isStrictSortedL7 = true)
    (hbounds_all : wLists.all (fun L ↦ L.all (fun x ↦ decide (1 ≤ x ∧ x ≤ N))) = true)
    (hhasz_all : wLists.all (fun L ↦ L.contains z) = true)
    (hmeet_all : wLists.all (fun L ↦ isAPListL7 (interListL7 L qList)) = true)
    (hpairs_all : allPairsAPL7 wLists = true)
    (hQeq : qList.toFinset = Q) :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet N G ∧
      (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = m := by
  let G : Finset (Finset ℕ) := (wLists.map List.toFinset).toFinset
  have hsorted : ∀ L ∈ wLists, isStrictSortedL7 L = true :=
    List.all_eq_true.mp hsorted_all
  have hbounds : ∀ L ∈ wLists, ∀ x ∈ L, 1 ≤ x ∧ x ≤ N := by
    intro L hL x hx
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hbounds_all L hL) x hx)
  have hmap_nodup : (wLists.map List.toFinset).Nodup := by
    refine List.Nodup.map_on ?_ hnodup
    intro L₁ hL₁ L₂ hL₂ heq
    apply eq_of_strictSortedL7_iff (hsorted L₁ hL₁) (hsorted L₂ hL₂)
    intro w
    have hmem : w ∈ L₁.toFinset ↔ w ∈ L₂.toFinset := by rw [heq]
    simpa using hmem
  have hGcard : G.card = m := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map, hlen]
  have hpair_list : wLists.Pairwise (fun x y ↦ isAPListL7 (interListL7 x y) = true) :=
    pairwise_isAPListL7_of_allPairsAPL7 hpairs_all
  have hpair_symm : ∀ L₁ ∈ wLists, ∀ L₂ ∈ wLists, L₁ ≠ L₂ →
      ∃ l > 0, (SetLike.coe (L₁.toFinset ∩ L₂.toFinset)).IsAPOfLength l := by
    intro L₁ hL₁ L₂ hL₂ hne
    have hord : isAPListL7 (interListL7 L₁ L₂) = true ∨ isAPListL7 (interListL7 L₂ L₁) = true := by
      have hmem_pair : ∀ {l : List (List ℕ)} (hp : l.Pairwise (fun x y ↦ isAPListL7 (interListL7 x y) = true))
          {a b : List ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b),
          isAPListL7 (interListL7 a b) = true ∨ isAPListL7 (interListL7 b a) = true := by
        intro l hp
        induction hp with
        | nil => intro a b ha; cases ha
        | @cons x xs hrel _ ih =>
          intro a b ha hb hab
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact (hab rfl).elim
            · exact Or.inl (hrel b hb')
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr (hrel a ha')
            · exact ih ha' hb' hab
      exact hmem_pair hpair_list hL₁ hL₂ hne
    rcases hord with h12 | h21
    · rw [← toFinset_interListL7 L₁ L₂]
      exact isAPOfLength_of_isAPListL7 h12
    · rw [Finset.inter_comm, ← toFinset_interListL7 L₂ L₁]
      exact isAPOfLength_of_isAPListL7 h21
  have hG : IsArithInterSet N G := by
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [List.mem_toFinset, List.mem_map] at hS
      obtain ⟨L, hL, rfl⟩ := hS
      rw [mem_powerset]
      intro w hw
      rw [List.mem_toFinset] at hw
      exact mem_Icc.mpr (hbounds L hL w hw)
    · intro S hS T hT hne
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hS hT
      obtain ⟨L₁, hL₁, rfl⟩ := hS
      obtain ⟨L₂, hL₂, rfl⟩ := hT
      exact hpair_symm L₁ hL₁ L₂ hL₂ (fun h ↦ hne (h ▸ rfl))
  have hz : ∀ S ∈ G, z ∈ S := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨L, hL, rfl⟩ := hS
    have hc := List.all_eq_true.mp hhasz_all L hL
    exact List.mem_toFinset.mpr (by simpa using hc)
  have hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨L, hL, rfl⟩ := hS
    rw [← hQeq, ← toFinset_interListL7 L qList]
    exact isAPOfLength_of_isAPListL7 (List.all_eq_true.mp hmeet_all L hL)
  exact ⟨G, hG, hz, hmeet, hGcard⟩

/- ### Part 1: Sub-17 Four-Avoiders Witness at `N = 9, z = 5` (`|G| = 33 = C(9, 2) - 3`) -/

private def q9List : List ℕ := [3, 6, 8, 9]
private def q9Set : Finset ℕ := {3, 6, 8, 9}

private def w33Lists : List (List ℕ) :=
  [
   [3, 5], [5, 6], [5, 8], [5, 9], [1, 3, 5], [1, 5, 8], [1, 5, 9], [2, 5, 8],
   [2, 5, 9], [3, 4, 5], [3, 5, 7], [3, 5, 8], [4, 5, 6], [4, 5, 8], [4, 5, 9], [5, 6, 7],
   [5, 6, 8], [5, 6, 9], [5, 7, 8], [5, 7, 9], [5, 8, 9], [1, 3, 5, 7], [2, 3, 4, 5], [3, 4, 5, 6],
   [3, 5, 7, 9], [4, 5, 6, 7], [1, 2, 3, 4, 5], [1, 3, 5, 7, 9], [2, 3, 4, 5, 6], [3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7],
   [1, 2, 3, 4, 5, 6, 7]]

set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

private lemma w33Lists_length : w33Lists.length = 33 := rfl
private lemma w33Lists_nodup : w33Lists.Nodup := by decide
private lemma w33Lists_sorted : w33Lists.all isStrictSortedL7 = true := by decide
private lemma w33Lists_bounds :
    w33Lists.all (fun L ↦ L.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 9))) = true := by decide
private lemma w33Lists_has5 : w33Lists.all (fun L ↦ L.contains 5) = true := by decide
private lemma w33Lists_meetQ :
    w33Lists.all (fun L ↦ isAPListL7 (interListL7 L q9List)) = true := by decide
private lemma w33Lists_allPairsAP : allPairsAPL7 w33Lists = true := by decide
private lemma q9List_toFinset : q9List.toFinset = q9Set := by decide
private lemma q9Set_sub_Icc : q9Set ⊆ Finset.Icc 1 9 := by decide
private lemma five_not_mem_q9Set : (5 : ℕ) ∉ q9Set := by decide
private lemma q9Set_comp_card : ((Finset.Icc 1 9 \ {5}) \ q9Set).card = 4 := by decide

/-- Explicit `N = 9, z = 5, Q = {3, 6, 8, 9}` (`c = 4`, relative complement `{-4, -3, -1, 2}`)
AP-intersecting witness of cardinality `33 = C(9, 2) - 3`. -/
theorem exists_avoider_family_9_5_card_33 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 9 G ∧
      (∀ S ∈ G, 5 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ ({3, 6, 8, 9} : Finset ℕ))).IsAPOfLength l) ∧
      G.card = 33 :=
  exists_avoider_family_of_verified_lists 9 5 33 q9Set q9List w33Lists
    w33Lists_length w33Lists_nodup w33Lists_sorted w33Lists_bounds
    w33Lists_has5 w33Lists_meetQ w33Lists_allPairsAP q9List_toFinset

/-- Constructive `c = 4` family of cardinality `N.choose 2 - 3` for every `N ≥ 9`,
certifying the sub-17 four-avoiders plateau `33, 42, 52, 63, 75, 88, 102, 117` on `9 ≤ N ≤ 16`. -/
theorem exists_four_avoider_family_card_choose_two_sub_three_all_ge_9 (N : ℕ) (hN : 9 ≤ N) :
    ∃ Q G,
      Q ⊆ Finset.Icc 1 N ∧ (5 : ℕ) ∉ Q ∧
      ((Finset.Icc 1 N \ {5}) \ Q).card = 4 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, 5 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3 := by
  have h5Icc : (5 : ℕ) ∈ Finset.Icc 1 9 := by decide
  have hex9 : ∃ Q₀ G₀,
      Q₀ ⊆ Finset.Icc 1 9 ∧ (5 : ℕ) ∉ Q₀ ∧
      ((Finset.Icc 1 9 \ {5}) \ Q₀).card = 4 ∧
      IsArithInterSet 9 G₀ ∧ (∀ S ∈ G₀, 5 ∈ S) ∧
      (∀ S ∈ G₀, ∃ l > 0, (SetLike.coe (S ∩ Q₀)).IsAPOfLength l) ∧
      G₀.card + 3 = (9 : ℕ).choose 2 := by
    obtain ⟨G₀, hG₀, h5₀, hmeet₀, hcard₀⟩ := exists_avoider_family_9_5_card_33
    refine ⟨q9Set, G₀, q9Set_sub_Icc, five_not_mem_q9Set, q9Set_comp_card, hG₀, h5₀, hmeet₀, ?_⟩
    rw [hcard₀]
    rfl
  obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hdef⟩ :=
    exists_avoider_family_preserving_deficit_ge (N₀ := 9) (z := 5) (c := 4) (k := 3)
      h5Icc hex9 N hN
  refine ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, ?_⟩
  omega

/- ### Part 2: Five-Avoiders Witness at `N = 13, z = 7` (`|G| = 75 = C(13, 2) - 3`) and `N ≥ 13` Regime -/

private def q13List : List ℕ := [1, 2, 5, 8, 11, 12, 13]
private def q13Set : Finset ℕ := {1, 2, 5, 8, 11, 12, 13}

private def w75Lists : List (List ℕ) :=
  [
   [1, 7], [2, 7], [5, 7], [7, 8], [7, 11], [7, 12], [7, 13], [1, 2, 7],
   [1, 3, 7], [1, 4, 7], [1, 5, 7], [1, 6, 7], [1, 7, 8], [1, 7, 9], [1, 7, 11], [1, 7, 12],
   [1, 7, 13], [2, 3, 7], [2, 4, 7], [2, 5, 7], [2, 6, 7], [2, 7, 8], [2, 7, 9], [2, 7, 10],
   [2, 7, 11], [2, 7, 12], [2, 7, 13], [3, 5, 7], [3, 7, 11], [3, 7, 12], [3, 7, 13], [4, 7, 12],
   [5, 6, 7], [5, 7, 9], [5, 7, 12], [5, 7, 13], [6, 7, 8], [6, 7, 12], [6, 7, 13], [7, 8, 9],
   [7, 8, 12], [7, 8, 13], [7, 9, 11], [7, 9, 12], [7, 9, 13], [7, 10, 12], [7, 10, 13], [7, 11, 12],
   [7, 11, 13], [7, 12, 13], [1, 4, 7, 10], [3, 5, 7, 9], [4, 5, 6, 7], [4, 7, 10, 13], [5, 6, 7, 8], [5, 7, 9, 11],
   [6, 7, 8, 9], [7, 8, 9, 10], [1, 4, 7, 10, 13], [3, 4, 5, 6, 7], [3, 5, 7, 9, 11], [4, 5, 6, 7, 8], [5, 6, 7, 8, 9], [6, 7, 8, 9, 10],
   [7, 8, 9, 10, 11], [3, 4, 5, 6, 7, 8], [4, 5, 6, 7, 8, 9], [5, 6, 7, 8, 9, 10], [6, 7, 8, 9, 10, 11], [3, 4, 5, 6, 7, 8, 9], [4, 5, 6, 7, 8, 9, 10], [5, 6, 7, 8, 9, 10, 11],
   [3, 4, 5, 6, 7, 8, 9, 10], [4, 5, 6, 7, 8, 9, 10, 11], [3, 4, 5, 6, 7, 8, 9, 10, 11]]

private lemma w75Lists_length : w75Lists.length = 75 := rfl
private lemma w75Lists_nodup : w75Lists.Nodup := by decide
private lemma w75Lists_sorted : w75Lists.all isStrictSortedL7 = true := by decide
private lemma w75Lists_bounds :
    w75Lists.all (fun L ↦ L.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 13))) = true := by decide
private lemma w75Lists_has7 : w75Lists.all (fun L ↦ L.contains 7) = true := by decide
private lemma w75Lists_meetQ :
    w75Lists.all (fun L ↦ isAPListL7 (interListL7 L q13List)) = true := by decide
private lemma w75Lists_allPairsAP : allPairsAPL7 w75Lists = true := by decide
private lemma q13List_toFinset : q13List.toFinset = q13Set := by decide
private lemma q13Set_sub_Icc : q13Set ⊆ Finset.Icc 1 13 := by decide
private lemma seven_not_mem_q13Set : (7 : ℕ) ∉ q13Set := by decide
private lemma q13Set_comp_card : ((Finset.Icc 1 13 \ {7}) \ q13Set).card = 5 := by decide

/-- Explicit `N = 13, z = 7, Q = {1, 2, 5, 8, 11, 12, 13}` (`c = 5`, relative complement
`{-4, -3, -1, 2, 3}`) AP-intersecting witness of cardinality `75 = C(13, 2) - 3`. -/
theorem exists_avoider_family_13_7_card_75 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 13 G ∧
      (∀ S ∈ G, 7 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ ({1, 2, 5, 8, 11, 12, 13} : Finset ℕ))).IsAPOfLength l) ∧
      G.card = 75 :=
  exists_avoider_family_of_verified_lists 13 7 75 q13Set q13List w75Lists
    w75Lists_length w75Lists_nodup w75Lists_sorted w75Lists_bounds
    w75Lists_has7 w75Lists_meetQ w75Lists_allPairsAP q13List_toFinset

/-- Constructive `c = 5` family of cardinality `N.choose 2 - 3` for every `N ≥ 13`. -/
theorem exists_five_avoider_family_card_choose_two_sub_three_all_ge_13 (N : ℕ) (hN : 13 ≤ N) :
    ∃ Q G,
      Q ⊆ Finset.Icc 1 N ∧ (7 : ℕ) ∉ Q ∧
      ((Finset.Icc 1 N \ {7}) \ Q).card = 5 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, 7 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3 := by
  have h7Icc : (7 : ℕ) ∈ Finset.Icc 1 13 := by decide
  have hex13 : ∃ Q₀ G₀,
      Q₀ ⊆ Finset.Icc 1 13 ∧ (7 : ℕ) ∉ Q₀ ∧
      ((Finset.Icc 1 13 \ {7}) \ Q₀).card = 5 ∧
      IsArithInterSet 13 G₀ ∧ (∀ S ∈ G₀, 7 ∈ S) ∧
      (∀ S ∈ G₀, ∃ l > 0, (SetLike.coe (S ∩ Q₀)).IsAPOfLength l) ∧
      G₀.card + 3 = (13 : ℕ).choose 2 := by
    obtain ⟨G₀, hG₀, h7₀, hmeet₀, hcard₀⟩ := exists_avoider_family_13_7_card_75
    refine ⟨q13Set, G₀, q13Set_sub_Icc, seven_not_mem_q13Set, q13Set_comp_card, hG₀, h7₀, hmeet₀, ?_⟩
    rw [hcard₀]
    rfl
  obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hdef⟩ :=
    exists_avoider_family_preserving_deficit_ge (N₀ := 13) (z := 7) (c := 5) (k := 3)
      h7Icc hex13 N hN
  refine ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, ?_⟩
  omega

/-- Unified five-avoiders theorem for all `N ≥ 13`: every `c ≥ 5` avoider configuration obeys
`G.card ≤ N.choose 2 - 2`, while an explicit `c = 5` family attains `G.card = N.choose 2 - 3`. -/
theorem five_avoider_bounds_all_ge_13 (N : ℕ) (hN : 13 ≤ N) :
    (∀ z Q G,
      IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
      Q ⊆ Finset.Icc 1 N → z ∉ Q →
      5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
      G.card ≤ N.choose 2 - 2) ∧
    (∃ z Q G,
      z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
      ((Finset.Icc 1 N \ {z}) \ Q).card = 5 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC5 hmeet
    exact card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four N z Q G hG hz hQ hzQ
      (Nat.le_trans (by decide : 4 ≤ 5) hC5) hmeet
  · obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
      exists_five_avoider_family_card_choose_two_sub_three_all_ge_13 N hN
    exact ⟨7, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

#print axioms Erdos272.exists_avoider_family_9_5_card_33
#print axioms Erdos272.exists_four_avoider_family_card_choose_two_sub_three_all_ge_9
#print axioms Erdos272.exists_avoider_family_13_7_card_75
#print axioms Erdos272.exists_five_avoider_family_card_choose_two_sub_three_all_ge_13
#print axioms Erdos272.five_avoider_bounds_all_ge_13

end Erdos272
