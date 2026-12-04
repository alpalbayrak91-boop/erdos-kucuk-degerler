import FormalConjectures.ErdosProblems.«272»
import Erdos272L5FourAvoidersTheorem

/-!
# Erdős Problem 272: Constructive L4 Sharpness (`N ≥ 3`) and `M_4(N)` Band (`N ≥ 9`)

Without modifying `FormalConjectures.ErdosProblems.«272»`, this layer builds on Layer L5
(`Erdos272L5FourAvoidersTheorem`, specifically `exists_avoider_family_preserving_deficit_ge`
and `card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four`) to establish:

1. **Constructive L4 Sharpness Lower Bound for all `N ≥ 3`**
   (`exists_one_avoider_family_card_choose_two_sub_one_all_ge_3`):
   Lifts the `N = 3, z = 2, Q = {1}, G = {{1, 2}, {1, 2, 3}}` base witness
   (`|G| = 2 = C(3,2) - 1`, `c = 1`, `Q ≠ (Icc 1 3).erase 2`) via
   `exists_avoider_family_preserving_deficit_ge` to every `N ≥ 3`, matching Layer L4's
   universal upper bound `G.card ≤ N.choose 2 - 1`.

2. **Explicit `N = 9, z = 5` Four-Avoider Witness (`|G| = 33 = C(9,2) - 3`)**
   (`exists_avoider_family_9_5_card_33`):
   Certifies a 33-subset AP-intersecting family for `Q = {3, 6, 8, 9}`
   (complement `{1, 2, 4, 7}` of size `c = 4`).

3. **Universal `c = 4` Lower Bound `C(N,2) - 3` and Band Theorem for all `N ≥ 9`**
   (`exists_four_avoider_family_card_choose_two_sub_three_all_ge_9`,
   `four_avoider_band_all_ge_9`):
   Lifts the `N = 9` witness to all `N ≥ 9` and pairs it with Layer L5's upper bound to
   pin `N.choose 2 - 3 ≤ M_4(N) ≤ N.choose 2 - 2` for every `N ≥ 9`.

## Scope of `decide`
- `decide` is used strictly on the finite concrete witness lists (`w2Lists` of 2 subsets
  of `[1..3]` and `w33Lists` of 33 subsets of `[1..9]`) and finite set membership/cardinality
  checks at `N = 3` and `N = 9`.
- The Finset bridge, the `N → N + 1` induction, and the universal bounds for all `N ≥ 3`
  and `N ≥ 9` are structural.
- No `sorry`, no `native_decide`, and no extra axioms are used.
-/

namespace Erdos272

open Finset

private def interListL45 : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => if ys.contains x then x :: interListL45 xs ys else interListL45 xs ys

private lemma mem_interListL45 {xs ys : List ℕ} {z : ℕ} :
    z ∈ interListL45 xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  induction xs with
  | nil => simp [interListL45]
  | cons x xs ih =>
    simp only [interListL45]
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

private lemma toFinset_interListL45 (xs ys : List ℕ) :
    (interListL45 xs ys).toFinset = xs.toFinset ∩ ys.toFinset := by
  ext z
  simp [mem_interListL45]

private def isStrictSortedL45 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSortedL45 (b :: rest)

private lemma strictSortedL45_lt_mem {a : ℕ} {xs : List ℕ}
    (h : isStrictSortedL45 (a :: xs) = true) : ∀ z ∈ xs, a < z := by
  induction xs generalizing a with
  | nil => intro z hz; cases hz
  | cons b rest ih =>
    simp only [isStrictSortedL45, Bool.and_eq_true, decide_eq_true_eq] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzrest
    · exact h.1
    · exact lt_trans h.1 (ih h.2 z hzrest)

private lemma strictSortedL45_tail {a : ℕ} {xs : List ℕ}
    (h : isStrictSortedL45 (a :: xs) = true) : isStrictSortedL45 xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    simp only [isStrictSortedL45, Bool.and_eq_true] at h
    exact h.2

private lemma eq_of_strictSortedL45_iff {L₁ L₂ : List ℕ}
    (h₁ : isStrictSortedL45 L₁ = true) (h₂ : isStrictSortedL45 L₂ = true)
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
          · have h1 := strictSortedL45_lt_mem h₂ x hxys
            have h2 := strictSortedL45_lt_mem h₁ y hyxs
            omega
      subst hxy
      congr 1
      apply ih (strictSortedL45_tail h₁) (strictSortedL45_tail h₂)
      intro z
      constructor
      · intro hz
        have hz_ne : x ≠ z := ne_of_lt (strictSortedL45_lt_mem h₁ z hz)
        have hmem := (hiff z).mp (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hmem with rfl | hzys
        · exact (hz_ne rfl).elim
        · exact hzys
      · intro hz
        have hz_ne : x ≠ z := ne_of_lt (strictSortedL45_lt_mem h₂ z hz)
        have hmem := (hiff z).mpr (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hmem with rfl | hzxs
        · exact (hz_ne rfl).elim
        · exact hzxs

private def isAPGoL45 (d prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x == prev + d) && isAPGoL45 d x xs

private lemma isAPGoL45_eq_map (d prev : ℕ) (xs : List ℕ) (h : isAPGoL45 d prev xs = true) :
    xs = (List.range xs.length).map (fun k ↦ prev + (k + 1) * d) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [isAPGoL45, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · conv_lhs => rw [ih (prev + d) hrest]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring

private def isAPListL45 : List ℕ → Bool
  | [] => false
  | [_] => true
  | [a, b] => decide (a < b)
  | a :: b :: c :: rest => decide (a < b) && isAPGoL45 (b - a) b (c :: rest)

private lemma isAPOfLength_of_isAPListL45 {L : List ℕ} (h : isAPListL45 L = true) :
    ∃ l > 0, (SetLike.coe L.toFinset).IsAPOfLength l := by
  match L with
  | [] => simp [isAPListL45] at h
  | [a] => exact ⟨1, zero_lt_one, by simp⟩
  | [a, b] =>
    simp only [isAPListL45, decide_eq_true_eq] at h
    exact ⟨2, by norm_num, by simpa using Nat.isAPOfLength_pair h⟩
  | a :: b :: c :: rest =>
    simp only [isAPListL45, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hab, hgo⟩
    let d : ℕ := b - a
    have hd : 1 ≤ d := by omega
    have had : a + d = b := by omega
    have htail := isAPGoL45_eq_map d b (c :: rest) hgo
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

private def allPairsAPL45 : List (List ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (fun y ↦ isAPListL45 (interListL45 x y)) && allPairsAPL45 xs

private lemma pairwise_isAPListL45_of_allPairsAP {LL : List (List ℕ)}
    (h : allPairsAPL45 LL = true) :
    LL.Pairwise (fun x y ↦ isAPListL45 (interListL45 x y) = true) := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [allPairsAPL45, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (ih h.2)

private lemma exists_avoider_family_of_lists
    (N z : ℕ) (qList : List ℕ) (wLists : List (List ℕ))
    (hNodup : wLists.Nodup)
    (hSorted : wLists.all isStrictSortedL45 = true)
    (hBounds : wLists.all (fun L ↦ L.all (fun x ↦ decide (1 ≤ x ∧ x ≤ N))) = true)
    (hHasZ : wLists.all (fun L ↦ L.contains z) = true)
    (hMeetQ : wLists.all (fun L ↦ isAPListL45 (interListL45 L qList)) = true)
    (hPairs : allPairsAPL45 wLists = true) :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet N G ∧
      (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ qList.toFinset)).IsAPOfLength l) ∧
      G.card = wLists.length := by
  let G : Finset (Finset ℕ) := (wLists.map List.toFinset).toFinset
  have hsorted' : ∀ L ∈ wLists, isStrictSortedL45 L = true :=
    List.all_eq_true.mp hSorted
  have hbounds' : ∀ L ∈ wLists, ∀ x ∈ L, 1 ≤ x ∧ x ≤ N := by
    intro L hL x hx
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hBounds L hL) x hx)
  have hmap_nodup : (wLists.map List.toFinset).Nodup := by
    refine List.Nodup.map_on ?_ hNodup
    intro L₁ hL₁ L₂ hL₂ heq
    apply eq_of_strictSortedL45_iff (hsorted' L₁ hL₁) (hsorted' L₂ hL₂)
    intro x
    have hmem : x ∈ L₁.toFinset ↔ x ∈ L₂.toFinset := by rw [heq]
    simpa using hmem
  have hGcard : G.card = wLists.length := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map]
  have hpair_list : wLists.Pairwise (fun x y ↦ isAPListL45 (interListL45 x y) = true) :=
    pairwise_isAPListL45_of_allPairsAP hPairs
  have hpair_symm : ∀ L₁ ∈ wLists, ∀ L₂ ∈ wLists, L₁ ≠ L₂ →
      ∃ l > 0, (SetLike.coe (L₁.toFinset ∩ L₂.toFinset)).IsAPOfLength l := by
    intro L₁ hL₁ L₂ hL₂ hne
    have hord : isAPListL45 (interListL45 L₁ L₂) = true ∨ isAPListL45 (interListL45 L₂ L₁) = true := by
      have hmem_pair : ∀ {l : List (List ℕ)}
          (hp : l.Pairwise (fun x y ↦ isAPListL45 (interListL45 x y) = true))
          {a b : List ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b),
          isAPListL45 (interListL45 a b) = true ∨ isAPListL45 (interListL45 b a) = true := by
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
    · rw [← toFinset_interListL45 L₁ L₂]
      exact isAPOfLength_of_isAPListL45 h12
    · rw [Finset.inter_comm, ← toFinset_interListL45 L₂ L₁]
      exact isAPOfLength_of_isAPListL45 h21
  have hG : IsArithInterSet N G := by
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [List.mem_toFinset, List.mem_map] at hS
      obtain ⟨L, hL, rfl⟩ := hS
      rw [mem_powerset]
      intro x hx
      rw [List.mem_toFinset] at hx
      exact mem_Icc.mpr (hbounds' L hL x hx)
    · intro S hS T hT hne
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hS hT
      obtain ⟨L₁, hL₁, rfl⟩ := hS
      obtain ⟨L₂, hL₂, rfl⟩ := hT
      exact hpair_symm L₁ hL₁ L₂ hL₂ (fun h ↦ hne (h ▸ rfl))
  have hzG : ∀ S ∈ G, z ∈ S := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨L, hL, rfl⟩ := hS
    have hc := List.all_eq_true.mp hHasZ L hL
    exact List.mem_toFinset.mpr (by simpa using hc)
  have hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ qList.toFinset)).IsAPOfLength l := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨L, hL, rfl⟩ := hS
    rw [← toFinset_interListL45 L qList]
    exact isAPOfLength_of_isAPListL45 (List.all_eq_true.mp hMeetQ L hL)
  exact ⟨G, hG, hzG, hmeet, hGcard⟩

/- ### Part 1: Constructive L4 Sharpness Lower Bound (`M_1(N) ≥ N.choose 2 - 1`) for all `N ≥ 3` -/

private def q3List : List ℕ := [1]
private def w2Lists : List (List ℕ) := [[1, 2], [1, 2, 3]]

private lemma w2Lists_nodup : w2Lists.Nodup := by decide
private lemma w2Lists_sorted : w2Lists.all isStrictSortedL45 = true := by decide
private lemma w2Lists_bounds :
    w2Lists.all (fun L ↦ L.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 3))) = true := by decide
private lemma w2Lists_has2 : w2Lists.all (fun L ↦ L.contains 2) = true := by decide
private lemma w2Lists_meetQ :
    w2Lists.all (fun L ↦ isAPListL45 (interListL45 L q3List)) = true := by decide
private lemma w2Lists_pairs : allPairsAPL45 w2Lists = true := by decide

/-- Constructive L4 sharpness witness for every `N ≥ 3`: there exists a `c = 1`
avoider configuration `(z = 2, Q, G)` with `Q ≠ (Icc 1 N).erase 2` and `G.card = N.choose 2 - 1`. -/
theorem exists_one_avoider_family_card_choose_two_sub_one_all_ge_3 (N : ℕ) (hN : 3 ≤ N) :
    ∃ Q G,
      Q ⊆ Finset.Icc 1 N ∧ (2 : ℕ) ∉ Q ∧
      Q ≠ (Finset.Icc 1 N).erase 2 ∧
      ((Finset.Icc 1 N \ {2}) \ Q).card = 1 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, 2 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 1 := by
  have h2Icc : (2 : ℕ) ∈ Finset.Icc 1 3 := by decide
  have hq3Sub : q3List.toFinset ⊆ Finset.Icc 1 3 := by decide
  have h2NotQ3 : (2 : ℕ) ∉ q3List.toFinset := by decide
  have hq3Comp : ((Finset.Icc 1 3 \ {2}) \ q3List.toFinset).card = 1 := by decide
  have hex3 : ∃ Q₀ G₀,
      Q₀ ⊆ Finset.Icc 1 3 ∧ (2 : ℕ) ∉ Q₀ ∧
      ((Finset.Icc 1 3 \ {2}) \ Q₀).card = 1 ∧
      IsArithInterSet 3 G₀ ∧ (∀ S ∈ G₀, 2 ∈ S) ∧
      (∀ S ∈ G₀, ∃ l > 0, (SetLike.coe (S ∩ Q₀)).IsAPOfLength l) ∧
      G₀.card + 1 = (3 : ℕ).choose 2 := by
    obtain ⟨G₀, hG₀, h2₀, hmeet₀, hcard₀⟩ :=
      exists_avoider_family_of_lists 3 2 q3List w2Lists
        w2Lists_nodup w2Lists_sorted w2Lists_bounds w2Lists_has2 w2Lists_meetQ w2Lists_pairs
    refine ⟨q3List.toFinset, G₀, hq3Sub, h2NotQ3, hq3Comp, hG₀, h2₀, hmeet₀, ?_⟩
    rw [hcard₀]
    rfl
  obtain ⟨Q, G, hQ, h2Q, hcomp, hG, h2, hmeet, hdef⟩ :=
    exists_avoider_family_preserving_deficit_ge (N₀ := 3) (z := 2) (c := 1) (k := 1)
      h2Icc hex3 N hN
  have hQne : Q ≠ (Finset.Icc 1 N).erase 2 := by
    intro hEq
    rw [Finset.sdiff_singleton_eq_erase, hEq, Finset.sdiff_self, Finset.card_empty] at hcomp
    omega
  refine ⟨Q, G, hQ, h2Q, hQne, hcomp, hG, h2, hmeet, ?_⟩
  omega

/- ### Part 2: Constructive `c = 4` Lower Bound `C(N,2) - 3` and Band for all `N ≥ 9` -/

private def q9List : List ℕ := [3, 6, 8, 9]

private def w33Lists : List (List ℕ) :=
  [[1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 7], [1, 3, 5], [1, 3, 5, 7],
   [1, 3, 5, 7, 9], [1, 5, 8], [1, 5, 9], [2, 3, 4, 5], [2, 3, 4, 5, 6],
   [2, 3, 4, 5, 6, 7], [2, 5, 8], [2, 5, 9], [3, 4, 5], [3, 4, 5, 6],
   [3, 4, 5, 6, 7], [3, 5], [3, 5, 7], [3, 5, 7, 9], [3, 5, 8],
   [4, 5, 6], [4, 5, 6, 7], [4, 5, 8], [4, 5, 9], [5, 6],
   [5, 6, 7], [5, 6, 7, 9], [5, 6, 8], [5, 7, 8], [5, 7, 9],
   [5, 8], [5, 8, 9], [5, 9]]

private lemma w33Lists_length : w33Lists.length = 33 := rfl
private lemma w33Lists_nodup : w33Lists.Nodup := by decide
private lemma w33Lists_sorted : w33Lists.all isStrictSortedL45 = true := by decide
private lemma w33Lists_bounds :
    w33Lists.all (fun L ↦ L.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 9))) = true := by decide
private lemma w33Lists_has5 : w33Lists.all (fun L ↦ L.contains 5) = true := by decide
private lemma w33Lists_meetQ :
    w33Lists.all (fun L ↦ isAPListL45 (interListL45 L q9List)) = true := by decide
private lemma w33Lists_pairs : allPairsAPL45 w33Lists = true := by decide

/-- Explicit 33-subset `c = 4` avoider witness at `N = 9, z = 5, Q = {3, 6, 8, 9}`
(`33 = 9.choose 2 - 3`, complement `{1, 2, 4, 7}` of size 4). -/
theorem exists_avoider_family_9_5_card_33 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 9 G ∧
      (∀ S ∈ G, 5 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ ({3, 6, 8, 9} : Finset ℕ))).IsAPOfLength l) ∧
      G.card = 33 := by
  have hQeq : q9List.toFinset = ({3, 6, 8, 9} : Finset ℕ) := by decide
  obtain ⟨G, hG, h5, hmeet, hcard⟩ :=
    exists_avoider_family_of_lists 9 5 q9List w33Lists
      w33Lists_nodup w33Lists_sorted w33Lists_bounds w33Lists_has5 w33Lists_meetQ w33Lists_pairs
  rw [hQeq] at hmeet
  rw [w33Lists_length] at hcard
  exact ⟨G, hG, h5, hmeet, hcard⟩

/-- Universal constructive `c = 4` lower bound for every `N ≥ 9`: there exists a `c = 4`
avoider configuration `(z = 5, Q, G)` achieving `G.card = N.choose 2 - 3`. -/
theorem exists_four_avoider_family_card_choose_two_sub_three_all_ge_9 (N : ℕ) (hN : 9 ≤ N) :
    ∃ Q G,
      Q ⊆ Finset.Icc 1 N ∧ (5 : ℕ) ∉ Q ∧
      ((Finset.Icc 1 N \ {5}) \ Q).card = 4 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, 5 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3 := by
  have h5Icc : (5 : ℕ) ∈ Finset.Icc 1 9 := by decide
  have hq9Sub : ({3, 6, 8, 9} : Finset ℕ) ⊆ Finset.Icc 1 9 := by decide
  have h5NotQ9 : (5 : ℕ) ∉ ({3, 6, 8, 9} : Finset ℕ) := by decide
  have hq9Comp : ((Finset.Icc 1 9 \ {5}) \ ({3, 6, 8, 9} : Finset ℕ)).card = 4 := by decide
  have hex9 : ∃ Q₀ G₀,
      Q₀ ⊆ Finset.Icc 1 9 ∧ (5 : ℕ) ∉ Q₀ ∧
      ((Finset.Icc 1 9 \ {5}) \ Q₀).card = 4 ∧
      IsArithInterSet 9 G₀ ∧ (∀ S ∈ G₀, 5 ∈ S) ∧
      (∀ S ∈ G₀, ∃ l > 0, (SetLike.coe (S ∩ Q₀)).IsAPOfLength l) ∧
      G₀.card + 3 = (9 : ℕ).choose 2 := by
    obtain ⟨G₀, hG₀, h5₀, hmeet₀, hcard₀⟩ := exists_avoider_family_9_5_card_33
    refine ⟨{3, 6, 8, 9}, G₀, hq9Sub, h5NotQ9, hq9Comp, hG₀, h5₀, hmeet₀, ?_⟩
    rw [hcard₀]
    rfl
  obtain ⟨Q, G, hQ, h5Q, hcomp, hG, h5, hmeet, hdef⟩ :=
    exists_avoider_family_preserving_deficit_ge (N₀ := 9) (z := 5) (c := 4) (k := 3)
      h5Icc hex9 N hN
  refine ⟨Q, G, hQ, h5Q, hcomp, hG, h5, hmeet, ?_⟩
  omega

/-- Universal `M_4(N)` band theorem for every `N ≥ 9`: combines Layer L5's upper bound
(`G.card ≤ N.choose 2 - 2`) with the inductive `N ≥ 9` constructive lower bound
(`∃ c = 4` avoider family with `G.card = N.choose 2 - 3`). -/
theorem four_avoider_band_all_ge_9 (N : ℕ) (hN : 9 ≤ N) :
    (∀ z Q G,
      IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
      Q ⊆ Finset.Icc 1 N → z ∉ Q →
      4 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
      G.card ≤ N.choose 2 - 2) ∧
    (∃ z Q G,
      z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
      ((Finset.Icc 1 N \ {z}) \ Q).card = 4 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC4 hmeet
    exact card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four N z Q G hG hz hQ hzQ hC4 hmeet
  · obtain ⟨Q, G, hQ, h5Q, hcomp, hG, h5, hmeet, hcard⟩ :=
      exists_four_avoider_family_card_choose_two_sub_three_all_ge_9 N hN
    exact ⟨5, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, h5Q, hcomp, hG, h5, hmeet, hcard⟩

#print axioms Erdos272.exists_one_avoider_family_card_choose_two_sub_one_all_ge_3
#print axioms Erdos272.exists_avoider_family_9_5_card_33
#print axioms Erdos272.exists_four_avoider_family_card_choose_two_sub_three_all_ge_9
#print axioms Erdos272.four_avoider_band_all_ge_9

end Erdos272
