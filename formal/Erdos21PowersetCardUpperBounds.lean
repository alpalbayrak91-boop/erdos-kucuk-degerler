import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Lattice.Nat

namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdős–Lovász family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

private lemma disjoint_iff_disjoint_inter_biUnion {F : Finset (Finset ℕ)} {S A : Finset ℕ}
    (hA : A ∈ F) :
    Disjoint S A ↔ Disjoint (S ∩ F.biUnion id) A := by
  constructor
  · intro h
    exact h.mono_left Finset.inter_subset_left
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    intro x hxS hxA
    exact h (Finset.mem_inter.mpr ⟨hxS, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩⟩) hxA

/-- Base powerset reduction from `formal/Erdos21SmallValuesMathlib.lean`. -/
theorem isErdosLovaszFamily_iff_powerset (n : ℕ) (F : Finset (Finset ℕ)) :
    IsErdosLovaszFamily n F ↔
      (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
        ∀ S ∈ (F.biUnion id).powerset, S.card ≤ n - 1 → ∃ A ∈ F, S ∩ A = ∅ := by
  unfold IsErdosLovaszFamily
  constructor
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S _ hScard => ?_⟩
    obtain ⟨A, hA, hdisj⟩ := hcov S hScard
    exact ⟨A, hA, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S hScard => ?_⟩
    have hsub : S ∩ F.biUnion id ∈ (F.biUnion id).powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_right
    have hcard' : (S ∩ F.biUnion id).card ≤ n - 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hScard
    obtain ⟨A, hA, hdisj⟩ := hcov (S ∩ F.biUnion id) hsub hcard'
    exact ⟨A, hA, (disjoint_iff_disjoint_inter_biUnion hA).mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)⟩

private lemma exists_superset_subset_card_eq {S U : Finset ℕ} {k : ℕ}
    (hsub : S ⊆ U) (hSk : S.card ≤ k) (hkU : k ≤ U.card) :
    ∃ T, S ⊆ T ∧ T ⊆ U ∧ T.card = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSk
  induction d generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hsub, by omega⟩
  | succ d ih =>
    have hne : (U \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    obtain ⟨x, hx⟩ := hne
    have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hsub' : insert x S ⊆ U := Finset.insert_subset hxU hsub
    have hcard' : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
    obtain ⟨T, hST, hTU, hTk⟩ := ih hsub' (by omega) (by omega)
    exact ⟨T, (Finset.subset_insert x S).trans hST, hTU, hTk⟩

/-- Reduction of `IsErdosLovaszFamily n F` to exact `(n - 1)`-subsets via `Finset.powersetCard`,
reducing the finite witness domain from `2^|V|` to `(|V| choose (n - 1))`. -/
theorem isErdosLovaszFamily_iff_powersetCard (n : ℕ) (F : Finset (Finset ℕ))
    (hV : n - 1 ≤ (F.biUnion id).card) :
    IsErdosLovaszFamily n F ↔
      (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
        ∀ S ∈ (F.biUnion id).powersetCard (n - 1), ∃ A ∈ F, S ∩ A = ∅ := by
  rw [isErdosLovaszFamily_iff_powerset]
  constructor
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S hS => ?_⟩
    rw [Finset.mem_powersetCard] at hS
    exact hcov S (Finset.mem_powerset.mpr hS.1) (le_of_eq hS.2)
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S hS hScard => ?_⟩
    have hSsub : S ⊆ F.biUnion id := Finset.mem_powerset.mp hS
    obtain ⟨T, hST, hTV, hTcard⟩ := exists_superset_subset_card_eq hSsub hScard hV
    have hTmem : T ∈ (F.biUnion id).powersetCard (n - 1) :=
      Finset.mem_powersetCard.mpr ⟨hTV, hTcard⟩
    obtain ⟨A, hA, hTA⟩ := hcov T hTmem
    refine ⟨A, hA, ?_⟩
    rw [← Finset.disjoint_iff_inter_eq_empty] at hTA ⊢
    exact hTA.mono_left hST

/-! ## Upper Bounds `f 1 ≤ 1`, `f 2 ≤ 3`, `f 3 ≤ 6` via `powersetCard` -/

theorem f_one_le : f 1 ≤ 1 := by
  let F₁ : Finset (Finset ℕ) := {{0}}
  have hmem : 1 ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 1 F ∧ F.card = m} := by
    refine ⟨F₁, ?_, by decide⟩
    exact (isErdosLovaszFamily_iff_powersetCard 1 F₁ (by decide)).mpr (by decide)
  exact Nat.sInf_le hmem

theorem f_two_le : f 2 ≤ 3 := by
  let F₂ : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}
  have hmem : 3 ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 2 F ∧ F.card = m} := by
    refine ⟨F₂, ?_, by decide⟩
    exact (isErdosLovaszFamily_iff_powersetCard 2 F₂ (by decide)).mpr (by decide)
  exact Nat.sInf_le hmem

theorem f_three_le : f 3 ≤ 6 := by
  let F₃ : Finset (Finset ℕ) := {{0, 1, 2}, {0, 1, 3}, {0, 4, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}
  have hmem : 6 ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 3 F ∧ F.card = m} := by
    refine ⟨F₃, ?_, by decide⟩
    exact (isErdosLovaszFamily_iff_powersetCard 3 F₃ (by decide)).mpr (by decide)
  exact Nat.sInf_le hmem

/-! ## Shared Bitmask Helper -/

private def edgeMask (e : List ℕ) : ℕ :=
  e.foldl (fun acc v => acc ||| (1 <<< v)) 0

private lemma and_eq_zero_of_and_or_eq_zero {m x y : ℕ} (h : (m &&& (x ||| y)) = 0) :
    (m &&& x) = 0 ∧ (m &&& y) = 0 := by
  constructor <;>
  · apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => Nat.testBit n i) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
    cases hm : Nat.testBit m i <;> cases hx : Nat.testBit x i <;>
      cases hy : Nat.testBit y i <;> simp_all

private lemma card_map_toFinset_le (L : List (List ℕ)) :
    (L.map List.toFinset).toFinset.card ≤ L.length :=
  (List.toFinset_card_le _).trans (by rw [List.length_map])

/-! ## Upper Bound `f 4 ≤ 9` via `isErdosLovaszFamily_iff_powersetCard` -/

/-- Tripathi (2014) 9-edge 4-uniform Erdős–Lovász family on 11 vertices. -/
private def F₄_list : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 4, 5, 6], [1, 4, 7, 8], [2, 5, 7, 9], [3, 6, 8, 9],
   [0, 7, 8, 10], [1, 5, 6, 10], [2, 3, 4, 10], [0, 1, 4, 9]]

private def F₄ : Finset (Finset ℕ) :=
  (F₄_list.map List.toFinset).toFinset

private def F₄_masks : List ℕ :=
  F₄_list.map edgeMask

private def avoidsTripleMask (a b c : ℕ) : Bool :=
  let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  F₄_masks.any (fun em => (em &&& m) == 0)

private def checkNo3CoverF4 : Bool :=
  (List.range 11).all fun a =>
    (List.range 11).all fun b =>
      if a < b then
        (List.range 11).all fun c =>
          if b < c then avoidsTripleMask a b c else true
      else true

private lemma checkNo3CoverF4_true : checkNo3CoverF4 = true := by decide

private lemma F₄_list_len : F₄_list.length = 9 := rfl

private lemma F₄_list_props :
    (∀ e ∈ F₄_list, e.length = 4 ∧ e.Nodup ∧ ∀ x ∈ e, x < 11) ∧
    (∀ e₁ ∈ F₄_list, ∀ e₂ ∈ F₄_list, ∃ x ∈ e₁, x ∈ e₂) := by
  decide

private lemma F₄_list_not_mem_of_mask_zero :
    ∀ e ∈ F₄_list, ∀ x < 11, (edgeMask e &&& (1 <<< x)) = 0 → x ∉ e := by
  decide

private lemma mem_F₄_of_mask_disjoint {a b c : ℕ}
    (ha : a < 11) (hb : b < 11) (hc : c < 11)
    (h : avoidsTripleMask a b c = true) :
    ∃ A ∈ F₄, a ∉ A ∧ b ∉ A ∧ c ∉ A := by
  unfold avoidsTripleMask at h
  rcases List.any_eq_true.mp h with ⟨em, hem, hzero⟩
  rcases List.mem_map.mp hem with ⟨e, he, rfl⟩
  have hz : (edgeMask e &&& (((1 <<< a) ||| (1 <<< b)) ||| (1 <<< c))) = 0 :=
    beq_iff_eq.mp hzero
  have ⟨hz_ab, hz_c⟩ := and_eq_zero_of_and_or_eq_zero hz
  have ⟨hz_a, hz_b⟩ := and_eq_zero_of_and_or_eq_zero hz_ab
  refine ⟨e.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem he), ?_, ?_, ?_⟩
  · simpa using F₄_list_not_mem_of_mask_zero e he a ha hz_a
  · simpa using F₄_list_not_mem_of_mask_zero e he b hb hz_b
  · simpa using F₄_list_not_mem_of_mask_zero e he c hc hz_c

private lemma card_three_ordered_triple {S : Finset ℕ} (hS : S.card = 3)
    (hsub : S ⊆ Finset.range 11) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < 11 ∧ S = {a, b, c} := by
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = 3 := by
    rw [Finset.length_sort, hS]
  have hLsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  match hL : L with
  | [a, b, c] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hLsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hLnodup
    have hmemS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c := by
      intro x
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      change x ∈ L ↔ _
      rw [hL]
      simp
    have hc11 : c < 11 := Finset.mem_range.mp (hsub ((hmemS c).mpr (by simp)))
    refine ⟨a, b, c, by omega, by omega, hc11, ?_⟩
    ext x
    rw [hmemS]
    simp
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp at hLlen

private lemma F₄_isErdosLovaszFamily_powersetCard : IsErdosLovaszFamily 4 F₄ := by
  have hV4_ge3 : 3 ≤ (F₄.biUnion id).card := by
    have hsub : ([0, 1, 2, 3] : List ℕ).toFinset ⊆ F₄.biUnion id := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨([0, 1, 2, 3] : List ℕ).toFinset, ?_, hx⟩
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide : [0, 1, 2, 3] ∈ F₄_list))
    have hc : ([0, 1, 2, 3] : List ℕ).toFinset.card = 4 := by decide
    have := Finset.card_le_card hsub
    omega
  rw [isErdosLovaszFamily_iff_powersetCard 4 F₄ hV4_ge3]
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e, he, rfl⟩
    have ⟨hlen, hnodup, _⟩ := F₄_list_props.1 e he
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  · intro A hA B hB
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨e₂, he₂, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := F₄_list_props.2 e₁ he₁ e₂ he₂
    exact ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx₁, List.mem_toFinset.mpr hx₂⟩⟩
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hV4_sub : F₄.biUnion id ⊆ Finset.range 11 := by
      intro x hx
      obtain ⟨A, hAF, hxA⟩ := Finset.mem_biUnion.mp hx
      simp only [id_eq] at hxA
      rcases List.mem_map.mp (List.mem_toFinset.mp hAF) with ⟨e, he, rfl⟩
      exact Finset.mem_range.mpr ((F₄_list_props.1 e he).2.2 x (List.mem_toFinset.mp hxA))
    have hsub : S ⊆ Finset.range 11 := hS.1.trans hV4_sub
    obtain ⟨a, b, c, hab, hbc, hc11, rfl⟩ := card_three_ordered_triple hS.2 hsub
    have ha11 : a < 11 := by omega
    have hb11 : b < 11 := by omega
    have h1 := List.all_eq_true.mp checkNo3CoverF4_true a (List.mem_range.mpr ha11)
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb11)
    simp only [hab, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc11)
    simp only [hbc, ↓reduceIte] at h3
    obtain ⟨A, hA, haA, hbA, hcA⟩ := mem_F₄_of_mask_disjoint ha11 hb11 hc11 h3
    refine ⟨A, hA, Finset.disjoint_iff_inter_eq_empty.mp ?_⟩
    rw [Finset.disjoint_left]
    intro x hxS hxA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · exact haA hxA
    · exact hbA hxA
    · exact hcA hxA

private lemma F₄_card_le_9 : F₄.card ≤ 9 :=
  Nat.le_trans (card_map_toFinset_le F₄_list) (Nat.le_of_eq F₄_list_len)

/-- Upper bound `f 4 ≤ 9` via `isErdosLovaszFamily_iff_powersetCard` and 165-triple bitmask check. -/
theorem f_four_le : f 4 ≤ 9 := by
  have hmem : F₄.card ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 4 F ∧ F.card = m} :=
    ⟨F₄, F₄_isErdosLovaszFamily_powersetCard, rfl⟩
  exact (Nat.sInf_le hmem).trans F₄_card_le_9

/-! ## Upper Bound `f 5 ≤ 13` via `isErdosLovaszFamily_iff_powersetCard` -/

/-- Barát–Wanless (2021) 13-edge 5-uniform Erdős–Lovász family `B₁` on 17 vertices. -/
private def F₅_list : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 5, 6, 7], [0, 2, 8, 9, 10], [0, 5, 8, 11, 12],
   [2, 5, 13, 14, 15], [3, 6, 8, 13, 16], [4, 5, 9, 10, 13], [2, 4, 6, 11, 12],
   [4, 7, 8, 14, 16], [3, 7, 9, 11, 15], [1, 10, 12, 15, 16], [1, 6, 9, 11, 14],
   [3, 7, 10, 12, 14]]

private def F₅ : Finset (Finset ℕ) :=
  (F₅_list.map List.toFinset).toFinset

private def F₅_masks : List ℕ :=
  F₅_list.map edgeMask

private def avoidsQuadMask (a b c d : ℕ) : Bool :=
  let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
  F₅_masks.any (fun em => (em &&& m) == 0)

private def checkNo4CoverF5 : Bool :=
  (List.range 17).all fun a =>
    (List.range 17).all fun b =>
      if a < b then
        (List.range 17).all fun c =>
          if b < c then
            (List.range 17).all fun d =>
              if c < d then avoidsQuadMask a b c d else true
          else true
      else true

private lemma checkNo4CoverF5_true : checkNo4CoverF5 = true := by decide

private lemma F₅_list_len : F₅_list.length = 13 := rfl

private lemma F₅_list_props :
    (∀ e ∈ F₅_list, e.length = 5 ∧ e.Nodup ∧ ∀ x ∈ e, x < 17) ∧
    (∀ e₁ ∈ F₅_list, ∀ e₂ ∈ F₅_list, ∃ x ∈ e₁, x ∈ e₂) := by
  decide

private lemma F₅_list_not_mem_of_mask_zero :
    ∀ e ∈ F₅_list, ∀ x < 17, (edgeMask e &&& (1 <<< x)) = 0 → x ∉ e := by
  decide

private lemma mem_F₅_of_mask_disjoint {a b c d : ℕ}
    (ha : a < 17) (hb : b < 17) (hc : c < 17) (hd : d < 17)
    (h : avoidsQuadMask a b c d = true) :
    ∃ A ∈ F₅, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧ d ∉ A := by
  unfold avoidsQuadMask at h
  rcases List.any_eq_true.mp h with ⟨em, hem, hzero⟩
  rcases List.mem_map.mp hem with ⟨e, he, rfl⟩
  have hz : (edgeMask e &&& (((1 <<< a) ||| (1 <<< b)) ||| (1 <<< c) ||| (1 <<< d))) = 0 :=
    beq_iff_eq.mp hzero
  have ⟨hz_abc, hz_d⟩ := and_eq_zero_of_and_or_eq_zero hz
  have ⟨hz_ab, hz_c⟩ := and_eq_zero_of_and_or_eq_zero hz_abc
  have ⟨hz_a, hz_b⟩ := and_eq_zero_of_and_or_eq_zero hz_ab
  refine ⟨e.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem he), ?_, ?_, ?_, ?_⟩
  · simpa using F₅_list_not_mem_of_mask_zero e he a ha hz_a
  · simpa using F₅_list_not_mem_of_mask_zero e he b hb hz_b
  · simpa using F₅_list_not_mem_of_mask_zero e he c hc hz_c
  · simpa using F₅_list_not_mem_of_mask_zero e he d hd hz_d

private lemma card_four_ordered_tuple {S : Finset ℕ} (hS : S.card = 4)
    (hsub : S ⊆ Finset.range 17) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < 17 ∧ S = {a, b, c, d} := by
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = 4 := by
    rw [Finset.length_sort, hS]
  have hLsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  match hL : L with
  | [a, b, c, d] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hLsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hLnodup
    have hmemS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      change x ∈ L ↔ _
      rw [hL]
      simp
    have hd17 : d < 17 := Finset.mem_range.mp (hsub ((hmemS d).mpr (by simp)))
    refine ⟨a, b, c, d, by omega, by omega, by omega, hd17, ?_⟩
    ext x
    rw [hmemS]
    simp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hLlen

private lemma F₅_isErdosLovaszFamily_powersetCard : IsErdosLovaszFamily 5 F₅ := by
  have hV5_ge4 : 4 ≤ (F₅.biUnion id).card := by
    have hsub : ([0, 1, 2, 3, 4] : List ℕ).toFinset ⊆ F₅.biUnion id := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨([0, 1, 2, 3, 4] : List ℕ).toFinset, ?_, hx⟩
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide : [0, 1, 2, 3, 4] ∈ F₅_list))
    have hc : ([0, 1, 2, 3, 4] : List ℕ).toFinset.card = 5 := by decide
    have := Finset.card_le_card hsub
    omega
  rw [isErdosLovaszFamily_iff_powersetCard 5 F₅ hV5_ge4]
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e, he, rfl⟩
    have ⟨hlen, hnodup, _⟩ := F₅_list_props.1 e he
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  · intro A hA B hB
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨e₂, he₂, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := F₅_list_props.2 e₁ he₁ e₂ he₂
    exact ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx₁, List.mem_toFinset.mpr hx₂⟩⟩
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hV5_sub : F₅.biUnion id ⊆ Finset.range 17 := by
      intro x hx
      obtain ⟨A, hAF, hxA⟩ := Finset.mem_biUnion.mp hx
      simp only [id_eq] at hxA
      rcases List.mem_map.mp (List.mem_toFinset.mp hAF) with ⟨e, he, rfl⟩
      exact Finset.mem_range.mpr ((F₅_list_props.1 e he).2.2 x (List.mem_toFinset.mp hxA))
    have hsub : S ⊆ Finset.range 17 := hS.1.trans hV5_sub
    obtain ⟨a, b, c, d, hab, hbc, hcd, hd17, rfl⟩ := card_four_ordered_tuple hS.2 hsub
    have ha17 : a < 17 := by omega
    have hb17 : b < 17 := by omega
    have hc17 : c < 17 := by omega
    have h1 := List.all_eq_true.mp checkNo4CoverF5_true a (List.mem_range.mpr ha17)
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb17)
    simp only [hab, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc17)
    simp only [hbc, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 d (List.mem_range.mpr hd17)
    simp only [hcd, ↓reduceIte] at h4
    obtain ⟨A, hA, haA, hbA, hcA, hdA⟩ := mem_F₅_of_mask_disjoint ha17 hb17 hc17 hd17 h4
    refine ⟨A, hA, Finset.disjoint_iff_inter_eq_empty.mp ?_⟩
    rw [Finset.disjoint_left]
    intro x hxS hxA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl
    · exact haA hxA
    · exact hbA hxA
    · exact hcA hxA
    · exact hdA hxA

private lemma F₅_card_le_13 : F₅.card ≤ 13 :=
  Nat.le_trans (card_map_toFinset_le F₅_list) (Nat.le_of_eq F₅_list_len)

/-- Upper bound `f 5 ≤ 13` via `isErdosLovaszFamily_iff_powersetCard` and 2380-quad bitmask check. -/
theorem f_five_le : f 5 ≤ 13 := by
  have hmem : F₅.card ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F ∧ F.card = m} :=
    ⟨F₅, F₅_isErdosLovaszFamily_powersetCard, rfl⟩
  exact (Nat.sInf_le hmem).trans F₅_card_le_13

theorem erdos_21_powersetCard_upper_bounds :
    f 1 ≤ 1 ∧ f 2 ≤ 3 ∧ f 3 ≤ 6 ∧ f 4 ≤ 9 ∧ f 5 ≤ 13 :=
  ⟨f_one_le, f_two_le, f_three_le, f_four_le, f_five_le⟩

#print axioms isErdosLovaszFamily_iff_powersetCard
#print axioms f_one_le
#print axioms f_two_le
#print axioms f_three_le
#print axioms f_four_le
#print axioms f_five_le
#print axioms erdos_21_powersetCard_upper_bounds

end Erdos21
