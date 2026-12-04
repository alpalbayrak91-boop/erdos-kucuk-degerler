import FormalConjectures.ErdosProblems.«272»

/-!
# Erdős 272 — Hedef L6 (`N = 17, z = 9, C = {1, -2, 4, -8}` için 134 Üyeli Tanık)

## Neyi kanıtlar?
`N = 17`, `z = 9` ve `Q = {2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17}` (`[17] \ ({9} ∪ {10, 7, 13, 1})`,
göreli kaçınılan küme `C = {1, -2, 4, -8}`) için 134 üyeli (`C(17, 2) - 2 = 136 - 2 = 134`)
AP-kesişimli, her üyesi `9` içeren ve her üyesinin `Q` ile kesişimi boş olmayan bir AP olan
`G : Finset (Finset ℕ)` ailesinin varlığını kanıtlar (`Erdos272.exists_avoider_family_17_9_card_134`).

## Neyi kanıtlamaz ve `decide` sınırı
- Bu dosya YALNIZ sonlu ve somut `N = 17, z = 9` tanığını `decide` ile doğrular;
  genel `N` için `|G| ≤ C(N,2) - 2` üst sınırını (Hedef L5) veya `t(17)` değerini kanıtlamaz.
- `sorry`, `native_decide` ve ek `axiom` kullanılmaz; yalnız standart aksiyomlar.
- `Erdos272.IsArithInterSet` tanımı `FormalConjectures.ErdosProblems.«272»` dosyasından birebir alınmıştır.
-/
open Finset

namespace Erdos272

private def interList : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => if ys.contains x then x :: interList xs ys else interList xs ys

private lemma mem_interList {xs ys : List ℕ} {z : ℕ} :
    z ∈ interList xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  induction xs with
  | nil => simp [interList]
  | cons x xs ih =>
    simp only [interList]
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

private lemma toFinset_interList (xs ys : List ℕ) :
    (interList xs ys).toFinset = xs.toFinset ∩ ys.toFinset := by
  ext z
  simp [mem_interList]

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma strictSorted_lt_mem {a : ℕ} {xs : List ℕ}
    (h : isStrictSorted (a :: xs) = true) : ∀ z ∈ xs, a < z := by
  induction xs generalizing a with
  | nil => intro z hz; cases hz
  | cons b rest ih =>
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzrest
    · exact h.1
    · exact lt_trans h.1 (ih h.2 z hzrest)

private lemma strictSorted_tail {a : ℕ} {xs : List ℕ}
    (h : isStrictSorted (a :: xs) = true) : isStrictSorted xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    simp only [isStrictSorted, Bool.and_eq_true] at h
    exact h.2

private lemma eq_of_strictSorted_iff {L₁ L₂ : List ℕ}
    (h₁ : isStrictSorted L₁ = true) (h₂ : isStrictSorted L₂ = true)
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
          · have h1 := strictSorted_lt_mem h₂ x hxys
            have h2 := strictSorted_lt_mem h₁ y hyxs
            omega
      subst hxy
      congr 1
      apply ih (strictSorted_tail h₁) (strictSorted_tail h₂)
      intro z
      constructor
      · intro hz
        have hz_ne : x ≠ z := ne_of_lt (strictSorted_lt_mem h₁ z hz)
        have hmem := (hiff z).mp (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hmem with rfl | hzys
        · exact (hz_ne rfl).elim
        · exact hzys
      · intro hz
        have hz_ne : x ≠ z := ne_of_lt (strictSorted_lt_mem h₂ z hz)
        have hmem := (hiff z).mpr (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hmem with rfl | hzxs
        · exact (hz_ne rfl).elim
        · exact hzxs

private def isAPGo (d prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x == prev + d) && isAPGo d x xs

private lemma isAPGo_eq_map (d prev : ℕ) (xs : List ℕ) (h : isAPGo d prev xs = true) :
    xs = (List.range xs.length).map (fun k ↦ prev + (k + 1) * d) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [isAPGo, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · conv_lhs => rw [ih (prev + d) hrest]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring

private def isAPList : List ℕ → Bool
  | [] => false
  | [_] => true
  | [a, b] => decide (a < b)
  | a :: b :: c :: rest => decide (a < b) && isAPGo (b - a) b (c :: rest)

private lemma isAPOfLength_of_isAPList {L : List ℕ} (h : isAPList L = true) :
    ∃ l > 0, (SetLike.coe L.toFinset).IsAPOfLength l := by
  match L with
  | [] => simp [isAPList] at h
  | [a] => exact ⟨1, zero_lt_one, by simp⟩
  | [a, b] =>
    simp only [isAPList, decide_eq_true_eq] at h
    exact ⟨2, by norm_num, by simpa using Nat.isAPOfLength_pair h⟩
  | a :: b :: c :: rest =>
    simp only [isAPList, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hab, hgo⟩
    let d : ℕ := b - a
    have hd : 1 ≤ d := by omega
    have had : a + d = b := by omega
    have htail := isAPGo_eq_map d b (c :: rest) hgo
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

private def allPairsAP : List (List ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (fun y ↦ isAPList (interList x y)) && allPairsAP xs

private lemma pairwise_isAPList_of_allPairsAP {LL : List (List ℕ)} (h : allPairsAP LL = true) :
    LL.Pairwise (fun x y ↦ isAPList (interList x y) = true) := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [allPairsAP, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (ih h.2)

private def q17List : List ℕ := [2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17]

private def w134Lists : List (List ℕ) :=
  [[2,9], [3,9], [4,9], [5,9], [6,9], [8,9], [9,11], [9,12], [9,14], [9,15],
   [9,16], [9,17], [1,2,9], [1,3,9], [1,4,9], [1,5,9], [1,6,9], [1,8,9], [1,9,11], [1,9,12],
   [1,9,14], [1,9,15], [1,9,16], [1,9,17], [2,3,9], [2,4,9], [2,5,9], [2,6,9], [2,7,9], [2,8,9],
   [2,9,10], [2,9,11], [2,9,12], [2,9,13], [2,9,14], [2,9,15], [2,9,16], [2,9,17], [3,4,9], [3,5,9],
   [3,6,9], [3,7,9], [3,8,9], [3,9,10], [3,9,11], [3,9,12], [3,9,13], [3,9,14], [3,9,15], [3,9,16],
   [3,9,17], [4,5,9], [4,6,9], [4,7,9], [4,8,9], [4,9,10], [4,9,11], [4,9,12], [4,9,13], [4,9,14],
   [4,9,15], [4,9,16], [4,9,17], [5,6,9], [5,7,9], [5,8,9], [5,9,10], [5,9,12], [5,9,13], [5,9,14],
   [5,9,15], [5,9,16], [6,7,9], [6,8,9], [6,9,10], [6,9,11], [6,9,12], [6,9,13], [6,9,14], [6,9,15],
   [6,9,16], [6,9,17], [7,8,9], [7,9,11], [7,9,12], [7,9,14], [7,9,15], [7,9,16], [7,9,17], [8,9,10],
   [8,9,12], [8,9,13], [8,9,14], [8,9,15], [8,9,16], [8,9,17], [9,10,11], [9,10,12], [9,10,14], [9,10,15],
   [9,10,16], [9,10,17], [9,11,12], [9,11,13], [9,11,14], [9,11,15], [9,11,16], [9,11,17], [9,12,13], [9,12,14],
   [9,12,15], [9,12,16], [9,12,17], [9,13,14], [9,13,15], [9,13,16], [9,13,17], [9,14,15], [9,14,16], [9,14,17],
   [9,15,16], [9,15,17], [9,16,17], [7,8,9,10], [8,9,10,11], [7,8,9,10,11], [5,7,9,11], [7,9,11,13], [5,7,9,11,13], [1,5,9,13],
   [5,9,13,17], [1,5,9,13,17], [9,10,11,13], [1,5,7,9]]

set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

private lemma w134Lists_length : w134Lists.length = 134 := rfl

private lemma w134Lists_nodup : w134Lists.Nodup := by decide

private lemma w134Lists_sorted : w134Lists.all isStrictSorted = true := by decide

private lemma w134Lists_bounds :
    w134Lists.all (fun L ↦ L.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 17))) = true := by decide

private lemma w134Lists_has9 :
    w134Lists.all (fun L ↦ L.contains 9) = true := by decide

private lemma w134Lists_meetQ :
    w134Lists.all (fun L ↦ isAPList (interList L q17List)) = true := by decide

private lemma w134Lists_allPairsAP : allPairsAP w134Lists = true := by decide

/-- HEDEF L6: N = 17, z = 9, C = {1, -2, 4, -8} (Q = {2,3,4,5,6,8,11,12,14,15,16,17}) için
134 = C(17,2) - 2 üyeli AP-kesişimli tanık (`decide` ile sonlu doğrulama). -/
theorem exists_avoider_family_17_9_card_134 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 17 G ∧
      (∀ S ∈ G, 9 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ ({2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17} : Finset ℕ))).IsAPOfLength l) ∧
      G.card = 134 := by
  let G : Finset (Finset ℕ) := (w134Lists.map List.toFinset).toFinset
  have hsorted : ∀ L ∈ w134Lists, isStrictSorted L = true :=
    List.all_eq_true.mp w134Lists_sorted
  have hbounds : ∀ L ∈ w134Lists, ∀ x ∈ L, 1 ≤ x ∧ x ≤ 17 := by
    intro L hL x hx
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp w134Lists_bounds L hL) x hx)
  have hmap_nodup : (w134Lists.map List.toFinset).Nodup := by
    refine List.Nodup.map_on ?_ w134Lists_nodup
    intro L₁ hL₁ L₂ hL₂ heq
    apply eq_of_strictSorted_iff (hsorted L₁ hL₁) (hsorted L₂ hL₂)
    intro z
    have hmem : z ∈ L₁.toFinset ↔ z ∈ L₂.toFinset := by rw [heq]
    simpa using hmem
  have hGcard : G.card = 134 := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map, w134Lists_length]
  have hpair_list : w134Lists.Pairwise (fun x y ↦ isAPList (interList x y) = true) :=
    pairwise_isAPList_of_allPairsAP w134Lists_allPairsAP
  have hpair_symm : ∀ L₁ ∈ w134Lists, ∀ L₂ ∈ w134Lists, L₁ ≠ L₂ →
      ∃ l > 0, (SetLike.coe (L₁.toFinset ∩ L₂.toFinset)).IsAPOfLength l := by
    intro L₁ hL₁ L₂ hL₂ hne
    have hord : isAPList (interList L₁ L₂) = true ∨ isAPList (interList L₂ L₁) = true := by
      have hmem_pair : ∀ {l : List (List ℕ)} (hp : l.Pairwise (fun x y ↦ isAPList (interList x y) = true))
          {a b : List ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b),
          isAPList (interList a b) = true ∨ isAPList (interList b a) = true := by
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
    · rw [← toFinset_interList L₁ L₂]
      exact isAPOfLength_of_isAPList h12
    · rw [Finset.inter_comm, ← toFinset_interList L₂ L₁]
      exact isAPOfLength_of_isAPList h21
  have hG : IsArithInterSet 17 G := by
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [List.mem_toFinset, List.mem_map] at hS
      obtain ⟨L, hL, rfl⟩ := hS
      rw [mem_powerset]
      intro z hz
      rw [List.mem_toFinset] at hz
      exact mem_Icc.mpr (hbounds L hL z hz)
    · intro S hS T hT hne
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hS hT
      obtain ⟨L₁, hL₁, rfl⟩ := hS
      obtain ⟨L₂, hL₂, rfl⟩ := hT
      exact hpair_symm L₁ hL₁ L₂ hL₂ (fun h ↦ hne (h ▸ rfl))
  have h9 : ∀ S ∈ G, 9 ∈ S := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨L, hL, rfl⟩ := hS
    have hc := List.all_eq_true.mp w134Lists_has9 L hL
    exact List.mem_toFinset.mpr (by simpa using hc)
  have hQeq : q17List.toFinset = ({2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17} : Finset ℕ) := by decide
  have hmeet : ∀ S ∈ G, ∃ l > 0,
      (SetLike.coe (S ∩ ({2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17} : Finset ℕ))).IsAPOfLength l := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨L, hL, rfl⟩ := hS
    rw [← hQeq, ← toFinset_interList L q17List]
    exact isAPOfLength_of_isAPList (List.all_eq_true.mp w134Lists_meetQ L hL)
  exact ⟨G, hG, h9, hmeet, hGcard⟩

#print axioms Erdos272.exists_avoider_family_17_9_card_134

end Erdos272
