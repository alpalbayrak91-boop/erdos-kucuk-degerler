import FormalConjectures.ErdosProblems.«272»
import Erdos272L8Sub17SharpnessAll9LeNLe16

/-!
# Erdos Problem 272: Katman L9 — Bes-Kacinicili Kesin Sikilik (`N >= 25`, `M_5(N) = C(N, 2) - 2`)

## Neyi kanitlar?
`FormalConjectures.ErdosProblems.«272»` icindeki `Erdos272.IsArithInterSet` tanimi hic
degistirilmeden ve `HEDEFLER.lean` bicimine birebir sadik kalarak:
1. `exists_avoider_family_25_13_card_298`:
   `N = 25, z = 13` ve `q25Set = (Finset.Icc 1 25 \ {13}) \ {5, 7, 11, 17, 19}` (`c = 5`,
   goreli dislanan kume `C_5* = {-8, -6, -2, 4, 6}`) icin tum uyeleri `13` iceren, `q25Set` ile
   bos olmayan AP'lerde kesisen ve `G.card = 298 = C(25, 2) - 2` buyuklugune ulasan acik
   AP-kesisimli tanik ailesi.
2. `card_le_298_of_avoider_25_13`:
   Ayni `(N = 25, z = 13, q25Set)` konfigurasyonu icin eslesen `G.card <= 298` ust siniri.
3. `exists_five_avoider_family_card_choose_two_sub_two_all_ge_25`:
   Katman L5'teki `exists_avoider_family_preserving_deficit_ge` tumevarimiyla her `N >= 25` icin
   `c = 5` ve `G.card = N.choose 2 - 2` saglayan insaci AP-kesisimli aile.
4. `five_avoider_sharp_extremal_all_ge_25`:
   Katman L7'deki `five_avoider_bounds_all_ge_13` icinde acik kalan `N.choose 2 - 3` ile
   `N.choose 2 - 2` arasindaki 1-birimlik boslugu tum `N >= 25` icin kapatan kesin ekstremal
   esitlik (`M_5(N) = N.choose 2 - 2`).
5. `not_forall_five_avoider_le_choose_two_sub_three_ge_25` ve `five_avoider_witness_33_13_card_526`:
   `c >= 5 -> G.card <= N.choose 2 - 3` sanisinin (`TRIYAJ2` #4 / `BOSLUK-H4-1`) tum `N >= 25`
   icin bicimsel curutulmesi ve `N = 33` referans noktasinda `526 = C(33, 2) - 2` tanigi.
6. `five_avoider_phase_shift_13_to_16_and_ge_25`:
   Katman L8 (`13 <= N <= 16 -> M_5(N) = N.choose 2 - 3`) ile Katman L9
   (`25 <= N -> M_5(N) = N.choose 2 - 2`) birlesik faz gecisi teoremi.

## Neyi kanitlamaz ve `decide` kapsami
- `17 <= N <= 24` ara bolgesinde `M_5(N) = N.choose 2 - 3` ust sinirini, yildizsiz genel
  `t_ns(N) <= C(N, 2) + 1` ust sinirini veya Erdos Problem 272 ana sanisini (`t(N) = B(N)`)
  kanitlamaz.
- Hicbir `sorry`, `native_decide` veya yeni `axiom` kullanilmaz.
- `decide` yalnizca `N = 25, z = 13` sonlu `Bool` liste fonksiyonlari (`x19Lists`, `y251Lists`,
  `z28Lists`, `q25List`, `c25List`) uzerinde kullanilir; `Finset` / `Multiset` esitliginde
  `decide` kullanilmaz ve tum `N >= 25` teoremleri tamamen yapisaldir.
-/

open Finset

namespace Erdos272

private def interListL9 : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => if ys.contains x then x :: interListL9 xs ys else interListL9 xs ys

private lemma mem_interListL9 {xs ys : List ℕ} {w : ℕ} :
    w ∈ interListL9 xs ys ↔ w ∈ xs ∧ w ∈ ys := by
  induction xs with
  | nil => simp [interListL9]
  | cons x xs ih =>
    simp only [interListL9]
    split_ifs with h
    · have hx : x ∈ ys := by simpa using h
      simp only [List.mem_cons, ih]
      exact ⟨by rintro (rfl | ⟨h1, h2⟩); exact ⟨Or.inl rfl, hx⟩; exact ⟨Or.inr h1, h2⟩,
             by rintro ⟨rfl | h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2⟩⟩
    · have hx : x ∉ ys := by simpa using h
      simp only [List.mem_cons, ih]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩,
             by rintro ⟨rfl | h1, h2⟩; exact (hx h2).elim; exact ⟨h1, h2⟩⟩

private lemma toFinset_interListL9 (xs ys : List ℕ) :
    (interListL9 xs ys).toFinset = xs.toFinset ∩ ys.toFinset := by
  ext w; simp [mem_interListL9]

private def isStrictSortedL9 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSortedL9 (b :: rest)

private lemma strictSortedL9_lt_mem {a : ℕ} {xs : List ℕ}
    (h : isStrictSortedL9 (a :: xs) = true) : ∀ w ∈ xs, a < w := by
  induction xs generalizing a with
  | nil => intro w hw; cases hw
  | cons b rest ih =>
    simp only [isStrictSortedL9, Bool.and_eq_true, decide_eq_true_eq] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwrest
    · exact h.1
    · exact lt_trans h.1 (ih h.2 w hwrest)

private lemma strictSortedL9_tail {a : ℕ} {xs : List ℕ}
    (h : isStrictSortedL9 (a :: xs) = true) : isStrictSortedL9 xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest => simp only [isStrictSortedL9, Bool.and_eq_true] at h; exact h.2

private lemma toFinset_card_of_strictSortedL9 {L : List ℕ}
    (h : isStrictSortedL9 L = true) : L.toFinset.card = L.length := by
  refine List.toFinset_card_of_nodup ?_
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    exact List.Nodup.cons (fun ha ↦ lt_irrefl a (strictSortedL9_lt_mem h a ha))
      (ih (strictSortedL9_tail h))

private lemma eq_of_strictSortedL9_iff {L₁ L₂ : List ℕ}
    (h₁ : isStrictSortedL9 L₁ = true) (h₂ : isStrictSortedL9 L₂ = true)
    (hiff : ∀ w, w ∈ L₁ ↔ w ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys => cases (hiff y).mpr (List.mem_cons_self ..)
  | cons x xs ih =>
    cases L₂ with
    | nil => cases (hiff x).mp (List.mem_cons_self ..)
    | cons y ys =>
      have hx := (hiff x).mp (List.mem_cons_self ..)
      have hy := (hiff y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        rcases List.mem_cons.mp hx with rfl | hxys
        · rfl
        · rcases List.mem_cons.mp hy with h' | hyxs
          · exact h'.symm
          · have h1 := strictSortedL9_lt_mem h₂ x hxys
            have h2 := strictSortedL9_lt_mem h₁ y hyxs
            omega
      subst hxy
      congr 1
      refine ih (strictSortedL9_tail h₁) (strictSortedL9_tail h₂) fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · have hw_ne : x ≠ w := ne_of_lt (strictSortedL9_lt_mem h₁ w hw)
        rcases List.mem_cons.mp ((hiff w).mp (List.mem_cons_of_mem x hw)) with rfl | hwys
        · exact (hw_ne rfl).elim
        · exact hwys
      · have hw_ne : x ≠ w := ne_of_lt (strictSortedL9_lt_mem h₂ w hw)
        rcases List.mem_cons.mp ((hiff w).mpr (List.mem_cons_of_mem x hw)) with rfl | hwxs
        · exact (hw_ne rfl).elim
        · exact hwxs

private def lexLtL9 : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else lexLtL9 as bs

private lemma lexLtL9_irrefl (L : List ℕ) : lexLtL9 L L = false := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [lexLtL9, ih]

private lemma lexLtL9_trans {L₁ L₂ L₃ : List ℕ}
    (h12 : lexLtL9 L₁ L₂ = true) (h23 : lexLtL9 L₂ L₃ = true) :
    lexLtL9 L₁ L₃ = true := by
  induction L₁ generalizing L₂ L₃ with
  | nil =>
    cases L₂ with
    | nil => simp [lexLtL9] at h12
    | cons b bs =>
      cases L₃ with
      | nil => simp [lexLtL9] at h23
      | cons c cs => rfl
  | cons a as ih =>
    cases L₂ with
    | nil => simp [lexLtL9] at h12
    | cons b bs =>
      cases L₃ with
      | nil => simp [lexLtL9] at h23
      | cons c cs =>
        simp only [lexLtL9] at h12 h23 ⊢
        split_ifs at h12 h23 ⊢
        all_goals try omega
        exact ih h12 h23

private def isLexStrictSortedL9 : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | L₁ :: L₂ :: rest => lexLtL9 L₁ L₂ && isLexStrictSortedL9 (L₂ :: rest)

private lemma lexStrictSortedL9_lt_mem {L : List ℕ} {LL : List (List ℕ)}
    (h : isLexStrictSortedL9 (L :: LL) = true) : ∀ M ∈ LL, lexLtL9 L M = true := by
  induction LL generalizing L with
  | nil => intro M hM; cases hM
  | cons L₂ rest ih =>
    simp only [isLexStrictSortedL9, Bool.and_eq_true] at h
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hMrest
    · exact h.1
    · exact lexLtL9_trans h.1 (ih h.2 M hMrest)

private lemma nodup_of_isLexStrictSortedL9 {LL : List (List ℕ)}
    (h : isLexStrictSortedL9 LL = true) : LL.Nodup := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons L rest ih =>
    have htail : isLexStrictSortedL9 rest = true := by
      cases rest with
      | nil => rfl
      | cons L₂ r => simp only [isLexStrictSortedL9, Bool.and_eq_true] at h; exact h.2
    refine List.Nodup.cons (fun hmem ↦ ?_) (ih htail)
    have hlt := lexStrictSortedL9_lt_mem h L hmem
    rw [lexLtL9_irrefl] at hlt; exact Bool.noConfusion hlt

private def isAPGoL9 (d prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x == prev + d) && isAPGoL9 d x xs

private lemma isAPGoL9_eq_map (d prev : ℕ) (xs : List ℕ) (h : isAPGoL9 d prev xs = true) :
    xs = (List.range xs.length).map (fun k ↦ prev + (k + 1) * d) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [isAPGoL9, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1; · simp
    · conv_lhs => rw [ih (prev + d) hrest]
      apply List.map_congr_left; intro k _; simp only [Function.comp_apply, Nat.succ_eq_add_one]; ring

private def isAPListL9 : List ℕ → Bool
  | [] => false
  | [_] => true
  | [a, b] => decide (a < b)
  | a :: b :: c :: rest => decide (a < b) && isAPGoL9 (b - a) b (c :: rest)

private lemma isAPOfLength_of_isAPListL9 {L : List ℕ} (h : isAPListL9 L = true) :
    ∃ l > 0, (SetLike.coe L.toFinset).IsAPOfLength l := by
  match L with
  | [] => simp [isAPListL9] at h
  | [a] => exact ⟨1, zero_lt_one, by simp⟩
  | [a, b] =>
    simp only [isAPListL9, decide_eq_true_eq] at h
    exact ⟨2, by norm_num, by simpa using Nat.isAPOfLength_pair h⟩
  | a :: b :: c :: rest =>
    simp only [isAPListL9, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hab, hgo⟩
    let d : ℕ := b - a
    have hd : 1 ≤ d := by omega
    have had : a + d = b := by omega
    have htail := isAPGoL9_eq_map d b (c :: rest) hgo
    let l : ℕ := rest.length + 3
    have hLeq : a :: b :: c :: rest = (List.range l).map (fun k ↦ a + k * d) := by
      change a :: b :: c :: rest = (List.range (rest.length + 1 + 1 + 1)).map (fun k ↦ a + k * d)
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; · simp
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; · simp [had]
        · conv_lhs => rw [htail]; simp only [List.length_cons]
          apply List.map_congr_left; intro k _; simp only [Function.comp_apply, Nat.succ_eq_add_one]
          rw [← had]; ring
    have hFinEq : (a :: b :: c :: rest).toFinset = (Finset.range l).image (fun k ↦ a + k * d) := by
      rw [hLeq]; ext i; simp
    have hinj : Function.Injective (fun k : ℕ ↦ a + k * d) := fun k₁ k₂ heq ↦
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq)
    have hcard : (a :: b :: c :: rest).toFinset.card = l := by
      rw [hFinEq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    refine ⟨(l : ℕ∞), by exact_mod_cast (by omega : 0 < l), a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
    · ext i; simp only [Finset.mem_coe, hFinEq, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨k, hk, he⟩ ↦ ⟨k, by exact_mod_cast hk, by simpa [smul_eq_mul] using he⟩,
             fun ⟨k, hk, he⟩ ↦ ⟨k, by exact_mod_cast hk, by simpa [smul_eq_mul] using he⟩⟩

private lemma isAPOfLength_of_card_one_or_two_L9 {I : Finset ℕ}
    (h1 : 1 ≤ I.card) (h2 : I.card ≤ 2) :
    ∃ l > 0, (SetLike.coe I).IsAPOfLength l := by
  have hcases : I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1; exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨2, by norm_num, by simpa using Nat.isAPOfLength_pair hlt⟩
    · refine ⟨2, by norm_num, ?_⟩; rw [Finset.pair_comm]; simpa using Nat.isAPOfLength_pair hgt

private def allPairsAPL9 : List (List ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (fun y ↦ isAPListL9 (interListL9 x y)) && allPairsAPL9 xs

private lemma pairwise_isAPListL9_of_allPairsAPL9 {LL : List (List ℕ)} (h : allPairsAPL9 LL = true) :
    LL.Pairwise (fun x y ↦ isAPListL9 (interListL9 x y) = true) := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [allPairsAPL9, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (ih h.2)

private def isSubListL9 (xs ys : List ℕ) : Bool :=
  xs.all (fun x ↦ ys.contains x)

private lemma not_subset_of_isSubListL9_false {xs ys : List ℕ}
    (h : isSubListL9 xs ys = false) : ¬ (xs.toFinset ⊆ ys.toFinset) := by
  intro hsub
  have htrue : isSubListL9 xs ys = true := by
    unfold isSubListL9; rw [List.all_eq_true]; intro w hw
    have hmem : w ∈ ys := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hw))
    simpa using hmem
  rw [htrue] at h; exact Bool.noConfusion h

private def inIccBool (N x : ℕ) : Bool := decide (1 ≤ x ∧ x ≤ N)

private lemma mem_Icc_of_inIccBool {N x : ℕ} (h : inIccBool N x = true) : x ∈ Finset.Icc 1 N := by
  simp only [inIccBool, decide_eq_true_eq] at h
  exact mem_Icc.mpr h

private lemma exists_avoider_family_of_xyz_lists
    (N z m : ℕ) (Q : Finset ℕ) (qList : List ℕ)
    (xLists yLists zLists : List (List ℕ))
    (hlen : xLists.length + yLists.length + zLists.length = m)
    (hx_lex : isLexStrictSortedL9 xLists = true)
    (hy_lex : isLexStrictSortedL9 yLists = true)
    (hz_lex : isLexStrictSortedL9 zLists = true)
    (hx_len2 : xLists.all (fun L ↦ L.length == 2) = true)
    (hy_len3 : yLists.all (fun L ↦ L.length == 3) = true)
    (hz_len4 : zLists.all (fun L ↦ decide (4 ≤ L.length)) = true)
    (hx_sort : xLists.all isStrictSortedL9 = true)
    (hy_sort : yLists.all isStrictSortedL9 = true)
    (hz_sort : zLists.all isStrictSortedL9 = true)
    (hx_bnd : xLists.all (fun L ↦ L.all (inIccBool N)) = true)
    (hy_bnd : yLists.all (fun L ↦ L.all (inIccBool N)) = true)
    (hz_bnd : zLists.all (fun L ↦ L.all (inIccBool N)) = true)
    (hx_hasz : xLists.all (fun L ↦ L.contains z) = true)
    (hy_hasz : yLists.all (fun L ↦ L.contains z) = true)
    (hz_hasz : zLists.all (fun L ↦ L.contains z) = true)
    (hx_hitQ : xLists.all (fun L ↦ L.any (fun x ↦ qList.contains x)) = true)
    (hy_hitQ : yLists.all (fun L ↦ L.any (fun x ↦ qList.contains x)) = true)
    (hz_meetQ : zLists.all (fun L ↦ isAPListL9 (interListL9 L qList)) = true)
    (hyz_compat : yLists.all (fun y ↦ isAPListL9 y || zLists.all (fun zL ↦ !isSubListL9 y zL)) = true)
    (hzz_pairs : allPairsAPL9 zLists = true)
    (hz_not_Q : z ∉ Q)
    (hQeq : qList.toFinset = Q) :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet N G ∧
      (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = m := by
  classical
  let X : Finset (Finset ℕ) := (xLists.map List.toFinset).toFinset
  let Y : Finset (Finset ℕ) := (yLists.map List.toFinset).toFinset
  let Z : Finset (Finset ℕ) := (zLists.map List.toFinset).toFinset
  let G : Finset (Finset ℕ) := (X ∪ Y) ∪ Z
  have hG_cases : ∀ {S : Finset ℕ}, S ∈ G → (S ∈ X ∨ S ∈ Y) ∨ S ∈ Z := by
    intro S hS
    rcases mem_union.mp hS with hXY | hZ
    · exact Or.inl (mem_union.mp hXY)
    · exact Or.inr hZ
  have hx_s : ∀ L ∈ xLists, isStrictSortedL9 L = true := List.all_eq_true.mp hx_sort
  have hy_s : ∀ L ∈ yLists, isStrictSortedL9 L = true := List.all_eq_true.mp hy_sort
  have hz_s : ∀ L ∈ zLists, isStrictSortedL9 L = true := List.all_eq_true.mp hz_sort
  have hX_card_mem : ∀ S ∈ X, S.card = 2 := by
    intro S hS; rw [List.mem_toFinset, List.mem_map] at hS; obtain ⟨L, hL, rfl⟩ := hS
    rw [toFinset_card_of_strictSortedL9 (hx_s L hL)]
    exact beq_iff_eq.mp (List.all_eq_true.mp hx_len2 L hL)
  have hY_card_mem : ∀ S ∈ Y, S.card = 3 := by
    intro S hS; rw [List.mem_toFinset, List.mem_map] at hS; obtain ⟨L, hL, rfl⟩ := hS
    rw [toFinset_card_of_strictSortedL9 (hy_s L hL)]
    exact beq_iff_eq.mp (List.all_eq_true.mp hy_len3 L hL)
  have hZ_card_mem : ∀ S ∈ Z, 4 ≤ S.card := by
    intro S hS; rw [List.mem_toFinset, List.mem_map] at hS; obtain ⟨L, hL, rfl⟩ := hS
    rw [toFinset_card_of_strictSortedL9 (hz_s L hL)]
    exact of_decide_eq_true (List.all_eq_true.mp hz_len4 L hL)
  have hX_card : X.card = xLists.length := by
    have hnd : (xLists.map List.toFinset).Nodup := by
      refine List.Nodup.map_on ?_ (nodup_of_isLexStrictSortedL9 hx_lex)
      intro L₁ h₁ L₂ h₂ heq
      exact eq_of_strictSortedL9_iff (hx_s L₁ h₁) (hx_s L₂ h₂) (fun w ↦ by
        have hm : w ∈ L₁.toFinset ↔ w ∈ L₂.toFinset := by rw [heq]
        simpa using hm)
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hY_card : Y.card = yLists.length := by
    have hnd : (yLists.map List.toFinset).Nodup := by
      refine List.Nodup.map_on ?_ (nodup_of_isLexStrictSortedL9 hy_lex)
      intro L₁ h₁ L₂ h₂ heq
      exact eq_of_strictSortedL9_iff (hy_s L₁ h₁) (hy_s L₂ h₂) (fun w ↦ by
        have hm : w ∈ L₁.toFinset ↔ w ∈ L₂.toFinset := by rw [heq]
        simpa using hm)
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hZ_card : Z.card = zLists.length := by
    have hnd : (zLists.map List.toFinset).Nodup := by
      refine List.Nodup.map_on ?_ (nodup_of_isLexStrictSortedL9 hz_lex)
      intro L₁ h₁ L₂ h₂ heq
      exact eq_of_strictSortedL9_iff (hz_s L₁ h₁) (hz_s L₂ h₂) (fun w ↦ by
        have hm : w ∈ L₁.toFinset ↔ w ∈ L₂.toFinset := by rw [heq]
        simpa using hm)
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hdisj_XY : Disjoint X Y := by
    rw [disjoint_left]; intro S hSX hSY
    have := hX_card_mem S hSX; have := hY_card_mem S hSY; omega
  have hdisj_XYZ : Disjoint (X ∪ Y) Z := by
    rw [disjoint_left]; intro S hSXY hSZ
    have := hZ_card_mem S hSZ
    rcases mem_union.mp hSXY with hSX | hSY
    · have := hX_card_mem S hSX; omega
    · have := hY_card_mem S hSY; omega
  have hG_card : G.card = m := by
    rw [card_union_of_disjoint hdisj_XYZ, card_union_of_disjoint hdisj_XY,
        hX_card, hY_card, hZ_card, hlen]
  have hz_all : ∀ S ∈ G, z ∈ S := by
    intro S hS
    rcases hG_cases hS with (hSX | hSY) | hSZ
    · rw [List.mem_toFinset, List.mem_map] at hSX; obtain ⟨L, hL, rfl⟩ := hSX
      exact List.mem_toFinset.mpr (by simpa using List.all_eq_true.mp hx_hasz L hL)
    · rw [List.mem_toFinset, List.mem_map] at hSY; obtain ⟨L, hL, rfl⟩ := hSY
      exact List.mem_toFinset.mpr (by simpa using List.all_eq_true.mp hy_hasz L hL)
    · rw [List.mem_toFinset, List.mem_map] at hSZ; obtain ⟨L, hL, rfl⟩ := hSZ
      exact List.mem_toFinset.mpr (by simpa using List.all_eq_true.mp hz_hasz L hL)
  have hG_sub : G ⊆ (Finset.Icc 1 N).powerset := by
    intro S hS; rw [mem_powerset]; intro w hw
    rcases hG_cases hS with (hSX | hSY) | hSZ
    · rw [List.mem_toFinset, List.mem_map] at hSX; obtain ⟨L, hL, rfl⟩ := hSX
      rw [List.mem_toFinset] at hw
      exact mem_Icc_of_inIccBool (List.all_eq_true.mp (List.all_eq_true.mp hx_bnd L hL) w hw)
    · rw [List.mem_toFinset, List.mem_map] at hSY; obtain ⟨L, hL, rfl⟩ := hSY
      rw [List.mem_toFinset] at hw
      exact mem_Icc_of_inIccBool (List.all_eq_true.mp (List.all_eq_true.mp hy_bnd L hL) w hw)
    · rw [List.mem_toFinset, List.mem_map] at hSZ; obtain ⟨L, hL, rfl⟩ := hSZ
      rw [List.mem_toFinset] at hw
      exact mem_Icc_of_inIccBool (List.all_eq_true.mp (List.all_eq_true.mp hz_bnd L hL) w hw)
  have hZZ_pair : ∀ L₁ ∈ zLists, ∀ L₂ ∈ zLists, L₁ ≠ L₂ →
      ∃ l > 0, (SetLike.coe (L₁.toFinset ∩ L₂.toFinset)).IsAPOfLength l := by
    have hp := pairwise_isAPListL9_of_allPairsAPL9 hzz_pairs
    intro L₁ h₁ L₂ h₂ hne
    have hord : isAPListL9 (interListL9 L₁ L₂) = true ∨ isAPListL9 (interListL9 L₂ L₁) = true := by
      have hmem_pair : ∀ {l : List (List ℕ)} (hpl : l.Pairwise (fun x y ↦ isAPListL9 (interListL9 x y) = true))
          {a b : List ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b),
          isAPListL9 (interListL9 a b) = true ∨ isAPListL9 (interListL9 b a) = true := by
        intro l hpl
        induction hpl with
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
      exact hmem_pair hp h₁ h₂ hne
    rcases hord with h12 | h21
    · rw [← toFinset_interListL9 L₁ L₂]; exact isAPOfLength_of_isAPListL9 h12
    · rw [Finset.inter_comm, ← toFinset_interListL9 L₂ L₁]; exact isAPOfLength_of_isAPListL9 h21
  have hYZ_pair : ∀ S ∈ Y, ∀ T ∈ Z,
      ∃ l > 0, (SetLike.coe (S ∩ T)).IsAPOfLength l := by
    intro S hSY T hTZ
    have hzST : 1 ≤ (S ∩ T).card := card_pos.mpr ⟨z, mem_inter.mpr
      ⟨hz_all S (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hSY)))),
       hz_all T (mem_union.mpr (Or.inr hTZ))⟩⟩
    rw [List.mem_toFinset, List.mem_map] at hSY hTZ
    obtain ⟨yL, hyL, rfl⟩ := hSY; obtain ⟨zL, hzL, rfl⟩ := hTZ
    have hcompat := List.all_eq_true.mp hyz_compat yL hyL
    rw [Bool.or_eq_true] at hcompat
    rcases hcompat with hyAP | hnoSub
    · by_cases hsub : yL.toFinset ⊆ zL.toFinset
      · rw [inter_eq_left.mpr hsub]; exact isAPOfLength_of_isAPListL9 hyAP
      · have hlt : (yL.toFinset ∩ zL.toFinset).card < yL.toFinset.card := by
          apply card_lt_card; rw [Finset.ssubset_iff_subset_ne]
          exact ⟨inter_subset_left, fun heq ↦ hsub (by rw [← heq]; exact inter_subset_right)⟩
        have hy3 : yL.toFinset.card = 3 := by
          rw [toFinset_card_of_strictSortedL9 (hy_s yL hyL)]
          exact beq_iff_eq.mp (List.all_eq_true.mp hy_len3 yL hyL)
        exact isAPOfLength_of_card_one_or_two_L9 hzST (by omega)
    · have hnsub : ¬ (yL.toFinset ⊆ zL.toFinset) := by
        have hb := List.all_eq_true.mp hnoSub zL hzL
        rw [Bool.not_eq_true'] at hb; exact not_subset_of_isSubListL9_false hb
      have hlt : (yL.toFinset ∩ zL.toFinset).card < yL.toFinset.card := by
        apply card_lt_card; rw [Finset.ssubset_iff_subset_ne]
        exact ⟨inter_subset_left, fun heq ↦ hnsub (by rw [← heq]; exact inter_subset_right)⟩
      have hy3 : yL.toFinset.card = 3 := by
        rw [toFinset_card_of_strictSortedL9 (hy_s yL hyL)]
        exact beq_iff_eq.mp (List.all_eq_true.mp hy_len3 yL hyL)
      exact isAPOfLength_of_card_one_or_two_L9 hzST (by omega)
  have hG_pair : (SetLike.coe G).Pairwise fun S T ↦
      ∃ l > 0, (SetLike.coe (S ∩ T)).IsAPOfLength l := by
    intro S hSG T hTG hne
    rw [Finset.mem_coe] at hSG hTG
    have hzST : 1 ≤ (S ∩ T).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hz_all S hSG, hz_all T hTG⟩⟩
    rcases hG_cases hSG with (hSX | hSY) | hSZ
    · have hle2 : (S ∩ T).card ≤ 2 := by
        calc (S ∩ T).card ≤ S.card := card_le_card inter_subset_left
          _ = 2 := hX_card_mem S hSX
      exact isAPOfLength_of_card_one_or_two_L9 hzST hle2
    · rcases hG_cases hTG with (hTX | hTY) | hTZ
      · have hle2 : (S ∩ T).card ≤ 2 := by
          calc (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
            _ = 2 := hX_card_mem T hTX
        exact isAPOfLength_of_card_one_or_two_L9 hzST hle2
      · have hlt : (S ∩ T).card < S.card := by
          apply card_lt_card; rw [Finset.ssubset_iff_subset_ne]
          refine ⟨inter_subset_left, fun heq ↦ hne ?_⟩
          have hsub : S ⊆ T := by rw [← heq]; exact inter_subset_right
          exact eq_of_subset_of_card_le hsub (by rw [hY_card_mem S hSY, hY_card_mem T hTY])
        have := hY_card_mem S hSY
        exact isAPOfLength_of_card_one_or_two_L9 hzST (by omega)
      · exact hYZ_pair S hSY T hTZ
    · rcases hG_cases hTG with (hTX | hTY) | hTZ
      · have hle2 : (S ∩ T).card ≤ 2 := by
          calc (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
            _ = 2 := hX_card_mem T hTX
        exact isAPOfLength_of_card_one_or_two_L9 hzST hle2
      · rw [Finset.inter_comm]; exact hYZ_pair T hTY S hSZ
      · rw [List.mem_toFinset, List.mem_map] at hSZ hTZ
        obtain ⟨L₁, h₁, rfl⟩ := hSZ; obtain ⟨L₂, h₂, rfl⟩ := hTZ
        exact hZZ_pair L₁ h₁ L₂ h₂ (fun h ↦ hne (h ▸ rfl))
  have hG_meet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l := by
    intro S hSG
    rcases hG_cases hSG with (hSX | hSY) | hSZ
    · have hcard2 := hX_card_mem S hSX
      have hzS := hz_all S hSG
      rw [List.mem_toFinset, List.mem_map] at hSX; obtain ⟨L, hL, rfl⟩ := hSX
      obtain ⟨q, hqL, hqQ⟩ := List.any_eq_true.mp (List.all_eq_true.mp hx_hitQ L hL)
      have hq_in_Q : q ∈ Q := by rw [← hQeq, List.mem_toFinset]; simpa using hqQ
      have hpos : 1 ≤ (L.toFinset ∩ Q).card := card_pos.mpr ⟨q, mem_inter.mpr ⟨List.mem_toFinset.mpr hqL, hq_in_Q⟩⟩
      have hsub : L.toFinset ∩ Q ⊆ L.toFinset.erase z := fun w hw ↦
        mem_erase.mpr ⟨fun h ↦ hz_not_Q (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩
      have hle2 : (L.toFinset ∩ Q).card ≤ 2 := by
        have := card_le_card hsub; rw [card_erase_of_mem hzS, hcard2] at this; omega
      exact isAPOfLength_of_card_one_or_two_L9 hpos hle2
    · have hcard3 := hY_card_mem S hSY
      have hzS := hz_all S hSG
      rw [List.mem_toFinset, List.mem_map] at hSY; obtain ⟨L, hL, rfl⟩ := hSY
      obtain ⟨q, hqL, hqQ⟩ := List.any_eq_true.mp (List.all_eq_true.mp hy_hitQ L hL)
      have hq_in_Q : q ∈ Q := by rw [← hQeq, List.mem_toFinset]; simpa using hqQ
      have hpos : 1 ≤ (L.toFinset ∩ Q).card := card_pos.mpr ⟨q, mem_inter.mpr ⟨List.mem_toFinset.mpr hqL, hq_in_Q⟩⟩
      have hsub : L.toFinset ∩ Q ⊆ L.toFinset.erase z := fun w hw ↦
        mem_erase.mpr ⟨fun h ↦ hz_not_Q (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩
      have hle2 : (L.toFinset ∩ Q).card ≤ 2 := by
        have := card_le_card hsub; rw [card_erase_of_mem hzS, hcard3] at this; omega
      exact isAPOfLength_of_card_one_or_two_L9 hpos hle2
    · rw [List.mem_toFinset, List.mem_map] at hSZ; obtain ⟨L, hL, rfl⟩ := hSZ
      rw [← hQeq, ← toFinset_interListL9 L qList]
      exact isAPOfLength_of_isAPListL9 (List.all_eq_true.mp hz_meetQ L hL)
  exact ⟨G, ⟨hG_sub, hG_pair⟩, hz_all, hG_meet, hG_card⟩

/- ### Katman L9 Acik `N = 25, z = 13` (`c = 5`, `|G| = 298 = C(25, 2) - 2`) Tanigi -/

set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

private def c25List : List ℕ := [5, 7, 11, 17, 19]
private def q25List : List ℕ := [1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25]

/-- `N = 25, z = 13` icin 5-kacinicili (`C = {5, 7, 11, 17, 19}`) kacinici kume `Q_25`. -/
def q25Set : Finset ℕ := (Finset.Icc 1 25 \ {13}) \ c25List.toFinset

private def x19Lists : List (List ℕ) :=
  [
  [1,13], [2,13], [3,13], [4,13], [6,13], [8,13], [9,13], [10,13], [12,13], [13,14],
  [13,15], [13,16], [13,18], [13,20], [13,21], [13,22], [13,23], [13,24], [13,25]]

private def yPart1 : List (List ℕ) :=
  [
  [1,2,13], [1,3,13], [1,4,13], [1,5,13], [1,6,13], [1,7,13], [1,8,13], [1,9,13], [1,10,13], [1,11,13],
  [1,12,13], [1,13,14], [1,13,15], [1,13,16], [1,13,17], [1,13,18], [1,13,20], [1,13,21], [1,13,22], [1,13,23],
  [1,13,24], [1,13,25], [2,3,13], [2,4,13], [2,5,13], [2,6,13], [2,7,13], [2,8,13], [2,9,13], [2,10,13],
  [2,11,13], [2,12,13], [2,13,14], [2,13,15], [2,13,16], [2,13,17], [2,13,18], [2,13,19], [2,13,20], [2,13,21],
  [2,13,22], [2,13,23], [2,13,24], [2,13,25], [3,4,13], [3,5,13], [3,6,13], [3,7,13], [3,8,13], [3,9,13],
  [3,10,13], [3,11,13], [3,12,13], [3,13,14], [3,13,15], [3,13,16], [3,13,17], [3,13,18], [3,13,19], [3,13,20],
  [3,13,21], [3,13,22], [3,13,23], [3,13,24], [3,13,25], [4,5,13], [4,6,13], [4,7,13], [4,8,13], [4,9,13],
  [4,10,13], [4,11,13], [4,12,13], [4,13,14], [4,13,15], [4,13,16], [4,13,17], [4,13,18], [4,13,19], [4,13,20],
  [4,13,21], [4,13,22], [4,13,23], [4,13,24]]

private def yPart2 : List (List ℕ) :=
  [
  [4,13,25], [5,6,13], [5,8,13], [5,9,13], [5,10,13], [5,12,13], [5,13,14], [5,13,16], [5,13,18], [5,13,20],
  [5,13,21], [5,13,22], [5,13,23], [5,13,24], [5,13,25], [6,7,13], [6,8,13], [6,9,13], [6,10,13], [6,11,13],
  [6,12,13], [6,13,14], [6,13,15], [6,13,16], [6,13,17], [6,13,18], [6,13,19], [6,13,20], [6,13,21], [6,13,22],
  [6,13,23], [6,13,24], [6,13,25], [7,8,13], [7,10,13], [7,12,13], [7,13,14], [7,13,18], [7,13,20], [7,13,22],
  [7,13,23], [7,13,24], [8,9,13], [8,10,13], [8,11,13], [8,12,13], [8,13,14], [8,13,15], [8,13,16], [8,13,17],
  [8,13,18], [8,13,19], [8,13,20], [8,13,21], [8,13,22], [8,13,23], [8,13,24], [8,13,25], [9,10,13], [9,11,13],
  [9,12,13], [9,13,14], [9,13,16], [9,13,17], [9,13,18], [9,13,20], [9,13,22], [9,13,23], [9,13,24], [9,13,25],
  [10,11,13], [10,12,13], [10,13,14], [10,13,15], [10,13,16], [10,13,17], [10,13,18], [10,13,20], [10,13,21], [10,13,22],
  [10,13,23], [10,13,24], [10,13,25], [11,12,13]]

private def yPart3 : List (List ℕ) :=
  [
  [11,13,14], [11,13,15], [11,13,16], [11,13,18], [11,13,20], [11,13,22], [11,13,23], [11,13,24], [11,13,25], [12,13,14],
  [12,13,15], [12,13,16], [12,13,17], [12,13,18], [12,13,19], [12,13,20], [12,13,21], [12,13,22], [12,13,23], [12,13,24],
  [12,13,25], [13,14,15], [13,14,16], [13,14,17], [13,14,18], [13,14,19], [13,14,20], [13,14,21], [13,14,22], [13,14,23],
  [13,14,24], [13,14,25], [13,15,16], [13,15,17], [13,15,18], [13,15,20], [13,15,22], [13,15,23], [13,15,24], [13,15,25],
  [13,16,17], [13,16,18], [13,16,19], [13,16,20], [13,16,21], [13,16,22], [13,16,23], [13,16,24], [13,16,25], [13,17,18],
  [13,17,20], [13,17,21], [13,17,22], [13,17,23], [13,17,24], [13,17,25], [13,18,19], [13,18,20], [13,18,21], [13,18,22],
  [13,18,23], [13,18,24], [13,18,25], [13,19,20], [13,19,22], [13,19,23], [13,19,24], [13,19,25], [13,20,21], [13,20,22],
  [13,20,23], [13,20,24], [13,20,25], [13,21,22], [13,21,23], [13,21,24], [13,21,25], [13,22,23], [13,22,24], [13,22,25],
  [13,23,24], [13,23,25], [13,24,25]]

private def y251Lists : List (List ℕ) := yPart1 ++ yPart2 ++ yPart3

private def z28Lists : List (List ℕ) :=
  [
  [1,7,13,19], [1,7,13,19,25], [5,7,9,11,13], [5,7,9,11,13,15], [5,7,9,11,13,15,17], [5,7,9,11,13,15,17,19],
  [5,7,9,11,13,15,17,19,21], [5,9,13,17], [5,9,13,17,21], [7,9,11,13], [7,9,11,13,15], [7,9,11,13,15,17],
  [7,9,11,13,15,17,19], [7,9,11,13,15,17,19,21], [7,10,13,16], [7,10,13,16,19], [7,13,19,25], [9,11,13,15],
  [9,11,13,15,17], [9,11,13,15,17,19], [9,11,13,15,17,19,21], [9,13,17,21], [10,13,16,19], [11,13,15,17],
  [11,13,15,17,19], [11,13,15,17,19,21], [13,15,17,19], [13,15,17,19,21]]

private lemma xyz298_len : x19Lists.length + y251Lists.length + z28Lists.length = 298 := by decide
private lemma x19_lex : isLexStrictSortedL9 x19Lists = true := by decide
private lemma y251_lex : isLexStrictSortedL9 y251Lists = true := by decide
private lemma z28_lex : isLexStrictSortedL9 z28Lists = true := by decide
private lemma x19_len2 : x19Lists.all (fun L ↦ L.length == 2) = true := by decide
private lemma y251_len3 : y251Lists.all (fun L ↦ L.length == 3) = true := by decide
private lemma z28_len4 : z28Lists.all (fun L ↦ decide (4 ≤ L.length)) = true := by decide
private lemma x19_sort : x19Lists.all isStrictSortedL9 = true := by decide
private lemma y251_sort : y251Lists.all isStrictSortedL9 = true := by decide
private lemma z28_sort : z28Lists.all isStrictSortedL9 = true := by decide
private lemma x19_bnd : x19Lists.all (fun L ↦ L.all (inIccBool 25)) = true := by decide
private lemma y251_bnd : y251Lists.all (fun L ↦ L.all (inIccBool 25)) = true := by decide
private lemma z28_bnd : z28Lists.all (fun L ↦ L.all (inIccBool 25)) = true := by decide
private lemma x19_has13 : x19Lists.all (fun L ↦ L.contains 13) = true := by decide
private lemma y251_has13 : y251Lists.all (fun L ↦ L.contains 13) = true := by decide
private lemma z28_has13 : z28Lists.all (fun L ↦ L.contains 13) = true := by decide
private lemma x19_hitQ :
    x19Lists.all (fun L ↦ L.any (fun x ↦ q25List.contains x)) = true := by decide
private lemma y251_hitQ :
    y251Lists.all (fun L ↦ L.any (fun x ↦ q25List.contains x)) = true := by decide
private lemma z28_meetQ :
    z28Lists.all (fun L ↦ isAPListL9 (interListL9 L q25List)) = true := by decide
private lemma y251_z28_compat :
    y251Lists.all (fun y ↦ isAPListL9 y || z28Lists.all (fun zL ↦ !isSubListL9 y zL)) = true := by
  decide
private lemma z28_pairs : allPairsAPL9 z28Lists = true := by decide

private lemma q25Set_sub_Icc : q25Set ⊆ Finset.Icc 1 25 :=
  sdiff_subset.trans sdiff_subset

private lemma thirteen_not_mem_q25Set : (13 : ℕ) ∉ q25Set := by
  simp [q25Set]

private lemma c25_check :
    isStrictSortedL9 c25List = true ∧
    c25List.all (fun x ↦ inIccBool 25 x && (x != 13)) = true := by
  decide

private lemma q25Set_comp_card : ((Finset.Icc 1 25 \ {13}) \ q25Set).card = 5 := by
  let U : Finset ℕ := Finset.Icc 1 25 \ {13}
  have hsub : c25List.toFinset ⊆ U := by
    intro x hx; rw [List.mem_toFinset] at hx
    have hb := List.all_eq_true.mp c25_check.2 x hx
    simp only [Bool.and_eq_true, bne_iff_ne] at hb
    exact mem_sdiff.mpr ⟨mem_Icc_of_inIccBool hb.1, by simp [hb.2]⟩
  have heq : U \ q25Set = c25List.toFinset := Finset.sdiff_sdiff_eq_self hsub
  change (U \ q25Set).card = 5
  rw [heq, toFinset_card_of_strictSortedL9 c25_check.1]
  rfl

private lemma q25_range_partition :
    q25List.all (inIccBool 25) = true ∧
    (List.range 26).all (fun x ↦
      q25List.contains x == (inIccBool 25 x && (x != 13) && !c25List.contains x)) = true := by
  decide

private lemma q25List_toFinset : q25List.toFinset = q25Set := by
  ext x
  simp only [q25Set, List.mem_toFinset, mem_sdiff, mem_Icc, mem_singleton]
  by_cases hx25 : x < 26
  · have hmem : x ∈ List.range 26 := List.mem_range.mpr hx25
    have hbeq := beq_iff_eq.mp (List.all_eq_true.mp q25_range_partition.2 x hmem)
    constructor
    · intro hq
      have htrue : q25List.contains x = true := by simpa using hq
      rw [htrue] at hbeq
      have hrhs : (inIccBool 25 x && (x != 13) && !c25List.contains x) = true := hbeq.symm
      simp only [inIccBool, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hrhs
      exact ⟨⟨hrhs.1.1, hrhs.1.2⟩, hrhs.2⟩
    · rintro ⟨⟨⟨h1, h25⟩, hne13⟩, hnotc⟩
      have hrhs : (inIccBool 25 x && (x != 13) && !c25List.contains x) = true := by
        simp only [inIccBool, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not]
        exact ⟨⟨⟨h1, h25⟩, hne13⟩, hnotc⟩
      rw [hrhs] at hbeq
      simpa using hbeq
  · constructor
    · intro hq
      have hb := mem_Icc.mp (mem_Icc_of_inIccBool (List.all_eq_true.mp q25_range_partition.1 x hq))
      omega
    · rintro ⟨⟨⟨_, h25⟩, _⟩, _⟩; omega

/-- **Teorem L9.1 (Acik `N = 25, z = 13, c = 5` Tanigi — `|G| = 298 = C(25, 2) - 2`)**:
`q25Set = (Finset.Icc 1 25 \ {13}) \ {5, 7, 11, 17, 19}` (`c = 5`) icin tum uyeleri `13`
iceren ve `q25Set` ile bos olmayan AP'lerde kesisen `298` uyeli bir AP-kesisimli `G` ailesi vardir. -/
theorem exists_avoider_family_25_13_card_298 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 25 G ∧
      (∀ S ∈ G, 13 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ q25Set)).IsAPOfLength l) ∧
      G.card = 298 :=
  exists_avoider_family_of_xyz_lists 25 13 298 q25Set q25List x19Lists y251Lists z28Lists
    xyz298_len x19_lex y251_lex z28_lex x19_len2 y251_len3 z28_len4
    x19_sort y251_sort z28_sort x19_bnd y251_bnd z28_bnd
    x19_has13 y251_has13 z28_has13 x19_hitQ y251_hitQ z28_meetQ
    y251_z28_compat z28_pairs thirteen_not_mem_q25Set q25List_toFinset

/-- **Teorem L9.2 (`N = 25, z = 13, q25Set` Ust Siniri — `|G| <= 298`)**:
`13` iceren ve `q25Set` ile bos olmayan AP'lerde kesisen her AP-kesisimli `G` ailesi en cok
`298` uyelidir. -/
theorem card_le_298_of_avoider_25_13 (G : Finset (Finset ℕ))
    (hG : IsArithInterSet 25 G) (hz : ∀ S ∈ G, 13 ∈ S)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ q25Set)).IsAPOfLength l) :
    G.card ≤ 298 := by
  have hC4 : 4 ≤ ((Finset.Icc 1 25 \ {13}) \ q25Set).card := by
    rw [q25Set_comp_card]; decide
  have hle :=
    card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four 25 13 q25Set G
      hG hz q25Set_sub_Icc thirteen_not_mem_q25Set hC4 hmeet
  have h298 : (25 : ℕ).choose 2 - 2 = 298 := rfl
  rwa [h298] at hle

/-- **Teorem L9.3 (`N >= 25` Insaci `c = 5` Alt Siniri — `|G| = C(N, 2) - 2`)**:
Her `N >= 25` icin `13 ∉ Q`, `|([1, N] \ {13}) \ Q| = 5` ve `G.card = N.choose 2 - 2` saglayan
`13`-yildizli bir AP-kesisimli `(Q, G)` cifti vardir. -/
theorem exists_five_avoider_family_card_choose_two_sub_two_all_ge_25 (N : ℕ) (hN : 25 ≤ N) :
    ∃ Q G,
      Q ⊆ Finset.Icc 1 N ∧ (13 : ℕ) ∉ Q ∧
      ((Finset.Icc 1 N \ {13}) \ Q).card = 5 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, 13 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 2 := by
  have h13Icc : (13 : ℕ) ∈ Finset.Icc 1 25 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hex25 : ∃ Q₀ G₀,
      Q₀ ⊆ Finset.Icc 1 25 ∧ (13 : ℕ) ∉ Q₀ ∧
      ((Finset.Icc 1 25 \ {13}) \ Q₀).card = 5 ∧
      IsArithInterSet 25 G₀ ∧ (∀ S ∈ G₀, 13 ∈ S) ∧
      (∀ S ∈ G₀, ∃ l > 0, (SetLike.coe (S ∩ Q₀)).IsAPOfLength l) ∧
      G₀.card + 2 = (25 : ℕ).choose 2 := by
    obtain ⟨G₀, hG₀, h13₀, hmeet₀, hcard₀⟩ := exists_avoider_family_25_13_card_298
    refine ⟨q25Set, G₀, q25Set_sub_Icc, thirteen_not_mem_q25Set, q25Set_comp_card,
      hG₀, h13₀, hmeet₀, ?_⟩
    rw [hcard₀]; rfl
  obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hdef⟩ :=
    exists_avoider_family_preserving_deficit_ge (N₀ := 25) (z := 13) (c := 5) (k := 2)
      h13Icc hex25 N hN
  exact ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, by omega⟩

/-- **Teorem L9.4 (Katman L7 Acik Araliginin Kapanisi — `N >= 25` Icin Kesin `M_5(N) = C(N, 2) - 2`)**:
Her `N >= 25` icin `c >= 5` olan tum kacinici konfigurasyonlar `G.card <= N.choose 2 - 2` ust
sinirina uyar ve acik bir `c = 5` konfigurasyonu `G.card = N.choose 2 - 2` degerine ulasir. -/
theorem five_avoider_sharp_extremal_all_ge_25 (N : ℕ) (hN : 25 ≤ N) :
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
      G.card = N.choose 2 - 2) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC5 hmeet
    exact card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four N z Q G hG hz hQ hzQ
      (by omega) hmeet
  · obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
      exists_five_avoider_family_card_choose_two_sub_two_all_ge_25 N hN
    exact ⟨13, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

/-- **Teorem L9.5 (`c >= 5 -> |G| <= C(N, 2) - 3` Sanisinin Curutulmesi — `N >= 25`)**:
Her `N >= 25` icin `c >= 5` altinda `G.card <= N.choose 2 - 3` evrensel ust siniri YANLISTIR. -/
theorem not_forall_five_avoider_le_choose_two_sub_three_ge_25 (N : ℕ) (hN : 25 ≤ N) :
    ¬ (∀ z Q G,
        IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
        Q ⊆ Finset.Icc 1 N → z ∉ Q →
        5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
        G.card ≤ N.choose 2 - 3) := by
  intro hall
  obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
    exists_five_avoider_family_card_choose_two_sub_two_all_ge_25 N hN
  have hle3 := hall 13 Q G hG hz hQ hzQ (by omega) hmeet
  have hch : 300 ≤ N.choose 2 := by
    have hmono := Nat.choose_le_choose 2 hN
    have h25 : (25 : ℕ).choose 2 = 300 := rfl
    omega
  omega

/-- **Teorem L9.6 (`N = 33` Referans Noktasi — `|G| = 526 = C(33, 2) - 2`)**:
Zikzak zinciri `C_5 = {1, -2, 4, -8, 16}` ailesinin `524 = C(33, 2) - 4` degerinde kaldigi
`N = 33` referans noktasinda `c = 5` ile `526 = C(33, 2) - 2` buyuklugunde AP-kesisimli aile vardir. -/
theorem five_avoider_witness_33_13_card_526 :
    ∃ Q G,
      Q ⊆ Finset.Icc 1 33 ∧ (13 : ℕ) ∉ Q ∧
      ((Finset.Icc 1 33 \ {13}) \ Q).card = 5 ∧
      IsArithInterSet 33 G ∧ (∀ S ∈ G, 13 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = 526 := by
  obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
    exists_five_avoider_family_card_choose_two_sub_two_all_ge_25 33 (by omega)
  have h526 : (33 : ℕ).choose 2 - 2 = 526 := rfl
  rw [h526] at hcard
  exact ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

/-- **Teorem L9.7 (Birlesik `c = 5` Faz Gecisi — `13 <= N <= 16` vs `N >= 25`)**:
`13 <= N <= 16` bolgesinde kesin maksimum `M_5(N) = N.choose 2 - 3`, `N >= 25` bolgesinde ise
kesin maksimum `M_5(N) = N.choose 2 - 2` olur. -/
theorem five_avoider_phase_shift_13_to_16_and_ge_25 (N : ℕ) :
    (13 ≤ N ∧ N ≤ 16 →
      (∀ z Q G,
        IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
        Q ⊆ Finset.Icc 1 N → z ∉ Q →
        5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
        G.card ≤ N.choose 2 - 3) ∧
      (∃ z Q G,
        z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
        ((Finset.Icc 1 N \ {z}) \ Q).card = 5 ∧
        IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
        G.card = N.choose 2 - 3)) ∧
    (25 ≤ N →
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
        G.card = N.choose 2 - 2)) :=
  ⟨fun ⟨h13, h16⟩ ↦ five_avoider_sharp_extremal_all_13_to_16 N h13 h16,
   fun h25 ↦ five_avoider_sharp_extremal_all_ge_25 N h25⟩

#print axioms Erdos272.exists_avoider_family_25_13_card_298
#print axioms Erdos272.card_le_298_of_avoider_25_13
#print axioms Erdos272.exists_five_avoider_family_card_choose_two_sub_two_all_ge_25
#print axioms Erdos272.five_avoider_sharp_extremal_all_ge_25
#print axioms Erdos272.not_forall_five_avoider_le_choose_two_sub_three_ge_25
#print axioms Erdos272.five_avoider_witness_33_13_card_526
#print axioms Erdos272.five_avoider_phase_shift_13_to_16_and_ge_25

end Erdos272
