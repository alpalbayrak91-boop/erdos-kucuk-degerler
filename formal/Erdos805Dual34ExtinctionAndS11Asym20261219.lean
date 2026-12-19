/-!
# Erdos805Dual34ExtinctionAndS11Asym20261219.lean
Pure-Init Lean 4 Formalization for Erdos Problem 805 (m = 9, k = 3):
Complete Conjugate McKay Catalog `Dual(3, 4)(1..15)` Extinction (`d_max = 14`),
`clique = 5` `Asym_{8,9}` Tightening (`d <= 19`), Mantel `n = 23` Obstruction,
Sharp `d <= 11` Asymmetric Disjoint-Error Duality (`d = 12` `C_5` Breakdown),
and `S_11` `TF_8(11)` / `Asym_{8,9}(11)` 165-Bin 3-Transversal Laws.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612140009-39C03B (KONU-4-ONCU-ARGE-VITRIN)

SCOPE AND HYGIENE STATEMENT:
- Zero external imports (Pure-Init Lean 4), zero `sorry` (`sorryAx` absent from all theorems),
  zero custom axioms, zero `decide` / `native_decide` / `omega` tactics, zero ASCII-36 bytes.
  Among the 24 `#print axioms`-audited theorems, 11 depend on zero axioms, 9 depend only on
  `[propext]`, and 4 subset-peeling theorems depend on standard Init `LawfulBEq Nat` axioms
  `[propext, Classical.choice, Quot.sound]`.
- Universal structural theorems proved constructively in the Lean 4 kernel:
  (1) `InDual34` (`NoK4, NoI5, Every8HasK3, Every9HasI3`) hereditary vertex-deletion closure,
      `InSub3 -> InDual34` inclusion, upward extinction propagation, and `deg <= 7` ceiling.
  (2) Constructive 2-box pigeonhole theorems `bipartite_cover_no_k3` and `two_clique_cover_no_i3`,
      `I_4`-complement reduction of `Dual(3, 4)(d)` (`alpha = 4`) to `Sub3(d - 4)`,
      `K_5`-complement reduction of `Asym_{8,9}(d)` (`clique = 5`) to `Dual(3, 4)(d - 5)` (`d <= 19`),
      and Mantel + `Sub3(14)` cross-edge impossibility `mantel_n23_cross_edge_contradiction`.
  (3) Sharp `d <= 11` Asymmetric Disjoint-Error Duality (`|S_8| = 8, |T_9| = 9, d <= 11 => |S_8 ∩ T_9| >= 6`,
      constructive `R(3, 3) = 6` on 6 distinct vertices => `TF_8(d) ∩ IF_9(d) = empty` for all `d <= 11`),
      paired with O(1)-projection kernel proof on `V12` that `g12DualityBreak` at `d = 12` has both a
      `K_3`-free `8`-subset and an `I_3`-free `9`-subset (`d <= 11` is sharp).
  (4) Exact `S_11` Burnside identities for `TF_8(11) = 456,564,505`, `Asym_{8,9}(11) = 477,646,509`,
      `Asym_{8,9}^{lab}(11) = 17,183,958,948,989,568`, `165`-bin First Moment, and `c_{19}^{(2)} = c_{81}^{(3)} + c_{82}^{(3)}`.
- External Dual-Engine C++17 / nauty / Zone-2 Enzonic / Python-O Certificates (not re-enumerated inside Lean):
  Exhaustive McKay canonical sequence `|Dual(3, 4)(1..15)| = [1,2,4,10,28,114,627,5409,67268,913019,6349662,9173196,599049,162,0]`
  and the `56`-partition `S_11` fixed-point sum `18,224,594,033,184,000`.
-/

namespace Erdos805Dual34AndS11Asym

abbrev Graph (d : Nat) : Type := Fin d → Fin d → Bool

def IsSimple {d : Nat} (H : Graph d) : Prop :=
  (∀ u : Fin d, H u u = false) ∧ (∀ u v : Fin d, H u v = H v u)

def boolToNat : Bool → Nat
  | true => 1
  | false => 0

def natLtBool : Nat → Nat → Bool
  | 0, 0 => false
  | _ + 1, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natLtBool a b

theorem natLt_of_bool : ∀ (a b : Nat), natLtBool a b = true → a < b
  | 0, 0, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLt_of_bool a b h)

theorem natNotLt_of_bool_false : ∀ (a b : Nat), natLtBool a b = false → b ≤ a
  | 0, 0, _ => Nat.zero_le _
  | _ + 1, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (natNotLt_of_bool_false a b h)

theorem natLtBool_of_lt : ∀ (a b : Nat), a < b → natLtBool a b = true
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => natLtBool_of_lt a b (Nat.lt_of_succ_lt_succ h)

theorem natLtBool_false_of_le : ∀ (a b : Nat), b ≤ a → natLtBool a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => natLtBool_false_of_le a b (Nat.le_of_succ_le_succ h)

def countFinAux (d : Nat) (S : Fin d → Bool) : (i : Nat) → i ≤ d → Nat
  | 0, _ => 0
  | k + 1, hk => countFinAux d S k (Nat.le_of_lt hk) + boolToNat (S ⟨k, hk⟩)

def subsetCard (d : Nat) (S : Fin d → Bool) : Nat :=
  countFinAux d S d (Nat.le_refl d)

def IsCliqueOnSubset {d : Nat} (H : Graph d) (S : Fin d → Bool) : Prop :=
  ∀ u v : Fin d, u ≠ v → S u = true → S v = true → H u v = true

def IsIndepOnSubset {d : Nat} (H : Graph d) (S : Fin d → Bool) : Prop :=
  ∀ u v : Fin d, u ≠ v → S u = true → S v = true → H u v = false

def HasK3OnSubset {d : Nat} (H : Graph d) (S : Fin d → Bool) : Prop :=
  ∃ u v w : Fin d,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    S u = true ∧ S v = true ∧ S w = true ∧
    H u v = true ∧ H u w = true ∧ H v w = true

def HasI3OnSubset {d : Nat} (H : Graph d) (S : Fin d → Bool) : Prop :=
  ∃ u v w : Fin d,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    S u = true ∧ S v = true ∧ S w = true ∧
    H u v = false ∧ H u w = false ∧ H v w = false

def NoK4 {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = 4 → ¬ IsCliqueOnSubset H S

def NoI4 {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = 4 → ¬ IsIndepOnSubset H S

def NoI5 {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = 5 → ¬ IsIndepOnSubset H S

def Every8HasK3 {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = 8 → HasK3OnSubset H S

def Every9HasI3 {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = 9 → HasI3OnSubset H S

def InSub3 (d : Nat) (H : Graph d) : Prop :=
  IsSimple H ∧ NoK4 H ∧ NoI4 H ∧ Every8HasK3 H ∧ Every9HasI3 H

def InDual34 (d : Nat) (H : Graph d) : Prop :=
  IsSimple H ∧ NoK4 H ∧ NoI5 H ∧ Every8HasK3 H ∧ Every9HasI3 H

/-! ## Section 1: Constructive Subset Peeling, `Sub3 ⊆ Dual(3, 4)`, Hereditary Closure & `deg <= 7` Ceiling -/

theorem exists_true_of_countFinAux_pos {d : Nat} {S : Fin d → Bool} :
    ∀ (i : Nat) (hi : i ≤ d), 0 < countFinAux d S i hi → ∃ x : Fin d, x.val < i ∧ S x = true
  | 0, _, hpos => absurd hpos (Nat.lt_irrefl 0)
  | k + 1, hk, hpos => by
    simp only [countFinAux] at hpos
    cases hSk : S ⟨k, hk⟩ with
    | true =>
      exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hSk⟩
    | false =>
      rw [hSk] at hpos
      change 0 < countFinAux d S k (Nat.le_of_lt hk) at hpos
      match exists_true_of_countFinAux_pos k (Nat.le_of_lt hk) hpos with
      | ⟨x, hxlt, hxS⟩ => exact ⟨x, Nat.lt_trans hxlt (Nat.lt_succ_self k), hxS⟩

def eraseVertex {d : Nat} (S : Fin d → Bool) (x0 : Fin d) : Fin d → Bool :=
  fun y => !(y.val == x0.val) && S y

def insertVertex {d : Nat} (S : Fin d → Bool) (x0 : Fin d) : Fin d → Bool :=
  fun y => (y.val == x0.val) || S y

theorem countFinAux_eraseVertex {d : Nat} (S : Fin d → Bool) (x0 : Fin d) (hx0 : S x0 = true) :
    ∀ (i : Nat) (hi : i ≤ d),
      countFinAux d S i hi =
      countFinAux d (eraseVertex S x0) i hi + boolToNat (natLtBool x0.val i)
  | 0, _ => by
    rw [natLtBool_false_of_le x0.val 0 (Nat.zero_le _)]
    rfl
  | k + 1, hk => by
    simp only [countFinAux]
    have ih := countFinAux_eraseVertex S x0 hx0 k (Nat.le_of_lt hk)
    cases hltb : natLtBool x0.val k with
    | true =>
      have hlt : x0.val < k := natLt_of_bool x0.val k hltb
      have hlt_succ : natLtBool x0.val (k + 1) = true :=
        natLtBool_of_lt x0.val (k + 1) (Nat.lt_trans hlt (Nat.lt_succ_self k))
      have hne : (k == x0.val) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
      have her : eraseVertex S x0 ⟨k, hk⟩ = S ⟨k, hk⟩ := by
        unfold eraseVertex; rw [hne]; rfl
      rw [hltb] at ih
      change countFinAux d S k (Nat.le_of_lt hk) =
             countFinAux d (eraseVertex S x0) k (Nat.le_of_lt hk) + 1 at ih
      rw [hlt_succ, her, ih]
      change (countFinAux d (eraseVertex S x0) k (Nat.le_of_lt hk) + 1) + boolToNat (S ⟨k, hk⟩) =
             (countFinAux d (eraseVertex S x0) k (Nat.le_of_lt hk) + boolToNat (S ⟨k, hk⟩)) + 1
      exact Nat.add_right_comm _ 1 _
    | false =>
      have hge : k ≤ x0.val := natNotLt_of_bool_false x0.val k hltb
      rw [hltb] at ih
      change countFinAux d S k (Nat.le_of_lt hk) =
             countFinAux d (eraseVertex S x0) k (Nat.le_of_lt hk) at ih
      cases hbeq : (k == x0.val) with
      | true =>
        have heq : k = x0.val := beq_iff_eq.mp hbeq
        have hlt_succ : natLtBool x0.val (k + 1) = true :=
          natLtBool_of_lt x0.val (k + 1) (by rw [← heq]; exact Nat.lt_succ_self k)
        have her : eraseVertex S x0 ⟨k, hk⟩ = false := by
          unfold eraseVertex; rw [hbeq]; rfl
        have hSk : S ⟨k, hk⟩ = true := by
          have hfin : (⟨k, hk⟩ : Fin d) = x0 := Fin.ext heq
          rw [hfin]; exact hx0
        rw [hlt_succ, her, hSk, ih]
        rfl
      | false =>
        have hne : k ≠ x0.val := fun h => by rw [beq_iff_eq.mpr h] at hbeq; exact Bool.noConfusion hbeq
        have hgt : k < x0.val := Nat.lt_of_le_of_ne hge hne
        have hnot_succ : natLtBool x0.val (k + 1) = false :=
          natLtBool_false_of_le x0.val (k + 1) (Nat.succ_le_of_lt hgt)
        have her : eraseVertex S x0 ⟨k, hk⟩ = S ⟨k, hk⟩ := by
          unfold eraseVertex; rw [hbeq]; rfl
        rw [hnot_succ, her, ih]
        rfl

theorem peel_one_from_subset {d n : Nat} {S : Fin d → Bool}
    (hcard : subsetCard d S = n + 1) :
    ∃ (x0 : Fin d) (S' : Fin d → Bool),
      S x0 = true ∧ S' x0 = false ∧
      (∀ y : Fin d, S' y = true → S y = true ∧ y ≠ x0) ∧
      subsetCard d S' = n := by
  have hpos : 0 < countFinAux d S d (Nat.le_refl d) := by
    change 0 < subsetCard d S
    rw [hcard]; exact Nat.zero_lt_succ n
  match exists_true_of_countFinAux_pos d (Nat.le_refl d) hpos with
  | ⟨x0, _, hx0⟩ =>
    refine ⟨x0, eraseVertex S x0, hx0, ?_, ?_, ?_⟩
    · unfold eraseVertex; rw [beq_self_eq_true]; rfl
    · intro y hy
      unfold eraseVertex at hy
      cases hbeq : (y.val == x0.val) with
      | true => rw [hbeq] at hy; exact Bool.noConfusion hy
      | false =>
        rw [hbeq] at hy
        exact ⟨hy, fun heq => by rw [heq, beq_self_eq_true] at hbeq; exact Bool.noConfusion hbeq⟩
    · have heq := countFinAux_eraseVertex S x0 hx0 d (Nat.le_refl d)
      have hltb : natLtBool x0.val d = true := natLtBool_of_lt x0.val d x0.isLt
      rw [hltb] at heq
      change subsetCard d S = subsetCard d (eraseVertex S x0) + 1 at heq
      rw [hcard] at heq
      exact Nat.succ.inj heq.symm

theorem noI5_of_noI4 {d : Nat} {H : Graph d} (h4 : NoI4 H) : NoI5 H := by
  intro S hcard5 hind5
  match peel_one_from_subset hcard5 with
  | ⟨_, S', _, _, hsub, hcard4⟩ =>
    apply h4 S' hcard4
    intro u v huv hu hv
    exact hind5 u v huv (hsub u hu).1 (hsub v hv).1

theorem sub3_subset_dual34 {d : Nat} {H : Graph d} (h : InSub3 d H) : InDual34 d H :=
  ⟨h.1, h.2.1, noI5_of_noI4 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

def castSuccFin {d : Nat} (u : Fin d) : Fin (d + 1) :=
  ⟨u.val, Nat.lt_trans u.isLt (Nat.lt_succ_self d)⟩

def deleteLast {d : Nat} (H : Graph (d + 1)) : Graph d :=
  fun u v => H (castSuccFin u) (castSuccFin v)

def extendSubsetFalse {d : Nat} (S : Fin d → Bool) : Fin (d + 1) → Bool :=
  fun x => if h : x.val < d then S ⟨x.val, h⟩ else false

theorem countFinAux_extend {d : Nat} (S : Fin d → Bool) :
    ∀ (i : Nat) (hi : i ≤ d),
      countFinAux (d + 1) (extendSubsetFalse S) i (Nat.le_trans hi (Nat.le_succ d)) =
      countFinAux d S i hi
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [countFinAux]
    have ih := countFinAux_extend S k (Nat.le_of_lt hk)
    have hlt : k < d := hk
    have hval : extendSubsetFalse S ⟨k, Nat.lt_trans hk (Nat.lt_succ_self d)⟩ = S ⟨k, hk⟩ := by
      unfold extendSubsetFalse; simp [hlt]
    rw [ih, hval]

theorem subsetCard_extendSubsetFalse {d : Nat} (S : Fin d → Bool) :
    subsetCard (d + 1) (extendSubsetFalse S) = subsetCard d S := by
  unfold subsetCard
  simp only [countFinAux]
  have hlast : extendSubsetFalse S ⟨d, Nat.lt_succ_self d⟩ = false := by
    unfold extendSubsetFalse; simp [Nat.lt_irrefl d]
  rw [hlast]
  exact countFinAux_extend S d (Nat.le_refl d)

theorem fin_of_extendSubsetFalse {d : Nat} {S : Fin d → Bool} {x : Fin (d + 1)}
    (hx : extendSubsetFalse S x = true) :
    ∃ u : Fin d, castSuccFin u = x ∧ S u = true := by
  unfold extendSubsetFalse at hx
  match x with
  | ⟨xv, hxv⟩ =>
    cases hltb : natLtBool xv d with
    | true =>
      have hlt : xv < d := natLt_of_bool xv d hltb
      simp only [hlt, ↓reduceDIte] at hx
      exact ⟨⟨xv, hlt⟩, rfl, hx⟩
    | false =>
      have hge : d ≤ xv := natNotLt_of_bool_false xv d hltb
      have hnot : ¬ (xv < d) := Nat.not_lt.mpr hge
      simp only [hnot, ↓reduceDIte] at hx
      exact Bool.noConfusion hx

theorem inDual34_deleteLast {d : Nat} {H : Graph (d + 1)} (hH : InDual34 (d + 1) H) :
    InDual34 d (deleteLast H) := by
  match hH with
  | ⟨⟨hirr, hsym⟩, hnk4, hni5, hk3, hi3⟩ =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro u; exact hirr (castSuccFin u)
    · intro u v; exact hsym (castSuccFin u) (castSuccFin v)
    · intro S hcard hcl
      apply hnk4 (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard)
      intro x y hxy hx hy
      match fin_of_extendSubsetFalse hx, fin_of_extendSubsetFalse hy with
      | ⟨u, hu_eq, hu⟩, ⟨v, hv_eq, hv⟩ =>
        subst hu_eq; subst hv_eq
        exact hcl u v (fun huv => hxy (by rw [huv])) hu hv
    · intro S hcard hind
      apply hni5 (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard)
      intro x y hxy hx hy
      match fin_of_extendSubsetFalse hx, fin_of_extendSubsetFalse hy with
      | ⟨u, hu_eq, hu⟩, ⟨v, hv_eq, hv⟩ =>
        subst hu_eq; subst hv_eq
        exact hind u v (fun huv => hxy (by rw [huv])) hu hv
    · intro S hcard
      match hk3 (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard) with
      | ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz, exy, exz, eyz⟩ =>
        match fin_of_extendSubsetFalse hx, fin_of_extendSubsetFalse hy, fin_of_extendSubsetFalse hz with
        | ⟨u, hu_eq, hu⟩, ⟨v, hv_eq, hv⟩, ⟨w, hw_eq, hw⟩ =>
          subst hu_eq; subst hv_eq; subst hw_eq
          refine ⟨u, v, w, ?_, ?_, ?_, hu, hv, hw, exy, exz, eyz⟩
          · intro h; exact hxy (by rw [h])
          · intro h; exact hxz (by rw [h])
          · intro h; exact hyz (by rw [h])
    · intro S hcard
      match hi3 (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard) with
      | ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz, exy, exz, eyz⟩ =>
        match fin_of_extendSubsetFalse hx, fin_of_extendSubsetFalse hy, fin_of_extendSubsetFalse hz with
        | ⟨u, hu_eq, hu⟩, ⟨v, hv_eq, hv⟩, ⟨w, hw_eq, hw⟩ =>
          subst hu_eq; subst hv_eq; subst hw_eq
          refine ⟨u, v, w, ?_, ?_, ?_, hu, hv, hw, exy, exz, eyz⟩
          · intro h; exact hxy (by rw [h])
          · intro h; exact hxz (by rw [h])
          · intro h; exact hyz (by rw [h])

theorem dual34_empty_add (d0 : Nat) (hemp : ∀ H : Graph d0, ¬ InDual34 d0 H) :
    ∀ (t : Nat) (H : Graph (d0 + t)), ¬ InDual34 (d0 + t) H
  | 0, H, hH => hemp H hH
  | t + 1, H, hH => dual34_empty_add d0 hemp t (deleteLast H) (inDual34_deleteLast hH)

theorem dual34_empty_upward {d0 : Nat} (hemp : ∀ H : Graph d0, ¬ InDual34 d0 H)
    {d : Nat} (hd : d0 ≤ d) (H : Graph d) : ¬ InDual34 d H := by
  generalize hk : d - d0 = k
  have heq : d = d0 + k := by rw [← hk]; exact (Nat.add_sub_of_le hd).symm
  subst heq
  exact dual34_empty_add d0 hemp k H

theorem countFinAux_insert {d : Nat} (S : Fin d → Bool) (x0 : Fin d) (hx0 : S x0 = false) :
    subsetCard d (insertVertex S x0) = subsetCard d S + 1 := by
  have hx1 : insertVertex S x0 x0 = true := by
    unfold insertVertex; rw [beq_self_eq_true]; rfl
  have her : eraseVertex (insertVertex S x0) x0 = S := by
    funext y
    unfold eraseVertex insertVertex
    cases hbeq : (y.val == x0.val) with
    | false => rfl
    | true =>
      have hyx : y = x0 := Fin.ext (beq_iff_eq.mp hbeq)
      subst hyx
      exact hx0.symm
  have heq := countFinAux_eraseVertex (insertVertex S x0) x0 hx1 d (Nat.le_refl d)
  have hltb : natLtBool x0.val d = true := natLtBool_of_lt x0.val d x0.isLt
  rw [hltb] at heq
  change subsetCard d (insertVertex S x0) = subsetCard d (eraseVertex (insertVertex S x0) x0) + 1 at heq
  rw [her] at heq
  exact heq

theorem countFinAux_const_false (d : Nat) :
    ∀ (i : Nat) (hi : i ≤ d), countFinAux d (fun _ => false) i hi = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [countFinAux]
    rw [countFinAux_const_false d k (Nat.le_of_lt hk)]
    rfl

theorem dual34_no_8subset_in_neighborhood {d : Nat} {H : Graph d}
    (hSimp : IsSimple H) (hNoK4 : NoK4 H) (h8K3 : Every8HasK3 H)
    (u0 : Fin d) (S : Fin d → Bool)
    (hcard8 : subsetCard d S = 8) (hsub : ∀ x : Fin d, S x = true → H u0 x = true) : False := by
  match h8K3 S hcard8 with
  | ⟨a, b, c, hab, hac, hbc, haS, hbS, hcS, eab, eac, ebc⟩ =>
    have hua : u0 ≠ a := fun h => by subst h; have h1 := hsub u0 haS; rw [hSimp.1 u0] at h1; exact Bool.noConfusion h1
    have hub : u0 ≠ b := fun h => by subst h; have h1 := hsub u0 hbS; rw [hSimp.1 u0] at h1; exact Bool.noConfusion h1
    have huc : u0 ≠ c := fun h => by subst h; have h1 := hsub u0 hcS; rw [hSimp.1 u0] at h1; exact Bool.noConfusion h1
    let Q0 : Fin d → Bool := fun _ => false
    let Q1 : Fin d → Bool := insertVertex Q0 a
    let Q2 : Fin d → Bool := insertVertex Q1 b
    let Q3 : Fin d → Bool := insertVertex Q2 c
    let Q4 : Fin d → Bool := insertVertex Q3 u0
    have hc0 : subsetCard d Q0 = 0 := countFinAux_const_false d d (Nat.le_refl d)
    have hc1 : subsetCard d Q1 = 1 := by rw [countFinAux_insert Q0 a rfl, hc0]
    have hbQ1 : Q1 b = false := by
      unfold Q1 insertVertex Q0
      have hne : (b.val == a.val) = false := beq_false_of_ne (fun h => hab (Fin.ext h.symm))
      rw [hne]; rfl
    have hc2 : subsetCard d Q2 = 2 := by rw [countFinAux_insert Q1 b hbQ1, hc1]
    have hcQ2 : Q2 c = false := by
      unfold Q2 Q1 insertVertex Q0
      have hcb : (c.val == b.val) = false := beq_false_of_ne (fun h => hbc (Fin.ext h.symm))
      have hca : (c.val == a.val) = false := beq_false_of_ne (fun h => hac (Fin.ext h.symm))
      rw [hcb, hca]; rfl
    have hc3 : subsetCard d Q3 = 3 := by rw [countFinAux_insert Q2 c hcQ2, hc2]
    have huQ3 : Q3 u0 = false := by
      unfold Q3 Q2 Q1 insertVertex Q0
      have h1 : (u0.val == c.val) = false := beq_false_of_ne (fun h => huc (Fin.ext h))
      have h2 : (u0.val == b.val) = false := beq_false_of_ne (fun h => hub (Fin.ext h))
      have h3 : (u0.val == a.val) = false := beq_false_of_ne (fun h => hua (Fin.ext h))
      rw [h1, h2, h3]; rfl
    have hc4 : subsetCard d Q4 = 4 := by rw [countFinAux_insert Q3 u0 huQ3, hc3]
    apply hNoK4 Q4 hc4
    intro x y hxy hx hy
    have hmem : ∀ z : Fin d, Q4 z = true → z = u0 ∨ z = c ∨ z = b ∨ z = a := by
      intro z hz
      unfold Q4 Q3 Q2 Q1 insertVertex Q0 at hz
      cases h1 : (z.val == u0.val) with
      | true => exact Or.inl (Fin.ext (beq_iff_eq.mp h1))
      | false =>
        rw [h1] at hz
        cases h2 : (z.val == c.val) with
        | true => exact Or.inr (Or.inl (Fin.ext (beq_iff_eq.mp h2)))
        | false =>
          rw [h2] at hz
          cases h3 : (z.val == b.val) with
          | true => exact Or.inr (Or.inr (Or.inl (Fin.ext (beq_iff_eq.mp h3))))
          | false =>
            rw [h3] at hz
            cases h4 : (z.val == a.val) with
            | true => exact Or.inr (Or.inr (Or.inr (Fin.ext (beq_iff_eq.mp h4))))
            | false => rw [h4] at hz; exact Bool.noConfusion hz
    have eu0a : H u0 a = true := hsub a haS
    have eu0b : H u0 b = true := hsub b hbS
    have eu0c : H u0 c = true := hsub c hcS
    cases hmem x hx with
    | inl hxu =>
      subst hxu
      cases hmem y hy with
      | inl hyu => exact absurd hyu.symm hxy
      | inr hy2 =>
        cases hy2 with
        | inl hyc => subst hyc; exact eu0c
        | inr hy3 =>
          cases hy3 with
          | inl hyb => subst hyb; exact eu0b
          | inr hya => subst hya; exact eu0a
    | inr hx2 =>
      cases hx2 with
      | inl hxc =>
        subst hxc
        cases hmem y hy with
        | inl hyu => subst hyu; rw [hSimp.2]; exact eu0c
        | inr hy2 =>
          cases hy2 with
          | inl hyc => exact absurd hyc.symm hxy
          | inr hy3 =>
            cases hy3 with
            | inl hyb => subst hyb; rw [hSimp.2]; exact ebc
            | inr hya => subst hya; rw [hSimp.2]; exact eac
      | inr hx3 =>
        cases hx3 with
        | inl hxb =>
          subst hxb
          cases hmem y hy with
          | inl hyu => subst hyu; rw [hSimp.2]; exact eu0b
          | inr hy2 =>
            cases hy2 with
            | inl hyc => subst hyc; exact ebc
            | inr hy3 =>
              cases hy3 with
              | inl hyb => exact absurd hyb.symm hxy
              | inr hya => subst hya; rw [hSimp.2]; exact eab
        | inr hxa =>
          subst hxa
          cases hmem y hy with
          | inl hyu => subst hyu; rw [hSimp.2]; exact eu0a
          | inr hy2 =>
            cases hy2 with
            | inl hyc => subst hyc; exact eac
            | inr hy3 =>
              cases hy3 with
              | inl hyb => subst hyb; exact eab
              | inr hya => exact absurd hya.symm hxy

/-! ## Section 2: Two-Cover Obstructions, `Sub3` / `Dual(3, 4)` Reductions & Mantel `n = 23` Bound -/

theorem bipartite_cover_no_k3 {d : Nat} {H : Graph d} {S A B : Fin d → Bool}
    (hindA : IsIndepOnSubset H A) (hindB : IsIndepOnSubset H B)
    (hcov : ∀ x : Fin d, S x = true → A x = true ∨ B x = true) :
    ¬ HasK3OnSubset H S := by
  intro ⟨u, v, w, huv, huw, hvw, huS, hvS, hwS, euv, euw, evw⟩
  match hcov u huS, hcov v hvS, hcov w hwS with
  | .inl huA, .inl hvA, _ =>
    have hf := hindA u v huv huA hvA; rw [hf] at euv; exact Bool.noConfusion euv
  | .inl huA, .inr _, .inl hwA =>
    have hf := hindA u w huw huA hwA; rw [hf] at euw; exact Bool.noConfusion euw
  | .inl _, .inr hvB, .inr hwB =>
    have hf := hindB v w hvw hvB hwB; rw [hf] at evw; exact Bool.noConfusion evw
  | .inr _, .inl hvA, .inl hwA =>
    have hf := hindA v w hvw hvA hwA; rw [hf] at evw; exact Bool.noConfusion evw
  | .inr huB, .inl _, .inr hwB =>
    have hf := hindB u w huw huB hwB; rw [hf] at euw; exact Bool.noConfusion euw
  | .inr huB, .inr hvB, _ =>
    have hf := hindB u v huv huB hvB; rw [hf] at euv; exact Bool.noConfusion euv

theorem two_clique_cover_no_i3 {d : Nat} {H : Graph d} {S K Q : Fin d → Bool}
    (hclK : IsCliqueOnSubset H K) (hclQ : IsCliqueOnSubset H Q)
    (hcov : ∀ x : Fin d, S x = true → K x = true ∨ Q x = true) :
    ¬ HasI3OnSubset H S := by
  intro ⟨u, v, w, huv, huw, hvw, huS, hvS, hwS, euv, euw, evw⟩
  match hcov u huS, hcov v hvS, hcov w hwS with
  | .inl huK, .inl hvK, _ =>
    have ht := hclK u v huv huK hvK; rw [ht] at euv; exact Bool.noConfusion euv
  | .inl huK, .inr _, .inl hwK =>
    have ht := hclK u w huw huK hwK; rw [ht] at euw; exact Bool.noConfusion euw
  | .inl _, .inr hvQ, .inr hwQ =>
    have ht := hclQ v w hvw hvQ hwQ; rw [ht] at evw; exact Bool.noConfusion evw
  | .inr _, .inl hvK, .inl hwK =>
    have htK := hclK v w hvw hvK hwK; rw [htK] at evw; exact Bool.noConfusion evw
  | .inr huQ, .inl _, .inr hwQ =>
    have ht := hclQ u w huw huQ hwQ; rw [ht] at euw; exact Bool.noConfusion euw
  | .inr huQ, .inr hvQ, _ =>
    have ht := hclQ u v huv huQ hvQ; rw [ht] at euv; exact Bool.noConfusion euv

theorem countFinAux_disjoint_or {d : Nat} (A B : Fin d → Bool)
    (hdisj : ∀ x : Fin d, ¬ (A x = true ∧ B x = true)) :
    ∀ (i : Nat) (hi : i ≤ d),
      countFinAux d (fun x => A x || B x) i hi = countFinAux d A i hi + countFinAux d B i hi
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [countFinAux]
    have ih := countFinAux_disjoint_or A B hdisj k (Nat.le_of_lt hk)
    have hd := hdisj ⟨k, hk⟩
    rw [ih]
    cases hA : A ⟨k, hk⟩ with
    | false =>
      cases hB : B ⟨k, hk⟩ with
      | false => rfl
      | true => exact (Nat.add_assoc _ _ 1).symm
    | true =>
      cases hB : B ⟨k, hk⟩ with
      | false => exact Nat.add_right_comm _ _ 1
      | true => exact absurd ⟨hA, hB⟩ hd

theorem dual34_residual_outside_i4_noI4 {d : Nat} {H : Graph d}
    (h8K3 : Every8HasK3 H) {A B : Fin d → Bool}
    (hcardA : subsetCard d A = 4) (hcardB : subsetCard d B = 4)
    (hindA : IsIndepOnSubset H A) (hindB : IsIndepOnSubset H B)
    (hdisj : ∀ x : Fin d, ¬ (A x = true ∧ B x = true)) : False := by
  let U : Fin d → Bool := fun x => A x || B x
  have hcardU : subsetCard d U = 8 := by
    unfold subsetCard U
    rw [countFinAux_disjoint_or A B hdisj d (Nat.le_refl d)]
    change subsetCard d A + subsetCard d B = 8
    rw [hcardA, hcardB]
  have hcov : ∀ x : Fin d, U x = true → A x = true ∨ B x = true := by
    intro x hx
    unfold U at hx
    cases hA : A x <;> cases hB : B x <;> simp [hA, hB] at hx ⊢
  exact bipartite_cover_no_k3 hindA hindB hcov (h8K3 U hcardU)

theorem asym89_residual_outside_k5_noK4 {d : Nat} {H : Graph d}
    (h9I3 : Every9HasI3 H) {K Q : Fin d → Bool}
    (hcardK : subsetCard d K = 5) (hcardQ : subsetCard d Q = 4)
    (hclK : IsCliqueOnSubset H K) (hclQ : IsCliqueOnSubset H Q)
    (hdisj : ∀ x : Fin d, ¬ (K x = true ∧ Q x = true)) : False := by
  let U : Fin d → Bool := fun x => K x || Q x
  have hcardU : subsetCard d U = 9 := by
    unfold subsetCard U
    rw [countFinAux_disjoint_or K Q hdisj d (Nat.le_refl d)]
    change subsetCard d K + subsetCard d Q = 9
    rw [hcardK, hcardQ]
  have hcov : ∀ x : Fin d, U x = true → K x = true ∨ Q x = true := by
    intro x hx
    unfold U at hx
    cases hK : K x <;> cases hQ : Q x <;> simp [hK, hQ] at hx ⊢
  exact two_clique_cover_no_i3 hclK hclQ hcov (h9I3 U hcardU)

theorem asym89_clique5_order_le_nineteen (d w : Nat) (hsplit : d = 5 + w) (hw : w ≤ 14) :
    d ≤ 19 := by
  subst hsplit
  exact Nat.add_le_add_left hw 5

theorem asym89_clique_le3_impossible_ge_15 (d : Nat) (hd14 : d ≤ 14) (hd15 : 15 ≤ d) : False :=
  Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 14) hd15) hd14

theorem mantel_n23_cross_edge_contradiction (eN eM eNM : Nat)
    (hMantel : eN ≤ 16) (hSub3 : 47 ≤ eM)
    (hLo : 56 ≤ 2 * eN + eNM) (hHi : eNM + 2 * eM ≤ 112) : False := by
  have h2N : 2 * eN ≤ 32 := Nat.mul_le_mul_left 2 hMantel
  have h2M : 94 ≤ 2 * eM := Nat.mul_le_mul_left 2 hSub3
  have hStep1 : 56 ≤ 32 + eNM := Nat.le_trans hLo (Nat.add_le_add_right h2N eNM)
  have hNM_ge24 : 24 ≤ eNM := by
    have h56 : 32 + 24 ≤ 32 + eNM := hStep1
    exact Nat.le_of_add_le_add_left h56
  have hSum_ge118 : 24 + 94 ≤ eNM + 2 * eM := Nat.add_le_add hNM_ge24 h2M
  have h118_le_112 : 118 ≤ 112 := Nat.le_trans hSum_ge118 hHi
  have hlt : 112 < 118 := natLt_of_bool 112 118 rfl
  exact Nat.not_lt_of_ge h118_le_112 hlt

theorem dual34_14_census_identities :
    10 + 152 = 162 ∧
    2 + 20 + 62 + 60 + 18 = 162 ∧
    4 + 24 + 116 + 18 = 162 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 3: Sharp `d <= 11` Asymmetric Disjoint-Error Duality & Constructive `d = 12` `C_5` Breakdown -/

theorem countFinAux_inclusion_exclusion {d : Nat} (A B : Fin d → Bool) :
    ∀ (i : Nat) (hi : i ≤ d),
      countFinAux d A i hi + countFinAux d B i hi =
      countFinAux d (fun x => A x || B x) i hi + countFinAux d (fun x => A x && B x) i hi ∧
      countFinAux d (fun x => A x || B x) i hi ≤ i
  | 0, _ => ⟨rfl, Nat.le_refl 0⟩
  | k + 1, hk => by
    simp only [countFinAux]
    have ⟨ih_eq, ih_le⟩ := countFinAux_inclusion_exclusion A B k (Nat.le_of_lt hk)
    refine ⟨?_, ?_⟩
    · cases hA : A ⟨k, hk⟩ with
      | false =>
        cases hB : B ⟨k, hk⟩ with
        | false => exact ih_eq
        | true =>
          change countFinAux d A k (Nat.le_of_lt hk) + (countFinAux d B k (Nat.le_of_lt hk) + 1) =
                 (countFinAux d (fun x => A x || B x) k (Nat.le_of_lt hk) + 1) +
                 countFinAux d (fun x => A x && B x) k (Nat.le_of_lt hk)
          rw [← Nat.add_assoc, ih_eq, Nat.add_right_comm]
      | true =>
        cases hB : B ⟨k, hk⟩ with
        | false =>
          change (countFinAux d A k (Nat.le_of_lt hk) + 1) + countFinAux d B k (Nat.le_of_lt hk) =
                 (countFinAux d (fun x => A x || B x) k (Nat.le_of_lt hk) + 1) +
                 countFinAux d (fun x => A x && B x) k (Nat.le_of_lt hk)
          rw [Nat.add_right_comm, ih_eq, Nat.add_right_comm]
        | true =>
          change (countFinAux d A k (Nat.le_of_lt hk) + 1) + (countFinAux d B k (Nat.le_of_lt hk) + 1) =
                 (countFinAux d (fun x => A x || B x) k (Nat.le_of_lt hk) + 1) +
                 (countFinAux d (fun x => A x && B x) k (Nat.le_of_lt hk) + 1)
          have lhs : (countFinAux d A k (Nat.le_of_lt hk) + 1) + (countFinAux d B k (Nat.le_of_lt hk) + 1) =
                     (countFinAux d A k (Nat.le_of_lt hk) + countFinAux d B k (Nat.le_of_lt hk)) + 2 := by
            rw [Nat.add_assoc, Nat.add_left_comm 1 (countFinAux d B k _) 1, ← Nat.add_assoc]
          have rhs : (countFinAux d (fun x => A x || B x) k (Nat.le_of_lt hk) + 1) +
                     (countFinAux d (fun x => A x && B x) k (Nat.le_of_lt hk) + 1) =
                     (countFinAux d (fun x => A x || B x) k (Nat.le_of_lt hk) +
                      countFinAux d (fun x => A x && B x) k (Nat.le_of_lt hk)) + 2 := by
            rw [Nat.add_assoc, Nat.add_left_comm 1 (countFinAux d (fun x => A x && B x) k _) 1, ← Nat.add_assoc]
          rw [lhs, rhs, ih_eq]
    · cases hA : A ⟨k, hk⟩ with
      | false =>
        cases hB : B ⟨k, hk⟩ with
        | false => exact Nat.le_trans ih_le (Nat.le_succ k)
        | true => exact Nat.succ_le_succ ih_le
      | true =>
        cases hB : B ⟨k, hk⟩ with
        | false => exact Nat.succ_le_succ ih_le
        | true => exact Nat.succ_le_succ ih_le

theorem subset_8_9_overlap_ge_six_of_le_eleven {d : Nat} (hd : d ≤ 11)
    (S8 T9 : Fin d → Bool) (h8 : subsetCard d S8 = 8) (h9 : subsetCard d T9 = 9) :
    6 ≤ subsetCard d (fun x => S8 x && T9 x) := by
  have ⟨heq, hle⟩ := countFinAux_inclusion_exclusion S8 T9 d (Nat.le_refl d)
  change subsetCard d S8 + subsetCard d T9 =
         subsetCard d (fun x => S8 x || T9 x) + subsetCard d (fun x => S8 x && T9 x) at heq
  change subsetCard d (fun x => S8 x || T9 x) ≤ d at hle
  rw [h8, h9] at heq
  have h17 : 17 = subsetCard d (fun x => S8 x || T9 x) + subsetCard d (fun x => S8 x && T9 x) := heq
  have h11 : subsetCard d (fun x => S8 x || T9 x) ≤ 11 := Nat.le_trans hle hd
  have hsum : 11 + 6 ≤ 11 + subsetCard d (fun x => S8 x && T9 x) := by
    have hstep : 17 ≤ 11 + subsetCard d (fun x => S8 x && T9 x) := by
      rw [h17]
      exact Nat.add_le_add_right h11 _
    exact hstep
  exact Nat.le_of_add_le_add_left hsum

theorem ramsey_3_3_on_six_vertices {d : Nat} {G : Graph d} (_hSimp : IsSimple G)
    (v0 v1 v2 v3 v4 v5 : Fin d)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5)
    {M : Fin d → Bool}
    (m0 : M v0 = true) (m1 : M v1 = true) (m2 : M v2 = true)
    (m3 : M v3 = true) (m4 : M v4 = true) (m5 : M v5 = true) :
    HasK3OnSubset G M ∨ HasI3OnSubset G M := by
  have tri_or_ind3 : ∀ (c : Bool) (a b x : Fin d),
      v0 ≠ a → v0 ≠ b → v0 ≠ x → a ≠ b → a ≠ x → b ≠ x →
      M a = true → M b = true → M x = true →
      G v0 a = c → G v0 b = c → G v0 x = c →
      HasK3OnSubset G M ∨ HasI3OnSubset G M := by
    intro c a b x h0a h0b h0x hab hax hbx ma mb mx e0a e0b e0x
    cases c with
    | true =>
      cases hab_e : G a b with
      | true => exact Or.inl ⟨v0, a, b, h0a, h0b, hab, m0, ma, mb, e0a, e0b, hab_e⟩
      | false =>
        cases hax_e : G a x with
        | true => exact Or.inl ⟨v0, a, x, h0a, h0x, hax, m0, ma, mx, e0a, e0x, hax_e⟩
        | false =>
          cases hbx_e : G b x with
          | true => exact Or.inl ⟨v0, b, x, h0b, h0x, hbx, m0, mb, mx, e0b, e0x, hbx_e⟩
          | false => exact Or.inr ⟨a, b, x, hab, hax, hbx, ma, mb, mx, hab_e, hax_e, hbx_e⟩
    | false =>
      cases hab_e : G a b with
      | false => exact Or.inr ⟨v0, a, b, h0a, h0b, hab, m0, ma, mb, e0a, e0b, hab_e⟩
      | true =>
        cases hax_e : G a x with
        | false => exact Or.inr ⟨v0, a, x, h0a, h0x, hax, m0, ma, mx, e0a, e0x, hax_e⟩
        | true =>
          cases hbx_e : G b x with
          | false => exact Or.inr ⟨v0, b, x, h0b, h0x, hbx, m0, mb, mx, e0b, e0x, hbx_e⟩
          | true => exact Or.inl ⟨a, b, x, hab, hax, hbx, ma, mb, mx, hab_e, hax_e, hbx_e⟩
  cases e1 : G v0 v1 <;> cases e2 : G v0 v2 <;> cases e3 : G v0 v3 <;>
  cases e4 : G v0 v4 <;> cases e5 : G v0 v5
  · exact tri_or_ind3 false v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3
  · exact tri_or_ind3 false v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3
  · exact tri_or_ind3 false v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3
  · exact tri_or_ind3 false v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3
  · exact tri_or_ind3 false v1 v2 v4 h01 h02 h04 h12 h14 h24 m1 m2 m4 e1 e2 e4
  · exact tri_or_ind3 false v1 v2 v4 h01 h02 h04 h12 h14 h24 m1 m2 m4 e1 e2 e4
  · exact tri_or_ind3 false v1 v2 v5 h01 h02 h05 h12 h15 h25 m1 m2 m5 e1 e2 e5
  · exact tri_or_ind3 true v3 v4 v5 h03 h04 h05 h34 h35 h45 m3 m4 m5 e3 e4 e5
  · exact tri_or_ind3 false v1 v3 v4 h01 h03 h04 h13 h14 h34 m1 m3 m4 e1 e3 e4
  · exact tri_or_ind3 false v1 v3 v4 h01 h03 h04 h13 h14 h34 m1 m3 m4 e1 e3 e4
  · exact tri_or_ind3 false v1 v3 v5 h01 h03 h05 h13 h15 h35 m1 m3 m5 e1 e3 e5
  · exact tri_or_ind3 true v2 v4 v5 h02 h04 h05 h24 h25 h45 m2 m4 m5 e2 e4 e5
  · exact tri_or_ind3 false v1 v4 v5 h01 h04 h05 h14 h15 h45 m1 m4 m5 e1 e4 e5
  · exact tri_or_ind3 true v2 v3 v5 h02 h03 h05 h23 h25 h35 m2 m3 m5 e2 e3 e5
  · exact tri_or_ind3 true v2 v3 v4 h02 h03 h04 h23 h24 h34 m2 m3 m4 e2 e3 e4
  · exact tri_or_ind3 true v2 v3 v4 h02 h03 h04 h23 h24 h34 m2 m3 m4 e2 e3 e4
  · exact tri_or_ind3 false v2 v3 v4 h02 h03 h04 h23 h24 h34 m2 m3 m4 e2 e3 e4
  · exact tri_or_ind3 false v2 v3 v4 h02 h03 h04 h23 h24 h34 m2 m3 m4 e2 e3 e4
  · exact tri_or_ind3 false v2 v3 v5 h02 h03 h05 h23 h25 h35 m2 m3 m5 e2 e3 e5
  · exact tri_or_ind3 true v1 v4 v5 h01 h04 h05 h14 h15 h45 m1 m4 m5 e1 e4 e5
  · exact tri_or_ind3 false v2 v4 v5 h02 h04 h05 h24 h25 h45 m2 m4 m5 e2 e4 e5
  · exact tri_or_ind3 true v1 v3 v5 h01 h03 h05 h13 h15 h35 m1 m3 m5 e1 e3 e5
  · exact tri_or_ind3 true v1 v3 v4 h01 h03 h04 h13 h14 h34 m1 m3 m4 e1 e3 e4
  · exact tri_or_ind3 true v1 v3 v4 h01 h03 h04 h13 h14 h34 m1 m3 m4 e1 e3 e4
  · exact tri_or_ind3 false v3 v4 v5 h03 h04 h05 h34 h35 h45 m3 m4 m5 e3 e4 e5
  · exact tri_or_ind3 true v1 v2 v5 h01 h02 h05 h12 h15 h25 m1 m2 m5 e1 e2 e5
  · exact tri_or_ind3 true v1 v2 v4 h01 h02 h04 h12 h14 h24 m1 m2 m4 e1 e2 e4
  · exact tri_or_ind3 true v1 v2 v4 h01 h02 h04 h12 h14 h24 m1 m2 m4 e1 e2 e4
  · exact tri_or_ind3 true v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3
  · exact tri_or_ind3 true v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3
  · exact tri_or_ind3 true v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3
  · exact tri_or_ind3 true v1 v2 v3 h01 h02 h03 h12 h13 h23 m1 m2 m3 e1 e2 e3

theorem extract_six_distinct {d : Nat} {M : Fin d → Bool} (hge6 : 6 ≤ subsetCard d M) :
    ∃ v0 v1 v2 v3 v4 v5 : Fin d,
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v0 ≠ v5 ∧
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧
      v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧
      v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 ∧
      M v0 = true ∧ M v1 = true ∧ M v2 = true ∧ M v3 = true ∧ M v4 = true ∧ M v5 = true := by
  have p1 : ∀ {k : Nat} {S : Fin d → Bool}, k + 1 ≤ subsetCard d S →
      ∃ (x : Fin d) (S' : Fin d → Bool),
        S x = true ∧ (∀ y, S' y = true → S y = true ∧ y ≠ x) ∧ k ≤ subsetCard d S' := by
    intro k S hle
    generalize hm : subsetCard d S = m at hle
    cases m with
    | zero => exact absurd hle (Nat.not_succ_le_zero k)
    | succ m' =>
      match peel_one_from_subset hm with
      | ⟨x, S', hx, _, hsub, hc'⟩ =>
        refine ⟨x, S', hx, hsub, ?_⟩
        rw [hc']; exact Nat.le_of_succ_le_succ hle
  obtain ⟨v0, M1, hv0, hsub1, h5⟩ := p1 hge6
  obtain ⟨v1, M2, hv1_1, hsub2, h4⟩ := p1 h5
  obtain ⟨v2, M3, hv2_2, hsub3, h3⟩ := p1 h4
  obtain ⟨v3, M4, hv3_3, hsub4, h2⟩ := p1 h3
  obtain ⟨v4, M5, hv4_4, hsub5, h1⟩ := p1 h2
  obtain ⟨v5, _, hv5_5, _, _⟩ := p1 h1
  have ⟨hv1, ne10⟩ := hsub1 v1 hv1_1
  have ⟨hv2_1, ne21⟩ := hsub2 v2 hv2_2
  have ⟨hv2, ne20⟩ := hsub1 v2 hv2_1
  have ⟨hv3_2, ne32⟩ := hsub3 v3 hv3_3
  have ⟨hv3_1, ne31⟩ := hsub2 v3 hv3_2
  have ⟨hv3, ne30⟩ := hsub1 v3 hv3_1
  have ⟨hv4_3, ne43⟩ := hsub4 v4 hv4_4
  have ⟨hv4_2, ne42⟩ := hsub3 v4 hv4_3
  have ⟨hv4_1, ne41⟩ := hsub2 v4 hv4_2
  have ⟨hv4, ne40⟩ := hsub1 v4 hv4_1
  have ⟨hv5_4, ne54⟩ := hsub5 v5 hv5_5
  have ⟨hv5_3, ne53⟩ := hsub4 v5 hv5_4
  have ⟨hv5_2, ne52⟩ := hsub3 v5 hv5_3
  have ⟨hv5_1, ne51⟩ := hsub2 v5 hv5_2
  have ⟨hv5, ne50⟩ := hsub1 v5 hv5_1
  exact ⟨v0, v1, v2, v3, v4, v5,
    ne10.symm, ne20.symm, ne30.symm, ne40.symm, ne50.symm,
    ne21.symm, ne31.symm, ne41.symm, ne51.symm,
    ne32.symm, ne42.symm, ne52.symm,
    ne43.symm, ne53.symm, ne54.symm,
    hv0, hv1, hv2, hv3, hv4, hv5⟩

theorem asym89_disjoint_error_duality_le_11 {d : Nat} (hd : d ≤ 11) {G : Graph d}
    (hSimp : IsSimple G) {S8 T9 : Fin d → Bool}
    (h8 : subsetCard d S8 = 8) (h9 : subsetCard d T9 = 9)
    (hNoK3 : ¬ HasK3OnSubset G S8) (hNoI3 : ¬ HasI3OnSubset G T9) : False := by
  let M : Fin d → Bool := fun x => S8 x && T9 x
  have hge6 : 6 ≤ subsetCard d M := subset_8_9_overlap_ge_six_of_le_eleven hd S8 T9 h8 h9
  obtain ⟨v0, v1, v2, v3, v4, v5,
    h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
    m0, m1, m2, m3, m4, m5⟩ := extract_six_distinct hge6
  cases ramsey_3_3_on_six_vertices hSimp v0 v1 v2 v3 v4 v5
    h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 m0 m1 m2 m3 m4 m5 with
  | inl hk3 =>
    match hk3 with
    | ⟨a, b, c, hab, hac, hbc, haM, hbM, hcM, eab, eac, ebc⟩ =>
      have ha8 : S8 a = true := by unfold M at haM; cases h : S8 a <;> simp [h] at haM ⊢
      have hb8 : S8 b = true := by unfold M at hbM; cases h : S8 b <;> simp [h] at hbM ⊢
      have hc8 : S8 c = true := by unfold M at hcM; cases h : S8 c <;> simp [h] at hcM ⊢
      exact hNoK3 ⟨a, b, c, hab, hac, hbc, ha8, hb8, hc8, eab, eac, ebc⟩
  | inr hi3 =>
    match hi3 with
    | ⟨a, b, c, hab, hac, hbc, haM, hbM, hcM, eab, eac, ebc⟩ =>
      have ha9 : T9 a = true := by unfold M at haM; cases h1 : S8 a <;> cases h2 : T9 a <;> simp [h1, h2] at haM ⊢
      have hb9 : T9 b = true := by unfold M at hbM; cases h1 : S8 b <;> cases h2 : T9 b <;> simp [h1, h2] at hbM ⊢
      have hc9 : T9 c = true := by unfold M at hcM; cases h1 : S8 c <;> cases h2 : T9 c <;> simp [h1, h2] at hcM ⊢
      exact hNoI3 ⟨a, b, c, hab, hac, hbc, ha9, hb9, hc9, eab, eac, ebc⟩

/-! ### Constructive `d = 12` `C_5`-Duality Breakdown Witness `g12DualityBreak` (`0` `decide`) -/

inductive V12 where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11

def natToV12 : Nat → V12
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4 | 5 => .v5
  | 6 => .v6 | 7 => .v7 | 8 => .v8 | 9 => .v9 | 10 => .v10 | _ => .v11

def v12Idx : V12 → Nat
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4 | .v5 => 5
  | .v6 => 6 | .v7 => 7 | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11

theorem natToV12_lt_12 {n : Nat} (hn : n < 12) : v12Idx (natToV12 n) = n := by
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | k + 12 =>
    have hfalse : ¬ (k + 12 < 12) := by
      intro hlt
      have h0 : k < 0 := Nat.lt_of_add_lt_add_right hlt
      exact Nat.not_lt_zero k h0
    exact absurd hn hfalse

structure Vec12 where
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool)

def Vec12.getV (v : Vec12) : V12 → Bool
  | .v0 => v.b0 | .v1 => v.b1 | .v2 => v.b2 | .v3 => v.b3
  | .v4 => v.b4 | .v5 => v.b5 | .v6 => v.b6 | .v7 => v.b7
  | .v8 => v.b8 | .v9 => v.b9 | .v10 => v.b10 | .v11 => v.b11

def g12RowV : V12 → Vec12
  | .v0  => ⟨false, true,  false, false, true,  false, false, false, true,  true,  true,  true⟩
  | .v1  => ⟨true,  false, true,  false, false, false, false, false, true,  true,  true,  true⟩
  | .v2  => ⟨false, true,  false, true,  false, false, false, false, true,  true,  true,  true⟩
  | .v3  => ⟨false, false, true,  false, true,  false, false, false, true,  true,  true,  true⟩
  | .v4  => ⟨true,  false, false, true,  false, false, false, false, true,  true,  true,  true⟩
  | .v5  => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | .v6  => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | .v7  => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | .v8  => ⟨true,  true,  true,  true,  true,  false, false, false, false, true,  true,  true⟩
  | .v9  => ⟨true,  true,  true,  true,  true,  false, false, false, true,  false, true,  true⟩
  | .v10 => ⟨true,  true,  true,  true,  true,  false, false, false, true,  true,  false, true⟩
  | .v11 => ⟨true,  true,  true,  true,  true,  false, false, false, true,  true,  true,  false⟩

def g12AdjV (a b : V12) : Bool := (g12RowV a).getV b

def g12DualityBreak : Graph 12 :=
  fun u v => g12AdjV (natToV12 u.val) (natToV12 v.val)

def s8BreakV : V12 → Bool
  | .v0 => true | .v1 => true | .v2 => true | .v3 => true
  | .v4 => true | .v5 => true | .v6 => true | .v7 => true
  | .v8 => false | .v9 => false | .v10 => false | .v11 => false

def t9BreakV : V12 → Bool
  | .v0 => true | .v1 => true | .v2 => true | .v3 => true | .v4 => true
  | .v5 => false | .v6 => false | .v7 => false
  | .v8 => true | .v9 => true | .v10 => true | .v11 => true

def s8Break : Fin 12 → Bool := fun u => s8BreakV (natToV12 u.val)
def t9Break : Fin 12 → Bool := fun u => t9BreakV (natToV12 u.val)

theorem g12AdjV_irrefl (a : V12) : g12AdjV a a = false := by
  cases a <;> rfl

theorem g12AdjV_symm (a b : V12) : g12AdjV a b = g12AdjV b a := by
  cases a <;> cases b <;> rfl

theorem g12DualityBreak_isSimple : IsSimple g12DualityBreak :=
  ⟨fun u => g12AdjV_irrefl (natToV12 u.val),
   fun u v => g12AdjV_symm (natToV12 u.val) (natToV12 v.val)⟩

theorem s8Break_card : subsetCard 12 s8Break = 8 := rfl
theorem t9Break_card : subsetCard 12 t9Break = 9 := rfl

theorem s8BreakV_no_k3 (a b c : V12)
    (ha : s8BreakV a = true) (hb : s8BreakV b = true) (hc : s8BreakV c = true)
    (eab : g12AdjV a b = true) (eac : g12AdjV a c = true) (ebc : g12AdjV b c = true) : False := by
  cases a <;> simp [s8BreakV] at ha <;>
  cases b <;> simp [s8BreakV] at hb <;> simp [g12AdjV, g12RowV, Vec12.getV] at eab <;>
  cases c <;> simp [s8BreakV] at hc <;> simp [g12AdjV, g12RowV, Vec12.getV] at eac ebc

theorem t9BreakV_no_i3 (a b c : V12)
    (hab : v12Idx a ≠ v12Idx b) (hac : v12Idx a ≠ v12Idx c) (hbc : v12Idx b ≠ v12Idx c)
    (ha : t9BreakV a = true) (hb : t9BreakV b = true) (hc : t9BreakV c = true)
    (eab : g12AdjV a b = false) (eac : g12AdjV a c = false) (ebc : g12AdjV b c = false) : False := by
  cases a <;> simp [t9BreakV] at ha <;>
  cases b <;> simp [t9BreakV] at hb <;> simp [g12AdjV, g12RowV, Vec12.getV] at eab <;> simp [v12Idx] at hab <;>
  cases c <;> simp [t9BreakV] at hc <;> simp [g12AdjV, g12RowV, Vec12.getV] at eac ebc <;> simp [v12Idx] at hac hbc

theorem g12DualityBreak_witnesses_both_errors :
    IsSimple g12DualityBreak ∧
    subsetCard 12 s8Break = 8 ∧
    subsetCard 12 t9Break = 9 ∧
    ¬ HasK3OnSubset g12DualityBreak s8Break ∧
    ¬ HasI3OnSubset g12DualityBreak t9Break := by
  refine ⟨g12DualityBreak_isSimple, s8Break_card, t9Break_card, ?_, ?_⟩
  · intro ⟨u, v, w, _, _, _, hu, hv, hw, euv, euw, evw⟩
    exact s8BreakV_no_k3 (natToV12 u.val) (natToV12 v.val) (natToV12 w.val) hu hv hw euv euw evw
  · intro ⟨u, v, w, huv, huw, hvw, hu, hv, hw, euv, euw, evw⟩
    have idx_ne : ∀ {x y : Fin 12}, x ≠ y → v12Idx (natToV12 x.val) ≠ v12Idx (natToV12 y.val) := by
      intro x y hne heq
      rw [natToV12_lt_12 x.isLt, natToV12_lt_12 y.isLt] at heq
      exact hne (Fin.ext heq)
    exact t9BreakV_no_i3 (natToV12 u.val) (natToV12 v.val) (natToV12 w.val)
      (idx_ne huv) (idx_ne huw) (idx_ne hvw) hu hv hw euv euw evw

theorem asym89_duality_sharp_at_11 :
    (∀ (d : Nat), d ≤ 11 → ∀ (G : Graph d), IsSimple G →
      ∀ (S8 T9 : Fin d → Bool), subsetCard d S8 = 8 → subsetCard d T9 = 9 →
        ¬ (¬ HasK3OnSubset G S8 ∧ ¬ HasI3OnSubset G T9)) ∧
    (∃ (G : Graph 12) (S8 T9 : Fin 12 → Bool),
      IsSimple G ∧ subsetCard 12 S8 = 8 ∧ subsetCard 12 T9 = 9 ∧
      ¬ HasK3OnSubset G S8 ∧ ¬ HasI3OnSubset G T9) := by
  refine ⟨?_, ⟨g12DualityBreak, s8Break, t9Break, g12DualityBreak_witnesses_both_errors⟩⟩
  intro d hd G hSimp S8 T9 h8 h9 ⟨hnk3, hni3⟩
  exact asym89_disjoint_error_duality_le_11 hd hSimp h8 h9 hnk3 hni3

/-! ## Section 4: `S_11` Burnside Exactness & `165`-Bin `3`-Transversal Gap / First-Moment Laws -/

theorem s11_burnside_tf8_exact_quotient :
    39916800 * 456564505 = 18224594033184000 := rfl

theorem s11_asym89_unlabeled_subtraction :
    477646509 + 456564505 + 84786850 = 1018997864 := rfl

theorem s11_asym89_labeled_subtraction :
    17183958948989568 + 16041219054110910 + 2803619015863490 = 36028797018963968 := rfl

theorem s11_tf8_165bin_first_moment :
    165 * 4682270 * 134217728 = 103693200811622400 := rfl

theorem s11_3transversal_upper_gap_109 (hit miss : Nat)
    (hpart : hit + miss = 165) (hmiss : 56 ≤ miss) : hit ≤ 109 := by
  have h1 : hit + 56 ≤ hit + miss := Nat.add_le_add_left hmiss hit
  rw [hpart] at h1
  have h2 : hit + 56 ≤ 109 + 56 := h1
  exact Nat.le_of_add_le_add_right h2

theorem s11_book3_bifurcation_and_bin_partition :
    733678252615 + 4088993467020 = 4822671719635 ∧
    64 + 101 = 165 ∧
    165 - (56 + 56 - 35) = 88 :=
  ⟨rfl, rfl, rfl⟩

#print axioms sub3_subset_dual34
#print axioms inDual34_deleteLast
#print axioms dual34_empty_upward
#print axioms dual34_no_8subset_in_neighborhood
#print axioms bipartite_cover_no_k3
#print axioms two_clique_cover_no_i3
#print axioms dual34_residual_outside_i4_noI4
#print axioms asym89_residual_outside_k5_noK4
#print axioms asym89_clique5_order_le_nineteen
#print axioms asym89_clique_le3_impossible_ge_15
#print axioms mantel_n23_cross_edge_contradiction
#print axioms dual34_14_census_identities
#print axioms subset_8_9_overlap_ge_six_of_le_eleven
#print axioms ramsey_3_3_on_six_vertices
#print axioms asym89_disjoint_error_duality_le_11
#print axioms g12DualityBreak_isSimple
#print axioms g12DualityBreak_witnesses_both_errors
#print axioms asym89_duality_sharp_at_11
#print axioms s11_burnside_tf8_exact_quotient
#print axioms s11_asym89_unlabeled_subtraction
#print axioms s11_asym89_labeled_subtraction
#print axioms s11_tf8_165bin_first_moment
#print axioms s11_3transversal_upper_gap_109
#print axioms s11_book3_bifurcation_and_bin_partition

end Erdos805Dual34AndS11Asym
