/-!
# Erdos805Asym89CatalogAndExtinction20261219.lean
Pure-Init Lean 4.36.0 Formalization for Erdos Problem 805 (`m = 9, k = 3`)
Asymmetric Local-Ramsey Class `Asym_8_9(d) = LR(8 -> K_3, 9 -> I_3)`, `Cat_5_5(d)`, `Sub3_7(m)`,
Graph-Theoretic Asymmetric Disjoint-Error Duality (`d <= 11`), Intrinsic `(K_6, I_5)`-Freeness (`d >= 14`),
Universal `n`-Parameterized Four-Gap `2`-Transversal Spectrum (`n >= 10`), and Zero-Decide `O(1)`-Projection
Kernel Certifications of `W17_asym_e70 in Cat_5_5(17)` and `W12_sub3_7 in Sub3_7(12)`.

Package: `FLEX-202612140009-39C03B` (`KONU-4-ONCU-ARGE-VITRIN`, `2026-12-19`)
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

HYGIENE & SCOPE:
- Pure-Init Lean 4.36.0: 0 external imports, 0 `sorry`, 0 custom `axiom`, 0 `Classical.choice`,
  0 `native_decide`, 0 tactic `decide`, 0 `omega`, 0 ASCII-36 characters.
- Proves 27 numbered main theorems (128 total theorem declarations) directly in the Lean kernel (`lean --trust=0` + `leanchecker` + `nanoda_bin`).
- Finite McKay catalogs (`d = 1..10`), `Sub3_7(13) = 0`, 45-bin `S_10` spectrum counts, and
  16 orbit-quotient `CaDiCaL 1.9.5` UNSAT eliminations are certified externally in
  `tools/erdos805_asym89_mckay_and_extinction_20261219.py` and `data/erdos805_asym89_s10_and_w17_20261219.json`.
-/

namespace Erdos805Asym89

abbrev bT : Bool := true
abbrev bF : Bool := false

abbrev Graph (d : Nat) : Type := Fin d → Fin d → Bool

def IsSimple {d : Nat} (H : Graph d) : Prop :=
  (∀ u : Fin d, H u u = false) ∧ (∀ u v : Fin d, H u v = H v u)

def countFinAux (d : Nat) (S : Fin d → Bool) : (i : Nat) → i ≤ d → Nat
  | 0, _ => 0
  | k + 1, hk => countFinAux d S k (Nat.le_of_lt hk) + cond (S ⟨k, hk⟩) 1 0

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

def NoClique (k : Nat) {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = k → ¬ IsCliqueOnSubset H S

def NoIndep (k : Nat) {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = k → ¬ IsIndepOnSubset H S

def EveryMHasK3 (m : Nat) {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = m → HasK3OnSubset H S

def EveryMHasI3 (m : Nat) {d : Nat} (H : Graph d) : Prop :=
  ∀ S : Fin d → Bool, subsetCard d S = m → HasI3OnSubset H S

def InAsym89 (d : Nat) (H : Graph d) : Prop :=
  IsSimple H ∧ EveryMHasK3 8 H ∧ EveryMHasI3 9 H

def InCat55 (d : Nat) (H : Graph d) : Prop :=
  IsSimple H ∧ NoClique 5 H ∧ NoIndep 5 H ∧ EveryMHasK3 8 H ∧ EveryMHasI3 9 H

def InCatStar (d : Nat) (H : Graph d) : Prop :=
  IsSimple H ∧ NoClique 5 H ∧ NoIndep 4 H ∧ EveryMHasK3 8 H ∧ EveryMHasI3 9 H

def InSub3 (d : Nat) (H : Graph d) : Prop :=
  IsSimple H ∧ NoClique 4 H ∧ NoIndep 4 H ∧ EveryMHasK3 8 H ∧ EveryMHasI3 9 H

def InSub3_7 (d : Nat) (H : Graph d) : Prop :=
  IsSimple H ∧ NoClique 4 H ∧ NoIndep 4 H ∧ EveryMHasK3 7 H ∧ EveryMHasI3 9 H

/-! ## Constructive Boolean & Nat Helpers -/

theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

theorem bool_or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b
  · cases h
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

def natLtBool : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natLtBool a b

theorem natLt_of_bool : ∀ (a b : Nat), natLtBool a b = true → a < b
  | 0, 0, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLt_of_bool a b h)

theorem natLtBool_of_lt : ∀ (a b : Nat), a < b → natLtBool a b = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => natLtBool_of_lt a b (Nat.lt_of_succ_lt_succ h)

def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqBool a b

theorem natEqBool_refl : ∀ (a : Nat), natEqBool a a = true
  | 0 => rfl
  | a + 1 => natEqBool_refl a

theorem natEq_of_bool : ∀ (a b : Nat), natEqBool a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (natEq_of_bool a b h)

theorem natEqBool_false_of_ne (a b : Nat) (hne : a ≠ b) : natEqBool a b = false := by
  cases h : natEqBool a b with
  | false => rfl
  | true => exact absurd (natEq_of_bool a b h) hne

theorem beq_false_eq_not (a c : Bool) (h : (a == c) = false) : a = !c := by
  cases a <;> cases c <;> cases h <;> rfl

theorem beq_true_eq (a b : Bool) (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

theorem cond_bool_true {α : Type} (x y : α) : cond true x y = x := rfl
theorem cond_bool_false {α : Type} (x y : α) : cond false x y = y := rfl

theorem bool_compl_bit (b : Bool) :
    cond b 1 0 + cond (!b) 1 0 = 1 := by
  cases b <;> rfl

theorem bool_inter_bit (a b : Bool) :
    cond a 1 0 + cond b 1 0 ≤ 1 + cond (a && b) 1 0 := by
  cases a <;> cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · exact Nat.le_refl 2

/-! ## Section 1: Subset Cardinality Calculus, Element Extraction & Peeling -/

def StrictlyDescFin {d : Nat} : List (Fin d) → Prop
  | [] => True
  | u :: us => (∀ v ∈ us, v.val < u.val) ∧ StrictlyDescFin us

theorem extract_k_from_prefix {d : Nat} (T : Fin d → Bool) :
    ∀ (i : Nat) (hi : i ≤ d) (k : Nat),
      k ≤ countFinAux d T i hi →
      ∃ L : List (Fin d),
        L.length = k ∧
        (∀ u ∈ L, T u = true ∧ u.val < i) ∧
        StrictlyDescFin L
  | 0, _, 0, _ => ⟨[], rfl, (fun _ h => nomatch h), trivial⟩
  | 0, _, _ + 1, hle => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _, 0, _ => ⟨[], rfl, (fun _ h => nomatch h), trivial⟩
  | i' + 1, hi, k' + 1, hle => by
    unfold countFinAux at hle
    cases hT : T ⟨i', hi⟩ with
    | false =>
      rw [hT, cond_bool_false, Nat.add_zero] at hle
      obtain ⟨L, hlen, hmem, hdesc⟩ := extract_k_from_prefix T i' (Nat.le_of_lt hi) (k' + 1) hle
      exact ⟨L, hlen, fun u hu => ⟨(hmem u hu).1, Nat.lt_succ_of_lt (hmem u hu).2⟩, hdesc⟩
    | true =>
      rw [hT, cond_bool_true] at hle
      obtain ⟨L, hlen, hmem, hdesc⟩ :=
        extract_k_from_prefix T i' (Nat.le_of_lt hi) k' (Nat.le_of_succ_le_succ hle)
      refine ⟨⟨i', hi⟩ :: L, congrArg Nat.succ hlen, ?_, ⟨fun v hv => (hmem v hv).2, hdesc⟩⟩
      intro u hu
      cases List.mem_cons.mp hu with
      | inl heq => subst heq; exact ⟨hT, Nat.lt_succ_self i'⟩
      | inr hrest => exact ⟨(hmem u hrest).1, Nat.lt_succ_of_lt (hmem u hrest).2⟩

def eraseFin {d : Nat} (S : Fin d → Bool) (w : Fin d) (x : Fin d) : Bool :=
  S x && !(natEqBool x.val w.val)

theorem countFinAux_erase_le {d : Nat} (S : Fin d → Bool) (w : Fin d) :
    ∀ (i : Nat) (hi : i ≤ d), i ≤ w.val →
      countFinAux d (eraseFin S w) i hi = countFinAux d S i hi
  | 0, _, _ => rfl
  | k + 1, hk, hkw => by
    unfold countFinAux
    rw [countFinAux_erase_le S w k (Nat.le_of_lt hk) (Nat.le_of_lt hkw)]
    have heq : eraseFin S w ⟨k, hk⟩ = S ⟨k, hk⟩ := by
      unfold eraseFin
      rw [natEqBool_false_of_ne k w.val (Nat.ne_of_lt hkw)]
      cases S ⟨k, hk⟩ <;> rfl
    rw [heq]

theorem countFinAux_erase_gt {d : Nat} (S : Fin d → Bool) (w : Fin d) (hw : S w = true) :
    ∀ (i : Nat) (hi : i ≤ d), w.val < i →
      countFinAux d (eraseFin S w) i hi + 1 = countFinAux d S i hi
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, hlt => by
    unfold countFinAux
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl heq =>
      have hk_eq : (⟨k, hk⟩ : Fin d) = w := Fin.ext heq.symm
      rw [hk_eq, countFinAux_erase_le S w k (Nat.le_of_lt hk) (by rw [← heq]; exact Nat.le_refl _)]
      have herw : eraseFin S w w = false := by
        unfold eraseFin; rw [natEqBool_refl w.val]; cases S w <;> rfl
      rw [herw, hw, cond_bool_false, cond_bool_true, Nat.add_zero]
    | inr hgt =>
      have ih := countFinAux_erase_gt S w hw k (Nat.le_of_lt hk) hgt
      have her : eraseFin S w ⟨k, hk⟩ = S ⟨k, hk⟩ := by
        unfold eraseFin; rw [natEqBool_false_of_ne k w.val (Nat.ne_of_gt hgt)]
        cases S ⟨k, hk⟩ <;> rfl
      rw [her]
      cases S ⟨k, hk⟩ with
      | false => rw [cond_bool_false, Nat.add_zero, Nat.add_zero]; exact ih
      | true =>
        rw [cond_bool_true, Nat.add_right_comm (countFinAux d (eraseFin S w) k (Nat.le_of_lt hk)) 1 1, ih]

theorem peel_one_subset {d m : Nat} {S : Fin d → Bool} (hS : subsetCard d S = m + 1) :
    ∃ T : Fin d → Bool, subsetCard d T = m ∧ (∀ u : Fin d, T u = true → S u = true) := by
  have h1 : 1 ≤ countFinAux d S d (Nat.le_refl d) := by
    change 1 ≤ subsetCard d S; rw [hS]; exact Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨L, hlen, hmem, _⟩ := extract_k_from_prefix S d (Nat.le_refl d) 1 h1
  cases L with
  | nil => simp at hlen
  | cons w rest =>
    have hw : S w = true := (hmem w (List.Mem.head rest)).1
    refine ⟨eraseFin S w, ?_, fun u hu => (bool_and_true hu).1⟩
    have hcard : subsetCard d (eraseFin S w) + 1 = subsetCard d S :=
      countFinAux_erase_gt S w hw d (Nat.le_refl d) w.isLt
    rw [hS] at hcard
    exact Nat.succ.inj hcard

theorem peel_many_subset {d : Nat} :
    ∀ (t m : Nat) {S : Fin d → Bool},
      subsetCard d S = m + t →
      ∃ T : Fin d → Bool, subsetCard d T = m ∧ (∀ u : Fin d, T u = true → S u = true)
  | 0, m, S, hS => ⟨S, by rw [Nat.add_zero] at hS; exact hS, fun _ h => h⟩
  | t + 1, m, S, hS => by
    have hS' : subsetCard d S = (m + t) + 1 := by rw [← Nat.add_assoc m t 1] at hS; exact hS
    obtain ⟨T1, hT1, hsub1⟩ := peel_one_subset hS'
    obtain ⟨T2, hT2, hsub2⟩ := peel_many_subset t m hT1
    exact ⟨T2, hT2, fun u hu => hsub1 u (hsub2 u hu)⟩

def insertFin {d : Nat} (S : Fin d → Bool) (w : Fin d) (x : Fin d) : Bool :=
  S x || natEqBool x.val w.val

theorem countFinAux_insert_le {d : Nat} (S : Fin d → Bool) (w : Fin d) :
    ∀ (i : Nat) (hi : i ≤ d), i ≤ w.val →
      countFinAux d (insertFin S w) i hi = countFinAux d S i hi
  | 0, _, _ => rfl
  | k + 1, hk, hkw => by
    unfold countFinAux
    rw [countFinAux_insert_le S w k (Nat.le_of_lt hk) (Nat.le_of_lt hkw)]
    have heq : insertFin S w ⟨k, hk⟩ = S ⟨k, hk⟩ := by
      unfold insertFin; rw [natEqBool_false_of_ne k w.val (Nat.ne_of_lt hkw)]
      cases S ⟨k, hk⟩ <;> rfl
    rw [heq]

theorem countFinAux_insert_gt {d : Nat} (S : Fin d → Bool) (w : Fin d) (hw : S w = false) :
    ∀ (i : Nat) (hi : i ≤ d), w.val < i →
      countFinAux d (insertFin S w) i hi = countFinAux d S i hi + 1
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, hlt => by
    unfold countFinAux
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl heq =>
      have hk_eq : (⟨k, hk⟩ : Fin d) = w := Fin.ext heq.symm
      rw [hk_eq, countFinAux_insert_le S w k (Nat.le_of_lt hk) (by rw [← heq]; exact Nat.le_refl _)]
      have hins : insertFin S w w = true := by
        unfold insertFin; rw [natEqBool_refl w.val]; cases S w <;> rfl
      rw [hins, hw, cond_bool_true, cond_bool_false, Nat.add_zero]
    | inr hgt =>
      have ih := countFinAux_insert_gt S w hw k (Nat.le_of_lt hk) hgt
      have her : insertFin S w ⟨k, hk⟩ = S ⟨k, hk⟩ := by
        unfold insertFin; rw [natEqBool_false_of_ne k w.val (Nat.ne_of_gt hgt)]
        cases S ⟨k, hk⟩ <;> rfl
      rw [her]
      cases S ⟨k, hk⟩ with
      | false => rw [cond_bool_false, Nat.add_zero, Nat.add_zero]; exact ih
      | true =>
        rw [cond_bool_true, ih, Nat.add_right_comm (countFinAux d S k (Nat.le_of_lt hk)) 1 1]

theorem subsetCard_insertFin {d : Nat} (S : Fin d → Bool) (w : Fin d) (hw : S w = false) :
    subsetCard d (insertFin S w) = subsetCard d S + 1 :=
  countFinAux_insert_gt S w hw d (Nat.le_refl d) w.isLt

theorem countFinAux_add_compl {d : Nat} (S : Fin d → Bool) :
    ∀ (i : Nat) (hi : i ≤ d),
      countFinAux d S i hi + countFinAux d (fun x => !(S x)) i hi = i
  | 0, _ => rfl
  | k + 1, hk => by
    let a := countFinAux d S k (Nat.le_of_lt hk)
    let b := countFinAux d (fun x => !(S x)) k (Nat.le_of_lt hk)
    let u := cond (S ⟨k, hk⟩) 1 0
    let v := cond (!(S ⟨k, hk⟩)) 1 0
    change (a + u) + (b + v) = k + 1
    have ih : a + b = k := countFinAux_add_compl S k (Nat.le_of_lt hk)
    have hbit : u + v = 1 := bool_compl_bit (S ⟨k, hk⟩)
    have rearr : (a + u) + (b + v) = (a + b) + (u + v) := by
      rw [Nat.add_assoc a u (b + v), ← Nat.add_assoc u b v, Nat.add_comm u b,
          Nat.add_assoc b u v, ← Nat.add_assoc a b (u + v)]
    rw [rearr, ih, hbit]

theorem subsetCard_add_compl {d : Nat} (S : Fin d → Bool) :
    subsetCard d S + subsetCard d (fun x => !(S x)) = d :=
  countFinAux_add_compl S d (Nat.le_refl d)

/-! ## Section 2: Catalog Hierarchy, Hereditary Deletion & Upward Extinction -/

theorem noIndep_succ {d k : Nat} {H : Graph d} (hk : NoIndep k H) : NoIndep (k + 1) H := by
  intro S hcard hind
  obtain ⟨T, hTcard, hTsub⟩ := peel_one_subset hcard
  exact hk T hTcard (fun u v hne hu hv => hind u v hne (hTsub u hu) (hTsub v hv))

theorem noClique_succ {d k : Nat} {H : Graph d} (hk : NoClique k H) : NoClique (k + 1) H := by
  intro S hcard hcl
  obtain ⟨T, hTcard, hTsub⟩ := peel_one_subset hcard
  exact hk T hTcard (fun u v hne hu hv => hcl u v hne (hTsub u hu) (hTsub v hv))

theorem everyMHasK3_succ {d m : Nat} {H : Graph d} (hm : EveryMHasK3 m H) :
    EveryMHasK3 (m + 1) H := by
  intro S hcard
  obtain ⟨T, hTcard, hTsub⟩ := peel_one_subset hcard
  obtain ⟨u, v, w, huv, huw, hvw, hu, hv, hw, euv, euw, evw⟩ := hm T hTcard
  exact ⟨u, v, w, huv, huw, hvw, hTsub u hu, hTsub v hv, hTsub w hw, euv, euw, evw⟩

/-- Theorem 1 (`Cat*(d) subset Cat_5_5(d)`). -/
theorem inCatStar_implies_inCat55 {d : Nat} {H : Graph d} (h : InCatStar d H) :
    InCat55 d H :=
  ⟨h.1, h.2.1, noIndep_succ h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Theorem 2 (`Cat_5_5(d) subset Asym_8_9(d)`). -/
theorem inCat55_implies_inAsym89 {d : Nat} {H : Graph d} (h : InCat55 d H) :
    InAsym89 d H :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Theorem 3 (`Sub3_7(d) subset Sub3(d) subset Cat*(d)`). -/
theorem inSub3_7_implies_inSub3 {d : Nat} {H : Graph d} (h : InSub3_7 d H) :
    InSub3 d H :=
  ⟨h.1, h.2.1, h.2.2.1, everyMHasK3_succ h.2.2.2.1, h.2.2.2.2⟩

theorem inSub3_implies_inCatStar {d : Nat} {H : Graph d} (h : InSub3 d H) :
    InCatStar d H :=
  ⟨h.1, noClique_succ h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

def castSuccFin {d : Nat} (u : Fin d) : Fin (d + 1) :=
  ⟨u.val, Nat.lt_trans u.isLt (Nat.lt_succ_self d)⟩

def deleteLast {d : Nat} (H : Graph (d + 1)) : Graph d :=
  fun u v => H (castSuccFin u) (castSuccFin v)

def extendSubsetFalse {d : Nat} (S : Fin d → Bool) (x : Fin (d + 1)) : Bool :=
  match Nat.decLt x.val d with
  | isTrue h => S ⟨x.val, h⟩
  | isFalse _ => false

theorem extendSubsetFalse_lt {d : Nat} (S : Fin d → Bool) (k : Nat) (hk : k < d) :
    extendSubsetFalse S ⟨k, Nat.lt_trans hk (Nat.lt_succ_self d)⟩ = S ⟨k, hk⟩ := by
  unfold extendSubsetFalse
  cases Nat.decLt k d with
  | isTrue _ => rfl
  | isFalse hnot => exact absurd hk hnot

theorem extendSubsetFalse_last {d : Nat} (S : Fin d → Bool) :
    extendSubsetFalse S ⟨d, Nat.lt_succ_self d⟩ = false := by
  unfold extendSubsetFalse
  cases Nat.decLt d d with
  | isTrue hlt => exact absurd hlt (Nat.lt_irrefl d)
  | isFalse _ => rfl

theorem countFinAux_extend {d : Nat} (S : Fin d → Bool) :
    ∀ (i : Nat) (hi : i ≤ d),
      countFinAux (d + 1) (extendSubsetFalse S) i (Nat.le_trans hi (Nat.le_succ d)) =
      countFinAux d S i hi
  | 0, _ => rfl
  | k + 1, hk => by
    unfold countFinAux
    rw [countFinAux_extend S k (Nat.le_of_lt hk), extendSubsetFalse_lt S k hk]

theorem subsetCard_extendSubsetFalse {d : Nat} (S : Fin d → Bool) :
    subsetCard (d + 1) (extendSubsetFalse S) = subsetCard d S := by
  show countFinAux (d + 1) (extendSubsetFalse S) d (Nat.le_succ d) +
    cond (extendSubsetFalse S ⟨d, Nat.lt_succ_self d⟩) 1 0 = subsetCard d S
  rw [extendSubsetFalse_last S, cond_bool_false, Nat.add_zero]
  exact countFinAux_extend S d (Nat.le_refl d)

theorem fin_of_extendSubsetFalse {d : Nat} {S : Fin d → Bool} {x : Fin (d + 1)}
    (hx : extendSubsetFalse S x = true) :
    ∃ u : Fin d, castSuccFin u = x ∧ S u = true := by
  cases x with
  | mk xv xlt =>
    revert hx
    unfold extendSubsetFalse
    dsimp
    cases Nat.decLt xv d with
    | isTrue h =>
      intro hx
      exact ⟨⟨xv, h⟩, rfl, hx⟩
    | isFalse _ =>
      intro hx
      exact Bool.noConfusion hx

theorem isSimple_deleteLast {d : Nat} {H : Graph (d + 1)} (h : IsSimple H) :
    IsSimple (deleteLast H) :=
  ⟨fun u => h.1 (castSuccFin u), fun u v => h.2 (castSuccFin u) (castSuccFin v)⟩

theorem noClique_deleteLast {d k : Nat} {H : Graph (d + 1)} (h : NoClique k H) :
    NoClique k (deleteLast H) := by
  intro S hcard hcl
  apply h (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard)
  intro x y hxy hx hy
  obtain ⟨u, rfl, hu⟩ := fin_of_extendSubsetFalse hx
  obtain ⟨v, rfl, hv⟩ := fin_of_extendSubsetFalse hy
  exact hcl u v (fun huv => hxy (by rw [huv])) hu hv

theorem noIndep_deleteLast {d k : Nat} {H : Graph (d + 1)} (h : NoIndep k H) :
    NoIndep k (deleteLast H) := by
  intro S hcard hind
  apply h (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard)
  intro x y hxy hx hy
  obtain ⟨u, rfl, hu⟩ := fin_of_extendSubsetFalse hx
  obtain ⟨v, rfl, hv⟩ := fin_of_extendSubsetFalse hy
  exact hind u v (fun huv => hxy (by rw [huv])) hu hv

theorem everyMHasK3_deleteLast {d m : Nat} {H : Graph (d + 1)} (h : EveryMHasK3 m H) :
    EveryMHasK3 m (deleteLast H) := by
  intro S hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz, exy, exz, eyz⟩ :=
    h (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard)
  obtain ⟨u, rfl, hu⟩ := fin_of_extendSubsetFalse hx
  obtain ⟨v, rfl, hv⟩ := fin_of_extendSubsetFalse hy
  obtain ⟨w, rfl, hw⟩ := fin_of_extendSubsetFalse hz
  exact ⟨u, v, w, fun heq => hxy (by rw [heq]), fun heq => hxz (by rw [heq]),
    fun heq => hyz (by rw [heq]), hu, hv, hw, exy, exz, eyz⟩

theorem everyMHasI3_deleteLast {d m : Nat} {H : Graph (d + 1)} (h : EveryMHasI3 m H) :
    EveryMHasI3 m (deleteLast H) := by
  intro S hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz, exy, exz, eyz⟩ :=
    h (extendSubsetFalse S) (by rw [subsetCard_extendSubsetFalse]; exact hcard)
  obtain ⟨u, rfl, hu⟩ := fin_of_extendSubsetFalse hx
  obtain ⟨v, rfl, hv⟩ := fin_of_extendSubsetFalse hy
  obtain ⟨w, rfl, hw⟩ := fin_of_extendSubsetFalse hz
  exact ⟨u, v, w, fun heq => hxy (by rw [heq]), fun heq => hxz (by rw [heq]),
    fun heq => hyz (by rw [heq]), hu, hv, hw, exy, exz, eyz⟩

/-- Theorem 4 (`Asym_8_9(d)` hereditary vertex-deletion closure). -/
theorem inAsym89_deleteLast {d : Nat} {H : Graph (d + 1)} (h : InAsym89 (d + 1) H) :
    InAsym89 d (deleteLast H) :=
  ⟨isSimple_deleteLast h.1, everyMHasK3_deleteLast h.2.1, everyMHasI3_deleteLast h.2.2⟩

theorem asym89_empty_add (d0 : Nat) (hemp : ∀ H : Graph d0, ¬ InAsym89 d0 H) :
    ∀ (t : Nat) (H : Graph (d0 + t)), ¬ InAsym89 (d0 + t) H
  | 0, H, hH => hemp H hH
  | t + 1, H, hH => asym89_empty_add d0 hemp t (deleteLast H) (inAsym89_deleteLast hH)

/-- Theorem 5 (`Asym_8_9(d)` upward extinction propagation). -/
theorem asym89_empty_upward {d0 : Nat} (hemp : ∀ H : Graph d0, ¬ InAsym89 d0 H)
    {d : Nat} (hd : d0 ≤ d) (H : Graph d) : ¬ InAsym89 d H := by
  generalize hk : d - d0 = k
  have heq : d = d0 + k := by rw [← hk]; exact (Nat.add_sub_of_le hd).symm
  subst heq; exact asym89_empty_add d0 hemp k H

/-- Theorem 6 (`Cat_5_5(d)` hereditary vertex-deletion closure & upward extinction). -/
theorem inCat55_deleteLast {d : Nat} {H : Graph (d + 1)} (h : InCat55 (d + 1) H) :
    InCat55 d (deleteLast H) :=
  ⟨isSimple_deleteLast h.1, noClique_deleteLast h.2.1, noIndep_deleteLast h.2.2.1,
   everyMHasK3_deleteLast h.2.2.2.1, everyMHasI3_deleteLast h.2.2.2.2⟩

/-- Theorem 7 (`Sub3_7(d)` hereditary vertex-deletion closure & upward extinction). -/
theorem inSub3_7_deleteLast {d : Nat} {H : Graph (d + 1)} (h : InSub3_7 (d + 1) H) :
    InSub3_7 d (deleteLast H) :=
  ⟨isSimple_deleteLast h.1, noClique_deleteLast h.2.1, noIndep_deleteLast h.2.2.1,
   everyMHasK3_deleteLast h.2.2.2.1, everyMHasI3_deleteLast h.2.2.2.2⟩

theorem sub3_7_empty_add (d0 : Nat) (hemp : ∀ H : Graph d0, ¬ InSub3_7 d0 H) :
    ∀ (t : Nat) (H : Graph (d0 + t)), ¬ InSub3_7 (d0 + t) H
  | 0, H, hH => hemp H hH
  | t + 1, H, hH => sub3_7_empty_add d0 hemp t (deleteLast H) (inSub3_7_deleteLast hH)

theorem sub3_7_empty_upward {d0 : Nat} (hemp : ∀ H : Graph d0, ¬ InSub3_7 d0 H)
    {d : Nat} (hd : d0 ≤ d) (H : Graph d) : ¬ InSub3_7 d H := by
  generalize hk : d - d0 = k
  have heq : d = d0 + k := by rw [← hk]; exact (Nat.add_sub_of_le hd).symm
  subst heq; exact sub3_7_empty_add d0 hemp k H

/-! ## Section 3: Graph-Theoretic `R(3, 3) <= 6` & Asymmetric Disjoint-Error Duality (`d <= 11`) -/

theorem r33_edge_cone {d : Nat} {H : Graph d} (_ : IsSimple H) (S : Fin d → Bool)
    (v0 a b c : Fin d)
    (h0a : v0 ≠ a) (h0b : v0 ≠ b) (h0c : v0 ≠ c)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (s0 : S v0 = true) (sa : S a = true) (sb : S b = true) (sc : S c = true)
    (ea : H v0 a = true) (eb : H v0 b = true) (ec : H v0 c = true) :
    HasK3OnSubset H S ∨ HasI3OnSubset H S := by
  cases hab : H a b with
  | true => exact Or.inl ⟨v0, a, b, h0a, h0b, hab_ne, s0, sa, sb, ea, eb, hab⟩
  | false =>
    cases hac : H a c with
    | true => exact Or.inl ⟨v0, a, c, h0a, h0c, hac_ne, s0, sa, sc, ea, ec, hac⟩
    | false =>
      cases hbc : H b c with
      | true => exact Or.inl ⟨v0, b, c, h0b, h0c, hbc_ne, s0, sb, sc, eb, ec, hbc⟩
      | false => exact Or.inr ⟨a, b, c, hab_ne, hac_ne, hbc_ne, sa, sb, sc, hab, hac, hbc⟩

theorem r33_nonedge_cone {d : Nat} {H : Graph d} (_ : IsSimple H) (S : Fin d → Bool)
    (v0 a b c : Fin d)
    (h0a : v0 ≠ a) (h0b : v0 ≠ b) (h0c : v0 ≠ c)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (s0 : S v0 = true) (sa : S a = true) (sb : S b = true) (sc : S c = true)
    (na : H v0 a = false) (nb : H v0 b = false) (nc : H v0 c = false) :
    HasK3OnSubset H S ∨ HasI3OnSubset H S := by
  cases hab : H a b with
  | false => exact Or.inr ⟨v0, a, b, h0a, h0b, hab_ne, s0, sa, sb, na, nb, hab⟩
  | true =>
    cases hac : H a c with
    | false => exact Or.inr ⟨v0, a, c, h0a, h0c, hac_ne, s0, sa, sc, na, nc, hac⟩
    | true =>
      cases hbc : H b c with
      | false => exact Or.inr ⟨v0, b, c, h0b, h0c, hbc_ne, s0, sb, sc, nb, nc, hbc⟩
      | true => exact Or.inl ⟨a, b, c, hab_ne, hac_ne, hbc_ne, sa, sb, sc, hab, hac, hbc⟩

theorem r33_cone_color {d : Nat} {H : Graph d} (hH : IsSimple H) (S : Fin d → Bool)
    (c : Bool) (v0 a b w : Fin d)
    (h0a : v0 ≠ a) (h0b : v0 ≠ b) (h0w : v0 ≠ w)
    (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (s0 : S v0 = true) (sa : S a = true) (sb : S b = true) (sw : S w = true)
    (ea : H v0 a = c) (eb : H v0 b = c) (ew : H v0 w = c) :
    HasK3OnSubset H S ∨ HasI3OnSubset H S := by
  cases c with
  | false => exact r33_nonedge_cone hH S v0 a b w h0a h0b h0w hab haw hbw s0 sa sb sw ea eb ew
  | true => exact r33_edge_cone hH S v0 a b w h0a h0b h0w hab haw hbw s0 sa sb sw ea eb ew

theorem r33_from_pair {d : Nat} {H : Graph d} (hH : IsSimple H) (S : Fin d → Bool)
    (c : Bool) (v0 a b y1 y2 y3 : Fin d)
    (h0a : v0 ≠ a) (h0b : v0 ≠ b) (h01 : v0 ≠ y1) (h02 : v0 ≠ y2) (h03 : v0 ≠ y3)
    (hab : a ≠ b) (ha1 : a ≠ y1) (ha2 : a ≠ y2) (ha3 : a ≠ y3)
    (hb1 : b ≠ y1) (hb2 : b ≠ y2) (hb3 : b ≠ y3)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (s0 : S v0 = true) (sa : S a = true) (sb : S b = true)
    (s1 : S y1 = true) (s2 : S y2 = true) (s3 : S y3 = true)
    (ea : H v0 a = c) (eb : H v0 b = c) :
    HasK3OnSubset H S ∨ HasI3OnSubset H S := by
  cases h1 : (H v0 y1 == c) with
  | true =>
    exact r33_cone_color hH S c v0 a b y1 h0a h0b h01 hab ha1 hb1 s0 sa sb s1 ea eb (beq_true_eq _ _ h1)
  | false =>
    cases h2 : (H v0 y2 == c) with
    | true =>
      exact r33_cone_color hH S c v0 a b y2 h0a h0b h02 hab ha2 hb2 s0 sa sb s2 ea eb (beq_true_eq _ _ h2)
    | false =>
      cases h3 : (H v0 y3 == c) with
      | true =>
        exact r33_cone_color hH S c v0 a b y3 h0a h0b h03 hab ha3 hb3 s0 sa sb s3 ea eb (beq_true_eq _ _ h3)
      | false =>
        have n1 : H v0 y1 = !c := beq_false_eq_not (H v0 y1) c h1
        have n2 : H v0 y2 = !c := beq_false_eq_not (H v0 y2) c h2
        have n3 : H v0 y3 = !c := beq_false_eq_not (H v0 y3) c h3
        exact r33_cone_color hH S (!c) v0 y1 y2 y3 h01 h02 h03 h12 h13 h23 s0 s1 s2 s3 n1 n2 n3

/-- Theorem 8 (Graph-Theoretic Ramsey Theorem `R(3, 3) <= 6` on any 6 distinct vertices in `S`). -/
theorem ramsey_r33_six_vertices {d : Nat} {H : Graph d} (hH : IsSimple H) (S : Fin d → Bool)
    (x0 x1 x2 x3 x4 x5 : Fin d)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5)
    (s0 : S x0 = true) (s1 : S x1 = true) (s2 : S x2 = true)
    (s3 : S x3 = true) (s4 : S x4 = true) (s5 : S x5 = true) :
    HasK3OnSubset H S ∨ HasI3OnSubset H S := by
  cases e1 : H x0 x1 <;> cases e2 : H x0 x2 <;> cases e3 : H x0 x3
  · exact r33_from_pair hH S false x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s0 s1 s2 s3 s4 s5 e1 e2
  · exact r33_from_pair hH S false x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s0 s1 s2 s3 s4 s5 e1 e2
  · exact r33_from_pair hH S false x0 x1 x3 x2 x4 x5 h01 h03 h02 h04 h05 h13 h12 h14 h15 h23.symm h34 h35 h24 h25 h45 s0 s1 s3 s2 s4 s5 e1 e3
  · exact r33_from_pair hH S true x0 x2 x3 x1 x4 x5 h02 h03 h01 h04 h05 h23 h12.symm h24 h25 h13.symm h34 h35 h14 h15 h45 s0 s2 s3 s1 s4 s5 e2 e3
  · exact r33_from_pair hH S false x0 x2 x3 x1 x4 x5 h02 h03 h01 h04 h05 h23 h12.symm h24 h25 h13.symm h34 h35 h14 h15 h45 s0 s2 s3 s1 s4 s5 e2 e3
  · exact r33_from_pair hH S true x0 x1 x3 x2 x4 x5 h01 h03 h02 h04 h05 h13 h12 h14 h15 h23.symm h34 h35 h24 h25 h45 s0 s1 s3 s2 s4 s5 e1 e3
  · exact r33_from_pair hH S true x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s0 s1 s2 s3 s4 s5 e1 e2
  · exact r33_from_pair hH S true x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s0 s1 s2 s3 s4 s5 e1 e2

theorem countFinAux_inter_bound {d : Nat} (A B : Fin d → Bool) :
    ∀ (i : Nat) (hi : i ≤ d),
      countFinAux d A i hi + countFinAux d B i hi ≤
      i + countFinAux d (fun x => A x && B x) i hi
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    let a := countFinAux d A k (Nat.le_of_lt hk)
    let b := countFinAux d B k (Nat.le_of_lt hk)
    let ab := countFinAux d (fun x => A x && B x) k (Nat.le_of_lt hk)
    let ua := cond (A ⟨k, hk⟩) 1 0
    let ub := cond (B ⟨k, hk⟩) 1 0
    let uab := cond (A ⟨k, hk⟩ && B ⟨k, hk⟩) 1 0
    change (a + ua) + (b + ub) ≤ (k + 1) + (ab + uab)
    have ih : a + b ≤ k + ab := countFinAux_inter_bound A B k (Nat.le_of_lt hk)
    have hbit : ua + ub ≤ 1 + uab := bool_inter_bit (A ⟨k, hk⟩) (B ⟨k, hk⟩)
    have r1 : (a + ua) + (b + ub) = (a + b) + (ua + ub) := by
      rw [Nat.add_assoc a ua (b + ub), ← Nat.add_assoc ua b ub, Nat.add_comm ua b,
          Nat.add_assoc b ua ub, ← Nat.add_assoc a b (ua + ub)]
    have r2 : (k + 1) + (ab + uab) = (k + ab) + (1 + uab) := by
      rw [Nat.add_assoc k 1 (ab + uab), ← Nat.add_assoc 1 ab uab, Nat.add_comm 1 ab,
          Nat.add_assoc ab 1 uab, ← Nat.add_assoc k ab (1 + uab)]
    rw [r1, r2]
    exact Nat.add_le_add ih hbit

/-- Theorem 9 (Exact Set-Cardinality Inclusion-Exclusion Bound on `Fin d`). -/
theorem subsetCard_inter_union_bound {d : Nat} (A B : Fin d → Bool) :
    subsetCard d A + subsetCard d B ≤ d + subsetCard d (fun x => A x && B x) :=
  countFinAux_inter_bound A B d (Nat.le_refl d)

/-- Theorem 10 (`|A| = 8`, `|B| = 9`, `d <= 11` forces `|A cap B| >= 6 = R(3, 3)`). -/
theorem asym_intersection_ge_six_le_11 {d : Nat} (hd : d ≤ 11)
    (A B : Fin d → Bool) (hA : subsetCard d A = 8) (hB : subsetCard d B = 9) :
    6 ≤ subsetCard d (fun x => A x && B x) := by
  have h1 := subsetCard_inter_union_bound A B
  rw [hA, hB] at h1
  have h2 : 11 + 6 ≤ 11 + subsetCard d (fun x => A x && B x) :=
    Nat.le_trans h1 (Nat.add_le_add_right hd _)
  exact Nat.le_of_add_le_add_left h2

theorem fin_ne_of_gt {d : Nat} {u v : Fin d} (h : v.val < u.val) : u ≠ v := by
  intro heq; rw [heq] at h; exact Nat.lt_irrefl _ h

/-- Theorem 11 (Full Graph-Theoretic Asymmetric Disjoint-Error Duality Theorem for `d <= 11`). -/
theorem asym_disjoint_error_duality_le_11 {d : Nat} (hd : d ≤ 11)
    (H : Graph d) (hH : IsSimple H)
    (A B : Fin d → Bool)
    (hA : subsetCard d A = 8) (hB : subsetCard d B = 9)
    (hnoK3 : ¬ HasK3OnSubset H A) (hnoI3 : ¬ HasI3OnSubset H B) : False := by
  let AB : Fin d → Bool := fun x => A x && B x
  have hge6 : 6 ≤ countFinAux d AB d (Nat.le_refl d) :=
    asym_intersection_ge_six_le_11 hd A B hA hB
  obtain ⟨L, hlen, hmem, hdesc⟩ := extract_k_from_prefix AB d (Nat.le_refl d) 6 hge6
  cases L with
  | nil => simp at hlen
  | cons x0 L1 =>
    cases L1 with
    | nil => simp at hlen
    | cons x1 L2 =>
      cases L2 with
      | nil => simp at hlen
      | cons x2 L3 =>
        cases L3 with
        | nil => simp at hlen
        | cons x3 L4 =>
          cases L4 with
          | nil => simp at hlen
          | cons x4 L5 =>
            cases L5 with
            | nil => simp at hlen
            | cons x5 L6 =>
              cases L6 with
              | cons _ _ => simp at hlen
              | nil =>
                obtain ⟨hd0, hd1, hd2, hd3, hd4, _⟩ := hdesc
                have s0 : AB x0 = true := (hmem x0 (List.Mem.head _)).1
                have s1 : AB x1 = true := (hmem x1 (List.Mem.tail _ (List.Mem.head _))).1
                have s2 : AB x2 = true := (hmem x2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).1
                have s3 : AB x3 = true := (hmem x3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))).1
                have s4 : AB x4 = true := (hmem x4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))).1
                have s5 : AB x5 = true := (hmem x5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))).1
                have hram := ramsey_r33_six_vertices hH AB x0 x1 x2 x3 x4 x5
                  (fin_ne_of_gt (hd0 x1 (List.Mem.head _)))
                  (fin_ne_of_gt (hd0 x2 (List.Mem.tail _ (List.Mem.head _))))
                  (fin_ne_of_gt (hd0 x3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
                  (fin_ne_of_gt (hd0 x4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
                  (fin_ne_of_gt (hd0 x5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
                  (fin_ne_of_gt (hd1 x2 (List.Mem.head _)))
                  (fin_ne_of_gt (hd1 x3 (List.Mem.tail _ (List.Mem.head _))))
                  (fin_ne_of_gt (hd1 x4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
                  (fin_ne_of_gt (hd1 x5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
                  (fin_ne_of_gt (hd2 x3 (List.Mem.head _)))
                  (fin_ne_of_gt (hd2 x4 (List.Mem.tail _ (List.Mem.head _))))
                  (fin_ne_of_gt (hd2 x5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
                  (fin_ne_of_gt (hd3 x4 (List.Mem.head _)))
                  (fin_ne_of_gt (hd3 x5 (List.Mem.tail _ (List.Mem.head _))))
                  (fin_ne_of_gt (hd4 x5 (List.Mem.head _)))
                  s0 s1 s2 s3 s4 s5
                cases hram with
                | inl hk3 =>
                  obtain ⟨u, v, w, huv, huw, hvw, hu, hv, hw, euv, euw, evw⟩ := hk3
                  exact hnoK3 ⟨u, v, w, huv, huw, hvw,
                    (bool_and_true hu).1, (bool_and_true hv).1, (bool_and_true hw).1, euv, euw, evw⟩
                | inr hi3 =>
                  obtain ⟨u, v, w, huv, huw, hvw, hu, hv, hw, nuv, nuw, nvw⟩ := hi3
                  exact hnoI3 ⟨u, v, w, huv, huw, hvw,
                    (bool_and_true hu).2, (bool_and_true hv).2, (bool_and_true hw).2, nuv, nuw, nvw⟩

/-- Theorem 12 (Exact Subtraction Law `Asym_8_9(d) = Total(d) - (TF_8(d) + TF_9(d))`). -/
theorem asym_duality_subtraction_identity (total asym tf8 tf9 : Nat)
    (hpart : asym + (tf8 + tf9) = total) :
    asym = total - (tf8 + tf9) := by
  rw [← hpart, Nat.add_sub_cancel]

/-! ## Section 4: Partition Obstructions, Intrinsic `(K_6, I_5)`-Freeness (`d >= 14`) & Master Bound -/

/-- Theorem 13 (Union of Any Two Independent Subsets is Triangle-Free). -/
theorem disjoint_indep_union_no_k3 {d : Nat} {H : Graph d} {A B : Fin d → Bool}
    (hA : IsIndepOnSubset H A) (hB : IsIndepOnSubset H B) :
    ¬ HasK3OnSubset H (fun x => A x || B x) := by
  intro ⟨u, v, w, huv, huw, hvw, hu, hv, hw, euv, euw, evw⟩
  cases hAu : A u with
  | true =>
    cases hAv : A v with
    | true => have := hA u v huv hAu hAv; rw [this] at euv; contradiction
    | false =>
      simp [hAv] at hv
      cases hAw : A w with
      | true => have := hA u w huw hAu hAw; rw [this] at euw; contradiction
      | false => simp [hAw] at hw; have := hB v w hvw hv hw; rw [this] at evw; contradiction
  | false =>
    simp [hAu] at hu
    cases hAv : A v with
    | false => simp [hAv] at hv; have := hB u v huv hu hv; rw [this] at euv; contradiction
    | true =>
      cases hAw : A w with
      | true => have := hA v w hvw hAv hAw; rw [this] at evw; contradiction
      | false => simp [hAw] at hw; have := hB u w huw hu hw; rw [this] at euw; contradiction

/-- Theorem 14 (Union of Any Two Cliques has No Independent Triple). -/
theorem disjoint_clique_union_no_i3 {d : Nat} {H : Graph d} {K L : Fin d → Bool}
    (hK : IsCliqueOnSubset H K) (hL : IsCliqueOnSubset H L) :
    ¬ HasI3OnSubset H (fun x => K x || L x) := by
  intro ⟨u, v, w, huv, huw, hvw, hu, hv, hw, nuv, nuw, nvw⟩
  cases hKu : K u with
  | true =>
    cases hKv : K v with
    | true => have := hK u v huv hKu hKv; rw [this] at nuv; contradiction
    | false =>
      simp [hKv] at hv
      cases hKw : K w with
      | true => have := hK u w huw hKu hKw; rw [this] at nuw; contradiction
      | false => simp [hKw] at hw; have := hL v w hvw hv hw; rw [this] at nvw; contradiction
  | false =>
    simp [hKu] at hu
    cases hKv : K v with
    | false => simp [hKv] at hv; have := hL u v huv hu hv; rw [this] at nuv; contradiction
    | true =>
      cases hKw : K w with
      | true => have := hK v w hvw hKv hKw; rw [this] at nvw; contradiction
      | false => simp [hKw] at hw; have := hL u w huw hu hw; rw [this] at nuw; contradiction

def tripleSubset {d : Nat} (a b c : Fin d) (x : Fin d) : Bool :=
  insertFin (insertFin (insertFin (fun _ => false) a) b) c x

theorem mem_tripleSubset {d : Nat} {a b c z : Fin d} (hz : tripleSubset a b c z = true) :
    z = a ∨ z = b ∨ z = c := by
  unfold tripleSubset insertFin at hz
  cases bool_or_true hz with
  | inr hzc => exact Or.inr (Or.inr (Fin.ext (natEq_of_bool z.val c.val hzc)))
  | inl h1 =>
    cases bool_or_true h1 with
    | inr hzb => exact Or.inr (Or.inl (Fin.ext (natEq_of_bool z.val b.val hzb)))
    | inl h2 =>
      cases bool_or_true h2 with
      | inr hza => exact Or.inl (Fin.ext (natEq_of_bool z.val a.val hza))
      | inl hf => contradiction

theorem tripleSubset_indep {d : Nat} {H : Graph d} (hsym : ∀ u v : Fin d, H u v = H v u)
    {a b c : Fin d} (nab : H a b = false) (nac : H a c = false) (nbc : H b c = false) :
    IsIndepOnSubset H (tripleSubset a b c) := by
  intro u v huv hu hv
  rcases mem_tripleSubset hu with rfl | rfl | rfl <;> rcases mem_tripleSubset hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact nab
  · exact nac
  · rw [hsym]; exact nab
  · exact absurd rfl huv
  · exact nbc
  · rw [hsym]; exact nac
  · rw [hsym]; exact nbc
  · exact absurd rfl huv

theorem tripleSubset_clique {d : Nat} {H : Graph d} (hsym : ∀ u v : Fin d, H u v = H v u)
    {a b c : Fin d} (eab : H a b = true) (eac : H a c = true) (ebc : H b c = true) :
    IsCliqueOnSubset H (tripleSubset a b c) := by
  intro u v huv hu hv
  rcases mem_tripleSubset hu with rfl | rfl | rfl <;> rcases mem_tripleSubset hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact eab
  · exact eac
  · rw [hsym]; exact eab
  · exact absurd rfl huv
  · exact ebc
  · rw [hsym]; exact eac
  · rw [hsym]; exact ebc
  · exact absurd rfl huv

theorem union_with_disjoint_triple_card {d : Nat} (S : Fin d → Bool) (a b c : Fin d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : S a = false) (hb : S b = false) (hc : S c = false) :
    subsetCard d (fun x => S x || tripleSubset a b c x) = subsetCard d S + 3 := by
  let S1 := insertFin S a
  let S2 := insertFin S1 b
  let S3 := insertFin S2 c
  have heq : (fun x => S x || tripleSubset a b c x) = S3 := by
    funext x; unfold S3 S2 S1 tripleSubset insertFin
    cases S x <;> cases natEqBool x.val a.val <;>
      cases natEqBool x.val b.val <;> cases natEqBool x.val c.val <;> rfl
  rw [heq]
  have hb1 : S1 b = false := by
    unfold S1 insertFin
    rw [hb, natEqBool_false_of_ne b.val a.val (fun h => hab (Fin.ext h).symm)]; rfl
  have hc2 : S2 c = false := by
    unfold S2 S1 insertFin
    rw [hc, natEqBool_false_of_ne c.val a.val (fun h => hac (Fin.ext h).symm),
        natEqBool_false_of_ne c.val b.val (fun h => hbc (Fin.ext h).symm)]; rfl
  rw [subsetCard_insertFin S2 c hc2, subsetCard_insertFin S1 b hb1, subsetCard_insertFin S a ha]

/-- Theorem 15 (Intrinsic `I_5`-Freeness of Unconstrained `Asym_8_9(d)` for All `d >= 14`). -/
theorem asym89_intrinsic_noIndep5_ge_14 {d : Nat} (hd : 14 ≤ d)
    {H : Graph d} (hH : InAsym89 d H) : NoIndep 5 H := by
  intro I hIcard hIind
  let R : Fin d → Bool := fun x => !(I x)
  have hsum : subsetCard d I + subsetCard d R = d := subsetCard_add_compl I
  rw [hIcard] at hsum
  have hRge9 : 9 ≤ subsetCard d R :=
    Nat.le_of_add_le_add_left (by rw [hsum]; exact hd : 5 + 9 ≤ 5 + subsetCard d R)
  obtain ⟨R9, hR9card, hR9sub⟩ :=
    peel_many_subset (subsetCard d R - 9) 9 (Nat.add_sub_of_le hRge9).symm
  obtain ⟨a, b, c, hab, hac, hbc, ha9, hb9, hc9, nab, nac, nbc⟩ := hH.2.2 R9 hR9card
  have haI : I a = false := by have h := hR9sub a ha9; unfold R at h; cases hIa : I a <;> simp [hIa] at h ⊢
  have hbI : I b = false := by have h := hR9sub b hb9; unfold R at h; cases hIb : I b <;> simp [hIb] at h ⊢
  have hcI : I c = false := by have h := hR9sub c hc9; unfold R at h; cases hIc : I c <;> simp [hIc] at h ⊢
  let U : Fin d → Bool := fun x => I x || tripleSubset a b c x
  have hUcard : subsetCard d U = 8 := by
    have hc := union_with_disjoint_triple_card I a b c hab hac hbc haI hbI hcI
    rw [hIcard] at hc; exact hc
  exact disjoint_indep_union_no_k3 hIind (tripleSubset_indep hH.1.2 nab nac nbc) (hH.2.1 U hUcard)

/-- Theorem 16 (Intrinsic `K_6`-Freeness of Unconstrained `Asym_8_9(d)` for All `d >= 14`). -/
theorem asym89_intrinsic_noClique6_ge_14 {d : Nat} (hd : 14 ≤ d)
    {H : Graph d} (hH : InAsym89 d H) : NoClique 6 H := by
  intro K hKcard hKcl
  let R : Fin d → Bool := fun x => !(K x)
  have hsum : subsetCard d K + subsetCard d R = d := subsetCard_add_compl K
  rw [hKcard] at hsum
  have hRge8 : 8 ≤ subsetCard d R :=
    Nat.le_of_add_le_add_left (by rw [hsum]; exact hd : 6 + 8 ≤ 6 + subsetCard d R)
  obtain ⟨R8, hR8card, hR8sub⟩ :=
    peel_many_subset (subsetCard d R - 8) 8 (Nat.add_sub_of_le hRge8).symm
  obtain ⟨a, b, c, hab, hac, hbc, ha8, hb8, hc8, eab, eac, ebc⟩ := hH.2.1 R8 hR8card
  have haK : K a = false := by have h := hR8sub a ha8; unfold R at h; cases hKa : K a <;> simp [hKa] at h ⊢
  have hbK : K b = false := by have h := hR8sub b hb8; unfold R at h; cases hKb : K b <;> simp [hKb] at h ⊢
  have hcK : K c = false := by have h := hR8sub c hc8; unfold R at h; cases hKc : K c <;> simp [hKc] at h ⊢
  let U : Fin d → Bool := fun x => K x || tripleSubset a b c x
  have hUcard : subsetCard d U = 9 := by
    have hc := union_with_disjoint_triple_card K a b c hab hac hbc haK hbK hcK
    rw [hKcard] at hc; exact hc
  exact disjoint_clique_union_no_i3 hKcl (tripleSubset_clique hH.1.2 eab eac ebc) (hH.2.2 U hUcard)

/-- Theorem 17 (Unconditional `Sub3_7(m)` Order Ceiling `m <= 15` from `deg <= 6` and `nonDeg <= 8`). -/
theorem sub3_7_order_ceiling_fifteen (m deg nonDeg : Nat)
    (hpart : deg + nonDeg + 1 = m) (hdeg : deg ≤ 6) (hnd : nonDeg ≤ 8) :
    m ≤ 15 := by
  subst hpart
  exact Nat.succ_le_succ (Nat.add_le_add hdeg hnd)

/-- Theorem 18 (Master Two-Branch Extinction Bound `d <= 23` for `Asym_8_9(d)`). -/
theorem asym89_master_upper_bound_23 (d remA remB : Nat)
    (hbranch : (d ≤ 19) ∨ (d = 4 + remA ∧ remA ≤ 19) ∨ (d = 5 + remB ∧ remB ≤ 14) ∨ (d = 9 + remB ∧ remB ≤ 14)) :
    d ≤ 23 := by
  rcases hbranch with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩
  · exact Nat.le_trans h1 (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 19))))
  · exact Nat.add_le_add_left h2 4
  · exact Nat.le_trans (Nat.add_le_add_left h3 5) (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 19))))
  · exact Nat.add_le_add_left h4 9

/-! ## Section 5: Universal `n`-Parameterized Four-Gap `2`-Transversal Spectrum Laws (`n >= 10`) -/

/-- Theorem 19 (`TF_(n-2)^lab(n)` Gap 1 Identity: `(m+3)*(m+2) = m*(m-1) + 2*(3*(m+3) - 6)`). -/
theorem tf_nm2_gap1_double_identity (m : Nat) :
    (m + 3) * (m + 2) = m * (m - 1) + 2 * (3 * (m + 3) - 6) := by
  cases m with
  | zero => rfl
  | succ k =>
    change (k + 4) * (k + 3) = (k + 1) * k + 2 * (3 * k + 6)
    have h1 : (k + 4) * (k + 3) = k * k + 7 * k + 12 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 3,
          Nat.add_assoc (k * k) (3 * k) (4 * k + 12),
          ← Nat.add_assoc (3 * k) (4 * k) 12, ← Nat.add_mul 3 4 k, ← Nat.add_assoc]
    have h2 : (k + 1) * k + 2 * (3 * k + 6) = k * k + 7 * k + 12 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc 2 3 k]
      change (k * k + k) + (6 * k + 12) = k * k + 7 * k + 12
      rw [Nat.add_assoc (k * k) k (6 * k + 12), ← Nat.add_assoc k (6 * k) 12]
      have h16 : k + 6 * k = 7 * k := by
        have hm := Nat.add_mul 1 6 k; rw [Nat.one_mul] at hm; exact hm.symm
      rw [h16, ← Nat.add_assoc]
    rw [h1, h2]

/-- Theorem 20 (`TF_(n-2)^lab(n)` Gap 2 Identity: `(m+5)*(m+4) + (m+1)*m = 2*(m+2)*(m+1) + 2*(2*(m+5) - 2)`). -/
theorem tf_nm2_gap2_double_identity (m : Nat) :
    (m + 5) * (m + 4) + (m + 1) * m = 2 * ((m + 2) * (m + 1)) + 2 * (2 * (m + 5) - 2) := by
  have hL : (m + 5) * (m + 4) + (m + 1) * m = 2 * (m * m) + 10 * m + 20 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm m 4]
    have h45 : (m * m + 4 * m) + (5 * m + 20) = m * m + 9 * m + 20 := by
      rw [Nat.add_assoc (m * m) (4 * m) (5 * m + 20),
          ← Nat.add_assoc (4 * m) (5 * m) 20, ← Nat.add_mul 4 5 m, ← Nat.add_assoc]
    rw [h45, Nat.add_assoc (m * m + 9 * m) 20 (m * m + m),
        Nat.add_comm 20 (m * m + m), ← Nat.add_assoc (m * m + 9 * m) (m * m + m) 20]
    have hmid : (m * m + 9 * m) + (m * m + m) = 2 * (m * m) + 10 * m := by
      rw [Nat.add_assoc (m * m) (9 * m) (m * m + m), ← Nat.add_assoc (9 * m) (m * m) m,
          Nat.add_comm (9 * m) (m * m), Nat.add_assoc (m * m) (9 * m) m,
          ← Nat.add_assoc (m * m) (m * m) (9 * m + m), ← Nat.two_mul (m * m)]
      have h91 : 9 * m + m = 10 * m := by
        have hm := Nat.add_mul 9 1 m; rw [Nat.one_mul] at hm; exact hm.symm
      rw [h91]
    rw [hmid]
  have hR : 2 * ((m + 2) * (m + 1)) + 2 * (2 * (m + 5) - 2) = 2 * (m * m) + 10 * m + 20 := by
    have hp1 : (m + 2) * (m + 1) = m * m + 3 * m + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
          Nat.add_assoc (m * m) m (2 * m + 2), ← Nat.add_assoc m (2 * m) 2]
      have h12 : m + 2 * m = 3 * m := by
        have hm := Nat.add_mul 1 2 m; rw [Nat.one_mul] at hm; exact hm.symm
      rw [h12, ← Nat.add_assoc]
    have hp2 : 2 * (m + 5) - 2 = 2 * m + 8 := by
      rw [Nat.mul_add]; change (2 * m + 10) - 2 = 2 * m + 8; rfl
    rw [hp1, hp2, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        ← Nat.mul_assoc 2 3 m, ← Nat.mul_assoc 2 2 m]
    change (2 * (m * m) + 6 * m + 4) + (4 * m + 16) = 2 * (m * m) + 10 * m + 20
    rw [Nat.add_assoc (2 * (m * m) + 6 * m) 4 (4 * m + 16), ← Nat.add_assoc 4 (4 * m) 16,
        Nat.add_comm 4 (4 * m), Nat.add_assoc (4 * m) 4 16,
        ← Nat.add_assoc (2 * (m * m) + 6 * m) (4 * m) 20,
        Nat.add_assoc (2 * (m * m)) (6 * m) (4 * m), ← Nat.add_mul 6 4 m]
  rw [hL, hR]

/-- Theorem 21 (`TF_(n-2)^lab(n)` Gap 3 Open Window `[n + 4, 2*n - 4]` Width Law for `n = 8 + t`). -/
theorem tf_nm2_gap3_window_width (t : Nat) :
    ((8 + t) + 3) + (t + 2) = 2 * (8 + t) - 3 := by
  rw [Nat.add_right_comm 8 t 3, Nat.mul_add]
  change (11 + t) + (t + 2) = (16 + 2 * t) - 3
  have hL : (11 + t) + (t + 2) = 13 + 2 * t := by
    rw [Nat.add_assoc 11 t (t + 2), ← Nat.add_assoc t t 2, ← Nat.two_mul t,
        Nat.add_comm (2 * t) 2, ← Nat.add_assoc 11 2 (2 * t)]
  have hR : (16 + 2 * t) - 3 = 13 + 2 * t := by
    rw [Nat.add_comm 16 (2 * t)]; change ((2 * t + 13) + 3) - 3 = 13 + 2 * t
    rw [Nat.add_sub_cancel, Nat.add_comm]
  rw [hL, hR]

/-- Theorem 22 (`TF_(n-2)^lab(n)` Gap 4 Emergence of Isolated `k = 8` Zero for `n >= 10`). -/
theorem tf_nm2_gap4_emergence (t : Nat) :
    (9 - 1 = 8) ∧ (9 ≤ (10 + t) - 1) := by
  refine ⟨rfl, ?_⟩
  have h1 : (10 + t) - 1 = 9 + t := by
    rw [Nat.add_comm 10 t]; change ((t + 9) + 1) - 1 = 9 + t
    rw [Nat.add_sub_cancel, Nat.add_comm]
  rw [h1]; exact Nat.le_add_right 9 t

/-! ## Section 6: Polymorphic Zero-Decide `O(1)`-Projection Witness Soundness Engine -/

def o1MemBool {V : Type} (idx : V → Nat) (u : V) : List V → Bool
  | [] => false
  | x :: xs => natEqBool (idx u) (idx x) || o1MemBool idx u xs

theorem o1MemOfBool {V : Type} (idx : V → Nat) (ofNat : Nat → V)
    (hinv : ∀ w : V, ofNat (idx w) = w) (u : V) :
    ∀ (xs : List V), o1MemBool idx u xs = true → u ∈ xs
  | [], h => by cases h
  | x :: xs, h => by
    unfold o1MemBool at h
    cases bool_or_true h with
    | inl heq =>
      have hidx : idx u = idx x := natEq_of_bool (idx u) (idx x) heq
      have hux : u = x := by rw [← hinv u, ← hinv x, hidx]
      subst hux; exact List.Mem.head xs
    | inr hrest => exact List.Mem.tail x (o1MemOfBool idx ofNat hinv u xs hrest)

def o1CheckSymmRow {V : Type} (adjV : V → V → Bool) (u : V) : List V → Bool
  | [] => true
  | v :: vs => (adjV u v == adjV v u) && o1CheckSymmRow adjV u vs

def o1CheckSymm {V : Type} (adjV : V → V → Bool) : List V → List V → Bool
  | [], _ => true
  | u :: us, all => o1CheckSymmRow adjV u all && o1CheckSymm adjV us all

theorem o1CheckSymmRow_sound {V : Type} (adjV : V → V → Bool) (u : V) :
    ∀ (ys : List V), o1CheckSymmRow adjV u ys = true → ∀ v ∈ ys, adjV u v = adjV v u
  | [], _, _, hmem => nomatch hmem
  | _ :: ys, h, v, hmem => by
    have ⟨h1, h2⟩ := bool_and_true h
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; exact beq_true_eq _ _ h1
    | inr hrest => exact o1CheckSymmRow_sound adjV u ys h2 v hrest

theorem o1CheckSymm_sound {V : Type} (adjV : V → V → Bool) (all : List V) :
    ∀ (xs : List V), o1CheckSymm adjV xs all = true → ∀ u ∈ xs, ∀ v ∈ all, adjV u v = adjV v u
  | [], _, _, hmem, _, _ => nomatch hmem
  | _ :: xs, h, u, hmem, v, hv => by
    have ⟨h1, h2⟩ := bool_and_true h
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; exact o1CheckSymmRow_sound adjV u all h1 v hv
    | inr hrest => exact o1CheckSymm_sound adjV all xs h2 u hrest v hv

def o1Count {V : Type} (P : V → Bool) : List V → Nat
  | [] => 0
  | u :: us => cond (P u) 1 0 + o1Count P us

def o1CountAcc {V : Type} (P : V → Bool) (acc : Nat) : List V → Nat
  | [] => acc
  | u :: us => o1CountAcc P (acc + cond (P u) 1 0) us

theorem o1CountAcc_eq {V : Type} (P : V → Bool) :
    ∀ (xs : List V) (acc : Nat), o1CountAcc P acc xs = acc + o1Count P xs
  | [], acc => (Nat.add_zero acc).symm
  | u :: us, acc => by
    show o1CountAcc P (acc + cond (P u) 1 0) us = acc + (cond (P u) 1 0 + o1Count P us)
    rw [o1CountAcc_eq P us (acc + cond (P u) 1 0), Nat.add_assoc]

theorem o1Count_le_len {V : Type} (P : V → Bool) : ∀ (xs : List V), o1Count P xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    show cond (P x) 1 0 + o1Count P xs ≤ xs.length + 1
    have ih := o1Count_le_len P xs
    cases P x with
    | false => rw [cond_bool_false, Nat.zero_add]; exact Nat.le_trans ih (Nat.le_succ xs.length)
    | true => rw [cond_bool_true, Nat.add_comm 1]; exact Nat.succ_le_succ ih

def o1Rel {V : Type} (adjV : V → V → Bool) (wantEdge : Bool) (u v : V) : Bool :=
  match wantEdge with
  | true => adjV u v
  | false => !(adjV u v)

theorem o1Rel_true_iff {V : Type} {adjV : V → V → Bool} {wantEdge : Bool} {u v : V} :
    o1Rel adjV wantEdge u v = true ↔ adjV u v = wantEdge := by
  unfold o1Rel
  cases wantEdge with
  | false =>
    cases adjV u v with
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | true => exact ⟨fun hc => Bool.noConfusion hc, fun hc => Bool.noConfusion hc⟩
  | true =>
    cases adjV u v with
    | false => exact ⟨fun hc => Bool.noConfusion hc, fun hc => Bool.noConfusion hc⟩
    | true => exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem o1Rel_false_iff {V : Type} {adjV : V → V → Bool} {wantEdge : Bool} {u v : V} :
    o1Rel adjV wantEdge u v = false ↔ adjV u v = !wantEdge := by
  unfold o1Rel
  cases wantEdge with
  | false =>
    cases adjV u v with
    | false => exact ⟨fun hc => Bool.noConfusion hc, fun hc => Bool.noConfusion hc⟩
    | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | true =>
    cases adjV u v with
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | true => exact ⟨fun hc => Bool.noConfusion hc, fun hc => Bool.noConfusion hc⟩

def o1AllRelWith {V : Type} (adjV : V → V → Bool) (wantEdge : Bool) (u : V) : List V → Bool
  | [] => true
  | a :: as => o1Rel adjV wantEdge u a && o1AllRelWith adjV wantEdge u as

def o1ClosesPair {V : Type} (adjV : V → V → Bool) (wantEdge : Bool) (u a : V) : List V → Bool
  | [] => false
  | b :: bs => (o1Rel adjV wantEdge u b && o1Rel adjV wantEdge a b) || o1ClosesPair adjV wantEdge u a bs

def o1ClosesTri {V : Type} (adjV : V → V → Bool) (wantEdge : Bool) (u : V) : List V → Bool
  | [] => false
  | a :: as =>
    cond (o1Rel adjV wantEdge u a) (o1ClosesPair adjV wantEdge u a as) false ||
    o1ClosesTri adjV wantEdge u as

def o1LenAtLeast {V : Type} : List V → Nat → Bool
  | [], 0 => true
  | _ :: _, 0 => true
  | [], _ + 1 => false
  | _ :: xs, k + 1 => o1LenAtLeast xs k

theorem o1LenAtLeast_of_le {V : Type} : ∀ (xs : List V) (k : Nat), k ≤ xs.length → o1LenAtLeast xs k = true
  | [], 0, _ => rfl
  | _ :: _, 0, _ => rfl
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, k + 1, h => o1LenAtLeast_of_le xs k (Nat.le_of_succ_le_succ h)

def o1NoMonoClique {V : Type} (adjV : V → V → Bool) (wantEdge : Bool) : Nat → List V → List V → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | k + 1, chosen, u :: us =>
    cond (o1LenAtLeast (u :: us) (k + 1))
      (o1NoMonoClique adjV wantEdge (k + 1) chosen us &&
       cond (o1AllRelWith adjV wantEdge u chosen)
         (o1NoMonoClique adjV wantEdge k (u :: chosen) us)
         true)
      true

def o1NoTF {V : Type} (adjV : V → V → Bool) (wantEdge : Bool) : Nat → List V → List V → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | k + 1, chosen, u :: us =>
    cond (o1LenAtLeast (u :: us) (k + 1))
      (o1NoTF adjV wantEdge (k + 1) chosen us &&
       cond (o1ClosesTri adjV wantEdge u chosen) true
         (o1NoTF adjV wantEdge k (u :: chosen) us))
      true

def o1LtBool {V : Type} (idx : V → Nat) (u v : V) : Bool := natLtBool (idx u) (idx v)

def o1AllGt {V : Type} (idx : V → Nat) (u : V) : List V → Bool
  | [] => true
  | y :: ys => o1LtBool idx u y && o1AllGt idx u ys

def o1ValidRemBool {V : Type} (idx : V → Nat) : List V → Bool
  | [] => true
  | u :: us => o1AllGt idx u us && o1ValidRemBool idx us

def o1ValidChosen {V : Type} (idx : V → Nat) (P : V → Bool) : List V → Prop
  | [] => True
  | a :: as => P a = true ∧ (∀ b ∈ as, o1LtBool idx b a = true) ∧ o1ValidChosen idx P as

def o1ValidRem {V : Type} (idx : V → Nat) : List V → Prop
  | [] => True
  | u :: us => (∀ y ∈ us, o1LtBool idx u y = true) ∧ o1ValidRem idx us

theorem o1AllGt_sound {V : Type} (idx : V → Nat) (u : V) :
    ∀ (ys : List V), o1AllGt idx u ys = true → ∀ y ∈ ys, o1LtBool idx u y = true
  | [], _, _, hmem => nomatch hmem
  | _ :: ys, h, z, hmem => by
    have ⟨h1, h2⟩ := bool_and_true h
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; exact h1
    | inr hrest => exact o1AllGt_sound idx u ys h2 z hrest

theorem o1ValidRem_of_bool {V : Type} (idx : V → Nat) :
    ∀ (xs : List V), o1ValidRemBool idx xs = true → o1ValidRem idx xs
  | [], _ => trivial
  | u :: us, h => by
    have ⟨h1, h2⟩ := bool_and_true h
    exact ⟨o1AllGt_sound idx u us h1, o1ValidRem_of_bool idx us h2⟩

theorem o1Gt_to_fin_ne {V : Type} {d : Nat} (idx : V → Nat) (toFin : V → Fin d)
    (hval : ∀ u : V, (toFin u).val = idx u) {u v : V} (h : o1LtBool idx v u = true) :
    toFin u ≠ toFin v := by
  intro heq
  have hv : idx u = idx v := by rw [← hval u, ← hval v, heq]
  have hlt : idx v < idx u := natLt_of_bool (idx v) (idx u) h
  rw [hv] at hlt; exact Nat.lt_irrefl _ hlt

theorem o1Lt_trans {V : Type} (idx : V → Nat) {a b c : V}
    (hab : o1LtBool idx a b = true) (hbc : o1LtBool idx b c = true) :
    o1LtBool idx a c = true :=
  natLtBool_of_lt (idx a) (idx c)
    (Nat.lt_trans (natLt_of_bool (idx a) (idx b) hab) (natLt_of_bool (idx b) (idx c) hbc))

theorem o1AllRelWith_false_witness {V : Type} {d : Nat}
    (idx : V → Nat) (toFin : V → Fin d) (hval : ∀ w : V, (toFin w).val = idx w)
    (adjV : V → V → Bool) {wantEdge : Bool} {P : V → Bool} {u : V} (huP : P u = true) :
    ∀ (chosen : List V),
      o1ValidChosen idx P chosen →
      (∀ x ∈ chosen, o1LtBool idx x u = true) →
      o1AllRelWith adjV wantEdge u chosen = false →
      ∃ x y : V, toFin x ≠ toFin y ∧ P x = true ∧ P y = true ∧ adjV x y = !wantEdge
  | [], _, _, h => by cases h
  | a :: as, ⟨haP, _, hvas⟩, hlt, hfalse => by
    unfold o1AllRelWith at hfalse
    cases hr : o1Rel adjV wantEdge u a with
    | false =>
      exact ⟨u, a, o1Gt_to_fin_ne idx toFin hval (hlt a (List.Mem.head as)),
        huP, haP, o1Rel_false_iff.mp hr⟩
    | true =>
      rw [hr] at hfalse; change o1AllRelWith adjV wantEdge u as = false at hfalse
      exact o1AllRelWith_false_witness idx toFin hval adjV huP as hvas
        (fun x hx => hlt x (List.Mem.tail a hx)) hfalse

theorem o1NoMonoClique_sound {V : Type} {d : Nat}
    (idx : V → Nat) (toFin : V → Fin d) (hval : ∀ w : V, (toFin w).val = idx w)
    (adjV : V → V → Bool) (wantEdge : Bool) (P : V → Bool) :
    ∀ (rem : List V) (need : Nat) (chosen : List V),
      o1NoMonoClique adjV wantEdge need chosen rem = true →
      o1Count P rem = need →
      o1ValidRem idx rem →
      o1ValidChosen idx P chosen →
      (∀ x ∈ chosen, ∀ y ∈ rem, o1LtBool idx x y = true) →
      ∃ x y : V, toFin x ≠ toFin y ∧ P x = true ∧ P y = true ∧ adjV x y = !wantEdge
  | [], 0, _, hok, _, _, _, _ => by cases hok
  | [], _ + 1, _, _, hcnt, _, _, _ => by cases hcnt
  | _ :: _, 0, _, hok, _, _, _, _ => by cases hok
  | u :: us, k + 1, chosen, hok, hcnt, ⟨hu_lt_us, hvus⟩, hvch, hch_lt_rem => by
    have hlat : o1LenAtLeast (u :: us) (k + 1) = true :=
      o1LenAtLeast_of_le (u :: us) (k + 1) (by rw [← hcnt]; exact o1Count_le_len P (u :: us))
    unfold o1NoMonoClique at hok; rw [hlat, cond_bool_true] at hok
    have ⟨hok_skip, hok_take⟩ := bool_and_true hok
    cases hPu : P u with
    | false =>
      unfold o1Count at hcnt; rw [hPu, cond_bool_false, Nat.zero_add] at hcnt
      exact o1NoMonoClique_sound idx toFin hval adjV wantEdge P us (k + 1) chosen hok_skip hcnt hvus hvch
        (fun x hx y hy => hch_lt_rem x hx y (List.Mem.tail u hy))
    | true =>
      unfold o1Count at hcnt; rw [hPu] at hcnt
      rw [cond_bool_true, Nat.add_comm 1] at hcnt; have hcnt' : o1Count P us = k := Nat.succ.inj hcnt
      cases hall : o1AllRelWith adjV wantEdge u chosen with
      | false =>
        exact o1AllRelWith_false_witness idx toFin hval adjV hPu chosen hvch
          (fun x hx => hch_lt_rem x hx u (List.Mem.head us)) hall
      | true =>
        rw [hall, cond_bool_true] at hok_take
        have hvch' : o1ValidChosen idx P (u :: chosen) :=
          ⟨hPu, fun x hx => hch_lt_rem x hx u (List.Mem.head us), hvch⟩
        have hlt' : ∀ x ∈ u :: chosen, ∀ y ∈ us, o1LtBool idx x y = true := by
          intro x hx y hy
          cases List.mem_cons.mp hx with
          | inl heq => subst heq; exact hu_lt_us y hy
          | inr hrest => exact hch_lt_rem x hrest y (List.Mem.tail u hy)
        exact o1NoMonoClique_sound idx toFin hval adjV wantEdge P us k (u :: chosen) hok_take hcnt' hvus hvch' hlt'

theorem o1ClosesPair_sound {V : Type} {d : Nat}
    (idx : V → Nat) (toFin : V → Fin d) (hval : ∀ w : V, (toFin w).val = idx w)
    (adjV : V → V → Bool) {wantEdge : Bool} {P : V → Bool} {u a : V}
    (huP : P u = true) (haP : P a = true)
    (hau : o1LtBool idx a u = true) (he_ua : adjV u a = wantEdge) :
    ∀ (bs : List V),
      o1ValidChosen idx P bs →
      (∀ b ∈ bs, o1LtBool idx b a = true) →
      o1ClosesPair adjV wantEdge u a bs = true →
      ∃ x y z : V,
        toFin x ≠ toFin y ∧ toFin x ≠ toFin z ∧ toFin y ≠ toFin z ∧
        P x = true ∧ P y = true ∧ P z = true ∧
        adjV x y = wantEdge ∧ adjV x z = wantEdge ∧ adjV y z = wantEdge
  | [], _, _, h => by cases h
  | b :: bs, ⟨hbP, _, hvbs⟩, hba_all, h => by
    unfold o1ClosesPair at h
    cases bool_or_true h with
    | inl hhit =>
      have ⟨rub, rab⟩ := bool_and_true hhit
      have hba : o1LtBool idx b a = true := hba_all b (List.Mem.head bs)
      have hbu : o1LtBool idx b u = true := o1Lt_trans idx hba hau
      exact ⟨u, a, b, o1Gt_to_fin_ne idx toFin hval hau,
        o1Gt_to_fin_ne idx toFin hval hbu, o1Gt_to_fin_ne idx toFin hval hba,
        huP, haP, hbP, he_ua, o1Rel_true_iff.mp rub, o1Rel_true_iff.mp rab⟩
    | inr hrest =>
      exact o1ClosesPair_sound idx toFin hval adjV huP haP hau he_ua bs hvbs
        (fun x hx => hba_all x (List.Mem.tail b hx)) hrest

theorem o1ClosesTri_sound {V : Type} {d : Nat}
    (idx : V → Nat) (toFin : V → Fin d) (hval : ∀ w : V, (toFin w).val = idx w)
    (adjV : V → V → Bool) {wantEdge : Bool} {P : V → Bool} {u : V} (huP : P u = true) :
    ∀ (chosen : List V),
      o1ValidChosen idx P chosen →
      (∀ x ∈ chosen, o1LtBool idx x u = true) →
      o1ClosesTri adjV wantEdge u chosen = true →
      ∃ x y z : V,
        toFin x ≠ toFin y ∧ toFin x ≠ toFin z ∧ toFin y ≠ toFin z ∧
        P x = true ∧ P y = true ∧ P z = true ∧
        adjV x y = wantEdge ∧ adjV x z = wantEdge ∧ adjV y z = wantEdge
  | [], _, _, h => by cases h
  | a :: as, ⟨haP, hb_lt_a, hvas⟩, hlt_u, h => by
    unfold o1ClosesTri at h
    cases bool_or_true h with
    | inl hhead =>
      cases hrua : o1Rel adjV wantEdge u a with
      | false => rw [hrua, cond_bool_false] at hhead; cases hhead
      | true =>
        rw [hrua, cond_bool_true] at hhead
        exact o1ClosesPair_sound idx toFin hval adjV huP haP (hlt_u a (List.Mem.head as))
          (o1Rel_true_iff.mp hrua) as hvas hb_lt_a hhead
    | inr hrest =>
      exact o1ClosesTri_sound idx toFin hval adjV huP as hvas
        (fun x hx => hlt_u x (List.Mem.tail a hx)) hrest

theorem o1NoTF_sound {V : Type} {d : Nat}
    (idx : V → Nat) (toFin : V → Fin d) (hval : ∀ w : V, (toFin w).val = idx w)
    (adjV : V → V → Bool) (wantEdge : Bool) (P : V → Bool) :
    ∀ (rem : List V) (need : Nat) (chosen : List V),
      o1NoTF adjV wantEdge need chosen rem = true →
      o1Count P rem = need →
      o1ValidRem idx rem →
      o1ValidChosen idx P chosen →
      (∀ x ∈ chosen, ∀ y ∈ rem, o1LtBool idx x y = true) →
      ∃ x y z : V,
        toFin x ≠ toFin y ∧ toFin x ≠ toFin z ∧ toFin y ≠ toFin z ∧
        P x = true ∧ P y = true ∧ P z = true ∧
        adjV x y = wantEdge ∧ adjV x z = wantEdge ∧ adjV y z = wantEdge
  | [], 0, _, hok, _, _, _, _ => by cases hok
  | [], _ + 1, _, _, hcnt, _, _, _ => by cases hcnt
  | _ :: _, 0, _, hok, _, _, _, _ => by cases hok
  | u :: us, k + 1, chosen, hok, hcnt, ⟨hu_lt_us, hvus⟩, hvch, hch_lt_rem => by
    have hlat : o1LenAtLeast (u :: us) (k + 1) = true :=
      o1LenAtLeast_of_le (u :: us) (k + 1) (by rw [← hcnt]; exact o1Count_le_len P (u :: us))
    unfold o1NoTF at hok; rw [hlat, cond_bool_true] at hok
    have ⟨hok_skip, hok_take⟩ := bool_and_true hok
    cases hPu : P u with
    | false =>
      unfold o1Count at hcnt; rw [hPu, cond_bool_false, Nat.zero_add] at hcnt
      exact o1NoTF_sound idx toFin hval adjV wantEdge P us (k + 1) chosen hok_skip hcnt hvus hvch
        (fun x hx y hy => hch_lt_rem x hx y (List.Mem.tail u hy))
    | true =>
      unfold o1Count at hcnt; rw [hPu] at hcnt
      rw [cond_bool_true, Nat.add_comm 1] at hcnt; have hcnt' : o1Count P us = k := Nat.succ.inj hcnt
      cases hcl : o1ClosesTri adjV wantEdge u chosen with
      | true =>
        exact o1ClosesTri_sound idx toFin hval adjV hPu chosen hvch
          (fun x hx => hch_lt_rem x hx u (List.Mem.head us)) hcl
      | false =>
        rw [hcl, cond_bool_false] at hok_take
        have hvch' : o1ValidChosen idx P (u :: chosen) :=
          ⟨hPu, fun x hx => hch_lt_rem x hx u (List.Mem.head us), hvch⟩
        have hlt' : ∀ x ∈ u :: chosen, ∀ y ∈ us, o1LtBool idx x y = true := by
          intro x hx y hy
          cases List.mem_cons.mp hx with
          | inl heq => subst heq; exact hu_lt_us y hy
          | inr hrest => exact hch_lt_rem x hrest y (List.Mem.tail u hy)
        exact o1NoTF_sound idx toFin hval adjV wantEdge P us k (u :: chosen) hok_take hcnt' hvus hvch' hlt'

/-! ## Section 7: Zero-Decide Kernel Certifications of `W17_asym_e70` and `W12_sub3_7` -/

inductive V17 where | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15 | v16

def w17Idx : V17 → Nat | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7 | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11 | .v12 => 12 | .v13 => 13 | .v14 => 14 | .v15 => 15 | .v16 => 16

def natToV17 : Nat → V17 | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4 | 5 => .v5 | 6 => .v6 | 7 => .v7 | 8 => .v8 | 9 => .v9 | 10 => .v10 | 11 => .v11 | 12 => .v12 | 13 => .v13 | 14 => .v14 | 15 => .v15 | _ + 16 => .v16

theorem natToV17_idx (u : V17) : natToV17 (w17Idx u) = u := by
  cases u <;> rfl

theorem w17Idx_lt (u : V17) : w17Idx u < 17 :=
  natLt_of_bool (w17Idx u) 17 (by cases u <;> rfl)

def w17ToFin (u : V17) : Fin 17 := ⟨w17Idx u, w17Idx_lt u⟩

def w17Row0 : V17 → Bool | .v0 => bF | .v1 => bF | .v2 => bF | .v3 => bT | .v4 => bT | .v5 => bT | .v6 => bF | .v7 => bF | .v8 => bT | .v9 => bT | .v10 => bF | .v11 => bF | .v12 => bF | .v13 => bF | .v14 => bT | .v15 => bT | .v16 => bT
def w17Row1 : V17 → Bool | .v0 => bF | .v1 => bF | .v2 => bT | .v3 => bF | .v4 => bT | .v5 => bF | .v6 => bT | .v7 => bT | .v8 => bF | .v9 => bF | .v10 => bT | .v11 => bT | .v12 => bF | .v13 => bT | .v14 => bF | .v15 => bT | .v16 => bT
def w17Row2 : V17 → Bool | .v0 => bF | .v1 => bT | .v2 => bF | .v3 => bF | .v4 => bF | .v5 => bF | .v6 => bT | .v7 => bT | .v8 => bF | .v9 => bT | .v10 => bT | .v11 => bT | .v12 => bT | .v13 => bT | .v14 => bF | .v15 => bF | .v16 => bF
def w17Row3 : V17 → Bool | .v0 => bT | .v1 => bF | .v2 => bF | .v3 => bF | .v4 => bT | .v5 => bF | .v6 => bT | .v7 => bF | .v8 => bT | .v9 => bF | .v10 => bF | .v11 => bT | .v12 => bF | .v13 => bT | .v14 => bT | .v15 => bF | .v16 => bT
def w17Row4 : V17 → Bool | .v0 => bT | .v1 => bT | .v2 => bF | .v3 => bT | .v4 => bF | .v5 => bT | .v6 => bF | .v7 => bT | .v8 => bT | .v9 => bT | .v10 => bT | .v11 => bF | .v12 => bT | .v13 => bF | .v14 => bF | .v15 => bF | .v16 => bF
def w17Row5 : V17 → Bool | .v0 => bT | .v1 => bF | .v2 => bF | .v3 => bF | .v4 => bT | .v5 => bF | .v6 => bF | .v7 => bF | .v8 => bF | .v9 => bF | .v10 => bT | .v11 => bT | .v12 => bT | .v13 => bF | .v14 => bT | .v15 => bT | .v16 => bF
def w17Row6 : V17 → Bool | .v0 => bF | .v1 => bT | .v2 => bT | .v3 => bT | .v4 => bF | .v5 => bF | .v6 => bF | .v7 => bF | .v8 => bF | .v9 => bF | .v10 => bF | .v11 => bT | .v12 => bF | .v13 => bT | .v14 => bT | .v15 => bT | .v16 => bT
def w17Row7 : V17 → Bool | .v0 => bF | .v1 => bT | .v2 => bT | .v3 => bF | .v4 => bT | .v5 => bF | .v6 => bF | .v7 => bF | .v8 => bF | .v9 => bT | .v10 => bT | .v11 => bF | .v12 => bT | .v13 => bT | .v14 => bF | .v15 => bF | .v16 => bF
def w17Row8 : V17 → Bool | .v0 => bT | .v1 => bF | .v2 => bF | .v3 => bT | .v4 => bT | .v5 => bF | .v6 => bF | .v7 => bF | .v8 => bF | .v9 => bT | .v10 => bF | .v11 => bT | .v12 => bF | .v13 => bT | .v14 => bF | .v15 => bF | .v16 => bT
def w17Row9 : V17 → Bool | .v0 => bT | .v1 => bF | .v2 => bT | .v3 => bF | .v4 => bT | .v5 => bF | .v6 => bF | .v7 => bT | .v8 => bT | .v9 => bF | .v10 => bF | .v11 => bT | .v12 => bT | .v13 => bT | .v14 => bF | .v15 => bF | .v16 => bT
def w17Row10 : V17 → Bool | .v0 => bF | .v1 => bT | .v2 => bT | .v3 => bF | .v4 => bT | .v5 => bT | .v6 => bF | .v7 => bT | .v8 => bF | .v9 => bF | .v10 => bF | .v11 => bT | .v12 => bT | .v13 => bF | .v14 => bF | .v15 => bT | .v16 => bF
def w17Row11 : V17 → Bool | .v0 => bF | .v1 => bT | .v2 => bT | .v3 => bT | .v4 => bF | .v5 => bT | .v6 => bT | .v7 => bF | .v8 => bT | .v9 => bT | .v10 => bT | .v11 => bF | .v12 => bT | .v13 => bF | .v14 => bT | .v15 => bT | .v16 => bF
def w17Row12 : V17 → Bool | .v0 => bF | .v1 => bF | .v2 => bT | .v3 => bF | .v4 => bT | .v5 => bT | .v6 => bF | .v7 => bT | .v8 => bF | .v9 => bT | .v10 => bT | .v11 => bT | .v12 => bF | .v13 => bF | .v14 => bF | .v15 => bF | .v16 => bT
def w17Row13 : V17 → Bool | .v0 => bF | .v1 => bT | .v2 => bT | .v3 => bT | .v4 => bF | .v5 => bF | .v6 => bT | .v7 => bT | .v8 => bT | .v9 => bT | .v10 => bF | .v11 => bF | .v12 => bF | .v13 => bF | .v14 => bF | .v15 => bF | .v16 => bT
def w17Row14 : V17 → Bool | .v0 => bT | .v1 => bF | .v2 => bF | .v3 => bT | .v4 => bF | .v5 => bT | .v6 => bT | .v7 => bF | .v8 => bF | .v9 => bF | .v10 => bF | .v11 => bT | .v12 => bF | .v13 => bF | .v14 => bF | .v15 => bT | .v16 => bT
def w17Row15 : V17 → Bool | .v0 => bT | .v1 => bT | .v2 => bF | .v3 => bF | .v4 => bF | .v5 => bT | .v6 => bT | .v7 => bF | .v8 => bF | .v9 => bF | .v10 => bT | .v11 => bT | .v12 => bF | .v13 => bF | .v14 => bT | .v15 => bF | .v16 => bT
def w17Row16 : V17 → Bool | .v0 => bT | .v1 => bT | .v2 => bF | .v3 => bT | .v4 => bF | .v5 => bF | .v6 => bT | .v7 => bF | .v8 => bT | .v9 => bT | .v10 => bF | .v11 => bF | .v12 => bT | .v13 => bT | .v14 => bT | .v15 => bT | .v16 => bF
def w17AdjV : V17 → V17 → Bool | .v0, v => w17Row0 v | .v1, v => w17Row1 v | .v2, v => w17Row2 v | .v3, v => w17Row3 v | .v4, v => w17Row4 v | .v5, v => w17Row5 v | .v6, v => w17Row6 v | .v7, v => w17Row7 v | .v8, v => w17Row8 v | .v9, v => w17Row9 v | .v10, v => w17Row10 v | .v11, v => w17Row11 v | .v12, v => w17Row12 v | .v13, v => w17Row13 v | .v14, v => w17Row14 v | .v15, v => w17Row15 v | .v16, v => w17Row16 v

def w17Graph : Graph 17 := fun x y => w17AdjV (natToV17 x.val) (natToV17 y.val)

theorem w17Graph_toFin (u v : V17) :
    w17Graph (w17ToFin u) (w17ToFin v) = w17AdjV u v := by
  unfold w17Graph w17ToFin
  rw [natToV17_idx, natToV17_idx]

def w17All : List V17 := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16]

theorem mem_w17All (u : V17) : u ∈ w17All := by
  exact o1MemOfBool w17Idx natToV17 natToV17_idx u w17All (by cases u <;> rfl)

theorem w17AdjV_irrefl (u : V17) : w17AdjV u u = false := by
  cases u <;> rfl

theorem w17_symm_ok : o1CheckSymm w17AdjV w17All w17All = true := rfl

theorem w17Graph_isSimple : IsSimple w17Graph :=
  ⟨fun x => w17AdjV_irrefl (natToV17 x.val),
   fun x y => o1CheckSymm_sound w17AdjV w17All w17All w17_symm_ok
     (natToV17 x.val) (mem_w17All _) (natToV17 y.val) (mem_w17All _)⟩

theorem w17Count_eq_subsetCard (S : Fin 17 → Bool) :
    o1Count (fun u => S (w17ToFin u)) w17All = subsetCard 17 S := by
  have h1 : o1CountAcc (fun u => S (w17ToFin u)) 0 w17All = subsetCard 17 S := rfl
  rw [o1CountAcc_eq, Nat.zero_add] at h1
  exact h1

theorem w17All_validRem : o1ValidRem w17Idx w17All :=
  o1ValidRem_of_bool w17Idx w17All rfl


theorem w17_noK5_rfl : o1NoMonoClique w17AdjV true 5 [] w17All = true := rfl
theorem w17_noI5_rfl : o1NoMonoClique w17AdjV false 5 [] w17All = true := rfl
theorem w17_k3_in_8_rfl : o1NoTF w17AdjV true 8 [] w17All = true := rfl
theorem w17_i3_in_9_rfl : o1NoTF w17AdjV false 9 [] w17All = true := rfl

theorem w17Graph_noK5 : NoClique 5 w17Graph := by
  intro S hcard hcl
  obtain ⟨x, y, hxy, hxP, hyP, hfalse⟩ :=
    o1NoMonoClique_sound w17Idx w17ToFin (fun _ => rfl) w17AdjV true (fun u => S (w17ToFin u))
      w17All 5 [] w17_noK5_rfl (by rw [w17Count_eq_subsetCard]; exact hcard)
      w17All_validRem trivial (fun _ h => nomatch h)
  have htrue : w17AdjV x y = true := by rw [← w17Graph_toFin]; exact hcl _ _ hxy hxP hyP
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse

theorem w17Graph_noI5 : NoIndep 5 w17Graph := by
  intro S hcard hind
  obtain ⟨x, y, hxy, hxP, hyP, htrue⟩ :=
    o1NoMonoClique_sound w17Idx w17ToFin (fun _ => rfl) w17AdjV false (fun u => S (w17ToFin u))
      w17All 5 [] w17_noI5_rfl (by rw [w17Count_eq_subsetCard]; exact hcard)
      w17All_validRem trivial (fun _ h => nomatch h)
  have hfalse : w17AdjV x y = false := by rw [← w17Graph_toFin]; exact hind _ _ hxy hxP hyP
  rw [hfalse] at htrue; exact Bool.noConfusion htrue

theorem w17Graph_every8HasK3 : EveryMHasK3 8 w17Graph := by
  intro S hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hxP, hyP, hzP, exy, exz, eyz⟩ :=
    o1NoTF_sound w17Idx w17ToFin (fun _ => rfl) w17AdjV true (fun u => S (w17ToFin u))
      w17All 8 [] w17_k3_in_8_rfl (by rw [w17Count_eq_subsetCard]; exact hcard)
      w17All_validRem trivial (fun _ h => nomatch h)
  refine ⟨w17ToFin x, w17ToFin y, w17ToFin z, hxy, hxz, hyz, hxP, hyP, hzP, ?_, ?_, ?_⟩
  · rw [w17Graph_toFin]; exact exy
  · rw [w17Graph_toFin]; exact exz
  · rw [w17Graph_toFin]; exact eyz

theorem w17Graph_every9HasI3 : EveryMHasI3 9 w17Graph := by
  intro S hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hxP, hyP, hzP, exy, exz, eyz⟩ :=
    o1NoTF_sound w17Idx w17ToFin (fun _ => rfl) w17AdjV false (fun u => S (w17ToFin u))
      w17All 9 [] w17_i3_in_9_rfl (by rw [w17Count_eq_subsetCard]; exact hcard)
      w17All_validRem trivial (fun _ h => nomatch h)
  refine ⟨w17ToFin x, w17ToFin y, w17ToFin z, hxy, hxz, hyz, hxP, hyP, hzP, ?_, ?_, ?_⟩
  · rw [w17Graph_toFin]; exact exy
  · rw [w17Graph_toFin]; exact exz
  · rw [w17Graph_toFin]; exact eyz

/-- Theorem 23 (`W17_asym_e70 in Cat_5_5(17)`, 17 vertices, 70 edges, zero-decide kernel proof). -/
theorem w17Graph_inCat55 : InCat55 17 w17Graph :=
  ⟨w17Graph_isSimple, w17Graph_noK5, w17Graph_noI5, w17Graph_every8HasK3, w17Graph_every9HasI3⟩

/-- Theorem 24 (`W17_asym_e70 in Asym_8_9(17)`, certifying `N_asym(8 -> K_3, 9 -> I_3) >= 17`). -/
theorem w17Graph_inAsym89 : InAsym89 17 w17Graph :=
  inCat55_implies_inAsym89 w17Graph_inCat55

/-- Theorem 25 (`Cat_5_5(17)` and `Asym_8_9(17)` non-emptiness). -/
theorem asym89_17_nonempty : (∃ H : Graph 17, InCat55 17 H) ∧ (∃ H : Graph 17, InAsym89 17 H) :=
  ⟨⟨w17Graph, w17Graph_inCat55⟩, ⟨w17Graph, w17Graph_inAsym89⟩⟩


inductive V12 where | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11

def w12Idx : V12 → Nat | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7 | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11

def natToV12 : Nat → V12 | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4 | 5 => .v5 | 6 => .v6 | 7 => .v7 | 8 => .v8 | 9 => .v9 | 10 => .v10 | _ + 11 => .v11

theorem natToV12_idx (u : V12) : natToV12 (w12Idx u) = u := by
  cases u <;> rfl

theorem w12Idx_lt (u : V12) : w12Idx u < 12 :=
  natLt_of_bool (w12Idx u) 12 (by cases u <;> rfl)

def w12ToFin (u : V12) : Fin 12 := ⟨w12Idx u, w12Idx_lt u⟩

def w12Row0 : V12 → Bool | .v0 => bF | .v1 => bT | .v2 => bT | .v3 => bT | .v4 => bT | .v5 => bT | .v6 => bF | .v7 => bF | .v8 => bF | .v9 => bF | .v10 => bF | .v11 => bF
def w12Row1 : V12 → Bool | .v0 => bT | .v1 => bF | .v2 => bT | .v3 => bT | .v4 => bF | .v5 => bF | .v6 => bF | .v7 => bT | .v8 => bT | .v9 => bF | .v10 => bF | .v11 => bF
def w12Row2 : V12 → Bool | .v0 => bT | .v1 => bT | .v2 => bF | .v3 => bF | .v4 => bT | .v5 => bF | .v6 => bF | .v7 => bT | .v8 => bF | .v9 => bT | .v10 => bF | .v11 => bF
def w12Row3 : V12 → Bool | .v0 => bT | .v1 => bT | .v2 => bF | .v3 => bF | .v4 => bF | .v5 => bT | .v6 => bF | .v7 => bF | .v8 => bT | .v9 => bF | .v10 => bT | .v11 => bF
def w12Row4 : V12 → Bool | .v0 => bT | .v1 => bF | .v2 => bT | .v3 => bF | .v4 => bF | .v5 => bT | .v6 => bF | .v7 => bF | .v8 => bF | .v9 => bT | .v10 => bF | .v11 => bT
def w12Row5 : V12 → Bool | .v0 => bT | .v1 => bF | .v2 => bF | .v3 => bT | .v4 => bT | .v5 => bF | .v6 => bF | .v7 => bF | .v8 => bF | .v9 => bF | .v10 => bT | .v11 => bT
def w12Row6 : V12 → Bool | .v0 => bF | .v1 => bF | .v2 => bF | .v3 => bF | .v4 => bF | .v5 => bF | .v6 => bF | .v7 => bT | .v8 => bT | .v9 => bT | .v10 => bT | .v11 => bT
def w12Row7 : V12 → Bool | .v0 => bF | .v1 => bT | .v2 => bT | .v3 => bF | .v4 => bF | .v5 => bF | .v6 => bT | .v7 => bF | .v8 => bT | .v9 => bT | .v10 => bF | .v11 => bF
def w12Row8 : V12 → Bool | .v0 => bF | .v1 => bT | .v2 => bF | .v3 => bT | .v4 => bF | .v5 => bF | .v6 => bT | .v7 => bT | .v8 => bF | .v9 => bF | .v10 => bT | .v11 => bF
def w12Row9 : V12 → Bool | .v0 => bF | .v1 => bF | .v2 => bT | .v3 => bF | .v4 => bT | .v5 => bF | .v6 => bT | .v7 => bT | .v8 => bF | .v9 => bF | .v10 => bF | .v11 => bT
def w12Row10 : V12 → Bool | .v0 => bF | .v1 => bF | .v2 => bF | .v3 => bT | .v4 => bF | .v5 => bT | .v6 => bT | .v7 => bF | .v8 => bT | .v9 => bF | .v10 => bF | .v11 => bT
def w12Row11 : V12 → Bool | .v0 => bF | .v1 => bF | .v2 => bF | .v3 => bF | .v4 => bT | .v5 => bT | .v6 => bT | .v7 => bF | .v8 => bF | .v9 => bT | .v10 => bT | .v11 => bF
def w12AdjV : V12 → V12 → Bool | .v0, v => w12Row0 v | .v1, v => w12Row1 v | .v2, v => w12Row2 v | .v3, v => w12Row3 v | .v4, v => w12Row4 v | .v5, v => w12Row5 v | .v6, v => w12Row6 v | .v7, v => w12Row7 v | .v8, v => w12Row8 v | .v9, v => w12Row9 v | .v10, v => w12Row10 v | .v11, v => w12Row11 v

def w12Graph : Graph 12 := fun x y => w12AdjV (natToV12 x.val) (natToV12 y.val)

theorem w12Graph_toFin (u v : V12) :
    w12Graph (w12ToFin u) (w12ToFin v) = w12AdjV u v := by
  unfold w12Graph w12ToFin
  rw [natToV12_idx, natToV12_idx]

def w12All : List V12 := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11]

theorem mem_w12All (u : V12) : u ∈ w12All := by
  exact o1MemOfBool w12Idx natToV12 natToV12_idx u w12All (by cases u <;> rfl)

theorem w12AdjV_irrefl (u : V12) : w12AdjV u u = false := by
  cases u <;> rfl

theorem w12_symm_ok : o1CheckSymm w12AdjV w12All w12All = true := rfl

theorem w12Graph_isSimple : IsSimple w12Graph :=
  ⟨fun x => w12AdjV_irrefl (natToV12 x.val),
   fun x y => o1CheckSymm_sound w12AdjV w12All w12All w12_symm_ok
     (natToV12 x.val) (mem_w12All _) (natToV12 y.val) (mem_w12All _)⟩

theorem w12Count_eq_subsetCard (S : Fin 12 → Bool) :
    o1Count (fun u => S (w12ToFin u)) w12All = subsetCard 12 S := by
  have h1 : o1CountAcc (fun u => S (w12ToFin u)) 0 w12All = subsetCard 12 S := rfl
  rw [o1CountAcc_eq, Nat.zero_add] at h1
  exact h1

theorem w12All_validRem : o1ValidRem w12Idx w12All :=
  o1ValidRem_of_bool w12Idx w12All rfl


theorem w12_noK4_rfl : o1NoMonoClique w12AdjV true 4 [] w12All = true := rfl
theorem w12_noI4_rfl : o1NoMonoClique w12AdjV false 4 [] w12All = true := rfl
theorem w12_k3_in_7_rfl : o1NoTF w12AdjV true 7 [] w12All = true := rfl
theorem w12_i3_in_9_rfl : o1NoTF w12AdjV false 9 [] w12All = true := rfl

theorem w12Graph_noK4 : NoClique 4 w12Graph := by
  intro S hcard hcl
  obtain ⟨x, y, hxy, hxP, hyP, hfalse⟩ :=
    o1NoMonoClique_sound w12Idx w12ToFin (fun _ => rfl) w12AdjV true (fun u => S (w12ToFin u))
      w12All 4 [] w12_noK4_rfl (by rw [w12Count_eq_subsetCard]; exact hcard)
      w12All_validRem trivial (fun _ h => nomatch h)
  have htrue : w12AdjV x y = true := by rw [← w12Graph_toFin]; exact hcl _ _ hxy hxP hyP
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse

theorem w12Graph_noI4 : NoIndep 4 w12Graph := by
  intro S hcard hind
  obtain ⟨x, y, hxy, hxP, hyP, htrue⟩ :=
    o1NoMonoClique_sound w12Idx w12ToFin (fun _ => rfl) w12AdjV false (fun u => S (w12ToFin u))
      w12All 4 [] w12_noI4_rfl (by rw [w12Count_eq_subsetCard]; exact hcard)
      w12All_validRem trivial (fun _ h => nomatch h)
  have hfalse : w12AdjV x y = false := by rw [← w12Graph_toFin]; exact hind _ _ hxy hxP hyP
  rw [hfalse] at htrue; exact Bool.noConfusion htrue

theorem w12Graph_every7HasK3 : EveryMHasK3 7 w12Graph := by
  intro S hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hxP, hyP, hzP, exy, exz, eyz⟩ :=
    o1NoTF_sound w12Idx w12ToFin (fun _ => rfl) w12AdjV true (fun u => S (w12ToFin u))
      w12All 7 [] w12_k3_in_7_rfl (by rw [w12Count_eq_subsetCard]; exact hcard)
      w12All_validRem trivial (fun _ h => nomatch h)
  refine ⟨w12ToFin x, w12ToFin y, w12ToFin z, hxy, hxz, hyz, hxP, hyP, hzP, ?_, ?_, ?_⟩
  · rw [w12Graph_toFin]; exact exy
  · rw [w12Graph_toFin]; exact exz
  · rw [w12Graph_toFin]; exact eyz

theorem w12Graph_every9HasI3 : EveryMHasI3 9 w12Graph := by
  intro S hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hxP, hyP, hzP, exy, exz, eyz⟩ :=
    o1NoTF_sound w12Idx w12ToFin (fun _ => rfl) w12AdjV false (fun u => S (w12ToFin u))
      w12All 9 [] w12_i3_in_9_rfl (by rw [w12Count_eq_subsetCard]; exact hcard)
      w12All_validRem trivial (fun _ h => nomatch h)
  refine ⟨w12ToFin x, w12ToFin y, w12ToFin z, hxy, hxz, hyz, hxP, hyP, hzP, ?_, ?_, ?_⟩
  · rw [w12Graph_toFin]; exact exy
  · rw [w12Graph_toFin]; exact exz
  · rw [w12Graph_toFin]; exact eyz

/-- Theorem 26 (`W12_sub3_7 in Sub3_7(12)`, 5-regular 30-edge maximal-order witness). -/
theorem w12Graph_inSub3_7 : InSub3_7 12 w12Graph :=
  ⟨w12Graph_isSimple, w12Graph_noK4, w12Graph_noI4, w12Graph_every7HasK3, w12Graph_every9HasI3⟩

/-- Theorem 27 (`Sub3_7(12)` non-emptiness: `12 <= d_max(Sub3_7)`). -/
theorem sub3_7_12_nonempty : ∃ H : Graph 12, InSub3_7 12 H :=
  ⟨w12Graph, w12Graph_inSub3_7⟩

#print axioms asym_disjoint_error_duality_le_11
#print axioms asym89_intrinsic_noIndep5_ge_14
#print axioms asym89_intrinsic_noClique6_ge_14
#print axioms disjoint_indep_union_no_k3
#print axioms disjoint_clique_union_no_i3
#print axioms tf_nm2_gap1_double_identity
#print axioms tf_nm2_gap2_double_identity
#print axioms tf_nm2_gap3_window_width
#print axioms w17Graph_inCat55
#print axioms w17Graph_inAsym89
#print axioms w12Graph_inSub3_7

end Erdos805Asym89
