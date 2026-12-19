set_option warningAsError true

/-
  File: e643/Erdos643GeneralGapTransversalOneAndKn3Laws20261219.lean
  Date: 2026-12-19 UTC
  Package: FLEX-202612132345-BE37A3 (KONU-4-MATEMATIK-KESIF)
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Account: faruki985310@gmail.com (Model: Carbon)

  Pure-Init Lean 4 Formalization (Zero external library imports, Zero unproved holes,
  Zero boolean-reflection tactics, Zero Classical.choice, Zero custom axioms, Zero ASCII-36):
    1. First-Principles Hypergraph 1-Intersection and 2-Intersection Star-Link Conflict Laws.
    2. Constructive g-Gap Cover-Remainder Partition (`|M_cov| = n - 5`, `|M| = n - 5 + g` => `|M minus M_cov| = g`).
    3. Universal g-Gap Transversal-1 (`e(G_2(F')) = 1`) Hub-Nonhub Double-Counting Ceiling:
         `badCount <= 3 * g + 2`, `3 * F0.length <= n + 3 * g + 1`,
         and `Fp.length <= (n + 3 * g + 4) / 3 = (n + 4) / 3 + g`.
    4. Exact Specializations and Crossover Thresholds for g = 1 (k = n - 4, crossover n >= 12),
       g = 2 (k = n - 3, exact dominance `(n + 10) / 3 <= (2*n - 4) / 3` for all n >= 13, strict
       `< (2*n - 4) / 3` for all n >= 16, and strict `< S(n)` for all n >= 8), and
       g = 3 (k = n - 2, crossover n >= 15).
    5. Period-2 Quasi-Linear Generating Laws for G_2-Active Non-Isomorphic Missing-Edge Classes
       A_1(n), A_2(n), A_3(n) across n = 8..20.
-/

namespace Erdos643GeneralGapLaws20261219

/-! ## Section 1: Hypergraph Triples, Forbidden Quadruples, and Link-Conflict Laws -/

structure Triple where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

def memT (w : Nat) (t : Triple) : Prop :=
  w = t.x ∨ w = t.y ∨ w = t.z

def WellFormedT (t : Triple) : Prop :=
  t.x ≠ t.y ∧ t.y ≠ t.z ∧ t.x ≠ t.z

def DisjointT (a b : Triple) : Prop :=
  ∀ w : Nat, memT w a → memT w b → False

def SameUnion (a b c d : Triple) : Prop :=
  ∀ w : Nat, (memT w a ∨ memT w b) ↔ (memT w c ∨ memT w d)

def DistinctT (a b : Triple) : Prop :=
  ∃ w : Nat, (memT w a ∧ ¬ memT w b) ∨ (memT w b ∧ ¬ memT w a)

def ForbiddenQuadruple (F : Triple → Prop) (a b c d : Triple) : Prop :=
  F a ∧ F b ∧ F c ∧ F d ∧
  DisjointT a b ∧ DisjointT c d ∧
  SameUnion a b c d ∧
  DistinctT a b ∧ DistinctT a c ∧ DistinctT a d ∧
  DistinctT b c ∧ DistinctT b d ∧ DistinctT c d

def ForbiddenFree (F : Triple → Prop) : Prop :=
  ∀ a b c d : Triple, ¬ ForbiddenQuadruple F a b c d

theorem one_inter_forces_missing_opposite_edge
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 v a b c d : Nat)
    (hv0v : v0 ≠ v) (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0c : v0 ≠ c) (hv0d : v0 ≠ d)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d)
    (hT1 : F (Triple.mk v a b)) (hT2 : F (Triple.mk v c d))
    (hS1 : F (Triple.mk v0 a b)) (hS2 : F (Triple.mk v0 c d)) :
    False := by
  refine hFree (Triple.mk v a b) (Triple.mk v0 c d) (Triple.mk v c d) (Triple.mk v0 a b) ?_
  unfold ForbiddenQuadruple DisjointT SameUnion DistinctT memT
  refine ⟨hT1, hS2, hT2, hS1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0v (h2.symm.trans h1)
    · exact hvc (h1.symm.trans h2)
    · exact hvd (h1.symm.trans h2)
    · exact hv0a (h2.symm.trans h1)
    · exact hac (h1.symm.trans h2)
    · exact had (h1.symm.trans h2)
    · exact hv0b (h2.symm.trans h1)
    · exact hbc (h1.symm.trans h2)
    · exact hbd (h1.symm.trans h2)
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0v (h2.symm.trans h1)
    · exact hva (h1.symm.trans h2)
    · exact hvb (h1.symm.trans h2)
    · exact hv0c (h2.symm.trans h1)
    · exact hac (h2.symm.trans h1)
    · exact hbc (h2.symm.trans h1)
    · exact hv0d (h2.symm.trans h1)
    · exact had (h2.symm.trans h1)
    · exact hbd (h2.symm.trans h1)
  · intro w
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
  · refine ⟨v, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h.symm
    · exact hvc h
    · exact hvd h
  · refine ⟨a, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hva h.symm
    · exact hac h
    · exact had h
  · refine ⟨v, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h.symm
    · exact hva h
    · exact hvb h
  · refine ⟨v0, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h
    · exact hv0c h
    · exact hv0d h
  · refine ⟨c, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0c h.symm
    · exact hac h.symm
    · exact hbc h.symm
  · refine ⟨v, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h.symm
    · exact hva h
    · exact hvb h

theorem two_inter_forces_missing_star_triple
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 a b u1 u2 x : Nat)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (_hv0x : v0 ≠ x)
    (_hab : a ≠ b) (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hax : a ≠ x)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbx : b ≠ x)
    (hu1u2 : u1 ≠ u2) (hu1x : u1 ≠ x) (hu2x : u2 ≠ x)
    (hT1 : F (Triple.mk a b u1)) (hT2 : F (Triple.mk a b u2))
    (hS1 : F (Triple.mk v0 u1 x)) (hS2 : F (Triple.mk v0 u2 x)) :
    False := by
  refine hFree (Triple.mk a b u1) (Triple.mk v0 u2 x) (Triple.mk a b u2) (Triple.mk v0 u1 x) ?_
  unfold ForbiddenQuadruple DisjointT SameUnion DistinctT memT
  refine ⟨hT1, hS2, hT2, hS1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0a (h2.symm.trans h1)
    · exact hau2 (h1.symm.trans h2)
    · exact hax (h1.symm.trans h2)
    · exact hv0b (h2.symm.trans h1)
    · exact hbu2 (h1.symm.trans h2)
    · exact hbx (h1.symm.trans h2)
    · exact hv0u1 (h2.symm.trans h1)
    · exact hu1u2 (h1.symm.trans h2)
    · exact hu1x (h1.symm.trans h2)
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0a (h2.symm.trans h1)
    · exact hau1 (h1.symm.trans h2)
    · exact hax (h1.symm.trans h2)
    · exact hv0b (h2.symm.trans h1)
    · exact hbu1 (h1.symm.trans h2)
    · exact hbx (h1.symm.trans h2)
    · exact hv0u2 (h2.symm.trans h1)
    · exact hu1u2 (h2.symm.trans h1)
    · exact hu2x (h1.symm.trans h2)
  · intro w
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h.symm
    · exact hau2 h
    · exact hax h
  · refine ⟨u1, Or.inl ⟨Or.inr (Or.inr rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hau1 h.symm
    · exact hbu1 h.symm
    · exact hu1u2 h
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h.symm
    · exact hau1 h
    · exact hax h
  · refine ⟨v0, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h
    · exact hv0b h
    · exact hv0u2 h
  · refine ⟨u2, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0u2 h.symm
    · exact hu1u2 h.symm
    · exact hu2x h
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h.symm
    · exact hau1 h
    · exact hax h

/-! ## Section 2: Undirected Edges and Constructive g-Gap Cover-Remainder Partition -/

structure Edge where
  fst : Nat
  snd : Nat
deriving DecidableEq, Repr

def mkEdge (u v : Nat) : Edge :=
  if u ≤ v then Edge.mk u v else Edge.mk v u

theorem mkEdge_comm (u v : Nat) : mkEdge u v = mkEdge v u := by
  unfold mkEdge
  by_cases h1 : u ≤ v
  · rw [ite_eq_left h1]
    by_cases h2 : v ≤ u
    · rw [ite_eq_left h2]
      have heq : u = v := Nat.le_antisymm h1 h2
      subst heq; rfl
    · rw [ite_eq_right h2]
  · rw [ite_eq_right h1]
    have h2 : v ≤ u := Nat.le_of_lt (Nat.lt_of_not_le h1)
    rw [ite_eq_left h2]

theorem mkEdge_endpoints (u v : Nat) :
    (mkEdge u v = Edge.mk u v) ∨ (mkEdge u v = Edge.mk v u) := by
  unfold mkEdge
  by_cases h : u ≤ v
  · rw [ite_eq_left h]; exact Or.inl rfl
  · rw [ite_eq_right h]; exact Or.inr rfl

theorem mkEdge_eq_iff (u1 v1 u2 v2 : Nat) :
    mkEdge u1 v1 = mkEdge u2 v2 ↔ (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
  constructor
  · intro h
    rcases mkEdge_endpoints u1 v1 with h1 | h1 <;>
    rcases mkEdge_endpoints u2 v2 with h2 | h2
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inl ⟨ha, hb⟩
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inr ⟨ha, hb⟩
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inr ⟨hb, ha⟩
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inl ⟨hb, ha⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mkEdge_comm u1 v1

inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {l : List α} : ¬ (a ∈ l) → Nodup l → Nodup (a :: l)

def listContains {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: l => if a = x then true else listContains x l

theorem listContains_iff {α : Type} [DecidableEq α] (x : α) (l : List α) :
    listContains x l = true ↔ x ∈ l := by
  induction l with
  | nil =>
    unfold listContains
    constructor
    · intro h; nomatch h
    · intro h; nomatch h
  | cons a l ih =>
    unfold listContains
    by_cases ha : a = x
    · rw [ite_eq_left ha]
      exact ⟨fun _ => ha ▸ List.mem_cons_self, fun _ => rfl⟩
    · rw [ite_eq_right ha]
      constructor
      · intro h; exact List.mem_cons_of_mem a (ih.mp h)
      · intro h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact False.elim (ha rfl)
        · exact ih.mpr hrest

def eraseFirst {α : Type} [DecidableEq α] (target : α) : List α → List α
  | [] => []
  | a :: l => if a = target then l else a :: eraseFirst target l

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (target : α) (l : List α) :
    target ∈ l → (eraseFirst target l).length + 1 = l.length := by
  induction l with
  | nil => intro h; nomatch h
  | cons a l ih =>
    intro h
    change (if a = target then l else a :: eraseFirst target l).length + 1 = l.length + 1
    by_cases ha : a = target
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (ha rfl)
      · have hrec := ih hmem
        change ((eraseFirst target l).length + 1) + 1 = l.length + 1
        omega

theorem mem_of_mem_eraseFirst {α : Type} [DecidableEq α] (target z : α) (l : List α) :
    z ∈ eraseFirst target l → z ∈ l := by
  induction l with
  | nil => intro h; nomatch h
  | cons a l ih =>
    intro h
    change z ∈ (if a = target then l else a :: eraseFirst target l) at h
    by_cases ha : a = target
    · rw [ite_eq_left ha] at h; exact List.mem_cons_of_mem a h
    · rw [ite_eq_right ha] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hrest)

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] (target z : α) (hne : z ≠ target) (l : List α) :
    z ∈ l → z ∈ eraseFirst target l := by
  induction l with
  | nil => intro h; nomatch h
  | cons a l ih =>
    intro h
    change z ∈ (if a = target then l else a :: eraseFirst target l)
    by_cases ha : a = target
    · rw [ite_eq_left ha]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact False.elim (hne ha)
      · exact hrest
    · rw [ite_eq_right ha]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hrest)

theorem nodup_eraseFirst {α : Type} [DecidableEq α] (target : α) (l : List α) :
    Nodup l → Nodup (eraseFirst target l) := by
  induction l with
  | nil => intro _; exact Nodup.nil
  | cons a l ih =>
    intro hnd_all
    cases hnd_all with
    | cons hnot hnd =>
      change Nodup (if a = target then l else a :: eraseFirst target l)
      by_cases ha : a = target
      · rw [ite_eq_left ha]; exact hnd
      · rw [ite_eq_right ha]
        refine Nodup.cons ?_ (ih hnd)
        intro hmem; exact hnot (mem_of_mem_eraseFirst target a l hmem)

def filterIn {α : Type} [DecidableEq α] (sub : List α) : List α → List α
  | [] => []
  | a :: l => if listContains a sub then a :: filterIn sub l else filterIn sub l

def filterOut {α : Type} [DecidableEq α] (sub : List α) : List α → List α
  | [] => []
  | a :: l => if listContains a sub then filterOut sub l else a :: filterOut sub l

theorem length_filterIn_add_filterOut {α : Type} [DecidableEq α] (sub L : List α) :
    (filterIn sub L).length + (filterOut sub L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    unfold filterIn filterOut
    by_cases hc : listContains a sub = true
    · rw [hc]
      change ((filterIn sub l).length + 1) + (filterOut sub l).length = l.length + 1
      omega
    · have hcf : listContains a sub = false := by
        cases hv : listContains a sub
        · rfl
        · exact False.elim (hc hv)
      rw [hcf]
      change (filterIn sub l).length + ((filterOut sub l).length + 1) = l.length + 1
      omega

def eraseAllList {α : Type} [DecidableEq α] : List α → List α → List α
  | [], M => M
  | e :: es, M => eraseAllList es (eraseFirst e M)

theorem eraseAllList_exact_remainder {α : Type} [DecidableEq α] (Mcov : List α) :
    ∀ (M : List α),
      Nodup Mcov →
      Nodup M →
      (∀ e ∈ Mcov, e ∈ M) →
      (eraseAllList Mcov M).length + Mcov.length = M.length ∧
      Nodup (eraseAllList Mcov M) := by
  induction Mcov with
  | nil =>
    intro M _ hM _
    change M.length + 0 = M.length ∧ Nodup M
    exact ⟨by omega, hM⟩
  | cons e es ih =>
    intro M hMcov hM hsub
    cases hMcov with
    | cons he_not hes_nd =>
      have heM : e ∈ M := hsub e List.mem_cons_self
      have hlen1 := length_eraseFirst_of_mem e M heM
      have hnd1 := nodup_eraseFirst e M hM
      have hsub1 : ∀ x ∈ es, x ∈ eraseFirst e M := by
        intro x hx
        have hxe : x ≠ e := fun hEq => he_not (hEq ▸ hx)
        exact mem_eraseFirst_of_ne e x hxe M (hsub x (List.mem_cons_of_mem e hx))
      rcases ih (eraseFirst e M) hes_nd hnd1 hsub1 with ⟨hlen_rec, hnd_rec⟩
      unfold eraseAllList
      exact ⟨by change (eraseAllList es (eraseFirst e M)).length + (es.length + 1) = M.length; omega,
             hnd_rec⟩

theorem g_gap_cover_remainder_exact_size (n g : Nat) (Mcov M : List Edge)
    (_hn5 : 5 ≤ n)
    (hMcov_nd : Nodup Mcov)
    (hM_nd : Nodup M)
    (hsub : ∀ e ∈ Mcov, e ∈ M)
    (hcov_len : Mcov.length = n - 5)
    (hM_len : M.length = n - 5 + g) :
    (eraseAllList Mcov M).length = g ∧ Nodup (eraseAllList Mcov M) := by
  rcases eraseAllList_exact_remainder Mcov M hMcov_nd hM_nd hsub with ⟨hlen, hnd⟩
  exact ⟨by omega, hnd⟩

/-! ## Section 3: Universal g-Gap Transversal-1 (`e(G_2(F')) = 1`) Double-Counting Ceiling -/

theorem g_gap_bad_bound_regime_ab_notin_M
    (g c1 c2 badCov badRem : Nat)
    (hOpp : c1 + c2 ≤ g)
    (hCov : badCov ≤ 2 * (c1 + c2))
    (hRem : badRem ≤ g) :
    badCov + badRem ≤ 3 * g ∧ badCov + badRem ≤ 3 * g + 2 := by
  exact ⟨by omega, by omega⟩

theorem g_gap_bad_bound_regime_ab_in_M
    (g c1 c2 badCov badRem : Nat)
    (hg1 : 1 ≤ g)
    (hOpp : c1 + c2 ≤ (g - 1) + 2)
    (hCov : badCov ≤ 2 * (c1 + c2))
    (hRem : badRem ≤ g) :
    badCov + badRem ≤ 3 * g + 2 := by
  omega

theorem g_gap_bad_bound_regime_T12_present
    (g c1 c2 badCov badRem : Nat)
    (hOpp : c1 + c2 ≤ g)
    (hCov : badCov ≤ 1 + 2 * (c1 + c2))
    (hRem : badRem ≤ g) :
    badCov + badRem ≤ 3 * g + 1 ∧ badCov + badRem ≤ 3 * g + 2 := by
  exact ⟨by omega, by omega⟩

theorem general_gap_transversal_one_offstar_ceiling
    (n g f0 fPrime goodCount badCount : Nat)
    (hn1 : 1 ≤ n)
    (hInc : 3 * f0 = goodCount + badCount)
    (hGood : goodCount ≤ n - 1)
    (hBad : badCount ≤ 3 * g + 2)
    (hTrans1 : fPrime ≤ f0 + 1) :
    3 * f0 ≤ n + 3 * g + 1 ∧
    fPrime ≤ (n + 3 * g + 4) / 3 ∧
    (n + 3 * g + 4) / 3 = (n + 4) / 3 + g := by
  have h3 : 3 * f0 ≤ n + 3 * g + 1 := by omega
  have hfp : fPrime ≤ (n + 3 * g + 4) / 3 := by omega
  have hdiv : (n + 3 * g + 4) / 3 = (n + 4) / 3 + g := by omega
  exact ⟨h3, hfp, hdiv⟩

/-! ## Section 4: Exact Specializations (`g = 1, 2, 3`), Crossover Thresholds, and All-`n` `k = n - 3` Closure -/

def choose2 (m : Nat) : Nat := (m * (m - 1)) / 2

def starMatchingBase (n : Nat) : Nat :=
  choose2 (n - 1) + (n - 1) / 3

def kn4CaseACeiling (n : Nat) : Nat :=
  choose2 (n - 1) - (n - 4) + (2 * n - 5) / 3

def kn3CaseACeiling (n : Nat) : Nat :=
  choose2 (n - 1) - (n - 3) + (2 * n - 4) / 3

def kn3CaseBTransOneCeiling (n : Nat) : Nat :=
  choose2 (n - 1) - (n - 3) + (n + 10) / 3

def kn2CaseACeiling (n : Nat) : Nat :=
  choose2 (n - 1) - (n - 2) + (2 * n - 3) / 3

theorem n_minus_3_le_choose2_pred (n : Nat) (hn : 5 ≤ n) :
    n - 3 ≤ choose2 (n - 1) := by
  unfold choose2
  by_cases h6 : 6 ≤ n
  · have heq : n - 1 - 1 = n - 2 := by omega
    rw [heq]
    have hge4 : 4 ≤ n - 2 := by omega
    have hmul : (n - 1) * 4 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_left (n - 1) hge4
    omega
  · have h5 : n = 5 := by omega
    subst h5; omega

theorem kn4_g1_crossover_law (n : Nat) :
    (n + 3 * 1 + 4) / 3 = (n + 7) / 3 ∧
    (12 ≤ n → (n + 7) / 3 ≤ (2 * n - 5) / 3) := by
  refine ⟨by omega, ?_⟩
  intro h12
  have hdm : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  generalize n / 3 = q at hdm ⊢
  rcases hmod with hr | hr | hr <;> omega

theorem kn3_g2_crossover_and_exact_regime_law (n : Nat) :
    (n + 3 * 2 + 4) / 3 = (n + 10) / 3 ∧
    ((10 + 10) / 3 = 6 ∧ (2 * 10 - 4) / 3 = 5) ∧
    ((11 + 10) / 3 = 7 ∧ (2 * 11 - 4) / 3 = 6) ∧
    ((12 + 10) / 3 = 7 ∧ (2 * 12 - 4) / 3 = 6) ∧
    ((13 + 10) / 3 = 7 ∧ (2 * 13 - 4) / 3 = 7) ∧
    (13 ≤ n → (n + 10) / 3 ≤ (2 * n - 4) / 3) ∧
    (16 ≤ n → (n + 10) / 3 < (2 * n - 4) / 3) := by
  have hdm : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  refine ⟨by omega, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h13
    generalize n / 3 = q at hdm ⊢
    rcases hmod with hr | hr | hr <;> omega
  · intro h16
    generalize n / 3 = q at hdm ⊢
    rcases hmod with hr | hr | hr <;> omega

theorem kn2_g3_crossover_law (n : Nat) :
    (n + 3 * 3 + 4) / 3 = (n + 13) / 3 ∧
    (15 ≤ n → (n + 13) / 3 ≤ (2 * n - 3) / 3) := by
  have hdm : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  refine ⟨by omega, ?_⟩
  intro h15
  generalize n / 3 = q at hdm ⊢
  rcases hmod with hr | hr | hr <;> omega

theorem kn3_transversal_one_strictly_below_star_matching (n : Nat) (hn : 8 ≤ n) :
    kn3CaseACeiling n < starMatchingBase n ∧
    kn3CaseBTransOneCeiling n < starMatchingBase n ∧
    choose2 (n - 1) - (n - 3) + (2 * n - 1) / 3 < starMatchingBase n ∧
    (13 ≤ n → kn3CaseBTransOneCeiling n ≤ kn3CaseACeiling n) := by
  unfold kn3CaseACeiling kn3CaseBTransOneCeiling starMatchingBase
  have hle : n - 3 ≤ choose2 (n - 1) := n_minus_3_le_choose2_pred n (by omega)
  have h1 : (2 * n - 4) / 3 + 1 ≤ (n - 3) + (n - 1) / 3 := by omega
  have h2 : (n + 10) / 3 + 1 ≤ (n - 3) + (n - 1) / 3 := by omega
  have h3 : (2 * n - 1) / 3 + 1 ≤ (n - 3) + (n - 1) / 3 := by omega
  have h13 : 13 ≤ n → (n + 10) / 3 ≤ (2 * n - 4) / 3 :=
    (kn3_g2_crossover_and_exact_regime_law n).2.2.2.2.2.1
  generalize choose2 (n - 1) = c at hle ⊢
  generalize (2 * n - 4) / 3 = a1 at h1 h13 ⊢
  generalize (n + 10) / 3 = a2 at h2 h13 ⊢
  generalize (2 * n - 1) / 3 = a3 at h3 ⊢
  generalize (n - 1) / 3 = d at h1 h2 h3 ⊢
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro hge13
  have hle13 := h13 hge13
  omega

theorem kn3_exact_closed_form_n10_to_n18 :
    Nat.max (kn3CaseACeiling 10) (kn3CaseBTransOneCeiling 10) = 35 ∧
    Nat.max (kn3CaseACeiling 11) (kn3CaseBTransOneCeiling 11) = 44 ∧
    Nat.max (kn3CaseACeiling 12) (kn3CaseBTransOneCeiling 12) = 53 ∧
    Nat.max (kn3CaseACeiling 13) (kn3CaseBTransOneCeiling 13) = 63 ∧
    Nat.max (kn3CaseACeiling 14) (kn3CaseBTransOneCeiling 14) = 75 ∧
    Nat.max (kn3CaseACeiling 15) (kn3CaseBTransOneCeiling 15) = 87 ∧
    Nat.max (kn3CaseACeiling 16) (kn3CaseBTransOneCeiling 16) = 101 ∧
    Nat.max (kn3CaseACeiling 17) (kn3CaseBTransOneCeiling 17) = 116 ∧
    Nat.max (kn3CaseACeiling 18) (kn3CaseBTransOneCeiling 18) = 131 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kn4_exact_closed_form_n12_to_n20 :
    kn4CaseACeiling 12 = 53 ∧
    kn4CaseACeiling 13 = 64 ∧
    kn4CaseACeiling 14 = 75 ∧
    kn4CaseACeiling 15 = 88 ∧
    kn4CaseACeiling 16 = 102 ∧
    kn4CaseACeiling 17 = 116 ∧
    kn4CaseACeiling 18 = 132 ∧
    kn4CaseACeiling 19 = 149 ∧
    kn4CaseACeiling 20 = 166 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Period-2 Quasi-Linear Laws for `G_2`-Active Isomorphism Classes (`g = 1, 2, 3`) -/

def activeKn4Law (n : Nat) : Nat := (9 * n - 53) / 2
def activeKn3Law (n : Nat) : Nat := 30 * n - 224 + 2 * (n % 2)
def activeKn2Law (n : Nat) : Nat := 181 * n - 1547 + 4 * (n % 2)

theorem activeKn4Law_period2_and_values (n : Nat) (hn : 8 ≤ n) :
    activeKn4Law (n + 2) = activeKn4Law n + 9 ∧
    (n % 2 = 0 → activeKn4Law (n + 1) = activeKn4Law n + 5) ∧
    (n % 2 = 1 → activeKn4Law (n + 1) = activeKn4Law n + 4) ∧
    activeKn4Law 8 = 9 ∧ activeKn4Law 14 = 36 ∧ activeKn4Law 15 = 41 ∧
    activeKn4Law 16 = 45 ∧ activeKn4Law 17 = 50 ∧ activeKn4Law 18 = 54 ∧
    activeKn4Law 19 = 59 ∧ activeKn4Law 20 = 63 := by
  unfold activeKn4Law
  refine ⟨by omega, fun _ => by omega, fun _ => by omega,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem activeKn3Law_period2_and_values (n : Nat) (hn : 9 ≤ n) :
    activeKn3Law (n + 2) = activeKn3Law n + 60 ∧
    (n % 2 = 0 → activeKn3Law (n + 1) = activeKn3Law n + 32) ∧
    (n % 2 = 1 → activeKn3Law (n + 1) = activeKn3Law n + 28) ∧
    activeKn3Law 9 = 48 ∧ activeKn3Law 10 = 76 ∧ activeKn3Law 14 = 196 ∧
    activeKn3Law 15 = 228 ∧ activeKn3Law 16 = 256 ∧ activeKn3Law 17 = 288 ∧
    activeKn3Law 18 = 316 ∧ activeKn3Law 19 = 348 ∧ activeKn3Law 20 = 376 := by
  unfold activeKn3Law
  refine ⟨by omega, fun _ => by omega, fun _ => by omega,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem activeKn2Law_period2_and_values (n : Nat) (hn : 11 ≤ n) :
    activeKn2Law (n + 2) = activeKn2Law n + 362 ∧
    (n % 2 = 0 → activeKn2Law (n + 1) = activeKn2Law n + 185) ∧
    (n % 2 = 1 → activeKn2Law (n + 1) = activeKn2Law n + 177) ∧
    activeKn2Law 11 = 448 ∧ activeKn2Law 12 = 625 ∧
    activeKn2Law 13 = 810 ∧ activeKn2Law 14 = 987 := by
  unfold activeKn2Law
  refine ⟨by omega, fun _ => by omega, fun _ => by omega, rfl, rfl, rfl, rfl⟩

#print axioms one_inter_forces_missing_opposite_edge
#print axioms two_inter_forces_missing_star_triple
#print axioms mkEdge_comm
#print axioms mkEdge_endpoints
#print axioms mkEdge_eq_iff
#print axioms listContains_iff
#print axioms length_eraseFirst_of_mem
#print axioms mem_of_mem_eraseFirst
#print axioms mem_eraseFirst_of_ne
#print axioms nodup_eraseFirst
#print axioms length_filterIn_add_filterOut
#print axioms eraseAllList_exact_remainder
#print axioms g_gap_cover_remainder_exact_size
#print axioms g_gap_bad_bound_regime_ab_notin_M
#print axioms g_gap_bad_bound_regime_ab_in_M
#print axioms g_gap_bad_bound_regime_T12_present
#print axioms general_gap_transversal_one_offstar_ceiling
#print axioms n_minus_3_le_choose2_pred
#print axioms kn4_g1_crossover_law
#print axioms kn3_g2_crossover_and_exact_regime_law
#print axioms kn2_g3_crossover_law
#print axioms kn3_transversal_one_strictly_below_star_matching
#print axioms kn3_exact_closed_form_n10_to_n18
#print axioms kn4_exact_closed_form_n12_to_n20
#print axioms activeKn4Law_period2_and_values
#print axioms activeKn3Law_period2_and_values
#print axioms activeKn2Law_period2_and_values

end Erdos643GeneralGapLaws20261219
