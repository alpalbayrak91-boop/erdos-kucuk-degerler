/-
  File: e643/dalga_121417_v2/Erdos643AffinePg24JammingAndKn2Obstruction20261214.lean
  Date: 2026-12-14 UTC
  Wave: AlpLab DALGA-E643-121417-fsporkulub — DALGA 1, AJAN W1-10
  Account: fsporkulubu9@gmail.com

  Pure-Init Lean 4.36.0 Formalization (Zero Mathlib imports, Zero unproved holes,
  Zero decidable-reflection tactics, Zero warnings, Zero ASCII-36 symbols):
    (T1) (3,4)-Line Jamming (Affine and Punctured Projective 0-Addability / Strict Inclusion-Maximality)
    (T2) Disjoint-Witness Unjamming Trade-off Theorem (|F'| <= |F| + 1 - m; net drop for m >= 2)
    (T3) 4-Book Internal + External Missing-Edge Lower Bound (3 * |S_ext| + 3 <= |M| and sharp +4,
         universally ruling out 4-book spines at k = n - 2 for all n >= 9, incl. n = 15..19)
    (T4) k = n - 2 (g = 3) Residue-Exact Division Identity and Exact tau(G_2(F')) Thresholds
         for n = 15..19 against S(n) = [95, 110, 125, 141, 159].
-/

namespace Erdos643AffinePg24JammingAndKn2

/-! ## Section 0: Core 3-Uniform Hypergraph Definitions -/

structure Triple where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq

def memT (w : Nat) (t : Triple) : Prop :=
  w = t.x ∨ w = t.y ∨ w = t.z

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

/-! ## Section 1: (T1) (3,4)-Line Jamming Theorem and Strict Inclusion-Maximality -/

/-- Structural quadruple behind (3,4)-line jamming:
    A = {x, y, z}, B = {u, v, w}, C = {x, y, u}, D = {z, v, w} on 6 pairwise distinct points. -/
theorem three_four_line_jamming_quadruple
    (x y z u v w : Nat)
    (_hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (_hvw : v ≠ w) :
    DisjointT (Triple.mk x y z) (Triple.mk u v w) ∧
    DisjointT (Triple.mk x y u) (Triple.mk z v w) ∧
    SameUnion (Triple.mk x y z) (Triple.mk u v w) (Triple.mk x y u) (Triple.mk z v w) ∧
    DistinctT (Triple.mk x y z) (Triple.mk u v w) ∧
    DistinctT (Triple.mk x y z) (Triple.mk x y u) ∧
    DistinctT (Triple.mk x y z) (Triple.mk z v w) ∧
    DistinctT (Triple.mk u v w) (Triple.mk x y u) ∧
    DistinctT (Triple.mk u v w) (Triple.mk z v w) ∧
    DistinctT (Triple.mk x y u) (Triple.mk z v w) := by
  unfold DisjointT SameUnion DistinctT memT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp1 hp2
    rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 | h2
    · exact hxu (h1.symm.trans h2)
    · exact hxv (h1.symm.trans h2)
    · exact hxw (h1.symm.trans h2)
    · exact hyu (h1.symm.trans h2)
    · exact hyv (h1.symm.trans h2)
    · exact hyw (h1.symm.trans h2)
    · exact hzu (h1.symm.trans h2)
    · exact hzv (h1.symm.trans h2)
    · exact hzw (h1.symm.trans h2)
  · intro p hp1 hp2
    rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 | h2
    · exact hxz (h1.symm.trans h2)
    · exact hxv (h1.symm.trans h2)
    · exact hxw (h1.symm.trans h2)
    · exact hyz (h1.symm.trans h2)
    · exact hyv (h1.symm.trans h2)
    · exact hyw (h1.symm.trans h2)
    · exact hzu (h2.symm.trans h1)
    · exact huv (h1.symm.trans h2)
    · exact huw (h1.symm.trans h2)
  · intro p
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨x, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hxu h
    · exact hxv h
    · exact hxw h
  · refine ⟨z, Or.inl ⟨Or.inr (Or.inr rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hxz h.symm
    · exact hyz h.symm
    · exact hzu h
  · refine ⟨x, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hxz h
    · exact hxv h
    · exact hxw h
  · refine ⟨v, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hxv h.symm
    · exact hyv h.symm
    · exact huv h.symm
  · refine ⟨u, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hzu h.symm
    · exact huv h
    · exact huw h
  · refine ⟨x, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hxz h
    · exact hxv h
    · exact hxw h

/-- Theorem T1 (Core (3,4)-Line Jamming Obstruction):
    If C = {x, y, u} is in F and two triples D = {z, v, w}, B = {u, v, w} from an intersecting
    4-point block {z, u, v, w} are in F on 6 distinct points {x, y, z, u, v, w}, then {x, y, z}
    cannot belong to any ForbiddenFree family F. -/
theorem three_four_line_jamming_obstruction
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (x y z u v w : Nat)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hC : F (Triple.mk x y u))
    (hD : F (Triple.mk z v w))
    (hB : F (Triple.mk u v w)) :
    ¬ F (Triple.mk x y z) := by
  intro hA
  have hQ := three_four_line_jamming_quadruple x y z u v w
    hxy hxz hxu hxv hxw hyz hyu hyv hyw hzu hzv hzw huv huw hvw
  rcases hQ with ⟨hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩
  exact hFree (Triple.mk x y z) (Triple.mk u v w) (Triple.mk x y u) (Triple.mk z v w)
    ⟨hA, hB, hC, hD, hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩

/-- Axiomatic Linear Block Design predicates (lines intersect in <= 1 point, and every 3 distinct
    collinear points form a triple in F). -/
def LinearLineSystem (Line : (Nat → Prop) → Prop) : Prop :=
  ∀ L1 L2 : Nat → Prop, Line L1 → Line L2 →
    (∃ p q : Nat, p ≠ q ∧ L1 p ∧ L1 q ∧ L2 p ∧ L2 q) →
    (∀ r : Nat, L1 r ↔ L2 r)

def BlockComplete (Line : (Nat → Prop) → Prop) (F : Triple → Prop) : Prop :=
  ∀ L : Nat → Prop, Line L →
    ∀ a b c : Nat, a ≠ b → a ≠ c → b ≠ c → L a → L b → L c → F (Triple.mk a b c)

def Collinear3 (Line : (Nat → Prop) → Prop) (x y z : Nat) : Prop :=
  ∃ L : Nat → Prop, Line L ∧ L x ∧ L y ∧ L z

/-- In any LinearLineSystem, if {x, y, z} is non-collinear, L1 contains {x, y, u} (with u not in {x, y}),
    and L2 contains {z, u, v, w} (with v, w distinct and outside {z, u}), then all 6 points are
    automatically pairwise distinct and {x, y, z} is excluded from every ForbiddenFree extension F' >= F. -/
theorem linear_design_noncollinear_triple_jammed
    (Line : (Nat → Prop) → Prop) (F F' : Triple → Prop)
    (hLin : LinearLineSystem Line)
    (hComp : BlockComplete Line F)
    (hSub : ∀ t : Triple, F t → F' t)
    (hFree' : ForbiddenFree F')
    (x y z u v w : Nat)
    (L1 L2 : Nat → Prop)
    (hL1 : Line L1) (hL2 : Line L2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNonCol : ¬ Collinear3 Line x y z)
    (hxL1 : L1 x) (hyL1 : L1 y) (huL1 : L1 u)
    (hxu : x ≠ u) (hyu : y ≠ u)
    (hzL2 : L2 z) (huL2 : L2 u) (hvL2 : L2 v) (hwL2 : L2 w)
    (hzv : z ≠ v) (hzw : z ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ¬ F' (Triple.mk x y z) := by
  have hzu : z ≠ u := by
    intro hEq
    subst hEq
    exact hNonCol ⟨L1, hL1, hxL1, hyL1, huL1⟩
  have hNotL1 : ∀ r : Nat, r ≠ u → L2 r → ¬ L1 r := by
    intro r hru hrL2 hrL1
    have hSame := hLin L1 L2 hL1 hL2 ⟨r, u, hru, hrL1, huL1, hrL2, huL2⟩
    have hzL1 : L1 z := (hSame z).mpr hzL2
    exact hNonCol ⟨L1, hL1, hxL1, hyL1, hzL1⟩
  have hxv : x ≠ v := by
    intro hEq; subst hEq
    exact hNotL1 x huv.symm hvL2 hxL1
  have hxw : x ≠ w := by
    intro hEq; subst hEq
    exact hNotL1 x huw.symm hwL2 hxL1
  have hyv : y ≠ v := by
    intro hEq; subst hEq
    exact hNotL1 y huv.symm hvL2 hyL1
  have hyw : y ≠ w := by
    intro hEq; subst hEq
    exact hNotL1 y huw.symm hwL2 hyL1
  have hC : F' (Triple.mk x y u) := hSub _ (hComp L1 hL1 x y u hxy hxu hyu hxL1 hyL1 huL1)
  have hD : F' (Triple.mk z v w) := hSub _ (hComp L2 hL2 z v w hzv hzw hvw hzL2 hvL2 hwL2)
  have hB : F' (Triple.mk u v w) := hSub _ (hComp L2 hL2 u v w huv huw hvw huL2 hvL2 hwL2)
  exact three_four_line_jamming_obstruction F' hFree' x y z u v w
    hxy hxz hxu hxv hxw hyz hyu hyv hyw hzu hzv hzw huv huw hvw hC hD hB

/-- Theorem T1-Cor1 (Strict Inclusion-Maximality / 0-Addability of >=4-Line Linear Spaces:
    covers AG(2,4) [n=16, 80 triples], PG(2,3) [n=13, 52 triples], PG(2,4) - 4 collinear points
    [n=17, 104 triples], PG(2,4) [n=21, 210 triples], and PG(2,4) - 1 point [n=20, 180 triples]):
    Whenever every pair of distinct vertices in V lies on a line with >= 4 points in V,
    every ForbiddenFree extension F' >= F admits ZERO new triples on V. -/
theorem four_line_rich_design_zero_addable
    (V : Nat → Prop) (Line : (Nat → Prop) → Prop) (F F' : Triple → Prop)
    (hLin : LinearLineSystem Line)
    (hComp : BlockComplete Line F)
    (_hOnlyCol : ∀ a b c : Nat, F (Triple.mk a b c) → Collinear3 Line a b c)
    (hPair4 : ∀ a b : Nat, V a → V b → a ≠ b →
      ∃ L : Nat → Prop, Line L ∧ L a ∧ L b ∧
        ∃ p q : Nat, V p ∧ V q ∧ p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ L p ∧ L q)
    (hSub : ∀ t : Triple, F t → F' t)
    (hFree' : ForbiddenFree F')
    (x y z : Nat) (hxV : V x) (hyV : V y) (hzV : V z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    F' (Triple.mk x y z) ↔ F (Triple.mk x y z) := by
  constructor
  · intro hF'
    by_cases hCol : Collinear3 Line x y z
    · rcases hCol with ⟨L, hL, hxL, hyL, hzL⟩
      exact hComp L hL x y z hxy hxz hyz hxL hyL hzL
    · rcases hPair4 x y hxV hyV hxy with ⟨L1, hL1, hxL1, hyL1, u, _u2, huV, _, _, hxu, _, hyu, _, huL1, _⟩
      have hzu : z ≠ u := by
        intro hEq; subst hEq
        exact hCol ⟨L1, hL1, hxL1, hyL1, huL1⟩
      rcases hPair4 z u hzV huV hzu with ⟨L2, hL2, hzL2, huL2, v, w, _, _, hvw, hzv, hzw, huv, huw, hvL2, hwL2⟩
      exact False.elim (linear_design_noncollinear_triple_jammed Line F F' hLin hComp hSub hFree'
        x y z u v w L1 L2 hL1 hL2 hxy hxz hyz hCol hxL1 hyL1 huL1 hxu hyu
        hzL2 huL2 hvL2 hwL2 hzv hzw huv huw hvw hF')
  · exact hSub (Triple.mk x y z)

/-- Theorem T1-Cor2 (Strict Inclusion-Maximality / 0-Addability of Punctured Planes PG(2,4) - <=3 pts):
    Even when some lines drop to size 3, if for non-collinear {x, y, z} one edge {x, y} lies on a
    >=4-point line {x, y, u1, u2} and at most ONE line through z has size 3 (so among the two distinct
    lines L(z, u1) and L(z, u2), at least one has >= 4 points), {x, y, z} is still strictly jammed! -/
theorem punctured_plane_at_most_one_three_line_jammed
    (Line : (Nat → Prop) → Prop) (F F' : Triple → Prop)
    (hLin : LinearLineSystem Line)
    (hComp : BlockComplete Line F)
    (hSub : ∀ t : Triple, F t → F' t)
    (hFree' : ForbiddenFree F')
    (x y z u1 u2 : Nat)
    (Lxy Lz1 Lz2 : Nat → Prop)
    (hLxy : Line Lxy) (hLz1 : Line Lz1) (hLz2 : Line Lz2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNonCol : ¬ Collinear3 Line x y z)
    (hxL : Lxy x) (hyL : Lxy y) (hu1L : Lxy u1) (hu2L : Lxy u2)
    (_hu12 : u1 ≠ u2) (hxu1 : x ≠ u1) (hyu1 : y ≠ u1) (hxu2 : x ≠ u2) (hyu2 : y ≠ u2)
    (hz1 : Lz1 z) (hu1z1 : Lz1 u1)
    (hz2 : Lz2 z) (hu2z2 : Lz2 u2)
    (hAtLeastOne4 :
      (∃ v w : Nat, v ≠ w ∧ z ≠ v ∧ z ≠ w ∧ u1 ≠ v ∧ u1 ≠ w ∧ Lz1 v ∧ Lz1 w) ∨
      (∃ v w : Nat, v ≠ w ∧ z ≠ v ∧ z ≠ w ∧ u2 ≠ v ∧ u2 ≠ w ∧ Lz2 v ∧ Lz2 w)) :
    ¬ F' (Triple.mk x y z) := by
  rcases hAtLeastOne4 with ⟨v, w, hvw, hzv, hzw, huv, huw, hvL, hwL⟩ | ⟨v, w, hvw, hzv, hzw, huv, huw, hvL, hwL⟩
  · exact linear_design_noncollinear_triple_jammed Line F F' hLin hComp hSub hFree'
      x y z u1 v w Lxy Lz1 hLxy hLz1 hxy hxz hyz hNonCol hxL hyL hu1L hxu1 hyu1
      hz1 hu1z1 hvL hwL hzv hzw huv huw hvw
  · exact linear_design_noncollinear_triple_jammed Line F F' hLin hComp hSub hFree'
      x y z u2 v w Lxy Lz2 hLxy hLz2 hxy hxz hyz hNonCol hxL hyL hu2L hxu2 hyu2
      hz2 hu2z2 hvL hwL hzv hzw huv huw hvw

/-! ## Section 2: (T2) Disjoint-Witness Unjamming Trade-off Theorem -/

inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {l : List α} : ¬ (a ∈ l) → Nodup l → Nodup (a :: l)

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
    · rw [ite_eq_left ha] at h
      exact List.mem_cons_of_mem a h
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
        intro hmem
        exact hnot (mem_of_mem_eraseFirst target a l hmem)

theorem not_mem_eraseFirst_of_nodup {α : Type} [DecidableEq α] (target : α) (l : List α) :
    Nodup l → ¬ (target ∈ eraseFirst target l) := by
  induction l with
  | nil => intro _ h; nomatch h
  | cons a l ih =>
    intro hnd_all h
    cases hnd_all with
    | cons hnot hnd =>
      change target ∈ (if a = target then l else a :: eraseFirst target l) at h
      by_cases ha : a = target
      · rw [ite_eq_left ha] at h; subst ha; exact hnot h
      · rw [ite_eq_right ha] at h
        rcases List.mem_cons.mp h with h1 | h2
        · exact ha h1.symm
        · exact ih hnd h2

theorem erase_one_spec {α : Type} [DecidableEq α] {target : α} {l : List α}
    (hmem : target ∈ l) (hnd : Nodup l) :
    ∃ l' : List α,
      l'.length + 1 = l.length ∧
      Nodup l' ∧
      ¬ (target ∈ l') ∧
      (∀ z : α, z ∈ l' → z ∈ l) ∧
      (∀ z : α, z ≠ target → z ∈ l → z ∈ l') :=
  ⟨eraseFirst target l,
   length_eraseFirst_of_mem target l hmem,
   nodup_eraseFirst target l hnd,
   not_mem_eraseFirst_of_nodup target l hnd,
   fun z hz => mem_of_mem_eraseFirst target z l hz,
   fun z hne hz => mem_eraseFirst_of_ne target z hne l hz⟩

theorem nodup_subset_length_le {α : Type} [DecidableEq α] (A : List α) :
    ∀ (B : List α), Nodup A → Nodup B → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  induction A with
  | nil =>
    intro _ _ _ _
    exact Nat.zero_le _
  | cons a as ih =>
    intro B hA_all hB_nd hsub
    cases hA_all with
    | cons ha_not hA_nd =>
      have haB : a ∈ B := hsub a List.mem_cons_self
      rcases erase_one_spec haB hB_nd with ⟨B', hlen, hB'_nd, _, _, hkeep⟩
      have hsub' : ∀ x ∈ as, x ∈ B' := by
        intro x hx
        have hxa : x ≠ a := fun hEq => ha_not (hEq ▸ hx)
        exact hkeep x hxa (hsub x (List.mem_cons_of_mem a hx))
      have hrec := ih B' hA_nd hB'_nd hsub'
      change as.length + 1 ≤ B.length
      omega

/-- A 3-triple obstruction witness pack (C_i, D_i, B_i) blocking an external triple T. -/
structure WitnessPack where
  c : Triple
  d : Triple
  b : Triple

def memPack (t : Triple) (w : WitnessPack) : Prop :=
  t = w.c ∨ t = w.d ∨ t = w.b

def DisjointPack (w1 w2 : WitnessPack) : Prop :=
  ∀ t : Triple, memPack t w1 → memPack t w2 → False

inductive PairwiseDisjointPacks : List WitnessPack → Prop where
  | nil : PairwiseDisjointPacks []
  | cons {w : WitnessPack} {ws : List WitnessPack} :
      (∀ w' ∈ ws, DisjointPack w w') →
      PairwiseDisjointPacks ws →
      PairwiseDisjointPacks (w :: ws)

/-- Bridge from Theorem T1 to WitnessPack: any (3,4)-line witness pack (C, D, B) on 6 distinct points
    forces every ForbiddenFree family F' containing T = {x, y, z} to omit at least one of {C, D, B}. -/
theorem three_four_witness_pack_blocks_triple
    (F' : Triple → Prop) (hFree' : ForbiddenFree F')
    (x y z u v w : Nat)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hT : F' (Triple.mk x y z)) :
    ¬ (F' (Triple.mk x y u) ∧ F' (Triple.mk z v w) ∧ F' (Triple.mk u v w)) := by
  intro ⟨hC, hD, hB⟩
  exact three_four_line_jamming_obstruction F' hFree' x y z u v w
    hxy hxz hxu hxv hxw hyz hyu hyv hyw hzu hzv hzw huv huw hvw hC hD hB hT

/-- Hitting-Set Lower Bound on Deleted Triples R:
    If R (Nodup) hits every pack in a pairwise-disjoint list `ws` of m obstruction packs,
    then at least m = ws.length triples are deleted (`ws.length ≤ R.length`). -/
theorem disjoint_witness_hitting_set_lower_bound (ws : List WitnessPack) :
    ∀ (R : List Triple),
      PairwiseDisjointPacks ws →
      Nodup R →
      (∀ w ∈ ws, ∃ t : Triple, memPack t w ∧ t ∈ R) →
      ws.length ≤ R.length := by
  induction ws with
  | nil =>
    intro _ _ _ _
    exact Nat.zero_le _
  | cons w ws ih =>
    intro R hpd_all hR_nd hhit
    cases hpd_all with
    | cons hdisj hpd =>
      rcases hhit w List.mem_cons_self with ⟨t0, ht0_pack, ht0_R⟩
      rcases erase_one_spec ht0_R hR_nd with ⟨R', hlen, hR'_nd, _, _, hkeep⟩
      have hhit' : ∀ w' ∈ ws, ∃ t : Triple, memPack t w' ∧ t ∈ R' := by
        intro w' hw'
        rcases hhit w' (List.mem_cons_of_mem w hw') with ⟨t, ht_pack, ht_R⟩
        have hne : t ≠ t0 := by
          intro hEq; subst hEq
          exact hdisj w' hw' t ht0_pack ht_pack
        exact ⟨t, ht_pack, hkeep t hne ht_R⟩
      have hrec := ih R' hpd hR'_nd hhit'
      change ws.length + 1 ≤ R.length
      omega

/-- Subset Deficit Lemma: if `A ⊆ B` (both Nodup) and `ws` is a list of pairwise-disjoint packs
    each containing an element of `B \ A`, then `A.length + ws.length ≤ B.length`. -/
theorem subset_with_disjoint_missing_packs_length_bound (ws : List WitnessPack) :
    ∀ (A B : List Triple),
      PairwiseDisjointPacks ws →
      Nodup A →
      Nodup B →
      (∀ t ∈ A, t ∈ B) →
      (∀ w ∈ ws, ∃ t : Triple, memPack t w ∧ t ∈ B ∧ ¬ (t ∈ A)) →
      A.length + ws.length ≤ B.length := by
  induction ws with
  | nil =>
    intro A B _ hA hB hsub _
    have hle := nodup_subset_length_le A B hA hB hsub
    omega
  | cons w ws ih =>
    intro A B hpd_all hA hB hsub hmiss
    cases hpd_all with
    | cons hdisj hpd =>
      rcases hmiss w List.mem_cons_self with ⟨t0, ht0_pack, ht0_B, ht0_notA⟩
      rcases erase_one_spec ht0_B hB with ⟨B', hlen, hB'_nd, _, _, hkeep⟩
      have hsub' : ∀ t ∈ A, t ∈ B' := by
        intro t htA
        have hne : t ≠ t0 := fun hEq => ht0_notA (hEq ▸ htA)
        exact hkeep t hne (hsub t htA)
      have hmiss' : ∀ w' ∈ ws, ∃ t : Triple, memPack t w' ∧ t ∈ B' ∧ ¬ (t ∈ A) := by
        intro w' hw'
        rcases hmiss w' (List.mem_cons_of_mem w hw') with ⟨t, ht_pack, ht_B, ht_notA⟩
        have hne : t ≠ t0 := by
          intro hEq; subst hEq
          exact hdisj w' hw' t ht0_pack ht_pack
        exact ⟨t, ht_pack, hkeep t hne ht_B, ht_notA⟩
      have hrec := ih A B' hpd hA hB'_nd hsub' hmiss'
      change A.length + (ws.length + 1) ≤ B.length
      omega

/-- Theorem T2 (Disjoint-Witness Unjamming Trade-off Theorem):
    Suppose F_list (Nodup) is an existing family and T is an external triple with m = ws.length
    pairwise-disjoint obstruction packs {(C_i, D_i, B_i)} inside F_list such that adding T to any
    ForbiddenFree family F'_list prevents keeping all three of (C_i, D_i, B_i).
    If F'_list (Nodup) is ForbiddenFree, contains T, and all its other triples come from F_list
    (`∀ t ∈ F'_list, t = T ∨ t ∈ F_list`), then:
      (1) `F'_list.length + ws.length ≤ F_list.length + 1` (at least m triples of F_list are deleted),
      (2) `F'_list.length ≤ F_list.length + 1 - ws.length` (`|F'| <= |F| + 1 - m`),
      (3) Whenever `2 ≤ ws.length` (`m >= 2`), `F'_list.length < F_list.length` (strict net loss!). -/
theorem disjoint_witness_unjamming_tradeoff
    (F_list F'_list : List Triple) (T : Triple) (ws : List WitnessPack)
    (hF_nd : Nodup F_list)
    (hF'_nd : Nodup F'_list)
    (hFree' : ForbiddenFree (fun t => t ∈ F'_list))
    (hT_in : T ∈ F'_list)
    (hFrom : ∀ t ∈ F'_list, t = T ∨ t ∈ F_list)
    (hDisj : PairwiseDisjointPacks ws)
    (hInF : ∀ w ∈ ws, w.c ∈ F_list ∧ w.d ∈ F_list ∧ w.b ∈ F_list)
    (hBlocks : ∀ w ∈ ws,
      ForbiddenFree (fun t => t ∈ F'_list) → T ∈ F'_list →
      ¬ (w.c ∈ F'_list ∧ w.d ∈ F'_list ∧ w.b ∈ F'_list)) :
    F'_list.length + ws.length ≤ F_list.length + 1 ∧
    F'_list.length ≤ F_list.length + 1 - ws.length ∧
    (2 ≤ ws.length → F'_list.length < F_list.length) := by
  rcases erase_one_spec hT_in hF'_nd with ⟨F_kept, hkept_len, hkept_nd, hT_not_kept, hkept_sub', _⟩
  have hsubF : ∀ t ∈ F_kept, t ∈ F_list := by
    intro t ht
    rcases hFrom t (hkept_sub' t ht) with rfl | hin
    · exact False.elim (hT_not_kept ht)
    · exact hin
  have hmiss : ∀ w ∈ ws, ∃ t : Triple, memPack t w ∧ t ∈ F_list ∧ ¬ (t ∈ F_kept) := by
    intro w hw
    rcases hInF w hw with ⟨hcF, hdF, hbF⟩
    have hnotAll := hBlocks w hw hFree' hT_in
    by_cases hc : w.c ∈ F_kept
    · by_cases hd : w.d ∈ F_kept
      · have hb_not : ¬ (w.b ∈ F_kept) := by
          intro hb
          exact hnotAll ⟨hkept_sub' _ hc, hkept_sub' _ hd, hkept_sub' _ hb⟩
        exact ⟨w.b, Or.inr (Or.inr rfl), hbF, hb_not⟩
      · exact ⟨w.d, Or.inr (Or.inl rfl), hdF, hd⟩
    · exact ⟨w.c, Or.inl rfl, hcF, hc⟩
  have hbound := subset_with_disjoint_missing_packs_length_bound ws F_kept F_list
    hDisj hkept_nd hF_nd hsubF hmiss
  refine ⟨by omega, by omega, ?_⟩
  intro hm2
  omega

/-! ## Section 3: (T3) 4-Book Internal + External Missing-Edge Obstruction (`3 * |S_ext| + 3 <= |M|`) -/

structure Edge where
  fst : Nat
  snd : Nat
deriving DecidableEq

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

theorem support_pair_neq (u1 u2 x : Nat) (hu : u1 ≠ u2) :
    mkEdge u1 x ≠ mkEdge u2 x := by
  intro h
  rcases (mkEdge_eq_iff u1 x u2 x).mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hu h1
  · subst h1; exact hu h2

theorem two_inter_star_conflict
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

theorem two_inter_missing_edge_or
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (M : List Edge) (v0 a b u1 u2 x : Nat)
    (hMiss : ∀ u v : Nat, ¬ F (Triple.mk v0 u v) → mkEdge u v ∈ M)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (hv0x : v0 ≠ x)
    (hab : a ≠ b) (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hax : a ≠ x)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbx : b ≠ x)
    (hu1u2 : u1 ≠ u2) (hu1x : u1 ≠ x) (hu2x : u2 ≠ x)
    (hT1 : F (Triple.mk a b u1)) (hT2 : F (Triple.mk a b u2)) :
    mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M := by
  by_cases hS1 : F (Triple.mk v0 u1 x)
  · by_cases hS2 : F (Triple.mk v0 u2 x)
    · exact False.elim (two_inter_star_conflict F hFree v0 a b u1 u2 x
        hv0a hv0b hv0u1 hv0u2 hv0x hab hau1 hau2 hax hbu1 hbu2 hbx hu1u2 hu1x hu2x
        hT1 hT2 hS1 hS2)
    · exact Or.inr (hMiss u2 x hS2)
  · exact Or.inl (hMiss u1 x hS1)

def InQuad (u1 u2 u3 u4 a : Nat) : Prop :=
  a = u1 ∨ a = u2 ∨ a = u3 ∨ a = u4

theorem quad_hub_pairs_disjoint (u1 u2 u3 u4 x y a b : Nat)
    (hx1 : x ≠ u1) (hx2 : x ≠ u2) (hx3 : x ≠ u3) (hx4 : x ≠ u4)
    (hxy : x ≠ y)
    (hb : InQuad u1 u2 u3 u4 b) :
    mkEdge a x ≠ mkEdge b y := by
  intro h
  rcases (mkEdge_eq_iff a x b y).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hxy h2
  · rcases hb with rfl | rfl | rfl | rfl
    · exact hx1 h2
    · exact hx2 h2
    · exact hx3 h2
    · exact hx4 h2

theorem quad_internal_external_edge_neq (u1 u2 u3 u4 p q c x : Nat)
    (hx1 : x ≠ u1) (hx2 : x ≠ u2) (hx3 : x ≠ u3) (hx4 : x ≠ u4)
    (hp : InQuad u1 u2 u3 u4 p)
    (hq : InQuad u1 u2 u3 u4 q) :
    mkEdge c x ≠ mkEdge p q := by
  intro h
  rcases (mkEdge_eq_iff c x p q).mp h with ⟨_, hxq⟩ | ⟨_, hxp⟩
  · rcases hq with rfl | rfl | rfl | rfl
    · exact hx1 hxq
    · exact hx2 hxq
    · exact hx3 hxq
    · exact hx4 hxq
  · rcases hp with rfl | rfl | rfl | rfl
    · exact hx1 hxp
    · exact hx2 hxp
    · exact hx3 hxp
    · exact hx4 hxp

/-- K_4 Pairwise Cover Lemma: if every pair among 4 distinct tips {u1, u2, u3, u4} hits M at x,
    then at least 3 distinct tips hit M at x! -/
theorem k4_pairwise_cover_yields_three_hits
    (u1 u2 u3 u4 x : Nat) (M : List Edge)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu14 : u1 ≠ u4)
    (hu23 : u2 ≠ u3) (hu24 : u2 ≠ u4) (hu34 : u3 ≠ u4)
    (h12 : mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M)
    (h13 : mkEdge u1 x ∈ M ∨ mkEdge u3 x ∈ M)
    (h14 : mkEdge u1 x ∈ M ∨ mkEdge u4 x ∈ M)
    (h23 : mkEdge u2 x ∈ M ∨ mkEdge u3 x ∈ M)
    (h24 : mkEdge u2 x ∈ M ∨ mkEdge u4 x ∈ M)
    (h34 : mkEdge u3 x ∈ M ∨ mkEdge u4 x ∈ M) :
    ∃ a b c : Nat,
      InQuad u1 u2 u3 u4 a ∧ InQuad u1 u2 u3 u4 b ∧ InQuad u1 u2 u3 u4 c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      mkEdge a x ∈ M ∧ mkEdge b x ∈ M ∧ mkEdge c x ∈ M := by
  have q1 : InQuad u1 u2 u3 u4 u1 := Or.inl rfl
  have q2 : InQuad u1 u2 u3 u4 u2 := Or.inr (Or.inl rfl)
  have q3 : InQuad u1 u2 u3 u4 u3 := Or.inr (Or.inr (Or.inl rfl))
  have q4 : InQuad u1 u2 u3 u4 u4 := Or.inr (Or.inr (Or.inr rfl))
  rcases h12 with h1 | h2
  · rcases h23 with h2 | h3
    · rcases h34 with h3 | h4
      · exact ⟨u1, u2, u3, q1, q2, q3, hu12, hu13, hu23, h1, h2, h3⟩
      · exact ⟨u1, u2, u4, q1, q2, q4, hu12, hu14, hu24, h1, h2, h4⟩
    · rcases h24 with h2 | h4
      · exact ⟨u1, u2, u3, q1, q2, q3, hu12, hu13, hu23, h1, h2, h3⟩
      · exact ⟨u1, u3, u4, q1, q3, q4, hu13, hu14, hu34, h1, h3, h4⟩
  · rcases h13 with h1 | h3
    · rcases h34 with h3 | h4
      · exact ⟨u1, u2, u3, q1, q2, q3, hu12, hu13, hu23, h1, h2, h3⟩
      · exact ⟨u1, u2, u4, q1, q2, q4, hu12, hu14, hu24, h1, h2, h4⟩
    · rcases h14 with h1 | h4
      · exact ⟨u1, u2, u3, q1, q2, q3, hu12, hu13, hu23, h1, h2, h3⟩
      · exact ⟨u2, u3, u4, q2, q3, q4, hu23, hu24, hu34, h2, h3, h4⟩

/-- External Triple-Hit Lower Bound: each `x ∈ S_ext` forces >= 3 distinct missing star edges in M,
    proving `3 * S_ext.length ≤ M.length`. -/
theorem triple_hit_external_lower_bound (u1 u2 u3 u4 : Nat)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu14 : u1 ≠ u4)
    (hu23 : u2 ≠ u3) (hu24 : u2 ≠ u4) (hu34 : u3 ≠ u4)
    (S_ext : List Nat) :
    ∀ (M : List Edge),
      Nodup S_ext →
      (∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ x ≠ u4) →
      Nodup M →
      (∀ x ∈ S_ext,
        (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
        (mkEdge u1 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
        (mkEdge u1 x ∈ M ∨ mkEdge u4 x ∈ M) ∧
        (mkEdge u2 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
        (mkEdge u2 x ∈ M ∨ mkEdge u4 x ∈ M) ∧
        (mkEdge u3 x ∈ M ∨ mkEdge u4 x ∈ M)) →
      3 * S_ext.length ≤ M.length := by
  induction S_ext with
  | nil =>
    intro _ _ _ _ _
    exact Nat.zero_le _
  | cons x xs ih =>
    intro M hS_all hS_ne hM_nd hcov
    cases hS_all with
    | cons hx_not hS_nd =>
      have hx_ne := hS_ne x List.mem_cons_self
      rcases hcov x List.mem_cons_self with ⟨c12, c13, c14, c23, c24, c34⟩
      rcases k4_pairwise_cover_yields_three_hits u1 u2 u3 u4 x M
        hu12 hu13 hu14 hu23 hu24 hu34 c12 c13 c14 c23 c24 c34 with
        ⟨a, b, c, _ha, _hb, _hc, hab, hac, hbc, hma, hmb, hmc⟩
      rcases erase_one_spec hma hM_nd with ⟨M1, hlen1, hM1_nd, _, _, hkeep1⟩
      have hmb1 : mkEdge b x ∈ M1 := hkeep1 _ (support_pair_neq a b x hab).symm hmb
      rcases erase_one_spec hmb1 hM1_nd with ⟨M2, hlen2, hM2_nd, _, _, hkeep2⟩
      have hmc2 : mkEdge c x ∈ M2 :=
        hkeep2 _ (support_pair_neq b c x hbc).symm (hkeep1 _ (support_pair_neq a c x hac).symm hmc)
      rcases erase_one_spec hmc2 hM2_nd with ⟨M3, hlen3, hM3_nd, _, _, hkeep3⟩
      have keep_xs : ∀ (d y : Nat), y ∈ xs → InQuad u1 u2 u3 u4 d →
          mkEdge d y ∈ M → mkEdge d y ∈ M3 := by
        intro d y hy hd hm
        have hxy : x ≠ y := fun hEq => hx_not (hEq ▸ hy)
        have h1 : mkEdge d y ≠ mkEdge a x := fun hEq =>
          quad_hub_pairs_disjoint u1 u2 u3 u4 x y a d hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2 hxy hd hEq.symm
        have h2 : mkEdge d y ≠ mkEdge b x := fun hEq =>
          quad_hub_pairs_disjoint u1 u2 u3 u4 x y b d hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2 hxy hd hEq.symm
        have h3 : mkEdge d y ≠ mkEdge c x := fun hEq =>
          quad_hub_pairs_disjoint u1 u2 u3 u4 x y c d hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2 hxy hd hEq.symm
        exact hkeep3 _ h3 (hkeep2 _ h2 (hkeep1 _ h1 hm))
      have q1 : InQuad u1 u2 u3 u4 u1 := Or.inl rfl
      have q2 : InQuad u1 u2 u3 u4 u2 := Or.inr (Or.inl rfl)
      have q3 : InQuad u1 u2 u3 u4 u3 := Or.inr (Or.inr (Or.inl rfl))
      have q4 : InQuad u1 u2 u3 u4 u4 := Or.inr (Or.inr (Or.inr rfl))
      have hxs_ne : ∀ y ∈ xs, y ≠ u1 ∧ y ≠ u2 ∧ y ≠ u3 ∧ y ≠ u4 :=
        fun y hy => hS_ne y (List.mem_cons_of_mem x hy)
      have hxs_cov : ∀ y ∈ xs,
          (mkEdge u1 y ∈ M3 ∨ mkEdge u2 y ∈ M3) ∧
          (mkEdge u1 y ∈ M3 ∨ mkEdge u3 y ∈ M3) ∧
          (mkEdge u1 y ∈ M3 ∨ mkEdge u4 y ∈ M3) ∧
          (mkEdge u2 y ∈ M3 ∨ mkEdge u3 y ∈ M3) ∧
          (mkEdge u2 y ∈ M3 ∨ mkEdge u4 y ∈ M3) ∧
          (mkEdge u3 y ∈ M3 ∨ mkEdge u4 y ∈ M3) := by
        intro y hy
        rcases hcov y (List.mem_cons_of_mem x hy) with ⟨e12, e13, e14, e23, e24, e34⟩
        exact ⟨e12.elim (fun h => Or.inl (keep_xs u1 y hy q1 h)) (fun h => Or.inr (keep_xs u2 y hy q2 h)),
               e13.elim (fun h => Or.inl (keep_xs u1 y hy q1 h)) (fun h => Or.inr (keep_xs u3 y hy q3 h)),
               e14.elim (fun h => Or.inl (keep_xs u1 y hy q1 h)) (fun h => Or.inr (keep_xs u4 y hy q4 h)),
               e23.elim (fun h => Or.inl (keep_xs u2 y hy q2 h)) (fun h => Or.inr (keep_xs u3 y hy q3 h)),
               e24.elim (fun h => Or.inl (keep_xs u2 y hy q2 h)) (fun h => Or.inr (keep_xs u4 y hy q4 h)),
               e34.elim (fun h => Or.inl (keep_xs u3 y hy q3 h)) (fun h => Or.inr (keep_xs u4 y hy q4 h))⟩
      have hrec := ih M3 hS_nd hxs_ne hM3_nd hxs_cov
      change 3 * (xs.length + 1) ≤ M.length
      omega

/-- K_3 Triangle 2-Hit Extraction Lemma: among 3 pairwise-covered edges on {u1, u2, u3},
    at least 2 distinct edges belong to M. -/
theorem k3_triangle_two_internal_hits (u1 u2 u3 : Nat) (M : List Edge)
    (hu12 : u1 ≠ u2) (hu23 : u2 ≠ u3) (hu13 : u1 ≠ u3)
    (c1 : mkEdge u1 u3 ∈ M ∨ mkEdge u2 u3 ∈ M)
    (c2 : mkEdge u2 u1 ∈ M ∨ mkEdge u3 u1 ∈ M)
    (c3 : mkEdge u3 u2 ∈ M ∨ mkEdge u1 u2 ∈ M) :
    ∃ p1 q1 p2 q2 : Nat,
      (p1 = u1 ∨ p1 = u2 ∨ p1 = u3) ∧ (q1 = u1 ∨ q1 = u2 ∨ q1 = u3) ∧
      (p2 = u1 ∨ p2 = u2 ∨ p2 = u3) ∧ (q2 = u1 ∨ q2 = u2 ∨ q2 = u3) ∧
      mkEdge p1 q1 ≠ mkEdge p2 q2 ∧
      mkEdge p1 q1 ∈ M ∧ mkEdge p2 q2 ∈ M := by
  have c2' : mkEdge u1 u2 ∈ M ∨ mkEdge u1 u3 ∈ M := by
    rw [mkEdge_comm u2 u1, mkEdge_comm u3 u1] at c2; exact c2
  have c3' : mkEdge u2 u3 ∈ M ∨ mkEdge u1 u2 ∈ M := by
    rw [mkEdge_comm u3 u2] at c3; exact c3
  have hne_13_23 : mkEdge u1 u3 ≠ mkEdge u2 u3 := support_pair_neq u1 u2 u3 hu12
  have hne_13_12 : mkEdge u1 u3 ≠ mkEdge u1 u2 := by
    rw [mkEdge_comm u1 u3, mkEdge_comm u1 u2]
    exact (support_pair_neq u2 u3 u1 hu23).symm
  have hne_23_12 : mkEdge u2 u3 ≠ mkEdge u1 u2 := by
    rw [mkEdge_comm u2 u3]
    exact (support_pair_neq u1 u3 u2 hu13).symm
  have t1 : u1 = u1 ∨ u1 = u2 ∨ u1 = u3 := Or.inl rfl
  have t2 : u2 = u1 ∨ u2 = u2 ∨ u2 = u3 := Or.inr (Or.inl rfl)
  have t3 : u3 = u1 ∨ u3 = u2 ∨ u3 = u3 := Or.inr (Or.inr rfl)
  rcases c1 with h13 | h23
  · rcases c3' with h23' | h12
    · exact ⟨u1, u3, u2, u3, t1, t3, t2, t3, hne_13_23, h13, h23'⟩
    · exact ⟨u1, u3, u1, u2, t1, t3, t1, t2, hne_13_12, h13, h12⟩
  · rcases c2' with h12 | h13'
    · exact ⟨u2, u3, u1, u2, t2, t3, t1, t2, hne_23_12, h23, h12⟩
    · exact ⟨u1, u3, u2, u3, t1, t3, t2, t3, hne_13_23, h13', h23⟩

/-- K_3 Star 2-Hit Extraction Lemma at tip u4: among `{mkEdge u1 u4, mkEdge u2 u4, mkEdge u3 u4}`,
    pairwise coverage forces at least 2 distinct edges in M (all disjoint from `{u1, u2, u3}`-triangle edges!). -/
theorem k3_star_u4_two_internal_hits (u1 u2 u3 u4 : Nat) (M : List Edge)
    (hu12 : u1 ≠ u2) (hu23 : u2 ≠ u3) (hu13 : u1 ≠ u3)
    (d12 : mkEdge u1 u4 ∈ M ∨ mkEdge u2 u4 ∈ M)
    (d23 : mkEdge u2 u4 ∈ M ∨ mkEdge u3 u4 ∈ M)
    (d31 : mkEdge u3 u4 ∈ M ∨ mkEdge u1 u4 ∈ M) :
    ∃ r1 r2 : Nat,
      (r1 = u1 ∨ r1 = u2 ∨ r1 = u3) ∧
      (r2 = u1 ∨ r2 = u2 ∨ r2 = u3) ∧
      r1 ≠ r2 ∧
      mkEdge r1 u4 ∈ M ∧ mkEdge r2 u4 ∈ M := by
  have t1 : u1 = u1 ∨ u1 = u2 ∨ u1 = u3 := Or.inl rfl
  have t2 : u2 = u1 ∨ u2 = u2 ∨ u2 = u3 := Or.inr (Or.inl rfl)
  have t3 : u3 = u1 ∨ u3 = u2 ∨ u3 = u3 := Or.inr (Or.inr rfl)
  rcases d12 with h1 | h2
  · rcases d23 with h2' | h3
    · exact ⟨u1, u2, t1, t2, hu12, h1, h2'⟩
    · exact ⟨u1, u3, t1, t3, hu13, h1, h3⟩
  · rcases d31 with h3 | h1'
    · exact ⟨u2, u3, t2, t3, hu23, h2, h3⟩
    · exact ⟨u1, u2, t1, t2, hu12, h1', h2⟩

/-- Theorem T3-Core (4-Book Internal + External Missing-Edge Lower Bound):
    Proves BOTH the prompt-specified `3 * S_ext.length + 3 ≤ M.length` AND the sharp
    `3 * S_ext.length + 4 ≤ M.length` (2 internal edges in `{u1,u2,u3}` + 2 internal edges incident to `u4`). -/
theorem four_book_internal_external_lower_bound (u1 u2 u3 u4 : Nat)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu14 : u1 ≠ u4)
    (hu23 : u2 ≠ u3) (hu24 : u2 ≠ u4) (hu34 : u3 ≠ u4)
    (S_ext : List Nat) (M : List Edge)
    (hS_nd : Nodup S_ext)
    (hS_ne : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ x ≠ u4)
    (hM_nd : Nodup M)
    (hExt : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
      (mkEdge u1 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
      (mkEdge u1 x ∈ M ∨ mkEdge u4 x ∈ M) ∧
      (mkEdge u2 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
      (mkEdge u2 x ∈ M ∨ mkEdge u4 x ∈ M) ∧
      (mkEdge u3 x ∈ M ∨ mkEdge u4 x ∈ M))
    (hIntTri :
      (mkEdge u1 u3 ∈ M ∨ mkEdge u2 u3 ∈ M) ∧
      (mkEdge u2 u1 ∈ M ∨ mkEdge u3 u1 ∈ M) ∧
      (mkEdge u3 u2 ∈ M ∨ mkEdge u1 u2 ∈ M))
    (hIntU4 :
      (mkEdge u1 u4 ∈ M ∨ mkEdge u2 u4 ∈ M) ∧
      (mkEdge u2 u4 ∈ M ∨ mkEdge u3 u4 ∈ M) ∧
      (mkEdge u3 u4 ∈ M ∨ mkEdge u1 u4 ∈ M)) :
    3 * S_ext.length + 3 ≤ M.length ∧ 3 * S_ext.length + 4 ≤ M.length := by
  rcases hIntTri with ⟨c1, c2, c3⟩
  rcases k3_triangle_two_internal_hits u1 u2 u3 M hu12 hu23 hu13 c1 c2 c3 with
    ⟨p1, q1, p2, q2, hp1, hq1, hp2, hq2, hne_pq, hmpq1, hmpq2⟩
  rcases hIntU4 with ⟨d12, d23, d31⟩
  rcases k3_star_u4_two_internal_hits u1 u2 u3 u4 M hu12 hu23 hu13 d12 d23 d31 with
    ⟨r1, r2, hr1, hr2, hne_r, hmr1, hmr2⟩
  have toQuad : ∀ z : Nat, (z = u1 ∨ z = u2 ∨ z = u3) → InQuad u1 u2 u3 u4 z := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have u4_not_tri : ∀ z : Nat, (z = u1 ∨ z = u2 ∨ z = u3) → u4 ≠ z := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hu14.symm
    · exact hu24.symm
    · exact hu34.symm
  have star_ne_tri : ∀ (r p q : Nat),
      (p = u1 ∨ p = u2 ∨ p = u3) → (q = u1 ∨ q = u2 ∨ q = u3) →
      mkEdge r u4 ≠ mkEdge p q := by
    intro r p q hp hq hEq
    rcases (mkEdge_eq_iff r u4 p q).mp hEq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact u4_not_tri q hq h2
    · exact u4_not_tri p hp h2
  rcases erase_one_spec hmpq1 hM_nd with ⟨M1, hlen1, hM1_nd, _, _, hk1⟩
  have hmpq2_1 : mkEdge p2 q2 ∈ M1 := hk1 _ hne_pq.symm hmpq2
  rcases erase_one_spec hmpq2_1 hM1_nd with ⟨M2, hlen2, hM2_nd, _, _, hk2⟩
  have hmr1_2 : mkEdge r1 u4 ∈ M2 :=
    hk2 _ (star_ne_tri r1 p2 q2 hp2 hq2) (hk1 _ (star_ne_tri r1 p1 q1 hp1 hq1) hmr1)
  rcases erase_one_spec hmr1_2 hM2_nd with ⟨M3, hlen3, hM3_nd, _, _, hk3⟩
  have hmr2_3 : mkEdge r2 u4 ∈ M3 :=
    hk3 _ (support_pair_neq r1 r2 u4 hne_r).symm
      (hk2 _ (star_ne_tri r2 p2 q2 hp2 hq2) (hk1 _ (star_ne_tri r2 p1 q1 hp1 hq1) hmr2))
  rcases erase_one_spec hmr2_3 hM3_nd with ⟨M4, hlen4, hM4_nd, _, _, hk4⟩
  have q_u4 : InQuad u1 u2 u3 u4 u4 := Or.inr (Or.inr (Or.inr rfl))
  have keep_ext : ∀ (c x : Nat), x ∈ S_ext → mkEdge c x ∈ M → mkEdge c x ∈ M4 := by
    intro c x hx hm
    rcases hS_ne x hx with ⟨hx1, hx2, hx3, hx4⟩
    have n1 : mkEdge c x ≠ mkEdge p1 q1 :=
      quad_internal_external_edge_neq u1 u2 u3 u4 p1 q1 c x hx1 hx2 hx3 hx4 (toQuad p1 hp1) (toQuad q1 hq1)
    have n2 : mkEdge c x ≠ mkEdge p2 q2 :=
      quad_internal_external_edge_neq u1 u2 u3 u4 p2 q2 c x hx1 hx2 hx3 hx4 (toQuad p2 hp2) (toQuad q2 hq2)
    have n3 : mkEdge c x ≠ mkEdge r1 u4 :=
      quad_internal_external_edge_neq u1 u2 u3 u4 r1 u4 c x hx1 hx2 hx3 hx4 (toQuad r1 hr1) q_u4
    have n4 : mkEdge c x ≠ mkEdge r2 u4 :=
      quad_internal_external_edge_neq u1 u2 u3 u4 r2 u4 c x hx1 hx2 hx3 hx4 (toQuad r2 hr2) q_u4
    exact hk4 _ n4 (hk3 _ n3 (hk2 _ n2 (hk1 _ n1 hm)))
  have hExt4 : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M4 ∨ mkEdge u2 x ∈ M4) ∧
      (mkEdge u1 x ∈ M4 ∨ mkEdge u3 x ∈ M4) ∧
      (mkEdge u1 x ∈ M4 ∨ mkEdge u4 x ∈ M4) ∧
      (mkEdge u2 x ∈ M4 ∨ mkEdge u3 x ∈ M4) ∧
      (mkEdge u2 x ∈ M4 ∨ mkEdge u4 x ∈ M4) ∧
      (mkEdge u3 x ∈ M4 ∨ mkEdge u4 x ∈ M4) := by
    intro x hx
    rcases hExt x hx with ⟨e12, e13, e14, e23, e24, e34⟩
    exact ⟨e12.elim (fun h => Or.inl (keep_ext u1 x hx h)) (fun h => Or.inr (keep_ext u2 x hx h)),
           e13.elim (fun h => Or.inl (keep_ext u1 x hx h)) (fun h => Or.inr (keep_ext u3 x hx h)),
           e14.elim (fun h => Or.inl (keep_ext u1 x hx h)) (fun h => Or.inr (keep_ext u4 x hx h)),
           e23.elim (fun h => Or.inl (keep_ext u2 x hx h)) (fun h => Or.inr (keep_ext u3 x hx h)),
           e24.elim (fun h => Or.inl (keep_ext u2 x hx h)) (fun h => Or.inr (keep_ext u4 x hx h)),
           e34.elim (fun h => Or.inl (keep_ext u3 x hx h)) (fun h => Or.inr (keep_ext u4 x hx h))⟩
  have hlb := triple_hit_external_lower_bound u1 u2 u3 u4
    hu12 hu13 hu14 hu23 hu24 hu34 S_ext M4 hS_nd hS_ne hM4_nd hExt4
  exact ⟨by omega, by omega⟩

/-- End-to-End Hypergraph 4-Book Theorem (Theorem T3):
    Directly derives `3 * S_ext.length + 3 ≤ M.length` (and sharp `3 * S_ext.length + 4 ≤ M.length`)
    from `ForbiddenFree F` and 4 off-star triples `{a,b,u1}, {a,b,u2}, {a,b,u3}, {a,b,u4}` in `F`. -/
theorem four_book_hypergraph_lower_bound
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 a b u1 u2 u3 u4 : Nat)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b)
    (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (hv0u3 : v0 ≠ u3) (hv0u4 : v0 ≠ u4)
    (hab : a ≠ b)
    (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hau3 : a ≠ u3) (hau4 : a ≠ u4)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbu3 : b ≠ u3) (hbu4 : b ≠ u4)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu14 : u1 ≠ u4)
    (hu23 : u2 ≠ u3) (hu24 : u2 ≠ u4) (hu34 : u3 ≠ u4)
    (S_ext : List Nat) (M : List Edge)
    (hS_nd : Nodup S_ext)
    (hS_disj : ∀ x ∈ S_ext,
      x ≠ v0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ x ≠ u4)
    (hM_nd : Nodup M)
    (hMiss : ∀ u v : Nat, ¬ F (Triple.mk v0 u v) → mkEdge u v ∈ M)
    (hT1 : F (Triple.mk a b u1))
    (hT2 : F (Triple.mk a b u2))
    (hT3 : F (Triple.mk a b u3))
    (hT4 : F (Triple.mk a b u4)) :
    3 * S_ext.length + 3 ≤ M.length ∧ 3 * S_ext.length + 4 ≤ M.length := by
  have hS_ne : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ x ≠ u4 := by
    intro x hx
    rcases hS_disj x hx with ⟨_, _, _, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  have hExt : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
      (mkEdge u1 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
      (mkEdge u1 x ∈ M ∨ mkEdge u4 x ∈ M) ∧
      (mkEdge u2 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
      (mkEdge u2 x ∈ M ∨ mkEdge u4 x ∈ M) ∧
      (mkEdge u3 x ∈ M ∨ mkEdge u4 x ∈ M) := by
    intro x hx
    rcases hS_disj x hx with ⟨hxv0, hxa, hxb, hxu1, hxu2, hxu3, hxu4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact two_inter_missing_edge_or F hFree M v0 a b u1 u2 x hMiss
        hv0a hv0b hv0u1 hv0u2 hxv0.symm hab hau1 hau2 hxa.symm hbu1 hbu2 hxb.symm
        hu12 hxu1.symm hxu2.symm hT1 hT2
    · exact two_inter_missing_edge_or F hFree M v0 a b u1 u3 x hMiss
        hv0a hv0b hv0u1 hv0u3 hxv0.symm hab hau1 hau3 hxa.symm hbu1 hbu3 hxb.symm
        hu13 hxu1.symm hxu3.symm hT1 hT3
    · exact two_inter_missing_edge_or F hFree M v0 a b u1 u4 x hMiss
        hv0a hv0b hv0u1 hv0u4 hxv0.symm hab hau1 hau4 hxa.symm hbu1 hbu4 hxb.symm
        hu14 hxu1.symm hxu4.symm hT1 hT4
    · exact two_inter_missing_edge_or F hFree M v0 a b u2 u3 x hMiss
        hv0a hv0b hv0u2 hv0u3 hxv0.symm hab hau2 hau3 hxa.symm hbu2 hbu3 hxb.symm
        hu23 hxu2.symm hxu3.symm hT2 hT3
    · exact two_inter_missing_edge_or F hFree M v0 a b u2 u4 x hMiss
        hv0a hv0b hv0u2 hv0u4 hxv0.symm hab hau2 hau4 hxa.symm hbu2 hbu4 hxb.symm
        hu24 hxu2.symm hxu4.symm hT2 hT4
    · exact two_inter_missing_edge_or F hFree M v0 a b u3 u4 x hMiss
        hv0a hv0b hv0u3 hv0u4 hxv0.symm hab hau3 hau4 hxa.symm hbu3 hbu4 hxb.symm
        hu34 hxu3.symm hxu4.symm hT3 hT4
  have hIntTri :
      (mkEdge u1 u3 ∈ M ∨ mkEdge u2 u3 ∈ M) ∧
      (mkEdge u2 u1 ∈ M ∨ mkEdge u3 u1 ∈ M) ∧
      (mkEdge u3 u2 ∈ M ∨ mkEdge u1 u2 ∈ M) := by
    refine ⟨?_, ?_, ?_⟩
    · exact two_inter_missing_edge_or F hFree M v0 a b u1 u2 u3 hMiss
        hv0a hv0b hv0u1 hv0u2 hv0u3 hab hau1 hau2 hau3 hbu1 hbu2 hbu3
        hu12 hu13 hu23 hT1 hT2
    · exact two_inter_missing_edge_or F hFree M v0 a b u2 u3 u1 hMiss
        hv0a hv0b hv0u2 hv0u3 hv0u1 hab hau2 hau3 hau1 hbu2 hbu3 hbu1
        hu23 hu12.symm hu13.symm hT2 hT3
    · exact two_inter_missing_edge_or F hFree M v0 a b u3 u1 u2 hMiss
        hv0a hv0b hv0u3 hv0u1 hv0u2 hab hau3 hau1 hau2 hbu3 hbu1 hbu2
        hu13.symm hu23.symm hu12 hT3 hT1
  have hIntU4 :
      (mkEdge u1 u4 ∈ M ∨ mkEdge u2 u4 ∈ M) ∧
      (mkEdge u2 u4 ∈ M ∨ mkEdge u3 u4 ∈ M) ∧
      (mkEdge u3 u4 ∈ M ∨ mkEdge u1 u4 ∈ M) := by
    refine ⟨?_, ?_, ?_⟩
    · exact two_inter_missing_edge_or F hFree M v0 a b u1 u2 u4 hMiss
        hv0a hv0b hv0u1 hv0u2 hv0u4 hab hau1 hau2 hau4 hbu1 hbu2 hbu4
        hu12 hu14 hu24 hT1 hT2
    · exact two_inter_missing_edge_or F hFree M v0 a b u2 u3 u4 hMiss
        hv0a hv0b hv0u2 hv0u3 hv0u4 hab hau2 hau3 hau4 hbu2 hbu3 hbu4
        hu23 hu24 hu34 hT2 hT3
    · exact two_inter_missing_edge_or F hFree M v0 a b u3 u1 u4 hMiss
        hv0a hv0b hv0u3 hv0u1 hv0u4 hab hau3 hau1 hau4 hbu3 hbu1 hbu4
        hu13.symm hu34 hu14 hT3 hT1
  exact four_book_internal_external_lower_bound u1 u2 u3 u4
    hu12 hu13 hu14 hu23 hu24 hu34 S_ext M hS_nd hS_ne hM_nd hExt hIntTri hIntU4

/-- Theorem T3-Cor1: At `k = n - 2` (`g = 3`), `3 * (n - 7) + 3 = 3 * n - 18 ≤ n - 2`
    is universally impossible (`False`) for ALL `n >= 9` (in particular for `n = 15..19`)! -/
theorem kn2_forbids_four_book_spine (n k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn : 9 ≤ n) (hk : k = n - 2) (hS : S_ext.length = n - 7) (hM : M.length = k)
    (hlb : 3 * S_ext.length + 3 ≤ M.length) :
    False := by
  omega

/-- Sharp Corollary: Using the `+ 4` internal bound (`3 * n - 17 ≤ n - 2`), 4-book spines are
    impossible at `k = n - 2` even at `n = 8` (`n >= 8`)! -/
theorem kn2_forbids_four_book_spine_sharp_n8 (n k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn : 8 ≤ n) (hk : k = n - 2) (hS : S_ext.length = n - 7) (hM : M.length = k)
    (hlb4 : 3 * S_ext.length + 4 ≤ M.length) :
    False := by
  omega

/-- General `g`-gap (`k = n - 5 + g`) 4-Book Obstruction: impossible whenever `g + 13 ≤ 2 * n`. -/
theorem general_gap_forbids_four_book_spine (n g k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn7 : 7 ≤ n) (hgn : g + 13 ≤ 2 * n) (hk : k = n - 5 + g)
    (hS : S_ext.length = n - 7) (hM : M.length = k)
    (hlb4 : 3 * S_ext.length + 4 ≤ M.length) :
    False := by
  omega

/-! ## Section 4: (T4) `k = n - 2` (`g = 3`) Residue-Exact Division Identity & `n = 15..19` Thresholds -/

def choose2 (m : Nat) : Nat := (m * (m - 1)) / 2

def starMatchingBase (n : Nat) : Nat :=
  choose2 (n - 1) + (n - 1) / 3

def kn2TauCeiling (n tau : Nat) : Nat :=
  choose2 (n - 1) - (n - 2) + (2 * n - 3) / 3 + tau

theorem n_minus_2_le_choose2_pred (n : Nat) (hn : 4 ≤ n) :
    n - 2 ≤ choose2 (n - 1) := by
  unfold choose2
  by_cases h6 : 6 ≤ n
  · have heq : n - 1 - 1 = n - 2 := by omega
    rw [heq]
    have hge4 : 4 ≤ n - 2 := by omega
    have hmul : (n - 1) * 4 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_left (n - 1) hge4
    omega
  · have h45 : n = 4 ∨ n = 5 := by omega
    rcases h45 with rfl | rfl <;> omega

/-- `k = n - 2` (`g = 3`) Vertex-Cover Ceiling:
    If removing `tau` triples from `F'` destroys all 2-intersections leaving a linear subfamily `F_0`
    with `3 * f0 ≤ (n - 1) + (n - 2) = 2 * n - 3`, then `|F| ≤ kn2TauCeiling n tau`. -/
theorem kn2_vertex_cover_ceiling
    (n tau fPrime f0 : Nat)
    (_hn : 4 ≤ n)
    (hCover : fPrime ≤ f0 + tau)
    (hLinear : 3 * f0 ≤ (n - 1) + (n - 2)) :
    choose2 (n - 1) - (n - 2) + fPrime ≤ kn2TauCeiling n tau := by
  unfold kn2TauCeiling
  omega

/-- Theorem T4-Id (`k = n - 2` Residue-Exact Division Identity across all `n mod 3`):
    For EVERY `n >= 2`,
      `(2 * n - 3) / 3 + (n - 1) / 3 = n - 2`
    and equivalently
      `(2 * n - 3) / 3 + 2 * ((n - 1) / 3) = (n - 2) + (n - 1) / 3`,
    as well as `(2 * n - 3) / 3 + (2 * n - 3) / 3 ≤ 4 * (n / 3) + 1`. -/
theorem kn2_residue_exact_division_identity (n : Nat) (hn : 2 ≤ n) :
    (2 * n - 3) / 3 + (n - 1) / 3 = n - 2 ∧
    (2 * n - 3) / 3 + 2 * ((n - 1) / 3) = (n - 2) + (n - 1) / 3 ∧
    (2 * n - 3) / 3 + (2 * n - 3) / 3 ≤ 4 * (n / 3) + 1 := by
  have hdm : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  generalize n / 3 = q at hdm ⊢
  rcases hmod with hr | hr | hr <;> omega

/-- Theorem T4-Strict (`kn2_tau_strict_obstruction`):
    For EVERY `n >= 4`, at `k = n - 2` (`g = 3`):
      (1) If `tau < 2 * ((n - 1) / 3)`, then `|F| < starMatchingBase n` strictly!
      (2) If `tau ≤ 2 * ((n - 1) / 3)`, then `|F| ≤ starMatchingBase n`.
      (3) Any family beating `starMatchingBase n` at `k = n - 2` MUST satisfy
          `2 * ((n - 1) / 3) + 1 ≤ tau` (`tau(G_2(F')) >= 2 * floor((n-1)/3) + 1`). -/
theorem kn2_tau_strict_obstruction
    (n tau fPrime f0 : Nat)
    (hn : 4 ≤ n)
    (hCover : fPrime ≤ f0 + tau)
    (hLinear : 3 * f0 ≤ (n - 1) + (n - 2)) :
    (tau < 2 * ((n - 1) / 3) → choose2 (n - 1) - (n - 2) + fPrime < starMatchingBase n) ∧
    (tau ≤ 2 * ((n - 1) / 3) → choose2 (n - 1) - (n - 2) + fPrime ≤ starMatchingBase n) ∧
    (starMatchingBase n < choose2 (n - 1) - (n - 2) + fPrime → 2 * ((n - 1) / 3) + 1 ≤ tau) := by
  have hle : n - 2 ≤ choose2 (n - 1) := n_minus_2_le_choose2_pred n hn
  have hCeil := kn2_vertex_cover_ceiling n tau fPrime f0 hn hCover hLinear
  unfold kn2TauCeiling at hCeil
  have hId := (kn2_residue_exact_division_identity n (by omega)).2.1
  unfold starMatchingBase
  generalize choose2 (n - 1) = c at hle hCeil ⊢
  generalize (2 * n - 3) / 3 = a at hCeil hId
  generalize (n - 1) / 3 = d at hId ⊢
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; omega)

/-- Theorem T4-Thresholds (`n = 15..19` Exact `S(n) = [95, 110, 125, 141, 159]` and
    Mandatory `tau >= tau_min(n) = [9, 11, 11, 11, 13]` Lower Bounds at `k = n - 2`):
    Also compares the locked affine/punctured projective designs (`80 < 110`, `104 < 125`,
    `129 < 141`, `154 < 159`) against `S(n)`, and the `n = 20` phase flip (`180 > 177 = S(20)`). -/
theorem kn2_n15_to_n19_exact_tau_thresholds :
    starMatchingBase 15 = 95 ∧
    starMatchingBase 16 = 110 ∧
    starMatchingBase 17 = 125 ∧
    starMatchingBase 18 = 141 ∧
    starMatchingBase 19 = 159 ∧
    starMatchingBase 20 = 177 ∧
    (∀ tau fPrime f0 : Nat, fPrime ≤ f0 + tau → 3 * f0 ≤ 14 + 13 →
      starMatchingBase 15 < choose2 14 - 13 + fPrime → 9 ≤ tau) ∧
    (∀ tau fPrime f0 : Nat, fPrime ≤ f0 + tau → 3 * f0 ≤ 15 + 14 →
      starMatchingBase 16 < choose2 15 - 14 + fPrime → 11 ≤ tau) ∧
    (∀ tau fPrime f0 : Nat, fPrime ≤ f0 + tau → 3 * f0 ≤ 16 + 15 →
      starMatchingBase 17 < choose2 16 - 15 + fPrime → 11 ≤ tau) ∧
    (∀ tau fPrime f0 : Nat, fPrime ≤ f0 + tau → 3 * f0 ≤ 17 + 16 →
      starMatchingBase 18 < choose2 17 - 16 + fPrime → 11 ≤ tau) ∧
    (∀ tau fPrime f0 : Nat, fPrime ≤ f0 + tau → 3 * f0 ≤ 18 + 17 →
      starMatchingBase 19 < choose2 18 - 17 + fPrime → 13 ≤ tau) ∧
    (20 * 4 < starMatchingBase 16 ∧
     4 * 10 + 16 * 4 < starMatchingBase 17 ∧
     3 * 1 + 9 * 4 + 9 * 10 < starMatchingBase 18 ∧
     1 * 1 + 8 * 4 + 12 * 10 < starMatchingBase 19 ∧
     starMatchingBase 20 < 5 * 4 + 16 * 10) := by
  have h15 : starMatchingBase 15 = 95 := rfl
  have h16 : starMatchingBase 16 = 110 := rfl
  have h17 : starMatchingBase 17 = 125 := rfl
  have h18 : starMatchingBase 18 = 141 := rfl
  have h19 : starMatchingBase 19 = 159 := rfl
  have h20 : starMatchingBase 20 = 177 := rfl
  refine ⟨h15, h16, h17, h18, h19, h20, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau fPrime f0 hc hl hgt
    have h := (kn2_tau_strict_obstruction 15 tau fPrime f0 (by omega) hc hl).2.2 hgt
    omega
  · intro tau fPrime f0 hc hl hgt
    have h := (kn2_tau_strict_obstruction 16 tau fPrime f0 (by omega) hc hl).2.2 hgt
    omega
  · intro tau fPrime f0 hc hl hgt
    have h := (kn2_tau_strict_obstruction 17 tau fPrime f0 (by omega) hc hl).2.2 hgt
    omega
  · intro tau fPrime f0 hc hl hgt
    have h := (kn2_tau_strict_obstruction 18 tau fPrime f0 (by omega) hc hl).2.2 hgt
    omega
  · intro tau fPrime f0 hc hl hgt
    have h := (kn2_tau_strict_obstruction 19 tau fPrime f0 (by omega) hc hl).2.2 hgt
    omega
  · rw [h16, h17, h18, h19, h20]
    omega

end Erdos643AffinePg24JammingAndKn2
