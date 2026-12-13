/-!
  File: e643/Erdos643MultiGapKn3Obstruction20261213.lean
  Date: 2026-12-13 UTC
  Wave: KOMUTAN-DALGA-20261213-22-faruki985310 (Subagent Arm 4)
  Task: IS-E643-ARAMA-01 + Handoffs DVR-28C684218F53 & DVR-3AFFC82EC3D9
  Account: faruki985310@gmail.com

  Pure-Init Lean 4.36.0 Formalization (Zero Mathlib imports, Zero unproved holes, Zero boolean-reflection tactics, Zero ASCII-36 characters):
    Multi-Gap (k = n - 3 and general g-gap) Structural Obstructions for Erdos Problem #643
    (t = 3: 3-uniform hypergraphs F avoiding four distinct triples A, B, C, D with
    A u B = C u D and A n B = C n D = empty).
-/

namespace Erdos643MultiGapKn3

structure Triple where
  x : Nat
  y : Nat
  z : Nat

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

theorem one_inter_creates_quadruple
    (v0 w a b c d : Nat)
    (hv0w : v0 ≠ w) (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0c : v0 ≠ c) (hv0d : v0 ≠ d)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) (hwd : w ≠ d)
    (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d) :
    DisjointT (Triple.mk w a b) (Triple.mk v0 c d) ∧
    DisjointT (Triple.mk w c d) (Triple.mk v0 a b) ∧
    SameUnion (Triple.mk w a b) (Triple.mk v0 c d) (Triple.mk w c d) (Triple.mk v0 a b) ∧
    DistinctT (Triple.mk w a b) (Triple.mk v0 c d) ∧
    DistinctT (Triple.mk w a b) (Triple.mk w c d) ∧
    DistinctT (Triple.mk w a b) (Triple.mk v0 a b) ∧
    DistinctT (Triple.mk v0 c d) (Triple.mk w c d) ∧
    DistinctT (Triple.mk v0 c d) (Triple.mk v0 a b) ∧
    DistinctT (Triple.mk w c d) (Triple.mk v0 a b) := by
  unfold DisjointT SameUnion DistinctT memT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl
    · exact hv0w.symm rfl
    · exact hwc rfl
    · exact hwd rfl
    · exact hv0a.symm rfl
    · exact hac rfl
    · exact had rfl
    · exact hv0b.symm rfl
    · exact hbc rfl
    · exact hbd rfl
  · intro z hz1 hz2
    rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl
    · exact hv0w.symm rfl
    · exact hwa rfl
    · exact hwb rfl
    · exact hv0c.symm rfl
    · exact hac.symm rfl
    · exact hbc.symm rfl
    · exact hv0d.symm rfl
    · exact had.symm rfl
    · exact hbd.symm rfl
  · intro z
    constructor
    · intro h
      rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
    · intro h
      rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
  · refine ⟨w, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with rfl | rfl | rfl
    · exact hv0w.symm rfl
    · exact hwc rfl
    · exact hwd rfl
  · refine ⟨a, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with rfl | rfl | rfl
    · exact hwa.symm rfl
    · exact hac rfl
    · exact had rfl
  · refine ⟨w, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with rfl | rfl | rfl
    · exact hv0w.symm rfl
    · exact hwa rfl
    · exact hwb rfl
  · refine ⟨v0, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with rfl | rfl | rfl
    · exact hv0w rfl
    · exact hv0c rfl
    · exact hv0d rfl
  · refine ⟨c, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with rfl | rfl | rfl
    · exact hv0c.symm rfl
    · exact hac.symm rfl
    · exact hbc.symm rfl
  · refine ⟨w, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with rfl | rfl | rfl
    · exact hv0w.symm rfl
    · exact hwa rfl
    · exact hwb rfl

theorem one_inter_forces_missing_star_triple
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 w a b c d : Nat)
    (hv0w : v0 ≠ w) (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0c : v0 ≠ c) (hv0d : v0 ≠ d)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) (hwd : w ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hT1 : F (Triple.mk w a b)) (hT2 : F (Triple.mk w c d))
    (hS1 : F (Triple.mk v0 a b)) (hS2 : F (Triple.mk v0 c d)) :
    False := by
  have hQ := one_inter_creates_quadruple v0 w a b c d
    hv0w hv0a hv0b hv0c hv0d hwa hwb hwc hwd hab hac had hbc hbd hcd
  rcases hQ with ⟨hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩
  exact hFree (Triple.mk w a b) (Triple.mk v0 c d) (Triple.mk w c d) (Triple.mk v0 a b)
    ⟨hT1, hS2, hT2, hS1, hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumMinusOne : List Nat → Nat
  | [] => 0
  | x :: xs => (x - 1) + sumMinusOne xs

theorem sumList_le_sumMinusOne_add_len (degs : List Nat) :
    sumList degs ≤ sumMinusOne degs + degs.length := by
  induction degs with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    change d + sumList ds ≤ ((d - 1) + sumMinusOne ds) + (ds.length + 1)
    omega

theorem linear_offstar_triple_bound
    (degs : List Nat) (f0 k : Nat)
    (hInc : 3 * f0 = sumList degs)
    (hMiss : sumMinusOne degs ≤ k) :
    3 * f0 ≤ degs.length + k := by
  have h1 := sumList_le_sumMinusOne_add_len degs
  omega

theorem two_inter_creates_quadruple
    (v0 a b u1 u2 x : Nat)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (_hv0x : v0 ≠ x)
    (_hab : a ≠ b) (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hax : a ≠ x)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbx : b ≠ x)
    (hu1u2 : u1 ≠ u2) (hu1x : u1 ≠ x) (hu2x : u2 ≠ x) :
    DisjointT (Triple.mk a b u1) (Triple.mk v0 u2 x) ∧
    DisjointT (Triple.mk a b u2) (Triple.mk v0 u1 x) ∧
    SameUnion (Triple.mk a b u1) (Triple.mk v0 u2 x) (Triple.mk a b u2) (Triple.mk v0 u1 x) ∧
    DistinctT (Triple.mk a b u1) (Triple.mk v0 u2 x) ∧
    DistinctT (Triple.mk a b u1) (Triple.mk a b u2) ∧
    DistinctT (Triple.mk a b u1) (Triple.mk v0 u1 x) ∧
    DistinctT (Triple.mk v0 u2 x) (Triple.mk a b u2) ∧
    DistinctT (Triple.mk v0 u2 x) (Triple.mk v0 u1 x) ∧
    DistinctT (Triple.mk a b u2) (Triple.mk v0 u1 x) := by
  unfold DisjointT SameUnion DistinctT memT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

theorem two_inter_forces_missing_star_triple
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 a b u1 u2 x : Nat)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (hv0x : v0 ≠ x)
    (hab : a ≠ b) (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hax : a ≠ x)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbx : b ≠ x)
    (hu1u2 : u1 ≠ u2) (hu1x : u1 ≠ x) (hu2x : u2 ≠ x)
    (hT1 : F (Triple.mk a b u1)) (hT2 : F (Triple.mk a b u2))
    (hS1 : F (Triple.mk v0 u1 x)) (hS2 : F (Triple.mk v0 u2 x)) :
    False := by
  have hQ := two_inter_creates_quadruple v0 a b u1 u2 x
    hv0a hv0b hv0u1 hv0u2 hv0x hab hau1 hau2 hax hbu1 hbu2 hbx hu1u2 hu1x hu2x
  rcases hQ with ⟨hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩
  exact hFree (Triple.mk a b u1) (Triple.mk v0 u2 x) (Triple.mk a b u2) (Triple.mk v0 u1 x)
    ⟨hT1, hS2, hT2, hS1, hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩

theorem disjoint_spines_same_tips_forbidden
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (a1 b1 a2 b2 u1 u2 : Nat)
    (_ha1b1 : a1 ≠ b1) (ha1a2 : a1 ≠ a2) (ha1b2 : a1 ≠ b2) (ha1u1 : a1 ≠ u1) (ha1u2 : a1 ≠ u2)
    (hb1a2 : b1 ≠ a2) (hb1b2 : b1 ≠ b2) (hb1u1 : b1 ≠ u1) (hb1u2 : b1 ≠ u2)
    (_ha2b2 : a2 ≠ b2) (ha2u1 : a2 ≠ u1) (ha2u2 : a2 ≠ u2)
    (hb2u1 : b2 ≠ u1) (hb2u2 : b2 ≠ u2)
    (hu1u2 : u1 ≠ u2)
    (h11 : F (Triple.mk a1 b1 u1)) (h12 : F (Triple.mk a1 b1 u2))
    (h21 : F (Triple.mk a2 b2 u1)) (h22 : F (Triple.mk a2 b2 u2)) :
    False := by
  refine hFree (Triple.mk a1 b1 u1) (Triple.mk a2 b2 u2) (Triple.mk a1 b1 u2) (Triple.mk a2 b2 u1) ?_
  unfold ForbiddenQuadruple DisjointT SameUnion DistinctT memT
  refine ⟨h11, h22, h12, h21, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact ha1a2 (h1.symm.trans h2)
    · exact ha1b2 (h1.symm.trans h2)
    · exact ha1u2 (h1.symm.trans h2)
    · exact hb1a2 (h1.symm.trans h2)
    · exact hb1b2 (h1.symm.trans h2)
    · exact hb1u2 (h1.symm.trans h2)
    · exact ha2u1 (h2.symm.trans h1)
    · exact hb2u1 (h2.symm.trans h1)
    · exact hu1u2 (h1.symm.trans h2)
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact ha1a2 (h1.symm.trans h2)
    · exact ha1b2 (h1.symm.trans h2)
    · exact ha1u1 (h1.symm.trans h2)
    · exact hb1a2 (h1.symm.trans h2)
    · exact hb1b2 (h1.symm.trans h2)
    · exact hb1u1 (h1.symm.trans h2)
    · exact ha2u2 (h2.symm.trans h1)
    · exact hb2u2 (h2.symm.trans h1)
    · exact hu1u2 (h2.symm.trans h1)
  · intro w
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
  · refine ⟨a1, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact ha1a2 h
    · exact ha1b2 h
    · exact ha1u2 h
  · refine ⟨u1, Or.inl ⟨Or.inr (Or.inr rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact ha1u1 h.symm
    · exact hb1u1 h.symm
    · exact hu1u2 h
  · refine ⟨a1, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact ha1a2 h
    · exact ha1b2 h
    · exact ha1u1 h
  · refine ⟨a2, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact ha1a2 h.symm
    · exact hb1a2 h.symm
    · exact ha2u2 h
  · refine ⟨u2, Or.inl ⟨Or.inr (Or.inr rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact ha2u2 h.symm
    · exact hb2u2 h.symm
    · exact hu1u2 h.symm
  · refine ⟨a1, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact ha1a2 h
    · exact ha1b2 h
    · exact ha1u1 h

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

theorem two_inter_forces_missing_edge_mem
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
    · exact False.elim (two_inter_forces_missing_star_triple F hFree v0 a b u1 u2 x
        hv0a hv0b hv0u1 hv0u2 hv0x hab hau1 hau2 hax hbu1 hbu2 hbx hu1u2 hu1x hu2x
        hT1 hT2 hS1 hS2)
    · exact Or.inr (hMiss u2 x hS2)
  · exact Or.inl (hMiss u1 x hS1)

inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {l : List α} : ¬ (a ∈ l) → Nodup l → Nodup (a :: l)

def eraseFirst {α : Type} [DecidableEq α] (target : α) : List α → List α
  | [] => []
  | a :: l => if a = target then l else a :: eraseFirst target l

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (target : α) (l : List α) :
    target ∈ l → (eraseFirst target l).length + 1 = l.length := by
  induction l with
  | nil =>
    intro h; nomatch h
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
  | nil =>
    intro h; nomatch h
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
  | nil =>
    intro h; nomatch h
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
  | nil =>
    intro _; exact Nodup.nil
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

theorem erase_one_spec {α : Type} [DecidableEq α] {target : α} {l : List α}
    (hmem : target ∈ l) (hnd : Nodup l) :
    ∃ l' : List α,
      l'.length + 1 = l.length ∧
      Nodup l' ∧
      (∀ z : α, z ∈ l' → z ∈ l) ∧
      (∀ z : α, z ≠ target → z ∈ l → z ∈ l') :=
  ⟨eraseFirst target l,
   length_eraseFirst_of_mem target l hmem,
   nodup_eraseFirst target l hnd,
   fun z hz => mem_of_mem_eraseFirst target z l hz,
   fun z hne hz => mem_eraseFirst_of_ne target z hne l hz⟩

def incidentCount (u : Nat) : List Edge → Nat
  | [] => 0
  | e :: es => (if e.fst = u ∨ e.snd = u then 1 else 0) + incidentCount u es

theorem mkEdge_incident_left (u v : Nat) :
    (mkEdge u v).fst = u ∨ (mkEdge u v).snd = u := by
  rcases mkEdge_endpoints u v with h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inr rfl

theorem incidentCount_eraseFirst_le (u : Nat) (target : Edge) (l : List Edge) :
    incidentCount u (eraseFirst target l) ≤ incidentCount u l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    change incidentCount u (if e = target then es else e :: eraseFirst target es) ≤
      (if e.fst = u ∨ e.snd = u then 1 else 0) + incidentCount u es
    by_cases he : e = target
    · rw [ite_eq_left he]; omega
    · rw [ite_eq_right he]
      change (if e.fst = u ∨ e.snd = u then 1 else 0) + incidentCount u (eraseFirst target es) ≤
        (if e.fst = u ∨ e.snd = u then 1 else 0) + incidentCount u es
      omega

theorem incidentCount_eraseFirst_hit (u : Nat) (target : Edge) (l : List Edge)
    (hmem : target ∈ l) (hinc : target.fst = u ∨ target.snd = u) :
    incidentCount u (eraseFirst target l) + 1 = incidentCount u l := by
  induction l with
  | nil => nomatch hmem
  | cons e es ih =>
    change incidentCount u (if e = target then es else e :: eraseFirst target es) + 1 =
      (if e.fst = u ∨ e.snd = u then 1 else 0) + incidentCount u es
    by_cases he : e = target
    · rw [ite_eq_left he]
      subst he
      rw [ite_eq_left hinc]
      omega
    · rw [ite_eq_right he]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact False.elim (he rfl)
      · have hrec := ih hrest
        change ((if e.fst = u ∨ e.snd = u then 1 else 0) + incidentCount u (eraseFirst target es)) + 1 =
          (if e.fst = u ∨ e.snd = u then 1 else 0) + incidentCount u es
        omega

theorem support_pairs_disjoint (u1 u2 x y a b : Nat)
    (hx1 : x ≠ u1) (hx2 : x ≠ u2)
    (_hy1 : y ≠ u1) (_hy2 : y ≠ u2)
    (hxy : x ≠ y)
    (_ha : a = u1 ∨ a = u2) (hb : b = u1 ∨ b = u2) :
    mkEdge a x ≠ mkEdge b y := by
  intro h
  rcases (mkEdge_eq_iff a x b y).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hxy h2
  · rcases hb with rfl | rfl
    · exact hx1 h2
    · exact hx2 h2

theorem two_inter_degree_sum_lower_bound (u1 u2 : Nat) (S : List Nat) :
    ∀ (M : List Edge),
      Nodup S →
      (∀ x ∈ S, x ≠ u1 ∧ x ≠ u2) →
      (∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) →
      S.length ≤ incidentCount u1 M + incidentCount u2 M := by
  induction S with
  | nil =>
    intro _ _ _ _
    exact Nat.zero_le _
  | cons x xs ih =>
    intro M hS_all hS_ne hcov
    cases hS_all with
    | cons hx_not hS_nd =>
      have hx_ne : x ≠ u1 ∧ x ≠ u2 := hS_ne x List.mem_cons_self
      have hxs_ne : ∀ y ∈ xs, y ≠ u1 ∧ y ≠ u2 := fun y hy =>
        hS_ne y (List.mem_cons_of_mem x hy)
      rcases hcov x List.mem_cons_self with h1 | h2
      · have hxs_cov : ∀ y ∈ xs,
            mkEdge u1 y ∈ eraseFirst (mkEdge u1 x) M ∨
            mkEdge u2 y ∈ eraseFirst (mkEdge u1 x) M := by
          intro y hy
          have hy_ne := hxs_ne y hy
          have hxy : x ≠ y := fun hEq => hx_not (hEq ▸ hy)
          have hne1 : mkEdge u1 y ≠ mkEdge u1 x := fun hEq =>
            support_pairs_disjoint u1 u2 x y u1 u1 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inl rfl) hEq.symm
          have hne2 : mkEdge u2 y ≠ mkEdge u1 x := fun hEq =>
            support_pairs_disjoint u1 u2 x y u1 u2 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inr rfl) hEq.symm
          rcases hcov y (List.mem_cons_of_mem x hy) with c1 | c2
          · exact Or.inl (mem_eraseFirst_of_ne _ _ hne1 M c1)
          · exact Or.inr (mem_eraseFirst_of_ne _ _ hne2 M c2)
        have hrec := ih (eraseFirst (mkEdge u1 x) M) hS_nd hxs_ne hxs_cov
        have hd1 := incidentCount_eraseFirst_hit u1 (mkEdge u1 x) M h1 (mkEdge_incident_left u1 x)
        have hd2 := incidentCount_eraseFirst_le u2 (mkEdge u1 x) M
        change xs.length + 1 ≤ incidentCount u1 M + incidentCount u2 M
        omega
      · have hxs_cov : ∀ y ∈ xs,
            mkEdge u1 y ∈ eraseFirst (mkEdge u2 x) M ∨
            mkEdge u2 y ∈ eraseFirst (mkEdge u2 x) M := by
          intro y hy
          have hy_ne := hxs_ne y hy
          have hxy : x ≠ y := fun hEq => hx_not (hEq ▸ hy)
          have hne1 : mkEdge u1 y ≠ mkEdge u2 x := fun hEq =>
            support_pairs_disjoint u1 u2 x y u2 u1 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inl rfl) hEq.symm
          have hne2 : mkEdge u2 y ≠ mkEdge u2 x := fun hEq =>
            support_pairs_disjoint u1 u2 x y u2 u2 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inr rfl) hEq.symm
          rcases hcov y (List.mem_cons_of_mem x hy) with c1 | c2
          · exact Or.inl (mem_eraseFirst_of_ne _ _ hne1 M c1)
          · exact Or.inr (mem_eraseFirst_of_ne _ _ hne2 M c2)
        have hrec := ih (eraseFirst (mkEdge u2 x) M) hS_nd hxs_ne hxs_cov
        have hd1 := incidentCount_eraseFirst_le u1 (mkEdge u2 x) M
        have hd2 := incidentCount_eraseFirst_hit u2 (mkEdge u2 x) M h2 (mkEdge_incident_left u2 x)
        change xs.length + 1 ≤ incidentCount u1 M + incidentCount u2 M
        omega

theorem triple_hub_pairs_disjoint (u1 u2 u3 x y a b : Nat)
    (hx1 : x ≠ u1) (hx2 : x ≠ u2) (hx3 : x ≠ u3)
    (hxy : x ≠ y)
    (_ha : a = u1 ∨ a = u2 ∨ a = u3)
    (hb : b = u1 ∨ b = u2 ∨ b = u3) :
    mkEdge a x ≠ mkEdge b y := by
  intro h
  rcases (mkEdge_eq_iff a x b y).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hxy h2
  · rcases hb with rfl | rfl | rfl
    · exact hx1 h2
    · exact hx2 h2
    · exact hx3 h2

theorem internal_external_edge_neq (u1 u2 u3 p q c x : Nat)
    (hx1 : x ≠ u1) (hx2 : x ≠ u2) (hx3 : x ≠ u3)
    (hp : p = u1 ∨ p = u2 ∨ p = u3)
    (hq : q = u1 ∨ q = u2 ∨ q = u3) :
    mkEdge c x ≠ mkEdge p q := by
  intro h
  rcases (mkEdge_eq_iff c x p q).mp h with ⟨_, hxq⟩ | ⟨_, hxp⟩
  · rcases hq with rfl | rfl | rfl
    · exact hx1 hxq
    · exact hx2 hxq
    · exact hx3 hxq
  · rcases hp with rfl | rfl | rfl
    · exact hx1 hxp
    · exact hx2 hxp
    · exact hx3 hxp

theorem double_hit_external_lower_bound (u1 u2 u3 : Nat)
    (hu12 : u1 ≠ u2) (hu23 : u2 ≠ u3) (hu13 : u1 ≠ u3) (S_ext : List Nat) :
    ∀ (M : List Edge),
      Nodup S_ext →
      (∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3) →
      Nodup M →
      (∀ x ∈ S_ext,
        (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
        (mkEdge u2 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
        (mkEdge u3 x ∈ M ∨ mkEdge u1 x ∈ M)) →
      2 * S_ext.length ≤ M.length := by
  induction S_ext with
  | nil =>
    intro _ _ _ _ _
    exact Nat.zero_le _
  | cons x xs ih =>
    intro M hS_all hS_ne hM_nd hcov
    cases hS_all with
    | cons hx_not hS_nd =>
      have hx_ne := hS_ne x List.mem_cons_self
      have hcx := hcov x List.mem_cons_self
      have step2 : ∀ (a b : Nat),
          (a = u1 ∨ a = u2 ∨ a = u3) →
          (b = u1 ∨ b = u2 ∨ b = u3) →
          a ≠ b → mkEdge a x ∈ M → mkEdge b x ∈ M →
          2 * (xs.length + 1) ≤ M.length := by
        intro a b ha hb hab hma hmb
        rcases erase_one_spec hma hM_nd with ⟨M1, hlen1, hM1_nd, _, hkeep1⟩
        have hne_ab : mkEdge b x ≠ mkEdge a x := (support_pair_neq a b x hab).symm
        have hmb_M1 : mkEdge b x ∈ M1 := hkeep1 _ hne_ab hmb
        rcases erase_one_spec hmb_M1 hM1_nd with ⟨M2, hlen2, hM2_nd, _, hkeep2⟩
        have hxs_ne : ∀ y ∈ xs, y ≠ u1 ∧ y ≠ u2 ∧ y ≠ u3 := fun y hy =>
          hS_ne y (List.mem_cons_of_mem x hy)
        have keep : ∀ (c y : Nat), y ∈ xs → (c = u1 ∨ c = u2 ∨ c = u3) →
            mkEdge c y ∈ M → mkEdge c y ∈ M2 := by
          intro c y hy hc hm
          have hxy : x ≠ y := fun hEq => hx_not (hEq ▸ hy)
          have h1 : mkEdge c y ≠ mkEdge a x := fun hEq =>
            triple_hub_pairs_disjoint u1 u2 u3 x y a c hx_ne.1 hx_ne.2.1 hx_ne.2.2 hxy ha hc hEq.symm
          have h2 : mkEdge c y ≠ mkEdge b x := fun hEq =>
            triple_hub_pairs_disjoint u1 u2 u3 x y b c hx_ne.1 hx_ne.2.1 hx_ne.2.2 hxy hb hc hEq.symm
          exact hkeep2 _ h2 (hkeep1 _ h1 hm)
        have hxs_cov : ∀ y ∈ xs,
            (mkEdge u1 y ∈ M2 ∨ mkEdge u2 y ∈ M2) ∧
            (mkEdge u2 y ∈ M2 ∨ mkEdge u3 y ∈ M2) ∧
            (mkEdge u3 y ∈ M2 ∨ mkEdge u1 y ∈ M2) := by
          intro y hy
          rcases hcov y (List.mem_cons_of_mem x hy) with ⟨c12, c23, c31⟩
          refine ⟨?_, ?_, ?_⟩
          · rcases c12 with h | h
            · exact Or.inl (keep u1 y hy (Or.inl rfl) h)
            · exact Or.inr (keep u2 y hy (Or.inr (Or.inl rfl)) h)
          · rcases c23 with h | h
            · exact Or.inl (keep u2 y hy (Or.inr (Or.inl rfl)) h)
            · exact Or.inr (keep u3 y hy (Or.inr (Or.inr rfl)) h)
          · rcases c31 with h | h
            · exact Or.inl (keep u3 y hy (Or.inr (Or.inr rfl)) h)
            · exact Or.inr (keep u1 y hy (Or.inl rfl) h)
        have hrec := ih M2 hS_nd hxs_ne hM2_nd hxs_cov
        omega
      change 2 * (xs.length + 1) ≤ M.length
      rcases hcx with ⟨h12, h23, h31⟩
      rcases h12 with h1 | h2
      · rcases h23 with h2' | h3
        · exact step2 u1 u2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hu12 h1 h2'
        · exact step2 u1 u3 (Or.inl rfl) (Or.inr (Or.inr rfl)) hu13 h1 h3
      · rcases h31 with h3 | h1'
        · exact step2 u2 u3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hu23 h2 h3
        · exact step2 u1 u2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hu12 h1' h2

theorem three_book_internal_external_lower_bound (u1 u2 u3 : Nat)
    (hu12 : u1 ≠ u2) (hu23 : u2 ≠ u3) (hu13 : u1 ≠ u3)
    (S_ext : List Nat) (M : List Edge)
    (hS_nd : Nodup S_ext)
    (hS_ne : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3)
    (hM_nd : Nodup M)
    (hExt : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
      (mkEdge u2 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
      (mkEdge u3 x ∈ M ∨ mkEdge u1 x ∈ M))
    (hInt :
      (mkEdge u1 u3 ∈ M ∨ mkEdge u2 u3 ∈ M) ∧
      (mkEdge u2 u1 ∈ M ∨ mkEdge u3 u1 ∈ M) ∧
      (mkEdge u3 u2 ∈ M ∨ mkEdge u1 u2 ∈ M)) :
    2 * S_ext.length + 2 ≤ M.length := by
  have hIntNorm :
      (mkEdge u1 u3 ∈ M ∨ mkEdge u2 u3 ∈ M) ∧
      (mkEdge u1 u2 ∈ M ∨ mkEdge u1 u3 ∈ M) ∧
      (mkEdge u2 u3 ∈ M ∨ mkEdge u1 u2 ∈ M) := by
    rcases hInt with ⟨c1, c2, c3⟩
    refine ⟨c1, ?_, ?_⟩
    · rw [mkEdge_comm u2 u1, mkEdge_comm u3 u1] at c2; exact c2
    · rw [mkEdge_comm u3 u2] at c3; exact c3
  have erase_two_internal : ∀ (p1 q1 p2 q2 : Nat),
      (p1 = u1 ∨ p1 = u2 ∨ p1 = u3) →
      (q1 = u1 ∨ q1 = u2 ∨ q1 = u3) →
      (p2 = u1 ∨ p2 = u2 ∨ p2 = u3) →
      (q2 = u1 ∨ q2 = u2 ∨ q2 = u3) →
      mkEdge p1 q1 ≠ mkEdge p2 q2 →
      mkEdge p1 q1 ∈ M → mkEdge p2 q2 ∈ M →
      2 * S_ext.length + 2 ≤ M.length := by
    intro p1 q1 p2 q2 hp1 hq1 hp2 hq2 hne12 hm1 hm2
    rcases erase_one_spec hm1 hM_nd with ⟨M1, hlen1, hM1_nd, _, hkeep1⟩
    have hm2_M1 : mkEdge p2 q2 ∈ M1 := hkeep1 _ hne12.symm hm2
    rcases erase_one_spec hm2_M1 hM1_nd with ⟨M2, hlen2, hM2_nd, _, hkeep2⟩
    have keep_ext : ∀ (c x : Nat), x ∈ S_ext → mkEdge c x ∈ M → mkEdge c x ∈ M2 := by
      intro c x hx hm
      have hx_ne := hS_ne x hx
      have hne1 : mkEdge c x ≠ mkEdge p1 q1 :=
        internal_external_edge_neq u1 u2 u3 p1 q1 c x hx_ne.1 hx_ne.2.1 hx_ne.2.2 hp1 hq1
      have hne2 : mkEdge c x ≠ mkEdge p2 q2 :=
        internal_external_edge_neq u1 u2 u3 p2 q2 c x hx_ne.1 hx_ne.2.1 hx_ne.2.2 hp2 hq2
      exact hkeep2 _ hne2 (hkeep1 _ hne1 hm)
    have hExt2 : ∀ x ∈ S_ext,
        (mkEdge u1 x ∈ M2 ∨ mkEdge u2 x ∈ M2) ∧
        (mkEdge u2 x ∈ M2 ∨ mkEdge u3 x ∈ M2) ∧
        (mkEdge u3 x ∈ M2 ∨ mkEdge u1 x ∈ M2) := by
      intro x hx
      rcases hExt x hx with ⟨e12, e23, e31⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases e12 with h | h
        · exact Or.inl (keep_ext u1 x hx h)
        · exact Or.inr (keep_ext u2 x hx h)
      · rcases e23 with h | h
        · exact Or.inl (keep_ext u2 x hx h)
        · exact Or.inr (keep_ext u3 x hx h)
      · rcases e31 with h | h
        · exact Or.inl (keep_ext u3 x hx h)
        · exact Or.inr (keep_ext u1 x hx h)
    have hlb := double_hit_external_lower_bound u1 u2 u3 hu12 hu23 hu13 S_ext M2 hS_nd hS_ne hM2_nd hExt2
    omega
  have hne_13_23 : mkEdge u1 u3 ≠ mkEdge u2 u3 := support_pair_neq u1 u2 u3 hu12
  have hne_13_12 : mkEdge u1 u3 ≠ mkEdge u1 u2 := by
    rw [mkEdge_comm u1 u3, mkEdge_comm u1 u2]
    exact (support_pair_neq u2 u3 u1 hu23).symm
  have hne_23_12 : mkEdge u2 u3 ≠ mkEdge u1 u2 := by
    rw [mkEdge_comm u2 u3]
    exact (support_pair_neq u1 u3 u2 hu13).symm
  rcases hIntNorm with ⟨c1, c2, c3⟩
  rcases c1 with h13 | h23
  · rcases c3 with h23' | h12
    · exact erase_two_internal u1 u3 u2 u3
        (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        hne_13_23 h13 h23'
    · exact erase_two_internal u1 u3 u1 u2
        (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
        hne_13_12 h13 h12
  · rcases c2 with h12 | h13'
    · exact erase_two_internal u2 u3 u1 u2
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
        hne_23_12 h23 h12
    · exact erase_two_internal u1 u3 u2 u3
        (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        hne_13_23 h13' h23

theorem three_book_hypergraph_lower_bound
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 a b u1 u2 u3 : Nat)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b)
    (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (hv0u3 : v0 ≠ u3)
    (hab : a ≠ b)
    (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hau3 : a ≠ u3)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbu3 : b ≠ u3)
    (hu12 : u1 ≠ u2) (hu23 : u2 ≠ u3) (hu13 : u1 ≠ u3)
    (S_ext : List Nat) (M : List Edge)
    (hS_nd : Nodup S_ext)
    (hS_disj : ∀ x ∈ S_ext, x ≠ v0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3)
    (hM_nd : Nodup M)
    (hMiss : ∀ u v : Nat, ¬ F (Triple.mk v0 u v) → mkEdge u v ∈ M)
    (hT1 : F (Triple.mk a b u1))
    (hT2 : F (Triple.mk a b u2))
    (hT3 : F (Triple.mk a b u3)) :
    2 * S_ext.length + 2 ≤ M.length := by
  have hS_ne : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 := by
    intro x hx
    rcases hS_disj x hx with ⟨_, _, _, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  have hExt : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
      (mkEdge u2 x ∈ M ∨ mkEdge u3 x ∈ M) ∧
      (mkEdge u3 x ∈ M ∨ mkEdge u1 x ∈ M) := by
    intro x hx
    rcases hS_disj x hx with ⟨hxv0, hxa, hxb, hxu1, hxu2, hxu3⟩
    refine ⟨?_, ?_, ?_⟩
    · exact two_inter_forces_missing_edge_mem F hFree M v0 a b u1 u2 x hMiss
        hv0a hv0b hv0u1 hv0u2 hxv0.symm hab hau1 hau2 hxa.symm hbu1 hbu2 hxb.symm
        hu12 hxu1.symm hxu2.symm hT1 hT2
    · exact two_inter_forces_missing_edge_mem F hFree M v0 a b u2 u3 x hMiss
        hv0a hv0b hv0u2 hv0u3 hxv0.symm hab hau2 hau3 hxa.symm hbu2 hbu3 hxb.symm
        hu23 hxu2.symm hxu3.symm hT2 hT3
    · exact two_inter_forces_missing_edge_mem F hFree M v0 a b u3 u1 x hMiss
        hv0a hv0b hv0u3 hv0u1 hxv0.symm hab hau3 hau1 hxa.symm hbu3 hbu1 hxb.symm
        hu13.symm hxu3.symm hxu1.symm hT3 hT1
  have hInt :
      (mkEdge u1 u3 ∈ M ∨ mkEdge u2 u3 ∈ M) ∧
      (mkEdge u2 u1 ∈ M ∨ mkEdge u3 u1 ∈ M) ∧
      (mkEdge u3 u2 ∈ M ∨ mkEdge u1 u2 ∈ M) := by
    refine ⟨?_, ?_, ?_⟩
    · exact two_inter_forces_missing_edge_mem F hFree M v0 a b u1 u2 u3 hMiss
        hv0a hv0b hv0u1 hv0u2 hv0u3 hab hau1 hau2 hau3 hbu1 hbu2 hbu3
        hu12 hu13 hu23 hT1 hT2
    · exact two_inter_forces_missing_edge_mem F hFree M v0 a b u2 u3 u1 hMiss
        hv0a hv0b hv0u2 hv0u3 hv0u1 hab hau2 hau3 hau1 hbu2 hbu3 hbu1
        hu23 hu12.symm hu13.symm hT2 hT3
    · exact two_inter_forces_missing_edge_mem F hFree M v0 a b u3 u1 u2 hMiss
        hv0a hv0b hv0u3 hv0u1 hv0u2 hab hau3 hau1 hau2 hbu3 hbu1 hbu2
        hu13.symm hu23.symm hu12 hT3 hT1
  exact three_book_internal_external_lower_bound u1 u2 u3 hu12 hu23 hu13 S_ext M hS_nd hS_ne hM_nd hExt hInt

theorem kn3_forbids_three_book_spine (n k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn : 8 ≤ n) (hk : k = n - 3) (hS : S_ext.length = n - 6) (hM : M.length = k)
    (hlb : 2 * S_ext.length + 2 ≤ M.length) :
    False := by
  omega

theorem kn2_forbids_three_book_spine (n k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn : 9 ≤ n) (hk : k = n - 2) (hS : S_ext.length = n - 6) (hM : M.length = k)
    (hlb : 2 * S_ext.length + 2 ≤ M.length) :
    False := by
  omega

theorem general_gap_forbids_three_book_spine (n g k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn : g + 6 ≤ n) (hk : k = n - 5 + g) (hS : S_ext.length = n - 6) (hM : M.length = k)
    (hlb : 2 * S_ext.length + 2 ≤ M.length) :
    False := by
  omega

theorem four_tip_pairs_disjoint (u1 u2 v1 v2 x y a c : Nat)
    (hx_u1 : x ≠ u1) (hx_u2 : x ≠ u2) (hx_v1 : x ≠ v1) (hx_v2 : x ≠ v2)
    (hxy : x ≠ y)
    (hc : c = u1 ∨ c = u2 ∨ c = v1 ∨ c = v2) :
    mkEdge c y ≠ mkEdge a x := by
  intro h
  rcases (mkEdge_eq_iff c y a x).mp h with ⟨_, hyx⟩ | ⟨hcx, _⟩
  · exact hxy hyx.symm
  · rcases hc with rfl | rfl | rfl | rfl
    · exact hx_u1 hcx.symm
    · exact hx_u2 hcx.symm
    · exact hx_v1 hcx.symm
    · exact hx_v2 hcx.symm

theorem disjoint_tip_pairs_double_lower_bound (u1 u2 v1 v2 : Nat)
    (hu1v1 : u1 ≠ v1) (hu1v2 : u1 ≠ v2) (hu2v1 : u2 ≠ v1) (hu2v2 : u2 ≠ v2)
    (S_rem : List Nat) :
    ∀ (M : List Edge),
      Nodup S_rem →
      (∀ x ∈ S_rem, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ v1 ∧ x ≠ v2) →
      Nodup M →
      (∀ x ∈ S_rem,
        (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
        (mkEdge v1 x ∈ M ∨ mkEdge v2 x ∈ M)) →
      2 * S_rem.length ≤ M.length := by
  induction S_rem with
  | nil =>
    intro _ _ _ _ _
    exact Nat.zero_le _
  | cons x xs ih =>
    intro M hS_all hS_ne hM_nd hcov
    cases hS_all with
    | cons hx_not hS_nd =>
      have hx_ne := hS_ne x List.mem_cons_self
      have hcx := hcov x List.mem_cons_self
      have step_uv : ∀ (a b : Nat),
          (a = u1 ∨ a = u2) → (b = v1 ∨ b = v2) →
          mkEdge a x ∈ M → mkEdge b x ∈ M →
          2 * (xs.length + 1) ≤ M.length := by
        intro a b ha hb hma hmb
        have hab : a ≠ b := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hu1v1
          · exact hu1v2
          · exact hu2v1
          · exact hu2v2
        rcases erase_one_spec hma hM_nd with ⟨M1, hlen1, hM1_nd, _, hkeep1⟩
        have hne_ba : mkEdge b x ≠ mkEdge a x := (support_pair_neq a b x hab).symm
        have hmb_M1 : mkEdge b x ∈ M1 := hkeep1 _ hne_ba hmb
        rcases erase_one_spec hmb_M1 hM1_nd with ⟨M2, hlen2, hM2_nd, _, hkeep2⟩
        have hxs_ne : ∀ y ∈ xs, y ≠ u1 ∧ y ≠ u2 ∧ y ≠ v1 ∧ y ≠ v2 := fun y hy =>
          hS_ne y (List.mem_cons_of_mem x hy)
        have keep : ∀ (c y : Nat), y ∈ xs →
            (c = u1 ∨ c = u2 ∨ c = v1 ∨ c = v2) →
            mkEdge c y ∈ M → mkEdge c y ∈ M2 := by
          intro c y hy hc hm
          have hxy : x ≠ y := fun hEq => hx_not (hEq ▸ hy)
          have h1 : mkEdge c y ≠ mkEdge a x :=
            four_tip_pairs_disjoint u1 u2 v1 v2 x y a c hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2 hxy hc
          have h2 : mkEdge c y ≠ mkEdge b x :=
            four_tip_pairs_disjoint u1 u2 v1 v2 x y b c hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2 hxy hc
          exact hkeep2 _ h2 (hkeep1 _ h1 hm)
        have hxs_cov : ∀ y ∈ xs,
            (mkEdge u1 y ∈ M2 ∨ mkEdge u2 y ∈ M2) ∧
            (mkEdge v1 y ∈ M2 ∨ mkEdge v2 y ∈ M2) := by
          intro y hy
          rcases hcov y (List.mem_cons_of_mem x hy) with ⟨cu, cv⟩
          constructor
          · rcases cu with h | h
            · exact Or.inl (keep u1 y hy (Or.inl rfl) h)
            · exact Or.inr (keep u2 y hy (Or.inr (Or.inl rfl)) h)
          · rcases cv with h | h
            · exact Or.inl (keep v1 y hy (Or.inr (Or.inr (Or.inl rfl))) h)
            · exact Or.inr (keep v2 y hy (Or.inr (Or.inr (Or.inr rfl))) h)
        have hrec := ih M2 hS_nd hxs_ne hM2_nd hxs_cov
        omega
      change 2 * (xs.length + 1) ≤ M.length
      rcases hcx with ⟨hu, hv⟩
      rcases hu with h1 | h2 <;> rcases hv with k1 | k2
      · exact step_uv u1 v1 (Or.inl rfl) (Or.inl rfl) h1 k1
      · exact step_uv u1 v2 (Or.inl rfl) (Or.inr rfl) h1 k2
      · exact step_uv u2 v1 (Or.inr rfl) (Or.inl rfl) h2 k1
      · exact step_uv u2 v2 (Or.inr rfl) (Or.inr rfl) h2 k2

theorem erase_bipartite_hit (p1 p2 z : Nat) (M : List Edge)
    (hM_nd : Nodup M)
    (hhit : mkEdge p1 z ∈ M ∨ mkEdge p2 z ∈ M) :
    ∃ M' : List Edge,
      M'.length + 1 = M.length ∧
      Nodup M' ∧
      (∀ (q y : Nat), q ≠ z → y ≠ z → mkEdge q y ∈ M → mkEdge q y ∈ M') ∧
      (∀ (q y : Nat), y ≠ p1 → y ≠ p2 → y ≠ z → mkEdge q y ∈ M → mkEdge q y ∈ M') := by
  have step : ∀ (p : Nat), (p = p1 ∨ p = p2) → mkEdge p z ∈ M →
      ∃ M' : List Edge,
        M'.length + 1 = M.length ∧
        Nodup M' ∧
        (∀ (q y : Nat), q ≠ z → y ≠ z → mkEdge q y ∈ M → mkEdge q y ∈ M') ∧
        (∀ (q y : Nat), y ≠ p1 → y ≠ p2 → y ≠ z → mkEdge q y ∈ M → mkEdge q y ∈ M') := by
    intro p hp hmem
    rcases erase_one_spec hmem hM_nd with ⟨M', hlen, hM'_nd, _, hkeep⟩
    refine ⟨M', hlen, hM'_nd, ?_, ?_⟩
    · intro q y hqz hyz hm
      have hne : mkEdge q y ≠ mkEdge p z := by
        intro hEq
        rcases (mkEdge_eq_iff q y p z).mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hyz h2
        · exact hqz h1
      exact hkeep _ hne hm
    · intro q y hyp1 hyp2 hyz hm
      have hyp : y ≠ p := by
        rcases hp with rfl | rfl
        · exact hyp1
        · exact hyp2
      have hne : mkEdge q y ≠ mkEdge p z := by
        intro hEq
        rcases (mkEdge_eq_iff q y p z).mp hEq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hyz h2
        · exact hyp h2
      exact hkeep _ hne hm
  rcases hhit with h1 | h2
  · exact step p1 (Or.inl rfl) h1
  · exact step p2 (Or.inr rfl) h2

theorem disjoint_tip_pairs_plus_four_lower_bound
    (u1 u2 v1 v2 a2 b2 : Nat)
    (hu1v1 : u1 ≠ v1) (hu1v2 : u1 ≠ v2) (hu2v1 : u2 ≠ v1) (hu2v2 : u2 ≠ v2)
    (hv12 : v1 ≠ v2) (ha2b2 : a2 ≠ b2)
    (ha2u1 : a2 ≠ u1) (ha2u2 : a2 ≠ u2) (ha2v1 : a2 ≠ v1) (ha2v2 : a2 ≠ v2)
    (hb2u1 : b2 ≠ u1) (hb2u2 : b2 ≠ u2) (hb2v1 : b2 ≠ v1) (hb2v2 : b2 ≠ v2)
    (S_ext : List Nat) (M : List Edge)
    (hS_nd : Nodup S_ext)
    (hS_disj : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ v1 ∧ x ≠ v2 ∧ x ≠ a2 ∧ x ≠ b2)
    (hM_nd : Nodup M)
    (hExt : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
      (mkEdge v1 x ∈ M ∨ mkEdge v2 x ∈ M))
    (hCrossV1 : mkEdge u1 v1 ∈ M ∨ mkEdge u2 v1 ∈ M)
    (hCrossV2 : mkEdge u1 v2 ∈ M ∨ mkEdge u2 v2 ∈ M)
    (hCrossA2 : mkEdge u1 a2 ∈ M ∨ mkEdge u2 a2 ∈ M)
    (hCrossB2 : mkEdge u1 b2 ∈ M ∨ mkEdge u2 b2 ∈ M) :
    2 * S_ext.length + 4 ≤ M.length := by
  rcases erase_bipartite_hit u1 u2 a2 M hM_nd hCrossA2 with ⟨M1, hlen1, hM1_nd, hk1, hs1⟩
  have hB2_1 : mkEdge u1 b2 ∈ M1 ∨ mkEdge u2 b2 ∈ M1 :=
    hCrossB2.elim (fun h => Or.inl (hk1 u1 b2 ha2u1.symm ha2b2.symm h))
                  (fun h => Or.inr (hk1 u2 b2 ha2u2.symm ha2b2.symm h))
  rcases erase_bipartite_hit u1 u2 b2 M1 hM1_nd hB2_1 with ⟨M2, hlen2, hM2_nd, hk2, hs2⟩
  have hV1_2 : mkEdge u1 v1 ∈ M2 ∨ mkEdge u2 v1 ∈ M2 :=
    hCrossV1.elim
      (fun h => Or.inl (hk2 u1 v1 hb2u1.symm hb2v1.symm (hk1 u1 v1 ha2u1.symm ha2v1.symm h)))
      (fun h => Or.inr (hk2 u2 v1 hb2u2.symm hb2v1.symm (hk1 u2 v1 ha2u2.symm ha2v1.symm h)))
  rcases erase_bipartite_hit u1 u2 v1 M2 hM2_nd hV1_2 with ⟨M3, hlen3, hM3_nd, hk3, hs3⟩
  have hV2_3 : mkEdge u1 v2 ∈ M3 ∨ mkEdge u2 v2 ∈ M3 :=
    hCrossV2.elim
      (fun h => Or.inl (hk3 u1 v2 hu1v1 hv12.symm (hk2 u1 v2 hb2u1.symm hb2v2.symm (hk1 u1 v2 ha2u1.symm ha2v2.symm h))))
      (fun h => Or.inr (hk3 u2 v2 hu2v1 hv12.symm (hk2 u2 v2 hb2u2.symm hb2v2.symm (hk1 u2 v2 ha2u2.symm ha2v2.symm h))))
  rcases erase_bipartite_hit u1 u2 v2 M3 hM3_nd hV2_3 with ⟨M4, hlen4, hM4_nd, _, hs4⟩
  have keepS : ∀ (c x : Nat), x ∈ S_ext → mkEdge c x ∈ M → mkEdge c x ∈ M4 := by
    intro c x hx hm
    rcases hS_disj x hx with ⟨hxu1, hxu2, hxv1, hxv2, hxa2, hxb2⟩
    exact hs4 c x hxu1 hxu2 hxv2 (hs3 c x hxu1 hxu2 hxv1 (hs2 c x hxu1 hxu2 hxb2 (hs1 c x hxu1 hxu2 hxa2 hm)))
  have hS_ne4 : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ v1 ∧ x ≠ v2 := fun x hx =>
    ⟨(hS_disj x hx).1, (hS_disj x hx).2.1, (hS_disj x hx).2.2.1, (hS_disj x hx).2.2.2.1⟩
  have hExt4 : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M4 ∨ mkEdge u2 x ∈ M4) ∧
      (mkEdge v1 x ∈ M4 ∨ mkEdge v2 x ∈ M4) := by
    intro x hx
    rcases hExt x hx with ⟨cu, cv⟩
    exact ⟨cu.elim (fun h => Or.inl (keepS u1 x hx h)) (fun h => Or.inr (keepS u2 x hx h)),
           cv.elim (fun h => Or.inl (keepS v1 x hx h)) (fun h => Or.inr (keepS v2 x hx h))⟩
  have hlb := disjoint_tip_pairs_double_lower_bound u1 u2 v1 v2 hu1v1 hu1v2 hu2v1 hu2v2
    S_ext M4 hS_nd hS_ne4 hM4_nd hExt4
  omega

theorem disjoint_spines_and_tips_plus_six_lower_bound
    (u1 u2 v1 v2 a1 b1 a2 b2 : Nat)
    (hu1v1 : u1 ≠ v1) (hu1v2 : u1 ≠ v2) (hu2v1 : u2 ≠ v1) (hu2v2 : u2 ≠ v2)
    (hv12 : v1 ≠ v2) (ha1b1 : a1 ≠ b1) (ha2b2 : a2 ≠ b2)
    (ha1u1 : a1 ≠ u1) (ha1u2 : a1 ≠ u2) (ha1v1 : a1 ≠ v1) (ha1v2 : a1 ≠ v2) (ha1a2 : a1 ≠ a2) (ha1b2 : a1 ≠ b2)
    (hb1u1 : b1 ≠ u1) (hb1u2 : b1 ≠ u2) (hb1v1 : b1 ≠ v1) (hb1v2 : b1 ≠ v2) (hb1a2 : b1 ≠ a2) (hb1b2 : b1 ≠ b2)
    (ha2u1 : a2 ≠ u1) (ha2u2 : a2 ≠ u2) (ha2v1 : a2 ≠ v1) (ha2v2 : a2 ≠ v2)
    (hb2u1 : b2 ≠ u1) (hb2u2 : b2 ≠ u2) (hb2v1 : b2 ≠ v1) (hb2v2 : b2 ≠ v2)
    (S_ext : List Nat) (M : List Edge)
    (hS_nd : Nodup S_ext)
    (hS_disj : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ v1 ∧ x ≠ v2 ∧ x ≠ a1 ∧ x ≠ b1 ∧ x ≠ a2 ∧ x ≠ b2)
    (hM_nd : Nodup M)
    (hExt : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) ∧
      (mkEdge v1 x ∈ M ∨ mkEdge v2 x ∈ M))
    (hCrossV1 : mkEdge u1 v1 ∈ M ∨ mkEdge u2 v1 ∈ M)
    (hCrossV2 : mkEdge u1 v2 ∈ M ∨ mkEdge u2 v2 ∈ M)
    (hCrossA2 : mkEdge u1 a2 ∈ M ∨ mkEdge u2 a2 ∈ M)
    (hCrossB2 : mkEdge u1 b2 ∈ M ∨ mkEdge u2 b2 ∈ M)
    (hCrossA1 : mkEdge v1 a1 ∈ M ∨ mkEdge v2 a1 ∈ M)
    (hCrossB1 : mkEdge v1 b1 ∈ M ∨ mkEdge v2 b1 ∈ M) :
    2 * S_ext.length + 6 ≤ M.length := by
  rcases erase_bipartite_hit v1 v2 a1 M hM_nd hCrossA1 with ⟨M1, hlen1, hM1_nd, hk1, hs1⟩
  have hB1_1 : mkEdge v1 b1 ∈ M1 ∨ mkEdge v2 b1 ∈ M1 :=
    hCrossB1.elim (fun h => Or.inl (hk1 v1 b1 ha1v1.symm ha1b1.symm h))
                  (fun h => Or.inr (hk1 v2 b1 ha1v2.symm ha1b1.symm h))
  rcases erase_bipartite_hit v1 v2 b1 M1 hM1_nd hB1_1 with ⟨M2, hlen2, hM2_nd, hk2, hs2⟩
  have hV1_2 : mkEdge u1 v1 ∈ M2 ∨ mkEdge u2 v1 ∈ M2 :=
    hCrossV1.elim
      (fun h => Or.inl (hk2 u1 v1 hb1u1.symm hb1v1.symm (hk1 u1 v1 ha1u1.symm ha1v1.symm h)))
      (fun h => Or.inr (hk2 u2 v1 hb1u2.symm hb1v1.symm (hk1 u2 v1 ha1u2.symm ha1v1.symm h)))
  have hV2_2 : mkEdge u1 v2 ∈ M2 ∨ mkEdge u2 v2 ∈ M2 :=
    hCrossV2.elim
      (fun h => Or.inl (hk2 u1 v2 hb1u1.symm hb1v2.symm (hk1 u1 v2 ha1u1.symm ha1v2.symm h)))
      (fun h => Or.inr (hk2 u2 v2 hb1u2.symm hb1v2.symm (hk1 u2 v2 ha1u2.symm ha1v2.symm h)))
  have hA2_2 : mkEdge u1 a2 ∈ M2 ∨ mkEdge u2 a2 ∈ M2 :=
    hCrossA2.elim
      (fun h => Or.inl (hk2 u1 a2 hb1u1.symm hb1a2.symm (hk1 u1 a2 ha1u1.symm ha1a2.symm h)))
      (fun h => Or.inr (hk2 u2 a2 hb1u2.symm hb1a2.symm (hk1 u2 a2 ha1u2.symm ha1a2.symm h)))
  have hB2_2 : mkEdge u1 b2 ∈ M2 ∨ mkEdge u2 b2 ∈ M2 :=
    hCrossB2.elim
      (fun h => Or.inl (hk2 u1 b2 hb1u1.symm hb1b2.symm (hk1 u1 b2 ha1u1.symm ha1b2.symm h)))
      (fun h => Or.inr (hk2 u2 b2 hb1u2.symm hb1b2.symm (hk1 u2 b2 ha1u2.symm ha1b2.symm h)))
  have hS_disj2 : ∀ x ∈ S_ext, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ v1 ∧ x ≠ v2 ∧ x ≠ a2 ∧ x ≠ b2 := by
    intro x hx
    rcases hS_disj x hx with ⟨h1, h2, h3, h4, _, _, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h7, h8⟩
  have hExt2 : ∀ x ∈ S_ext,
      (mkEdge u1 x ∈ M2 ∨ mkEdge u2 x ∈ M2) ∧
      (mkEdge v1 x ∈ M2 ∨ mkEdge v2 x ∈ M2) := by
    intro x hx
    rcases hS_disj x hx with ⟨_, _, hxv1, hxv2, hxa1, hxb1, _, _⟩
    rcases hExt x hx with ⟨cu, cv⟩
    exact ⟨cu.elim (fun h => Or.inl (hs2 u1 x hxv1 hxv2 hxb1 (hs1 u1 x hxv1 hxv2 hxa1 h)))
                   (fun h => Or.inr (hs2 u2 x hxv1 hxv2 hxb1 (hs1 u2 x hxv1 hxv2 hxa1 h))),
           cv.elim (fun h => Or.inl (hs2 v1 x hxv1 hxv2 hxb1 (hs1 v1 x hxv1 hxv2 hxa1 h)))
                   (fun h => Or.inr (hs2 v2 x hxv1 hxv2 hxb1 (hs1 v2 x hxv1 hxv2 hxa1 h)))⟩
  have hlb := disjoint_tip_pairs_plus_four_lower_bound u1 u2 v1 v2 a2 b2
    hu1v1 hu1v2 hu2v1 hu2v2 hv12 ha2b2 ha2u1 ha2u2 ha2v1 ha2v2 hb2u1 hb2u2 hb2v1 hb2v2
    S_ext M2 hS_nd hS_disj2 hM2_nd hExt2 hV1_2 hV2_2 hA2_2 hB2_2
  omega

theorem kn3_forbids_disjoint_pairs_plus_four (n k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn : 12 ≤ n) (hk : k = n - 3) (hS : S_ext.length = n - 9) (hM : M.length = k)
    (hlb : 2 * S_ext.length + 4 ≤ M.length) :
    False := by
  omega

theorem kn3_forbids_disjoint_spines_and_tips (n k : Nat) (S_ext : List Nat) (M : List Edge)
    (hn : 10 ≤ n) (hk : k = n - 3) (hS : S_ext.length = n - 9) (hM : M.length = k)
    (hlb : 2 * S_ext.length + 6 ≤ M.length) :
    False := by
  omega

def choose2 (m : Nat) : Nat := (m * (m - 1)) / 2

def starMatchingBase (n : Nat) : Nat :=
  choose2 (n - 1) + (n - 1) / 3

def kn3TauCeiling (n tau : Nat) : Nat :=
  choose2 (n - 1) - (n - 3) + (2 * n - 4) / 3 + tau

theorem n_minus_3_le_choose2_pred (n : Nat) (hn : 4 ≤ n) :
    n - 3 ≤ choose2 (n - 1) := by
  unfold choose2
  by_cases h6 : 6 ≤ n
  · have heq : n - 1 - 1 = n - 2 := by omega
    rw [heq]
    have hge4 : 4 ≤ n - 2 := by omega
    have hmul : (n - 1) * 4 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_left (n - 1) hge4
    omega
  · have h45 : n = 4 ∨ n = 5 := by omega
    rcases h45 with rfl | rfl <;> omega

theorem multigap_vertex_cover_general_ceiling
    (n k tau fPrime f0 : Nat)
    (hCover : fPrime ≤ f0 + tau)
    (hLinear : 3 * f0 ≤ (n - 1) + k) :
    f0 ≤ ((n - 1) + k) / 3 ∧
    choose2 (n - 1) - k + fPrime ≤ choose2 (n - 1) - k + ((n - 1) + k) / 3 + tau := by
  constructor <;> omega

theorem kn3_vertex_cover_ceiling
    (n tau fPrime f0 : Nat)
    (_hn : 4 ≤ n)
    (hCover : fPrime ≤ f0 + tau)
    (hLinear : 3 * f0 ≤ (n - 1) + (n - 3)) :
    choose2 (n - 1) - (n - 3) + fPrime ≤
      choose2 (n - 1) - (n - 3) + (2 * n - 4) / 3 + tau := by
  omega

theorem kn3_residue_exact_division_identity (n : Nat) (hn : 3 ≤ n) :
    (2 * n - 4) / 3 + (2 * n - 5) / 3 = (n - 3) + (n - 1) / 3 := by
  have hdm : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  generalize n / 3 = q at hdm
  rcases hmod with hr | hr | hr <;> omega

theorem kn3_tau_residue_exact_strict_obstruction
    (n tau fPrime f0 : Nat)
    (hn : 4 ≤ n)
    (hCover : fPrime ≤ f0 + tau)
    (hLinear : 3 * f0 ≤ (n - 1) + (n - 3))
    (hTauSharp : tau < (2 * n - 5) / 3) :
    choose2 (n - 1) - (n - 3) + fPrime < starMatchingBase n := by
  have hle : n - 3 ≤ choose2 (n - 1) := n_minus_3_le_choose2_pred n hn
  have hCeil := kn3_vertex_cover_ceiling n tau fPrime f0 hn hCover hLinear
  have hId := kn3_residue_exact_division_identity n (by omega)
  unfold starMatchingBase
  generalize choose2 (n - 1) = c at hle hCeil ⊢
  generalize (2 * n - 4) / 3 = a at hCeil hId
  generalize (2 * n - 5) / 3 = b at hTauSharp hId
  generalize (n - 1) / 3 = d at hId ⊢
  omega

theorem kn3_tau_strict_obstruction
    (n tau fPrime f0 : Nat)
    (hn : 6 ≤ n)
    (hCover : fPrime ≤ f0 + tau)
    (hLinear : 3 * f0 ≤ (n - 1) + (n - 3))
    (hTau : tau * 3 + 3 ≤ n - 3) :
    choose2 (n - 1) - (n - 3) + fPrime < starMatchingBase n := by
  apply kn3_tau_residue_exact_strict_obstruction n tau fPrime f0 (by omega) hCover hLinear
  omega

theorem kn3_n14_k11_tau_threshold
    (tau fPrime f0 : Nat)
    (hCover : fPrime ≤ f0 + tau)
    (hLinear : 3 * f0 ≤ 13 + 11) :
    starMatchingBase 14 = 82 ∧
    f0 ≤ 8 ∧
    choose2 13 - 11 + fPrime ≤ 75 + tau ∧
    (tau ≤ 6 → choose2 13 - 11 + fPrime < starMatchingBase 14) ∧
    (tau ≤ 7 → choose2 13 - 11 + fPrime ≤ starMatchingBase 14) ∧
    (starMatchingBase 14 < choose2 13 - 11 + fPrime → 8 ≤ tau) := by
  have hBase : starMatchingBase 14 = 82 := rfl
  have hC13 : choose2 13 = 78 := rfl
  rw [hBase, hC13]
  refine ⟨rfl, by omega, by omega, ?_, ?_, ?_⟩
  · intro h6; omega
  · intro h7; omega
  · intro hgt; omega

#print axioms one_inter_creates_quadruple
#print axioms one_inter_forces_missing_star_triple
#print axioms sumList_le_sumMinusOne_add_len
#print axioms linear_offstar_triple_bound
#print axioms two_inter_creates_quadruple
#print axioms two_inter_forces_missing_star_triple
#print axioms disjoint_spines_same_tips_forbidden
#print axioms mkEdge_comm
#print axioms mkEdge_endpoints
#print axioms mkEdge_eq_iff
#print axioms support_pair_neq
#print axioms two_inter_forces_missing_edge_mem
#print axioms length_eraseFirst_of_mem
#print axioms mem_of_mem_eraseFirst
#print axioms mem_eraseFirst_of_ne
#print axioms nodup_eraseFirst
#print axioms erase_one_spec
#print axioms mkEdge_incident_left
#print axioms incidentCount_eraseFirst_le
#print axioms incidentCount_eraseFirst_hit
#print axioms support_pairs_disjoint
#print axioms two_inter_degree_sum_lower_bound
#print axioms triple_hub_pairs_disjoint
#print axioms internal_external_edge_neq
#print axioms double_hit_external_lower_bound
#print axioms three_book_internal_external_lower_bound
#print axioms three_book_hypergraph_lower_bound
#print axioms kn3_forbids_three_book_spine
#print axioms kn2_forbids_three_book_spine
#print axioms general_gap_forbids_three_book_spine
#print axioms four_tip_pairs_disjoint
#print axioms disjoint_tip_pairs_double_lower_bound
#print axioms erase_bipartite_hit
#print axioms disjoint_tip_pairs_plus_four_lower_bound
#print axioms disjoint_spines_and_tips_plus_six_lower_bound
#print axioms kn3_forbids_disjoint_pairs_plus_four
#print axioms kn3_forbids_disjoint_spines_and_tips
#print axioms n_minus_3_le_choose2_pred
#print axioms multigap_vertex_cover_general_ceiling
#print axioms kn3_vertex_cover_ceiling
#print axioms kn3_residue_exact_division_identity
#print axioms kn3_tau_residue_exact_strict_obstruction
#print axioms kn3_tau_strict_obstruction
#print axioms kn3_n14_k11_tau_threshold

end Erdos643MultiGapKn3
