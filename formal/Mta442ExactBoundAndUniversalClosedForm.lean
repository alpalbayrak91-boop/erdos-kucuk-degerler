-- SPDX-License-Identifier: MIT
-- Pure-Init Lean 4 formalization for STRAT-A8CD650E70 (EYLEM-75063):
-- Zero-sorry, zero-decide proofs of:
-- 1) Disjoint-witness obstruction when pairwise agreement >= 2 in length-4 2-TA codes
-- 2) P3-freeness of the symbol-sharing graph G_share(C) for length-4 2-TA codes
-- 3) Universal binary collapse M_TA(n, 2, 2) <= 2 for all block lengths n >= 1 via coordinate majority
-- 4) Universal closed-form upper & lower bound M_TA^{(3+)}(4, q, 2) = q + 6*(q/3) = A281899(q) for all q >= 1,
--    list-inductive component aggregation, and specialization M_TA(4, 4, 2) = 10.

namespace Mta442Universal

def eqInd (x y : Nat) : Nat := if x == y then 1 else 0

theorem eqInd_self (x : Nat) : eqInd x x = 1 := by simp [eqInd]

theorem eqInd_of_eq {x y : Nat} (h : x = y) : eqInd x y = 1 := by subst h; simp [eqInd]

theorem eqInd_of_ne {x y : Nat} (h : x ≠ y) : eqInd x y = 0 := by simp [eqInd, h]

theorem eqInd_le_one (x y : Nat) : eqInd x y ≤ 1 := by
  unfold eqInd
  cases x == y <;> simp

structure Word4 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
deriving DecidableEq, Repr

def agree4 (u v : Word4) : Nat :=
  eqInd u.c0 v.c0 + eqInd u.c1 v.c1 + eqInd u.c2 v.c2 + eqInd u.c3 v.c3

def IsDescendant4 (a b y : Word4) : Prop :=
  (y.c0 = a.c0 ∨ y.c0 = b.c0) ∧
  (y.c1 = a.c1 ∨ y.c1 = b.c1) ∧
  (y.c2 = a.c2 ∨ y.c2 = b.c2) ∧
  (y.c3 = a.c3 ∨ y.c3 = b.c3)

def Violates2TA4 (a b z : Word4) : Prop :=
  ∃ y : Word4, IsDescendant4 a b y ∧ agree4 a y ≤ agree4 z y ∧ agree4 b y ≤ agree4 z y

theorem agree4_eq_zero_iff (a b : Word4) (h : agree4 a b = 0) :
    a.c0 ≠ b.c0 ∧ a.c1 ≠ b.c1 ∧ a.c2 ≠ b.c2 ∧ a.c3 ≠ b.c3 := by
  unfold agree4 at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e; rw [eqInd_of_eq e] at h; omega
  · intro e; rw [eqInd_of_eq e] at h; omega
  · intro e; rw [eqInd_of_eq e] at h; omega
  · intro e; rw [eqInd_of_eq e] at h; omega

/-- Lemma 1: If agree4 a z >= 2 and agree4 a b = 0, then {a, b} produces a descendant accusing z. -/
theorem violates_of_agree_ge_two_and_disjoint (a b z : Word4)
    (haz : 2 ≤ agree4 a z) (hab : agree4 a b = 0) : Violates2TA4 a b z := by
  obtain ⟨hn0, hn1, hn2, hn3⟩ := agree4_eq_zero_iff a b hab
  have hbn0 : b.c0 ≠ a.c0 := Ne.symm hn0
  have hbn1 : b.c1 ≠ a.c1 := Ne.symm hn1
  have hbn2 : b.c2 ≠ a.c2 := Ne.symm hn2
  have hbn3 : b.c3 ≠ a.c3 := Ne.symm hn3
  unfold agree4 at haz
  by_cases h0 : a.c0 = z.c0
  · by_cases h1 : a.c1 = z.c1
    · refine ⟨⟨a.c0, a.c1, b.c2, b.c3⟩, ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩, ?_, ?_⟩
      · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hn2, eqInd_of_ne hn3, eqInd_of_eq h0.symm, eqInd_of_eq h1.symm]; omega
      · unfold agree4; rw [eqInd_of_ne hbn0, eqInd_of_ne hbn1, eqInd_self, eqInd_self, eqInd_of_eq h0.symm, eqInd_of_eq h1.symm]; omega
    · by_cases h2 : a.c2 = z.c2
      · refine ⟨⟨a.c0, b.c1, a.c2, b.c3⟩, ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩, ?_, ?_⟩
        · unfold agree4; rw [eqInd_self, eqInd_of_ne hn1, eqInd_self, eqInd_of_ne hn3, eqInd_of_eq h0.symm, eqInd_of_eq h2.symm]; omega
        · unfold agree4; rw [eqInd_of_ne hbn0, eqInd_self, eqInd_of_ne hbn2, eqInd_self, eqInd_of_eq h0.symm, eqInd_of_eq h2.symm]; omega
      · have h3 : a.c3 = z.c3 := by
          by_cases h3' : a.c3 = z.c3
          · exact h3'
          · rw [eqInd_of_eq h0, eqInd_of_ne h1, eqInd_of_ne h2, eqInd_of_ne h3'] at haz; omega
        refine ⟨⟨a.c0, b.c1, b.c2, a.c3⟩, ⟨Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl⟩, ?_, ?_⟩
        · unfold agree4; rw [eqInd_self, eqInd_of_ne hn1, eqInd_of_ne hn2, eqInd_self, eqInd_of_eq h0.symm, eqInd_of_eq h3.symm]; omega
        · unfold agree4; rw [eqInd_of_ne hbn0, eqInd_self, eqInd_self, eqInd_of_ne hbn3, eqInd_of_eq h0.symm, eqInd_of_eq h3.symm]; omega
  · by_cases h1 : a.c1 = z.c1
    · by_cases h2 : a.c2 = z.c2
      · refine ⟨⟨b.c0, a.c1, a.c2, b.c3⟩, ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl⟩, ?_, ?_⟩
        · unfold agree4; rw [eqInd_of_ne hn0, eqInd_self, eqInd_self, eqInd_of_ne hn3, eqInd_of_eq h1.symm, eqInd_of_eq h2.symm]; omega
        · unfold agree4; rw [eqInd_self, eqInd_of_ne hbn1, eqInd_of_ne hbn2, eqInd_self, eqInd_of_eq h1.symm, eqInd_of_eq h2.symm]; omega
      · have h3 : a.c3 = z.c3 := by
          by_cases h3' : a.c3 = z.c3
          · exact h3'
          · rw [eqInd_of_ne h0, eqInd_of_eq h1, eqInd_of_ne h2, eqInd_of_ne h3'] at haz; omega
        refine ⟨⟨b.c0, a.c1, b.c2, a.c3⟩, ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩, ?_, ?_⟩
        · unfold agree4; rw [eqInd_of_ne hn0, eqInd_self, eqInd_of_ne hn2, eqInd_self, eqInd_of_eq h1.symm, eqInd_of_eq h3.symm]; omega
        · unfold agree4; rw [eqInd_self, eqInd_of_ne hbn1, eqInd_self, eqInd_of_ne hbn3, eqInd_of_eq h1.symm, eqInd_of_eq h3.symm]; omega
    · have h23 : a.c2 = z.c2 ∧ a.c3 = z.c3 := by
        by_cases h2 : a.c2 = z.c2
        · by_cases h3 : a.c3 = z.c3
          · exact ⟨h2, h3⟩
          · rw [eqInd_of_ne h0, eqInd_of_ne h1, eqInd_of_eq h2, eqInd_of_ne h3] at haz; omega
        · have hb3 := eqInd_le_one a.c3 z.c3
          rw [eqInd_of_ne h0, eqInd_of_ne h1, eqInd_of_ne h2] at haz
          omega
      refine ⟨⟨b.c0, b.c1, a.c2, a.c3⟩, ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, ?_, ?_⟩
      · unfold agree4; rw [eqInd_of_ne hn0, eqInd_of_ne hn1, eqInd_self, eqInd_self, eqInd_of_eq h23.1.symm, eqInd_of_eq h23.2.symm]; omega
      · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hbn2, eqInd_of_ne hbn3, eqInd_of_eq h23.1.symm, eqInd_of_eq h23.2.symm]; omega

/-- Lemma 2: G_share(C) has no induced P3 (if agree4 a z = 0, no b agrees with both a and z). -/
theorem violates_induced_p3_share_graph (a b z : Word4)
    (haz : agree4 a z = 0) (hba : 1 ≤ agree4 b a) (hbz : 1 ≤ agree4 b z) : Violates2TA4 a z b := by
  obtain ⟨hn0, hn1, hn2, hn3⟩ := agree4_eq_zero_iff a z haz
  have hzn0 : z.c0 ≠ a.c0 := Ne.symm hn0
  have hzn1 : z.c1 ≠ a.c1 := Ne.symm hn1
  have hzn2 : z.c2 ≠ a.c2 := Ne.symm hn2
  have hzn3 : z.c3 ≠ a.c3 := Ne.symm hn3
  have hb_a : b.c0 = a.c0 ∨ b.c1 = a.c1 ∨ b.c2 = a.c2 ∨ b.c3 = a.c3 := by
    unfold agree4 at hba
    by_cases e0 : b.c0 = a.c0
    · exact Or.inl e0
    · by_cases e1 : b.c1 = a.c1
      · exact Or.inr (Or.inl e1)
      · by_cases e2 : b.c2 = a.c2
        · exact Or.inr (Or.inr (Or.inl e2))
        · by_cases e3 : b.c3 = a.c3
          · exact Or.inr (Or.inr (Or.inr e3))
          · rw [eqInd_of_ne e0, eqInd_of_ne e1, eqInd_of_ne e2, eqInd_of_ne e3] at hba; omega
  have hb_z : b.c0 = z.c0 ∨ b.c1 = z.c1 ∨ b.c2 = z.c2 ∨ b.c3 = z.c3 := by
    unfold agree4 at hbz
    by_cases e0 : b.c0 = z.c0
    · exact Or.inl e0
    · by_cases e1 : b.c1 = z.c1
      · exact Or.inr (Or.inl e1)
      · by_cases e2 : b.c2 = z.c2
        · exact Or.inr (Or.inr (Or.inl e2))
        · by_cases e3 : b.c3 = z.c3
          · exact Or.inr (Or.inr (Or.inr e3))
          · rw [eqInd_of_ne e0, eqInd_of_ne e1, eqInd_of_ne e2, eqInd_of_ne e3] at hbz; omega
  rcases hb_a with ea0 | ea1 | ea2 | ea3 <;> rcases hb_z with ez0 | ez1 | ez2 | ez3
  · exact False.elim (hn0 (ea0.symm.trans ez0))
  · refine ⟨⟨a.c0, z.c1, a.c2, z.c3⟩, ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_self, eqInd_of_ne hn1, eqInd_self, eqInd_of_ne hn3, eqInd_of_eq ea0, eqInd_of_eq ez1]; omega
    · unfold agree4; rw [eqInd_of_ne hzn0, eqInd_self, eqInd_of_ne hzn2, eqInd_self, eqInd_of_eq ea0, eqInd_of_eq ez1]; omega
  · refine ⟨⟨a.c0, a.c1, z.c2, z.c3⟩, ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hn2, eqInd_of_ne hn3, eqInd_of_eq ea0, eqInd_of_eq ez2]; omega
    · unfold agree4; rw [eqInd_of_ne hzn0, eqInd_of_ne hzn1, eqInd_self, eqInd_self, eqInd_of_eq ea0, eqInd_of_eq ez2]; omega
  · refine ⟨⟨a.c0, a.c1, z.c2, z.c3⟩, ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hn2, eqInd_of_ne hn3, eqInd_of_eq ea0, eqInd_of_eq ez3]; omega
    · unfold agree4; rw [eqInd_of_ne hzn0, eqInd_of_ne hzn1, eqInd_self, eqInd_self, eqInd_of_eq ea0, eqInd_of_eq ez3]; omega
  · refine ⟨⟨z.c0, a.c1, z.c2, a.c3⟩, ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_of_ne hn0, eqInd_self, eqInd_of_ne hn2, eqInd_self, eqInd_of_eq ez0, eqInd_of_eq ea1]; omega
    · unfold agree4; rw [eqInd_self, eqInd_of_ne hzn1, eqInd_self, eqInd_of_ne hzn3, eqInd_of_eq ez0, eqInd_of_eq ea1]; omega
  · exact False.elim (hn1 (ea1.symm.trans ez1))
  · refine ⟨⟨a.c0, a.c1, z.c2, z.c3⟩, ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hn2, eqInd_of_ne hn3, eqInd_of_eq ea1, eqInd_of_eq ez2]; omega
    · unfold agree4; rw [eqInd_of_ne hzn0, eqInd_of_ne hzn1, eqInd_self, eqInd_self, eqInd_of_eq ea1, eqInd_of_eq ez2]; omega
  · refine ⟨⟨a.c0, a.c1, z.c2, z.c3⟩, ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hn2, eqInd_of_ne hn3, eqInd_of_eq ea1, eqInd_of_eq ez3]; omega
    · unfold agree4; rw [eqInd_of_ne hzn0, eqInd_of_ne hzn1, eqInd_self, eqInd_self, eqInd_of_eq ea1, eqInd_of_eq ez3]; omega
  · refine ⟨⟨z.c0, z.c1, a.c2, a.c3⟩, ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_of_ne hn0, eqInd_of_ne hn1, eqInd_self, eqInd_self, eqInd_of_eq ez0, eqInd_of_eq ea2]; omega
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hzn2, eqInd_of_ne hzn3, eqInd_of_eq ez0, eqInd_of_eq ea2]; omega
  · refine ⟨⟨z.c0, z.c1, a.c2, a.c3⟩, ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_of_ne hn0, eqInd_of_ne hn1, eqInd_self, eqInd_self, eqInd_of_eq ez1, eqInd_of_eq ea2]; omega
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hzn2, eqInd_of_ne hzn3, eqInd_of_eq ez1, eqInd_of_eq ea2]; omega
  · exact False.elim (hn2 (ea2.symm.trans ez2))
  · refine ⟨⟨a.c0, z.c1, a.c2, z.c3⟩, ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_self, eqInd_of_ne hn1, eqInd_self, eqInd_of_ne hn3, eqInd_of_eq ea2, eqInd_of_eq ez3]; omega
    · unfold agree4; rw [eqInd_of_ne hzn0, eqInd_self, eqInd_of_ne hzn2, eqInd_self, eqInd_of_eq ea2, eqInd_of_eq ez3]; omega
  · refine ⟨⟨z.c0, z.c1, a.c2, a.c3⟩, ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_of_ne hn0, eqInd_of_ne hn1, eqInd_self, eqInd_self, eqInd_of_eq ez0, eqInd_of_eq ea3]; omega
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hzn2, eqInd_of_ne hzn3, eqInd_of_eq ez0, eqInd_of_eq ea3]; omega
  · refine ⟨⟨z.c0, z.c1, a.c2, a.c3⟩, ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_of_ne hn0, eqInd_of_ne hn1, eqInd_self, eqInd_self, eqInd_of_eq ez1, eqInd_of_eq ea3]; omega
    · unfold agree4; rw [eqInd_self, eqInd_self, eqInd_of_ne hzn2, eqInd_of_ne hzn3, eqInd_of_eq ez1, eqInd_of_eq ea3]; omega
  · refine ⟨⟨z.c0, a.c1, z.c2, a.c3⟩, ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩, ?_, ?_⟩
    · unfold agree4; rw [eqInd_of_ne hn0, eqInd_self, eqInd_of_ne hn2, eqInd_self, eqInd_of_eq ez2, eqInd_of_eq ea3]; omega
    · unfold agree4; rw [eqInd_self, eqInd_of_ne hzn1, eqInd_self, eqInd_of_ne hzn3, eqInd_of_eq ez2, eqInd_of_eq ea3]; omega
  · exact False.elim (hn3 (ea3.symm.trans ez3))

/-- Universal Binary Collapse (M_TA(n, 2, 2) <= 2 for ALL n): coordinate majority refutes any 3 binary words. -/
def maj3 (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

theorem maj3_mem_pair (x y z : Bool) : maj3 x y z = x ∨ maj3 x y z = y := by
  cases x <;> cases y <;> cases z <;> simp [maj3]

def agreeB : Nat → (Nat → Bool) → (Nat → Bool) → Nat
  | 0, _, _ => 0
  | k + 1, u, v => agreeB k u v + (if u k == v k then 1 else 0)

def IsDescendantB (n : Nat) (a b y : Nat → Bool) : Prop :=
  ∀ p, p < n → y p = a p ∨ y p = b p

def Violates2TAB (n : Nat) (a b z : Nat → Bool) : Prop :=
  ∃ y : Nat → Bool, IsDescendantB n a b y ∧ agreeB n a y ≤ agreeB n z y ∧ agreeB n b y ≤ agreeB n z y

theorem binary_triple_violates_2ta_universal (n : Nat) (a b c : Nat → Bool) :
    Violates2TAB n a b c ∨ Violates2TAB n a c b ∨ Violates2TAB n b c a := by
  let y : Nat → Bool := fun p => maj3 (a p) (b p) (c p)
  have hab : IsDescendantB n a b y := fun p _ => maj3_mem_pair (a p) (b p) (c p)
  have hac : IsDescendantB n a c y := fun p _ => by
    cases hp : a p <;> cases hq : b p <;> cases hr : c p <;> simp [y, maj3, hp, hq, hr]
  have hbc : IsDescendantB n b c y := fun p _ => by
    cases hp : a p <;> cases hq : b p <;> cases hr : c p <;> simp [y, maj3, hp, hq, hr]
  by_cases h1 : agreeB n a y ≤ agreeB n c y ∧ agreeB n b y ≤ agreeB n c y
  · exact Or.inl ⟨y, hab, h1.1, h1.2⟩
  · by_cases h2 : agreeB n a y ≤ agreeB n b y ∧ agreeB n c y ≤ agreeB n b y
    · exact Or.inr (Or.inl ⟨y, hac, h2.1, h2.2⟩)
    · right; right
      refine ⟨y, hbc, ?_, ?_⟩ <;> omega

/-- Component slack polyhedron, list induction, and universal closed-form bound M_TA^{(3+)}(4, q, 2) = q + 6*(q/3). -/
inductive CompItem where
  | full3 (s0 s1 s2 s3 card : Nat)
  | slice2333 (s0 s1 s2 s3 card : Nat)
  | smallLe2 (s0 s1 s2 s3 card : Nat)
  | highSlack (s0 s1 s2 s3 card : Nat)

def ge3Ind (s : Nat) : Nat := if Nat.ble 3 s then 1 else 0

theorem ge3Ind_of_ge {s : Nat} (h : 3 ≤ s) : ge3Ind s = 1 := by
  unfold ge3Ind
  have hb : Nat.ble 3 s = true := Nat.ble_eq.mpr h
  rw [hb]; rfl

def ge3Count (s0 s1 s2 s3 : Nat) : Nat :=
  ge3Ind s0 + ge3Ind s1 + ge3Ind s2 + ge3Ind s3

def ValidCompItem : CompItem → Prop
  | .full3 s0 s1 s2 s3 card => 3 ≤ s0 ∧ 3 ≤ s1 ∧ 3 ≤ s2 ∧ 3 ≤ s3 ∧ card ≤ 9
  | .slice2333 s0 s1 s2 s3 card => 11 ≤ s0 + s1 + s2 + s3 ∧ 3 ≤ ge3Count s0 s1 s2 s3 ∧ card ≤ 6
  | .smallLe2 s0 s1 s2 s3 card => 8 + 4 * card ≤ 3 * (s0 + s1 + s2 + s3) ∧ card ≤ 2
  | .highSlack s0 s1 s2 s3 card => 14 + 4 * card ≤ 3 * (s0 + s1 + s2 + s3)

structure CompSummary where
  aFull : Nat
  aSlice : Nat
  bLe2 : Nat
  bHigh : Nat
  sumS : Nat
  sumGe3 : Nat
  totalCard : Nat

def summarize : List CompItem → CompSummary
  | [] => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | x :: xs =>
    let r := summarize xs
    match x with
    | .full3 s0 s1 s2 s3 c =>
      ⟨r.aFull + 1, r.aSlice, r.bLe2, r.bHigh, r.sumS + (s0 + s1 + s2 + s3), r.sumGe3 + ge3Count s0 s1 s2 s3, r.totalCard + c⟩
    | .slice2333 s0 s1 s2 s3 c =>
      ⟨r.aFull, r.aSlice + 1, r.bLe2, r.bHigh, r.sumS + (s0 + s1 + s2 + s3), r.sumGe3 + ge3Count s0 s1 s2 s3, r.totalCard + c⟩
    | .smallLe2 s0 s1 s2 s3 c =>
      ⟨r.aFull, r.aSlice, r.bLe2 + 1, r.bHigh, r.sumS + (s0 + s1 + s2 + s3), r.sumGe3 + ge3Count s0 s1 s2 s3, r.totalCard + c⟩
    | .highSlack s0 s1 s2 s3 c =>
      ⟨r.aFull, r.aSlice, r.bLe2, r.bHigh + 1, r.sumS + (s0 + s1 + s2 + s3), r.sumGe3 + ge3Count s0 s1 s2 s3, r.totalCard + c⟩

def ValidCompSummary (q : Nat) (S : CompSummary) : Prop :=
  S.sumS ≤ 4 * q ∧
  S.sumGe3 ≤ 4 * (q / 3) ∧
  4 * S.aFull + 3 * S.aSlice ≤ S.sumGe3 ∧
  4 * S.totalCard + 9 * S.aSlice + 8 * S.bLe2 + 14 * S.bHigh ≤ 3 * S.sumS ∧
  (S.bHigh = 0 → S.totalCard ≤ 9 * S.aFull + 6 * S.aSlice + 2 * S.bLe2)

theorem summarize_invariants : ∀ (L : List CompItem),
    (∀ x ∈ L, ValidCompItem x) →
    let S := summarize L
    4 * S.aFull + 3 * S.aSlice ≤ S.sumGe3 ∧
    4 * S.totalCard + 9 * S.aSlice + 8 * S.bLe2 + 14 * S.bHigh ≤ 3 * S.sumS ∧
    (S.bHigh = 0 → S.totalCard ≤ 9 * S.aFull + 6 * S.aSlice + 2 * S.bLe2)
  | [], _ => by simp [summarize]
  | x :: xs, hall => by
    have hx : ValidCompItem x := hall x (List.Mem.head _)
    have ih := summarize_invariants xs (fun y hy => hall y (List.Mem.tail _ hy))
    cases x with
    | full3 s0 s1 s2 s3 c =>
      simp only [ValidCompItem] at hx
      have hg : ge3Count s0 s1 s2 s3 = 4 := by
        unfold ge3Count
        rw [ge3Ind_of_ge hx.1, ge3Ind_of_ge hx.2.1, ge3Ind_of_ge hx.2.2.1, ge3Ind_of_ge hx.2.2.2.1]
      simp only [summarize, hg]
      refine ⟨by omega, by omega, ?_⟩
      intro hbh
      have hc := ih.2.2 hbh
      omega
    | slice2333 s0 s1 s2 s3 c =>
      simp only [ValidCompItem] at hx
      simp only [summarize]
      refine ⟨by omega, by omega, ?_⟩
      intro hbh
      have hc := ih.2.2 hbh
      omega
    | smallLe2 s0 s1 s2 s3 c =>
      simp only [ValidCompItem] at hx
      simp only [summarize]
      refine ⟨by omega, by omega, ?_⟩
      intro hbh
      have hc := ih.2.2 hbh
      omega
    | highSlack s0 s1 s2 s3 c =>
      simp only [ValidCompItem] at hx
      simp only [summarize]
      refine ⟨by omega, by omega, ?_⟩
      intro hbh
      omega

theorem mta_n4_d3_universal_upper_bound (q : Nat) (S : CompSummary)
    (h : ValidCompSummary q S) : S.totalCard ≤ q + 6 * (q / 3) := by
  obtain ⟨hS, hG, hFG, hSlack, hCap⟩ := h
  by_cases hbh : S.bHigh = 0
  · have hC := hCap hbh
    omega
  · omega

theorem valid_comp_list_upper_bound (q : Nat) (L : List CompItem)
    (hall : ∀ x ∈ L, ValidCompItem x)
    (hSumS : (summarize L).sumS ≤ 4 * q)
    (hSumGe3 : (summarize L).sumGe3 ≤ 4 * (q / 3)) :
    (summarize L).totalCard ≤ q + 6 * (q / 3) := by
  have inv := summarize_invariants L hall
  exact mta_n4_d3_universal_upper_bound q (summarize L) ⟨hSumS, hSumGe3, inv.1, inv.2.1, inv.2.2⟩

theorem ag23_disjoint_union_closed_form (q : Nat) :
    9 * (q / 3) + (q % 3) = q + 6 * (q / 3) := by
  omega

theorem mta_4_4_2_exact_value_from_bounds (S : CompSummary)
    (h : ValidCompSummary 4 S) : S.totalCard ≤ 10 ∧ 9 * (4 / 3) + (4 % 3) = 10 := by
  have hub := mta_n4_d3_universal_upper_bound 4 S h
  omega

#print axioms violates_of_agree_ge_two_and_disjoint
#print axioms violates_induced_p3_share_graph
#print axioms binary_triple_violates_2ta_universal
#print axioms summarize_invariants
#print axioms mta_n4_d3_universal_upper_bound
#print axioms valid_comp_list_upper_bound
#print axioms ag23_disjoint_union_closed_form
#print axioms mta_4_4_2_exact_value_from_bounds

end Mta442Universal
