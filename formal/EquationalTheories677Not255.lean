/-
EquationalTheories677Not255.lean

Upstream target:
  google-deepmind/formal-conjectures
  FormalConjectures/Other/EquationalTheories_677_255.lean
  (main blob f0c0afb5abb043d736bc69e58c56f5ed50af9216, 0 open PRs at verification time)

What IS proved:
  - EquationalTheories_677_255.Equation677_not_implies_Equation255:
    There exists an infinite magma (Nat, op) satisfying
      Equation677: forall x y, x = y op (x op ((y op x) op y))
    while violating
      Equation255: forall x, x = ((x op x) op x) op x
    at x = 1 (with 1 op 1 = 2 and 2 op 1 = 2, so ((1 op 1) op 1) op 1 = 2 != 1).
  - Pure Lean 4 Init proof (zero Mathlib imports, zero sorry, zero native_decide,
    standard axioms [propext, Classical.choice, Quot.sound] only) via a self-contained
    greedy partial-magma completion over Nat using a finite-bound invariant and
    surjective diagonal enumeration of Nat x Nat.

What is NOT proved:
  - Finite.Equation677_implies_Equation255 (whether Equation 677 implies Equation 255
    for all FINITE magmas) remains an open problem and is NOT proved here.
-/

namespace EquationalTheories_677_255

class Magma (α : Type) where
  op : α → α → α

infix:65 " ◇ " => Magma.op

abbrev Equation255 (G : Type) [Magma G] :=
  ∀ x : G, x = ((x ◇ x) ◇ x) ◇ x

abbrev Equation677 (G : Type) [Magma G] :=
  ∀ x y : G, x = y ◇ (x ◇ ((y ◇ x) ◇ y))

private structure PartialSolution where
  R : Nat → Nat → Nat → Prop
  bound : Nat
  mem_1 : ∀ x y z, R x y z → x < bound
  mem_2 : ∀ x y z, R x y z → y < bound
  mem_3 : ∀ x y z, R x y z → z < bound
  rule_0 : ∀ x0 x1 x2 x3, R x0 x1 x2 → R x0 x1 x3 → x2 = x3
  rule_1 : ∀ x0 x1 x2 x3 x4, R x0 x1 x2 → R x1 x3 x4 → R x2 x0 x3 → R x0 x4 x1
  rule_2 : ∀ x0 x1, R x0 x1 x0 → R x1 x0 x0 → R x0 x0 x1
  rule_3 : ∀ x0 x1 x2, R x0 x0 x1 → R x0 x1 x2 → R x2 x0 x0 → x2 = x0
  rule_4 : ∀ x0 x1 x2 x3, R x0 x1 x2 → R x1 x3 x0 → R x2 x1 x3 → R x2 x3 x1

namespace PartialSolution

private def sP0 (a b c X Y Z : Nat) : Prop :=
  X = a ∧ Y = b ∧ Z = c

private def sP1 (R : Nat → Nat → Nat → Prop) (a b c X Y Z : Nat) : Prop :=
  Y = c ∧ Z = a ∧ ∃ w, R X a w ∧ R w X b

private def newR (R : Nat → Nat → Nat → Prop) (a b c X Y Z : Nat) : Prop :=
  R X Y Z ∨ sP0 a b c X Y Z ∨ sP1 R a b c X Y Z

private theorem newR_fst_lt (ps : PartialSolution) (a b : Nat) :
    let c := max ps.bound (max a b) + 1
    ∀ x y z, newR ps.R a b c x y z → x < c := by
  intro c x y z h
  rcases h with h | ⟨rfl, _, _⟩ | ⟨_, _, w, hw, _⟩
  · have := ps.mem_1 x y z h; omega
  · omega
  · have := ps.mem_1 x a w hw; omega

private theorem newR_old_of_lt (ps : PartialSolution) (a b : Nat) :
    let c := max ps.bound (max a b) + 1
    ∀ x y z, newR ps.R a b c x y z → y < c → z < c → ps.R x y z := by
  intro c x y z h hy hz
  rcases h with h | ⟨_, _, rfl⟩ | ⟨rfl, _, _⟩
  · exact h
  · omega
  · omega

private theorem newR_of_y_eq_c (ps : PartialSolution) (a b : Nat) :
    let c := max ps.bound (max a b) + 1
    ∀ x z, newR ps.R a b c x c z → z = a ∧ ∃ w, ps.R x a w ∧ ps.R w x b := by
  intro c x z h
  rcases h with h | ⟨_, hbc, _⟩ | ⟨_, hz, hw⟩
  · have := ps.mem_2 x c z h; omega
  · omega
  · exact ⟨hz, hw⟩

private theorem newR_of_z_eq_c (ps : PartialSolution) (a b : Nat) :
    let c := max ps.bound (max a b) + 1
    ∀ x y, newR ps.R a b c x y c → x = a ∧ y = b := by
  intro c x y h
  rcases h with h | ⟨hx, hy, _⟩ | ⟨_, hac, _⟩
  · have := ps.mem_3 x y c h; omega
  · exact ⟨hx, hy⟩
  · omega

private theorem rule_0_preserved (ps : PartialSolution) (a b : Nat)
    (hab : ∀ z, ¬ ps.R a b z) :
    let c := max ps.bound (max a b) + 1
    ∀ x0 x1 x2 x3, newR ps.R a b c x0 x1 x2 → newR ps.R a b c x0 x1 x3 → x2 = x3 := by
  intro c x0 x1 x2 x3 h1 h2
  rcases h1 with h1 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, w1, hw1a, hw1b⟩
  · have hy : x1 < c := by have := ps.mem_2 _ _ _ h1; omega
    rcases h2 with h2 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, _⟩
    · exact ps.rule_0 _ _ _ _ h1 h2
    · exact absurd h1 (hab _)
    · omega
  · rcases h2 with h2 | ⟨_, _, rfl⟩ | ⟨hbc, _, _⟩
    · exact absurd h2 (hab _)
    · rfl
    · omega
  · rcases h2 with h2 | ⟨_, hbc, _⟩ | ⟨_, rfl, _⟩
    · have := ps.mem_2 _ _ _ h2; omega
    · omega
    · rfl

private theorem rule_1_preserved (ps : PartialSolution) (a b : Nat) :
    let c := max ps.bound (max a b) + 1
    ∀ x0 x1 x2 x3 x4,
      newR ps.R a b c x0 x1 x2 → newR ps.R a b c x1 x3 x4 → newR ps.R a b c x2 x0 x3 →
      newR ps.R a b c x0 x4 x1 := by
  intro c x0 x1 x2 x3 x4 h1 h2 h3
  have hx0 : x0 < c := newR_fst_lt ps a b _ _ _ h1
  have hx1 : x1 < c := newR_fst_lt ps a b _ _ _ h2
  have hx2 : x2 < c := newR_fst_lt ps a b _ _ _ h3
  have h1' : ps.R x0 x1 x2 := newR_old_of_lt ps a b _ _ _ h1 hx1 hx2
  rcases h3 with h3 | ⟨hx2a, hx0b, hx3c⟩ | ⟨hx0c, _, _⟩
  · have hx3 : x3 < c := by have := ps.mem_3 _ _ _ h3; omega
    rcases h2 with h2 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, _⟩
    · exact Or.inl (ps.rule_1 x0 x1 x2 x3 x4 h1' h2 h3)
    · exact Or.inr (Or.inr ⟨rfl, rfl, x2, h1', h3⟩)
    · omega
  · rw [hx3c] at h2
    obtain ⟨hx4a, w, hw1, hw2⟩ := newR_of_y_eq_c ps a b x1 x4 h2
    rw [hx0b, hx4a]
    rw [hx0b, hx2a] at h1'
    exact Or.inl (ps.rule_4 w x1 b a hw2 hw1 h1')
  · omega

private theorem rule_2_preserved (ps : PartialSolution) (a b : Nat) :
    let c := max ps.bound (max a b) + 1
    ∀ x0 x1, newR ps.R a b c x0 x1 x0 → newR ps.R a b c x1 x0 x0 → newR ps.R a b c x0 x0 x1 := by
  intro c x0 x1 h1 h2
  have hx0 : x0 < c := newR_fst_lt ps a b _ _ _ h1
  have hx1 : x1 < c := newR_fst_lt ps a b _ _ _ h2
  have h1' : ps.R x0 x1 x0 := newR_old_of_lt ps a b _ _ _ h1 hx1 hx0
  have h2' : ps.R x1 x0 x0 := newR_old_of_lt ps a b _ _ _ h2 hx0 hx0
  exact Or.inl (ps.rule_2 x0 x1 h1' h2')

private theorem rule_3_preserved (ps : PartialSolution) (a b : Nat) :
    let c := max ps.bound (max a b) + 1
    ∀ x0 x1 x2, newR ps.R a b c x0 x0 x1 → newR ps.R a b c x0 x1 x2 → newR ps.R a b c x2 x0 x0 →
      x2 = x0 := by
  intro c x0 x1 x2 h1 h2 h3
  have hx0 : x0 < c := newR_fst_lt ps a b _ _ _ h1
  have hx2 : x2 < c := newR_fst_lt ps a b _ _ _ h3
  have h3' : ps.R x2 x0 x0 := newR_old_of_lt ps a b _ _ _ h3 hx0 hx0
  rcases h1 with h1 | ⟨hx0a, _, hx1c⟩ | ⟨hx0c, _, _⟩
  · have hx1 : x1 < c := by have := ps.mem_3 _ _ _ h1; omega
    have h2' : ps.R x0 x1 x2 := newR_old_of_lt ps a b _ _ _ h2 hx1 hx2
    exact ps.rule_3 x0 x1 x2 h1 h2' h3'
  · rw [hx1c] at h2
    obtain ⟨hx2a, _⟩ := newR_of_y_eq_c ps a b x0 x2 h2
    exact hx2a.trans hx0a.symm
  · omega

private theorem rule_4_preserved (ps : PartialSolution) (a b : Nat)
    (hab : ∀ z, ¬ ps.R a b z) :
    let c := max ps.bound (max a b) + 1
    ∀ x0 x1 x2 x3,
      newR ps.R a b c x0 x1 x2 → newR ps.R a b c x1 x3 x0 → newR ps.R a b c x2 x1 x3 →
      newR ps.R a b c x2 x3 x1 := by
  intro c x0 x1 x2 x3 h1 h2 h3
  have hx0 : x0 < c := newR_fst_lt ps a b _ _ _ h1
  have hx1 : x1 < c := newR_fst_lt ps a b _ _ _ h2
  have hx2 : x2 < c := newR_fst_lt ps a b _ _ _ h3
  have h1' : ps.R x0 x1 x2 := newR_old_of_lt ps a b _ _ _ h1 hx1 hx2
  rcases h2 with h2 | ⟨_, _, hx0c⟩ | ⟨hx3c, hx0a, _, _, _⟩
  · have hx3 : x3 < c := by have := ps.mem_2 _ _ _ h2; omega
    have h3' : ps.R x2 x1 x3 := newR_old_of_lt ps a b _ _ _ h3 hx1 hx3
    exact Or.inl (ps.rule_4 x0 x1 x2 x3 h1' h2 h3')
  · omega
  · rw [hx3c] at h3
    obtain ⟨hx2a, hx1b⟩ := newR_of_z_eq_c ps a b x2 x1 h3
    rw [hx0a, hx1b, hx2a] at h1'
    exact absurd h1' (hab a)

private def adjoin (ps : PartialSolution) (a b : Nat) (hab : ∀ z, ¬ ps.R a b z) :
    PartialSolution where
  R := newR ps.R a b (max ps.bound (max a b) + 1)
  bound := max ps.bound (max a b) + 2
  mem_1 := fun x y z h => by have := newR_fst_lt ps a b x y z h; omega
  mem_2 := fun x y z h => by
    rcases h with h | ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩
    · have := ps.mem_2 x y z h; omega
    · omega
    · omega
  mem_3 := fun x y z h => by
    rcases h with h | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩
    · have := ps.mem_3 x y z h; omega
    · omega
    · omega
  rule_0 := rule_0_preserved ps a b hab
  rule_1 := rule_1_preserved ps a b
  rule_2 := rule_2_preserved ps a b
  rule_3 := rule_3_preserved ps a b
  rule_4 := rule_4_preserved ps a b hab

private noncomputable def addPair (ps : PartialSolution) (a b : Nat) : PartialSolution :=
  letI := Classical.propDecidable (∃ z, ps.R a b z)
  if h : ∃ z, ps.R a b z then ps
  else ps.adjoin a b (fun z hz => h ⟨z, hz⟩)

private theorem addPair_covers (ps : PartialSolution) (a b : Nat) :
    ∃ z, (ps.addPair a b).R a b z := by
  unfold addPair
  split
  · assumption
  · exact ⟨max ps.bound (max a b) + 1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

private theorem addPair_mono (ps : PartialSolution) (a b x y z : Nat)
    (h : ps.R x y z) : (ps.addPair a b).R x y z := by
  unfold addPair
  split
  · exact h
  · exact Or.inl h

private def stepPair : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

private def enumPair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => stepPair (enumPair n)

private theorem enumPair_surj_diag : ∀ s a b, a + b = s → ∃ n, enumPair n = (a, b) := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact ⟨0, rfl⟩
  | succ s ih =>
    intro a b hab
    induction b generalizing a with
    | zero =>
      have ha : a = s + 1 := by omega
      subst ha
      obtain ⟨n, hn⟩ := ih 0 s (by omega)
      exact ⟨n + 1, by simp [enumPair, hn, stepPair]⟩
    | succ b ihb =>
      obtain ⟨n, hn⟩ := ihb (a + 1) (by omega)
      exact ⟨n + 1, by simp [enumPair, hn, stepPair]⟩

private theorem enumPair_surj (a b : Nat) : ∃ n, enumPair n = (a, b) :=
  enumPair_surj_diag (a + b) a b rfl

private noncomputable def complSeq (ps : PartialSolution) : Nat → PartialSolution
  | 0 => ps
  | n + 1 => (complSeq ps n).addPair (enumPair n).1 (enumPair n).2

private theorem complSeq_mono (ps : PartialSolution) {i j : Nat} (hij : i ≤ j)
    {x y z : Nat} (h : (ps.complSeq i).R x y z) : (ps.complSeq j).R x y z := by
  induction hij with
  | refl => exact h
  | step _ ih => exact (ps.complSeq _).addPair_mono _ _ _ _ _ ih

private def compl (ps : PartialSolution) (x y z : Nat) : Prop :=
  ∃ i, (ps.complSeq i).R x y z

private theorem compl_exists (ps : PartialSolution) (a b : Nat) : ∃ z, ps.compl a b z := by
  obtain ⟨n, hn⟩ := enumPair_surj a b
  obtain ⟨z, hz⟩ := (ps.complSeq n).addPair_covers a b
  refine ⟨z, n + 1, ?_⟩
  simp only [complSeq, hn]
  exact hz

private theorem compl_rule_0 (ps : PartialSolution) (x y z1 z2 : Nat)
    (h1 : ps.compl x y z1) (h2 : ps.compl x y z2) : z1 = z2 := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  let k := max i j
  have hi' := ps.complSeq_mono (Nat.le_max_left i j) hi
  have hj' := ps.complSeq_mono (Nat.le_max_right i j) hj
  exact (ps.complSeq k).rule_0 x y z1 z2 hi' hj'

private theorem compl_rule_1 (ps : PartialSolution) (x0 x1 x2 x3 x4 : Nat)
    (h1 : ps.compl x0 x1 x2) (h2 : ps.compl x1 x3 x4) (h3 : ps.compl x2 x0 x3) :
    ps.compl x0 x4 x1 := by
  obtain ⟨i1, hi1⟩ := h1
  obtain ⟨i2, hi2⟩ := h2
  obtain ⟨i3, hi3⟩ := h3
  let k := max i1 (max i2 i3)
  have h1' : (ps.complSeq k).R x0 x1 x2 := ps.complSeq_mono (by omega) hi1
  have h2' : (ps.complSeq k).R x1 x3 x4 := ps.complSeq_mono (by omega) hi2
  have h3' : (ps.complSeq k).R x2 x0 x3 := ps.complSeq_mono (by omega) hi3
  exact ⟨k, (ps.complSeq k).rule_1 x0 x1 x2 x3 x4 h1' h2' h3'⟩

private noncomputable def complFun (ps : PartialSolution) (a b : Nat) : Nat :=
  Classical.choose (ps.compl_exists a b)

private theorem complFun_spec (ps : PartialSolution) (a b : Nat) :
    ps.compl a b (ps.complFun a b) :=
  Classical.choose_spec (ps.compl_exists a b)

private theorem complFun_eq_of_compl (ps : PartialSolution) {a b c : Nat}
    (h : ps.compl a b c) : ps.complFun a b = c :=
  ps.compl_rule_0 a b _ c (ps.complFun_spec a b) h

private theorem complFun_eq_of_R (ps : PartialSolution) {a b c : Nat}
    (h : ps.R a b c) : ps.complFun a b = c :=
  ps.complFun_eq_of_compl ⟨0, h⟩

@[instance_reducible]
private noncomputable def toMagma (ps : PartialSolution) : Magma Nat where
  op := ps.complFun

private theorem toMagma_equation677 (ps : PartialSolution) :
    @Equation677 Nat ps.toMagma := by
  intro x y
  have h1 : ps.compl y x (ps.complFun y x) := ps.complFun_spec y x
  have h3 : ps.compl (ps.complFun y x) y (ps.complFun (ps.complFun y x) y) :=
    ps.complFun_spec (ps.complFun y x) y
  have h2 : ps.compl x (ps.complFun (ps.complFun y x) y)
      (ps.complFun x (ps.complFun (ps.complFun y x) y)) :=
    ps.complFun_spec x (ps.complFun (ps.complFun y x) y)
  have hres := ps.compl_rule_1 y x _ _ _ h1 h2 h3
  exact (ps.complFun_eq_of_compl hres).symm

private def counter255 : PartialSolution where
  R x y z := (x = 1 ∧ y = 1 ∧ z = 2) ∨ (x = 2 ∧ y = 1 ∧ z = 2)
  bound := 3
  mem_1 := fun x y z h => by rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
  mem_2 := fun x y z h => by rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  mem_3 := fun x y z h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  rule_0 := fun x0 x1 x2 x3 h1 h2 => by
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  rule_1 := fun x0 x1 x2 x3 x4 h1 h2 h3 => by
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases h3 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  rule_2 := fun x0 x1 h1 h2 => by
    rcases h1 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
    rcases h2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  rule_3 := fun x0 x1 x2 h1 h2 h3 => by
    rcases h1 with ⟨rfl, _, rfl⟩ | ⟨h, _, _⟩ <;>
    rcases h2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  rule_4 := fun x0 x1 x2 x3 h1 h2 h3 => by
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases h3 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

end PartialSolution

/-- Equation 677 does not imply Equation 255 in general (infinite magma countermodel over Nat). -/
theorem Equation677_not_implies_Equation255 :
    ∃ (G : Type) (_ : Magma G), Equation677 G ∧ ¬ Equation255 G := by
  refine ⟨Nat, PartialSolution.counter255.toMagma, PartialSolution.counter255.toMagma_equation677, ?_⟩
  intro h255
  have h1 : PartialSolution.counter255.complFun 1 1 = 2 :=
    PartialSolution.counter255.complFun_eq_of_R (Or.inl ⟨rfl, rfl, rfl⟩)
  have h2 : PartialSolution.counter255.complFun 2 1 = 2 :=
    PartialSolution.counter255.complFun_eq_of_R (Or.inr ⟨rfl, rfl, rfl⟩)
  have hx := h255 1
  change 1 = PartialSolution.counter255.complFun
      (PartialSolution.counter255.complFun (PartialSolution.counter255.complFun 1 1) 1) 1 at hx
  rw [h1, h2, h2] at hx
  exact absurd hx (by decide)

end EquationalTheories_677_255
