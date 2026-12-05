/-
  Independent Pure-Init Lean 4.36.0 Verification for teorth/equational_theories PR #1536
  Order-5 Austin Law Dual Pairs:
    (E21714, E24200), (E21864, E24199), (E21865, E24197), (E21866, E24201)

  WHAT THIS PROVES (universal, zero Mathlib, zero sorry):
  1. Exact duality equivalences under `opRev op a b := op b a` for all 4 dual pairs.
  2. Specialization hierarchy `E21866 -> E21864 / E21865 / E21714` and duals.
  3. Pair-map left inverse `G (F (a, b)) = (a, b)` and injectivity of `F` for E21714/E21866.
  4. Full universal triviality (`forall x y, x = y`) for E21866 whenever `F` is surjective
     (automatic for every finite magma since `F` is injective) via directed-graph rigidity.
  5. Final triviality step for E21864 and E21865 given right projection (`op a b = b`).
  6. Structural size lemmas and countable infinity witness (`tower_injective`) for 2-leaf BinTree.

  WHAT THIS DOES NOT PROVE:
  - Does not prove `E21714 + F surjective -> E21866` or `E21864/E21865 + pair-inverse -> right projection`
    (those steps rely on certified derivations in El Khatibi El Hanana 2026, Zenodo 10.5281/zenodo.24294129).
  - Does not formalize the 4-rule infinite-tree multiplication relation R from Zenodo 10.5281/zenodo.24310726.
-/

namespace Order5AustinPR1536

section Equations

variable {α : Type u} (op : α → α → α)

def E21714 : Prop := ∀ x y z : α, x = op (op y (op y x)) (op x (op x z))
def E24200 : Prop := ∀ x y z : α, x = op (op (op y x) x) (op (op x z) z)

def E21864 : Prop := ∀ x y z : α, x = op (op y (op z x)) (op x (op x y))
def E24199 : Prop := ∀ x y z : α, x = op (op (op y x) x) (op (op x z) y)

def E21865 : Prop := ∀ x y z : α, x = op (op y (op z x)) (op x (op x z))
def E24197 : Prop := ∀ x y z : α, x = op (op (op y x) x) (op (op x y) z)

def E21866 : Prop := ∀ x y z w : α, x = op (op y (op z x)) (op x (op x w))
def E24201 : Prop := ∀ x y z w : α, x = op (op (op y x) x) (op (op x z) w)

def opRev (op : α → α → α) : α → α → α := fun a b => op b a

theorem dual_E21714_E24200 : E21714 op ↔ E24200 (opRev op) := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem dual_E21864_E24199 : E21864 op ↔ E24199 (opRev op) := by
  constructor
  · intro h x y z; exact h x y z
  · intro h x y z; exact h x y z

theorem dual_E21865_E24197 : E21865 op ↔ E24197 (opRev op) := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem dual_E21866_E24201 : E21866 op ↔ E24201 (opRev op) := by
  constructor
  · intro h x y z w; exact h x w z y
  · intro h x y z w; exact h x w z y

theorem E21866_implies_E21864 (h : E21866 op) : E21864 op := fun x y z => h x y z y
theorem E21866_implies_E21865 (h : E21866 op) : E21865 op := fun x y z => h x y z z
theorem E21866_implies_E21714 (h : E21866 op) : E21714 op := fun x y z => h x y y z

theorem E24201_implies_E24199 (h : E24201 op) : E24199 op := fun x y z => h x y z y
theorem E24201_implies_E24197 (h : E24201 op) : E24197 op := fun x y z => h x y y z
theorem E24201_implies_E24200 (h : E24201 op) : E24200 op := fun x y z => h x y z z

def D (a t : α) : α := op a (op a t)
def F (p : α × α) : α × α := (D op p.1 p.2, D op p.2 p.1)
def G (q : α × α) : α × α := (op q.2 q.1, op q.1 q.2)

theorem G_comp_F_of_E21714 (h : E21714 op) (a b : α) :
    G op (F op (a, b)) = (a, b) := by
  simp only [G, F, D]
  have h1 : a = op (op b (op b a)) (op a (op a b)) := h a b b
  have h2 : b = op (op a (op a b)) (op b (op b a)) := h b a a
  rw [← h1, ← h2]

theorem F_injective_of_E21714 (h : E21714 op) : Function.Injective (F op) := by
  intro p q hpq
  cases p with
  | mk a b =>
    cases q with
    | mk c d =>
      have h1 := G_comp_F_of_E21714 op h a b
      have h2 := G_comp_F_of_E21714 op h c d
      rw [hpq] at h1
      rw [← h1, h2]

theorem G_comp_F_of_E21866 (h : E21866 op) (a b : α) :
    G op (F op (a, b)) = (a, b) :=
  G_comp_F_of_E21714 op (E21866_implies_E21714 op h) a b

theorem F_injective_of_E21866 (h : E21866 op) : Function.Injective (F op) :=
  F_injective_of_E21714 op (E21866_implies_E21714 op h)

theorem F_comp_G_of_surj (h : E21714 op) (hsurj : Function.Surjective (F op)) (u v : α) :
    F op (G op (u, v)) = (u, v) := by
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj (u, v)
  have hgf := G_comp_F_of_E21714 op h a b
  rw [hab] at hgf
  rw [hgf, hab]

theorem D_op_cancel_of_surj (h : E21714 op) (hsurj : Function.Surjective (F op)) (u v : α) :
    D op (op v u) (op u v) = u := by
  have hfg := F_comp_G_of_surj op h hsurj u v
  exact congrArg Prod.fst hfg

def R (a b : α) : Prop := ∃ t : α, b = D op a t

theorem R_out (a : α) : ∃ b : α, R op a b := ⟨D op a a, a, rfl⟩

theorem R_op_right (h : E21714 op) (hsurj : Function.Surjective (F op)) (v u : α) :
    R op (op v u) u :=
  ⟨op u v, (D_op_cancel_of_surj op h hsurj u v).symm⟩

theorem R_subdivide (h : E21714 op) (hsurj : Function.Surjective (F op)) {a b : α}
    (hab : R op a b) : ∃ c : α, R op a c ∧ R op c b := by
  obtain ⟨t, rfl⟩ := hab
  refine ⟨op a (D op a t), ⟨op a t, rfl⟩, ?_⟩
  exact R_op_right op h hsurj a (D op a t)

theorem R_walk3 (h : E21714 op) (hsurj : Function.Surjective (F op)) (a b : α) :
    ∃ c d : α, R op a c ∧ R op c d ∧ R op d b := by
  refine ⟨D op a b, op a b, ⟨b, rfl⟩, ?_, ?_⟩
  · exact R_op_right op h hsurj a (op a b)
  · exact R_op_right op h hsurj a b

theorem eq_op_D_of_R (h : E21714 op) {a b : α} (hab : R op a b) (y : α) :
    a = op (D op y a) b := by
  obtain ⟨t, rfl⟩ := hab
  exact h a y t

theorem op_eq_mid_of_R3 (h : E21866 op) {a x y z : α}
    (h1 : R op a x) (h2 : R op x y) (h3 : R op y z) :
    op a z = y := by
  have h17 : E21714 op := E21866_implies_E21714 op h
  have ha : a = op (D op a a) x := eq_op_D_of_R op h17 h1 a
  have hx : x = op (D op x x) y := eq_op_D_of_R op h17 h2 x
  obtain ⟨t, rfl⟩ := h3
  have heq : y = op (op (D op a a) (op (D op x x) y)) (D op y t) :=
    h y (D op a a) (D op x x) t
  rw [← hx, ← ha] at heq
  exact heq.symm

theorem walk3_first_eq_D (h : E21866 op) (hsurj : Function.Surjective (F op))
    {a b c d : α} (h1 : R op a c) (h2 : R op c d) (h3 : R op d b) :
    c = D op a b := by
  have h17 : E21714 op := E21866_implies_E21714 op h
  have hab : op a b = d := op_eq_mid_of_R3 op h h1 h2 h3
  obtain ⟨m, ham, hmc⟩ := R_subdivide op h17 hsurj h1
  have had : op a d = c := op_eq_mid_of_R3 op h ham hmc h2
  change c = op a (op a b)
  rw [hab, had]

theorem R_walk3_unique_first (h : E21866 op) (hsurj : Function.Surjective (F op))
    {a b c1 d1 c2 d2 : α}
    (h1 : R op a c1) (h2 : R op c1 d1) (h3 : R op d1 b)
    (h4 : R op a c2) (h5 : R op c2 d2) (h6 : R op d2 b) :
    c1 = c2 := by
  rw [walk3_first_eq_D op h hsurj h1 h2 h3, walk3_first_eq_D op h hsurj h4 h5 h6]

theorem graph_rigidity_trivial
    (Rel : α → α → Prop)
    (hOut : ∀ x, ∃ y, Rel x y)
    (hSub : ∀ {a b}, Rel a b → ∃ c, Rel a c ∧ Rel c b)
    (hWalk3 : ∀ a b, ∃ c d, Rel a c ∧ Rel c d ∧ Rel d b)
    (hUniq : ∀ {a b c1 d1 c2 d2},
      Rel a c1 → Rel c1 d1 → Rel d1 b →
      Rel a c2 → Rel c2 d2 → Rel d2 b → c1 = c2) :
    ∀ x y : α, x = y := by
  have hSelfOfEdge : ∀ {x y}, Rel x y → Rel y y := by
    intro x y hxy
    obtain ⟨z, hyz⟩ := hOut y
    obtain ⟨c, hxc, hcy⟩ := hSub hxy
    obtain ⟨w, hyw, hwz⟩ := hSub hyz
    have hcy_eq : c = y := hUniq hxc hcy hyz hxy hyw hwz
    rw [hcy_eq] at hcy
    exact hcy
  have hRefl : ∀ y, Rel y y := by
    intro y
    obtain ⟨c, d, _, _, hdy⟩ := hWalk3 y y
    exact hSelfOfEdge hdy
  have hEqOfEdge : ∀ {a b}, Rel a b → a = b := by
    intro a b hab
    exact hUniq (hRefl a) (hRefl a) hab hab (hRefl b) (hRefl b)
  intro x y
  obtain ⟨c, d, hxc, hcd, hdy⟩ := hWalk3 x y
  exact (hEqOfEdge hxc).trans ((hEqOfEdge hcd).trans (hEqOfEdge hdy))

theorem trivial_of_E21866_surj (h : E21866 op) (hsurj : Function.Surjective (F op)) :
    ∀ x y : α, x = y := by
  have h17 : E21714 op := E21866_implies_E21714 op h
  exact graph_rigidity_trivial (R op)
    (R_out op)
    (fun hab => R_subdivide op h17 hsurj hab)
    (R_walk3 op h17 hsurj)
    (fun h1 h2 h3 h4 h5 h6 => R_walk3_unique_first op h hsurj h1 h2 h3 h4 h5 h6)

theorem trivial_of_E21864_right_proj (h : E21864 op) (hrp : ∀ a b : α, op a b = b) :
    ∀ x y : α, x = y := by
  intro x y
  have h1 := h x y x
  rw [hrp, hrp, hrp] at h1
  exact h1

theorem trivial_of_E21865_right_proj (h : E21865 op) (hrp : ∀ a b : α, op a b = b) :
    ∀ x y : α, x = y := by
  intro x y
  have h1 := h x x y
  rw [hrp, hrp, hrp] at h1
  exact h1

end Equations

inductive BinTree : Type where
  | leaf0 : BinTree
  | leaf1 : BinTree
  | node : BinTree → BinTree → BinTree
  deriving DecidableEq, Repr

namespace BinTree

def size : BinTree → Nat
  | leaf0 => 1
  | leaf1 => 1
  | node l r => size l + size r + 1

theorem size_pos (t : BinTree) : 0 < size t := by
  cases t with
  | leaf0 => exact Nat.zero_lt_one
  | leaf1 => exact Nat.zero_lt_one
  | node l r => simp only [size]; exact Nat.succ_pos _

theorem size_left_lt (l r : BinTree) : size l < size (node l r) := by
  simp only [size]; omega

theorem size_right_lt (l r : BinTree) : size r < size (node l r) := by
  simp only [size]; omega

theorem leaf0_ne_leaf1 : leaf0 ≠ leaf1 := by
  intro h; cases h

def tower : Nat → BinTree
  | 0 => leaf0
  | n + 1 => node leaf0 (tower n)

theorem size_tower (n : Nat) : size (tower n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [tower, size, ih]; omega

theorem tower_injective : Function.Injective tower := by
  intro m n h
  have hs : size (tower m) = size (tower n) := congrArg size h
  rw [size_tower, size_tower] at hs
  omega

end BinTree

end Order5AustinPR1536

#print axioms Order5AustinPR1536.dual_E21714_E24200
#print axioms Order5AustinPR1536.dual_E21864_E24199
#print axioms Order5AustinPR1536.dual_E21865_E24197
#print axioms Order5AustinPR1536.dual_E21866_E24201
#print axioms Order5AustinPR1536.E21866_implies_E21864
#print axioms Order5AustinPR1536.E21866_implies_E21865
#print axioms Order5AustinPR1536.E21866_implies_E21714
#print axioms Order5AustinPR1536.G_comp_F_of_E21714
#print axioms Order5AustinPR1536.F_injective_of_E21714
#print axioms Order5AustinPR1536.trivial_of_E21866_surj
#print axioms Order5AustinPR1536.trivial_of_E21864_right_proj
#print axioms Order5AustinPR1536.trivial_of_E21865_right_proj
#print axioms Order5AustinPR1536.BinTree.tower_injective
