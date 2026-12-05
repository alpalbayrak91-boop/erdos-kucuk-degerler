/-
  Eq21866AustinDualPairsAudit.lean
  AlpLab KONU-3-LEAN4-META-DENETIM — Pure-Init Lean 4.36.0 Independent Audit
  Target: teorth/equational_theories PR #1536 & Issue #1527
  (Four order-5 Austin-law dual pairs: 21714/24200, 21864/24199, 21865/24197, 21866/24201)

  SCOPE — WHAT THIS FILE PROVES:
  1. Exact Pure-Init definitions of all eight order-5 equational laws verbatim from
     teorth/equational_theories PR #1536 (blueprint/src/chapter/order_5.tex).
  2. Exact duality equivalences under opposite multiplication `opRev op x y := op y x`
     for all four dual pairs: 21866 <-> 24201, 21714 <-> 24200, 21864 <-> 24199, 21865 <-> 24197.
  3. Specialization implications: Eq21866 implies Eq21714, Eq21864, and Eq21865.
  4. Universal left-inverse (`pairInv op (pairMap op p) = p`) and injectivity of the pair map
     `F(a, b) = (a ◇ (a ◇ b), b ◇ (b ◇ a))` in any magma satisfying Eq21866.
  5. Universal triviality (`∀ x y, x = y`) under right projection (`∀ a b, op a b = b`)
     for any magma satisfying Eq21864 or Eq21865.

  SCOPE — WHAT THIS FILE DOES NOT PROVE:
  - It does NOT formalize the full finite-triviality proofs (finite bijectivity + directed-path
    rigidity lemma for Eq21866, finite reduction Eq21714 -> Eq21866, or the certified equational
    derivations of right projection for Eq21864 and Eq21865).
  - It does NOT formalize the explicit countably infinite ordered binary-tree models from
    El Khatibi El Hanana (2026, Zenodo DOIs 10.5281/zenodo.24294129 & 10.5281/zenodo.24310726).
-/

namespace Eq21866AustinDualPairsAudit

universe u

/-- Opposite magma operation: `(opRev op) x y = op y x`. -/
def opRev {α : Type u} (op : α → α → α) : α → α → α :=
  fun x y => op y x

/-- Equation 21714: `x = (y ◇ (y ◇ x)) ◇ (x ◇ (x ◇ z))`. -/
def Eq21714 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op y (op y x)) (op x (op x z))

/-- Equation 24200 (dual of 21714): `x = ((y ◇ x) ◇ x) ◇ ((x ◇ z) ◇ z)`. -/
def Eq24200 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op (op y x) x) (op (op x z) z)

/-- Equation 21864: `x = (y ◇ (z ◇ x)) ◇ (x ◇ (x ◇ y))`. -/
def Eq21864 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op y (op z x)) (op x (op x y))

/-- Equation 24199 (dual of 21864): `x = ((y ◇ x) ◇ x) ◇ ((x ◇ z) ◇ y)`. -/
def Eq24199 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op (op y x) x) (op (op x z) y)

/-- Equation 21865: `x = (y ◇ (z ◇ x)) ◇ (x ◇ (x ◇ z))`. -/
def Eq21865 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op y (op z x)) (op x (op x z))

/-- Equation 24197 (dual of 21865): `x = ((y ◇ x) ◇ x) ◇ ((x ◇ y) ◇ z)`. -/
def Eq24197 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op (op y x) x) (op (op x y) z)

/-- Equation 21866: `x = (y ◇ (z ◇ x)) ◇ (x ◇ (x ◇ w))`. -/
def Eq21866 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z w : α, x = op (op y (op z x)) (op x (op x w))

/-- Equation 24201 (dual of 21866): `x = ((y ◇ x) ◇ x) ◇ ((x ◇ z) ◇ w)`. -/
def Eq24201 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z w : α, x = op (op (op y x) x) (op (op x z) w)

/-! ### 1. Exact Duality Equivalences Under `opRev` -/

theorem dual_21866_iff_24201 {α : Type u} (op : α → α → α) :
    Eq21866 op ↔ Eq24201 (opRev op) :=
  Iff.intro (fun h x y z w => h x w z y) (fun h x y z w => h x w z y)

theorem dual_21714_iff_24200 {α : Type u} (op : α → α → α) :
    Eq21714 op ↔ Eq24200 (opRev op) :=
  Iff.intro (fun h x y z => h x z y) (fun h x y z => h x z y)

theorem dual_21864_iff_24199 {α : Type u} (op : α → α → α) :
    Eq21864 op ↔ Eq24199 (opRev op) :=
  Iff.intro (fun h x y z => h x y z) (fun h x y z => h x y z)

theorem dual_21865_iff_24197 {α : Type u} (op : α → α → α) :
    Eq21865 op ↔ Eq24197 (opRev op) :=
  Iff.intro (fun h x y z => h x z y) (fun h x y z => h x z y)

/-! ### 2. Specialization Implications From Eq21866 -/

theorem eq21866_implies_eq21714 {α : Type u} (op : α → α → α) (h : Eq21866 op) :
    Eq21714 op :=
  fun x y z => h x y y z

theorem eq21866_implies_eq21864 {α : Type u} (op : α → α → α) (h : Eq21866 op) :
    Eq21864 op :=
  fun x y z => h x y z y

theorem eq21866_implies_eq21865 {α : Type u} (op : α → α → α) (h : Eq21866 op) :
    Eq21865 op :=
  fun x y z => h x y z z

/-! ### 3. Pair Map Left Inverse and Injectivity for Eq21866 -/

/-- Pair map `F(a, b) = (a ◇ (a ◇ b), b ◇ (b ◇ a))`. -/
def pairMap {α : Type u} (op : α → α → α) (p : α × α) : α × α :=
  (op p.1 (op p.1 p.2), op p.2 (op p.2 p.1))

/-- Candidate left inverse `G(u, v) = (v ◇ u, u ◇ v)`. -/
def pairInv {α : Type u} (op : α → α → α) (q : α × α) : α × α :=
  (op q.2 q.1, op q.1 q.2)

theorem pairMap_left_inv {α : Type u} (op : α → α → α) (h : Eq21866 op) (p : α × α) :
    pairInv op (pairMap op p) = p := by
  cases p with
  | mk a b =>
    dsimp [pairInv, pairMap]
    have h1 : a = op (op b (op b a)) (op a (op a b)) := h a b b b
    have h2 : b = op (op a (op a b)) (op b (op b a)) := h b a a a
    rw [← h1, ← h2]

theorem pairMap_injective {α : Type u} (op : α → α → α) (h : Eq21866 op) :
    ∀ p₁ p₂ : α × α, pairMap op p₁ = pairMap op p₂ → p₁ = p₂ := by
  intro p₁ p₂ heq
  have h1 := pairMap_left_inv op h p₁
  have h2 := pairMap_left_inv op h p₂
  rw [← h1, ← h2, heq]

/-! ### 4. Right-Projection Triviality for Eq21864 and Eq21865 -/

/-- Right projection property: `∀ a b, a ◇ b = b`. -/
def IsRightProjection {α : Type u} (op : α → α → α) : Prop :=
  ∀ a b : α, op a b = b

theorem eq21864_rightProjection_trivial {α : Type u} (op : α → α → α)
    (h : Eq21864 op) (hrp : IsRightProjection op) : ∀ x y : α, x = y := by
  intro x y
  have hx := h x y x
  rw [hrp, hrp, hrp] at hx
  exact hx

theorem eq21865_rightProjection_trivial {α : Type u} (op : α → α → α)
    (h : Eq21865 op) (hrp : IsRightProjection op) : ∀ x y : α, x = y := by
  intro x y
  have hx := h x x y
  rw [hrp, hrp, hrp] at hx
  exact hx

/-! ### 5. Axiom Audits -/

#print axioms dual_21866_iff_24201
#print axioms dual_21714_iff_24200
#print axioms dual_21864_iff_24199
#print axioms dual_21865_iff_24197
#print axioms eq21866_implies_eq21714
#print axioms eq21866_implies_eq21864
#print axioms eq21866_implies_eq21865
#print axioms pairMap_left_inv
#print axioms pairMap_injective
#print axioms eq21864_rightProjection_trivial
#print axioms eq21865_rightProjection_trivial

end Eq21866AustinDualPairsAudit
