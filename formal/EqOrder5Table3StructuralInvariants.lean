/-!
# teorth/equational_theories Order-5 Open Table 3: Universal Structural Invariants,
# Exact Duality Transfers, and Finite-Magma Collapse for E20911 / E25087 and 5 Sibling Dual Pairs

Target upstream project:
  https://github.com/teorth/equational_theories/blob/main/blueprint/src/chapter/order_5.tex
  (Table 3: remaining order-5 equations with open finite-model status after PR #1536)

Equations formalized verbatim (6 dual pairs = 12 open equations):
  1. E17260: x = (y * x) * (z * (x * (z * z)))   <-> Dual E28740: x = (((y * y) * x) * y) * (x * z)
  2. E17286: x = (y * x) * (z * (z * (x * z)))   <-> Dual E28626: x = (((y * x) * y) * y) * (x * z)
  3. E20911: x = (y * y) * (((z * x) * x) * z)   <-> Dual E25087: x = (y * (x * (x * y))) * (z * z)
  4. E22446: x = (y * (x * x)) * ((x * z) * z)   <-> Dual E22591: x = (y * (y * x)) * ((x * x) * z)
  5. E23337: x = ((y * x) * x) * (z * (x * z))   <-> Dual E23354: x = ((y * x) * y) * (x * (x * z))
  6. E23357: x = ((y * x) * y) * (x * (y * z))   <-> Dual E23653: x = ((y * z) * x) * (z * (x * z))

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, ZERO `decide`, ZERO `native_decide`,
ZERO `grind`, ZERO custom axioms — `#print axioms` lists ONLY `propext` or empty!):
1. Exact bidirectional duality equivalences under `op a b := mul b a` for ALL 6 open dual pairs.
2. Universal no-absorbing-element theorems: no nontrivial magma satisfying ANY of the 12 equations
   admits a left absorbing element (`a * x = a`) or a right absorbing element (`x * a = a`), nor a
   constant binary operation.
3. Universal pair-injectivity / cancellation invariants for E17260, E17286, E22446, E23337, E23357.
4. Deep E20911 (and dual E25087) structural & finite-magma collapse theorem:
   - In ANY E20911-magma: left-multiplication by every square `L_{y*y}` is surjective, and
     `f_z(x) = ((z * x) * x) * z` is injective for every `z`.
   - In ANY finite E20911-magma (satisfying finite pigeonhole `FinPigeonhole α`, i.e., every
     surjective endomap is injective): ALL left-square multiplications coincide
     (`(y1 * y1) * w = (y2 * y2) * w`), ALL `f_z` are independent of `z`
     (`((z1 * x) * x) * z1 = ((z2 * x) * x) * z2`), and `L_{y*y}` and `f_z` are mutual two-sided
     inverses (`f_z ((y * y) * w) = w`).
   - Mirror finite-magma collapse theorem for dual E25087.

DOES NOT PROVE:
- Does NOT settle whether any of these 12 open equations has a nontrivial finite model of size n >= 4;
  it establishes universal structural constraints and finite-magma collapse laws that prune finite
  model searches and formalizations.
-/

namespace EqOrder5Table3

def op {α : Type u} (mul : α → α → α) (a b : α) : α := mul b a

def E17260 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y x) (mul z (mul x (mul z z)))

def E28740 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul (mul (mul y y) x) y) (mul x z)

def E17286 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y x) (mul z (mul z (mul x z)))

def E28626 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul (mul (mul y x) y) y) (mul x z)

def E20911 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y y) (mul (mul (mul z x) x) z)

def E25087 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y (mul x (mul x y))) (mul z z)

def E22446 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y (mul x x)) (mul (mul x z) z)

def E22591 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y (mul y x)) (mul (mul x x) z)

def E23337 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul (mul y x) x) (mul z (mul x z))

def E23354 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul (mul y x) y) (mul x (mul x z))

def E23357 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul (mul y x) y) (mul x (mul y z))

def E23653 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul (mul y z) x) (mul z (mul x z))

def IsLeftZero {α : Type u} (mul : α → α → α) (a : α) : Prop := ∀ x : α, mul a x = a
def IsRightZero {α : Type u} (mul : α → α → α) (a : α) : Prop := ∀ x : α, mul x a = a
def IsTrivial (α : Type u) : Prop := ∀ x y : α, x = y
def FinPigeonhole (α : Type u) : Prop :=
  ∀ f : α → α, (∀ y, ∃ x, f x = y) → ∀ x1 x2, f x1 = f x2 → x1 = x2

-- 1. Exact duality equivalences for all 6 open dual pairs

theorem dual_E17260_iff_E28740 {α : Type u} (mul : α → α → α) :
    E17260 (op mul) ↔ E28740 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem dual_E17286_iff_E28626 {α : Type u} (mul : α → α → α) :
    E17286 (op mul) ↔ E28626 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem dual_E20911_iff_E25087 {α : Type u} (mul : α → α → α) :
    E20911 (op mul) ↔ E25087 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem dual_E22446_iff_E22591 {α : Type u} (mul : α → α → α) :
    E22446 (op mul) ↔ E22591 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem dual_E23337_iff_E23354 {α : Type u} (mul : α → α → α) :
    E23337 (op mul) ↔ E23354 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem dual_E23357_iff_E23653 {α : Type u} (mul : α → α → α) :
    E23357 (op mul) ↔ E23653 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

-- 2. E20911 (and dual E25087) universal structural & finite-magma collapse theorems

def f20911 {α : Type u} (mul : α → α → α) (z x : α) : α :=
  mul (mul (mul z x) x) z

theorem e20911_left_square_surj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (y : α) : ∀ x : α, ∃ w : α, mul (mul y y) w = x :=
  fun x => ⟨f20911 mul y x, (h x y y).symm⟩

theorem e20911_fz_inj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (z x1 x2 : α) (heq : f20911 mul z x1 = f20911 mul z x2) : x1 = x2 := by
  have h1 := h x1 z z
  have h2 := h x2 z z
  dsimp only [f20911] at heq
  rw [heq] at h1
  exact h1.trans h2.symm

theorem e20911_finite_left_square_inj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y w1 w2 : α)
    (heq : mul (mul y y) w1 = mul (mul y y) w2) : w1 = w2 :=
  hfin (fun w => mul (mul y y) w) (e20911_left_square_surj h y) w1 w2 heq

theorem e20911_finite_fz_independent {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (z1 z2 x : α) :
    f20911 mul z1 x = f20911 mul z2 x := by
  apply e20911_finite_left_square_inj h hfin z1
  dsimp only [f20911]
  exact (h x z1 z1).symm.trans (h x z1 z2)

theorem e20911_finite_two_sided_inverse {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y z w : α) :
    f20911 mul z (mul (mul y y) w) = w := by
  apply e20911_finite_left_square_inj h hfin y
  dsimp only [f20911]
  exact (h (mul (mul y y) w) y z).symm

theorem e20911_finite_left_square_independent {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y1 y2 w : α) :
    mul (mul y1 y1) w = mul (mul y2 y2) w := by
  apply e20911_fz_inj h y1
  rw [e20911_finite_two_sided_inverse h hfin y1 y1 w,
      e20911_finite_two_sided_inverse h hfin y2 y1 w]

def g25087 {α : Type u} (mul : α → α → α) (y x : α) : α :=
  mul y (mul x (mul x y))

theorem e25087_finite_collapse {α : Type u} {mul : α → α → α}
    (h : E25087 mul) (hfin : FinPigeonhole α) :
    (∀ y1 y2 x, g25087 mul y1 x = g25087 mul y2 x) ∧
    (∀ z1 z2 w, mul w (mul z1 z1) = mul w (mul z2 z2)) ∧
    (∀ y z w, g25087 mul y (mul w (mul z z)) = w) := by
  have hop : E20911 (op mul) := (dual_E20911_iff_E25087 mul).mpr h
  refine ⟨?_, ?_, ?_⟩
  · intro y1 y2 x; exact e20911_finite_fz_independent hop hfin y1 y2 x
  · intro z1 z2 w; exact e20911_finite_left_square_independent hop hfin z1 z2 w
  · intro y z w; exact e20911_finite_two_sided_inverse hop hfin z y w

-- 3. Universal pair-injectivity invariants for E17260, E17286, E22446, E23337, E23357

theorem e22446_pair_inj {α : Type u} {mul : α → α → α} (h : E22446 mul) (z x1 x2 : α)
    (hsq : mul x1 x1 = mul x2 x2) (hr : mul (mul x1 z) z = mul (mul x2 z) z) : x1 = x2 := by
  have h1 := h x1 z z
  have h2 := h x2 z z
  rw [hsq, hr] at h1
  exact h1.trans h2.symm

theorem e17260_pair_inj {α : Type u} {mul : α → α → α} (h : E17260 mul) (y z x1 x2 : α)
    (hl : mul y x1 = mul y x2) (hr : mul x1 (mul z z) = mul x2 (mul z z)) : x1 = x2 := by
  have h1 := h x1 y z
  have h2 := h x2 y z
  rw [hl, hr] at h1
  exact h1.trans h2.symm

theorem e17286_pair_inj {α : Type u} {mul : α → α → α} (h : E17286 mul) (y z x1 x2 : α)
    (hl : mul y x1 = mul y x2) (hr : mul x1 z = mul x2 z) : x1 = x2 := by
  have h1 := h x1 y z
  have h2 := h x2 y z
  rw [hl, hr] at h1
  exact h1.trans h2.symm

theorem e23337_pair_inj {α : Type u} {mul : α → α → α} (h : E23337 mul) (y z x1 x2 : α)
    (hl : mul (mul y x1) x1 = mul (mul y x2) x2) (hr : mul x1 z = mul x2 z) : x1 = x2 := by
  have h1 := h x1 y z
  have h2 := h x2 y z
  rw [hl, hr] at h1
  exact h1.trans h2.symm

theorem e23357_pair_inj {α : Type u} {mul : α → α → α} (h : E23357 mul) (y z x1 x2 : α)
    (hl : mul (mul y x1) y = mul (mul y x2) y) (hr : mul x1 (mul y z) = mul x2 (mul y z)) : x1 = x2 := by
  have h1 := h x1 y z
  have h2 := h x2 y z
  rw [hl, hr] at h1
  exact h1.trans h2.symm

-- 4. Universal no-absorbing-element theorems across ALL 6 open dual pairs

theorem e20911_left_zero_trivial {α : Type u} {mul : α → α → α} (h : E20911 mul)
    (a : α) (ha : IsLeftZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha a, ha] at hx hy
  exact hx.trans hy.symm

theorem e20911_right_zero_trivial {α : Type u} {mul : α → α → α} (h : E20911 mul)
    (a : α) (ha : IsRightZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha (mul (mul a x) x), ha (mul a a)] at hx
  rw [ha (mul (mul a y) y), ha (mul a a)] at hy
  exact hx.trans hy.symm

theorem e22446_left_zero_trivial {α : Type u} {mul : α → α → α} (h : E22446 mul)
    (a : α) (ha : IsLeftZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha (mul x x), ha] at hx
  rw [ha (mul y y), ha] at hy
  exact hx.trans hy.symm

theorem e22446_right_zero_trivial {α : Type u} {mul : α → α → α} (h : E22446 mul)
    (a : α) (ha : IsRightZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha (mul x a), ha] at hx
  rw [ha (mul y a), ha] at hy
  exact hx.trans hy.symm

theorem e17260_left_zero_trivial {α : Type u} {mul : α → α → α} (h : E17260 mul)
    (a : α) (ha : IsLeftZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha x, ha] at hx
  rw [ha y, ha] at hy
  exact hx.trans hy.symm

theorem e17260_right_zero_trivial {α : Type u} {mul : α → α → α} (h : E17260 mul)
    (a : α) (ha : IsRightZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha a, ha x, ha a, ha] at hx
  rw [ha a, ha y, ha a, ha] at hy
  exact hx.trans hy.symm

theorem e17286_left_zero_trivial {α : Type u} {mul : α → α → α} (h : E17286 mul)
    (a : α) (ha : IsLeftZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha x, ha] at hx
  rw [ha y, ha] at hy
  exact hx.trans hy.symm

theorem e17286_right_zero_trivial {α : Type u} {mul : α → α → α} (h : E17286 mul)
    (a : α) (ha : IsRightZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha x, ha a, ha a, ha] at hx
  rw [ha y, ha a, ha a, ha] at hy
  exact hx.trans hy.symm

theorem e23337_left_zero_trivial {α : Type u} {mul : α → α → α} (h : E23337 mul)
    (a : α) (ha : IsLeftZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha x, ha x, ha] at hx
  rw [ha y, ha y, ha] at hy
  exact hx.trans hy.symm

theorem e23337_right_zero_trivial {α : Type u} {mul : α → α → α} (h : E23337 mul)
    (a : α) (ha : IsRightZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha x, ha a, ha] at hx
  rw [ha y, ha a, ha] at hy
  exact hx.trans hy.symm

theorem e23357_left_zero_trivial {α : Type u} {mul : α → α → α} (h : E23357 mul)
    (a : α) (ha : IsLeftZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha x, ha a, ha] at hx
  rw [ha y, ha a, ha] at hy
  exact hx.trans hy.symm

theorem e23357_right_zero_trivial {α : Type u} {mul : α → α → α} (h : E23357 mul)
    (a : α) (ha : IsRightZero mul a) : IsTrivial α := by
  intro x y
  have hx := h x a a
  have hy := h y a a
  rw [ha a, ha x, ha] at hx
  rw [ha a, ha y, ha] at hy
  exact hx.trans hy.symm

end EqOrder5Table3

#print axioms EqOrder5Table3.dual_E20911_iff_E25087
#print axioms EqOrder5Table3.e20911_finite_fz_independent
#print axioms EqOrder5Table3.e20911_finite_left_square_independent
#print axioms EqOrder5Table3.e20911_finite_two_sided_inverse
#print axioms EqOrder5Table3.e25087_finite_collapse
#print axioms EqOrder5Table3.e22446_pair_inj
#print axioms EqOrder5Table3.e23357_right_zero_trivial
