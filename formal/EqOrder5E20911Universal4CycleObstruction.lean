-- SPDX-License-Identifier: MIT
/-!
# Universal 4-Cycle Obstruction for Finite Models of E20911 and Dual E25087

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Extends `formal/EqOrder5E20911UnipotentCycleObstruction.lean` (commit 7b4c6ddb30e1):
Proves that in EVERY finite magma satisfying E20911 (`x = (y * y) * (((z * x) * x) * z)`)
of ANY finite cardinality (not only isolated 5-element magmas), the permutation
`sigma(x) = ((a * x) * x) * a` has NO 4-cycle outside the unipotent constant `e = a * a`.
By duality, the same universal 4-cycle obstruction holds for E25087.

Pure-Init Lean 4.36.0: zero `sorry`, zero `decide`, zero `native_decide`, zero `Classical.choice`,
zero axioms (not even `propext` or `Quot.sound`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace EqOrder5E20911Universal4Cycle

universe u

def op {α : Type u} (mul : α → α → α) (a b : α) : α := mul b a

def E20911 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y y) (mul (mul (mul z x) x) z)

def E25087 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y (mul x (mul x y))) (mul z z)

def FinPigeonhole (α : Type u) : Prop :=
  ∀ f : α → α, (∀ y, ∃ x, f x = y) → ∀ x1 x2, f x1 = f x2 → x1 = x2

def f20911 {α : Type u} (mul : α → α → α) (z x : α) : α :=
  mul (mul (mul z x) x) z

def sigma {α : Type u} (mul : α → α → α) (a x : α) : α :=
  f20911 mul a x

theorem dual_E20911_iff_E25087 {α : Type u} (mul : α → α → α) :
    E20911 (op mul) ↔ E25087 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

theorem e20911_left_sq_surj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (y : α) : ∀ x, ∃ w, mul (mul y y) w = x :=
  fun x => ⟨f20911 mul y x, (h x y y).symm⟩

theorem e20911_finite_left_sq_inj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y : α) :
    ∀ w1 w2, mul (mul y y) w1 = mul (mul y y) w2 → w1 = w2 :=
  hfin (fun w => mul (mul y y) w) (e20911_left_sq_surj h y)

theorem e20911_finite_fz_indep {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (z1 z2 x : α) :
    f20911 mul z1 x = f20911 mul z2 x :=
  e20911_finite_left_sq_inj h hfin z1 _ _ ((h x z1 z1).symm.trans (h x z1 z2))

theorem e20911_finite_left_sq_indep {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y1 y2 w : α) :
    mul (mul y1 y1) w = mul (mul y2 y2) w := by
  let x := mul (mul y1 y1) w
  have h1 : mul (mul y1 y1) (f20911 mul y1 x) = mul (mul y1 y1) w := (h x y1 y1).symm
  have hw : f20911 mul y1 x = w := e20911_finite_left_sq_inj h hfin y1 _ _ h1
  rw [← hw]
  exact (h x y1 y1).symm.trans (h x y2 y1)

theorem e20911_finite_right_surj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (z : α) : ∀ w, ∃ u, mul u z = w := by
  intro w
  have h1 : mul (mul z z) (f20911 mul z (mul (mul z z) w)) = mul (mul z z) w :=
    (h (mul (mul z z) w) z z).symm
  have h2 : f20911 mul z (mul (mul z z) w) = w :=
    e20911_finite_left_sq_inj h hfin z _ _ h1
  exact ⟨mul (mul z (mul (mul z z) w)) (mul (mul z z) w), h2⟩

theorem e20911_finite_right_cancel {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (z u1 u2 : α) :
    mul u1 z = mul u2 z → u1 = u2 :=
  hfin (fun u => mul u z) (e20911_finite_right_surj h hfin z) u1 u2

theorem e20911_finite_unipotent {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y1 y2 : α) :
    mul y1 y1 = mul y2 y2 :=
  e20911_finite_right_cancel h hfin y1 _ _ (e20911_finite_left_sq_indep h hfin y1 y2 y1)

theorem e20911_finite_no_1cycle {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a x : α)
    (hfix : sigma mul a x = x) : x = mul a a := by
  have h1 : mul (mul a a) (sigma mul a x) = x := (h x a a).symm
  rw [hfix] at h1
  have h3 : f20911 mul x x = x :=
    (e20911_finite_fz_indep h hfin x a x).trans hfix
  unfold f20911 at h3
  rw [e20911_finite_unipotent h hfin x a, h1, e20911_finite_unipotent h hfin x a] at h3
  exact h3.symm

theorem e20911_finite_no_4cycle {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a x : α)
    (h4 : sigma mul a (sigma mul a (sigma mul a (sigma mul a x))) = x) :
    x = mul a a := by
  let e := mul a a
  let b := sigma mul a x
  let c := sigma mul a b
  let d := sigma mul a c
  have hsd : sigma mul a d = x := h4
  have hstep1 : mul (mul (mul b d) d) b = mul e b := by
    have hl : mul (mul (mul b d) d) b = sigma mul a d :=
      e20911_finite_fz_indep h hfin b a d
    have hr : mul e b = x := (h x a a).symm
    exact hl.trans (hsd.trans hr.symm)
  have hstep2 : mul (mul b d) d = mul d d := by
    have hbd : mul (mul b d) d = e := e20911_finite_right_cancel h hfin b _ _ hstep1
    exact hbd.trans (e20911_finite_unipotent h hfin a d)
  have hbd_eq_d : mul b d = d := e20911_finite_right_cancel h hfin d _ _ hstep2
  have hstep4 : mul (mul (mul d c) c) d = mul b d := by
    have hl : mul (mul (mul d c) c) d = sigma mul a c :=
      e20911_finite_fz_indep h hfin d a c
    exact hl.trans hbd_eq_d.symm
  have hstep5 : mul (mul d c) c = mul e c := by
    have hdc : mul (mul d c) c = b := e20911_finite_right_cancel h hfin d _ _ hstep4
    have hec : mul e c = b := (h b a a).symm
    exact hdc.trans hec.symm
  have hstep6 : mul d c = mul c c := by
    have hdc2 : mul d c = e := e20911_finite_right_cancel h hfin c _ _ hstep5
    exact hdc2.trans (e20911_finite_unipotent h hfin a c)
  have hdc_eq : sigma mul a c = c := e20911_finite_right_cancel h hfin c _ _ hstep6
  have hc_eq_e : c = e := e20911_finite_no_1cycle h hfin a c hdc_eq
  have hd_eq_e : d = e := hdc_eq.trans hc_eq_e
  have hse : sigma mul a e = e := by
    have hfz : f20911 mul a e = f20911 mul e e := e20911_finite_fz_indep h hfin a e e
    have hee : mul e e = e := e20911_finite_unipotent h hfin e a
    change f20911 mul a e = e
    rw [hfz]; unfold f20911; rw [hee, hee, hee]
  calc x = sigma mul a d := hsd.symm
    _ = sigma mul a e := congrArg (sigma mul a) hd_eq_e
    _ = e := hse

theorem e25087_finite_no_4cycle {α : Type u} {mul : α → α → α}
    (h : E25087 mul) (hfin : FinPigeonhole α) (a x : α)
    (h4 : sigma (op mul) a (sigma (op mul) a (sigma (op mul) a (sigma (op mul) a x))) = x) :
    x = mul a a :=
  e20911_finite_no_4cycle ((dual_E20911_iff_E25087 mul).mpr h) hfin a x h4

#print axioms e20911_finite_no_4cycle
#print axioms e25087_finite_no_4cycle

end EqOrder5E20911Universal4Cycle
