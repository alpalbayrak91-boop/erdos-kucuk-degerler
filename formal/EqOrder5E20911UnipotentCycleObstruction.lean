-- SPDX-License-Identifier: MIT
/-!
# teorth/equational_theories Order-5 Open Table 3: Universal Finite Unipotence, Right Identity,
# 1/2/3-Cycle Obstruction, and Deductive Collapse for |M| <= 5 on E20911 and Dual E25087

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Target upstream open problem:
  https://github.com/teorth/equational_theories/blob/main/blueprint/src/chapter/order_5.tex
  Table 3 ("Unknown whether they admit finite models"):
  - Equation 20911: `x = (y * y) * (((z * x) * x) * z)`
  - Dual Equation 25087: `x = (y * (x * (x * y))) * (z * z)`

Strictly extends `formal/EqOrder5Table3StructuralInvariants.lean`:
1. Pure-Init finite pigeonhole (`finPigeonhole_of_list_cover`) via inductive list-erasure shrinkage
   (`L' := (L.erase x2).map f`), discharging `FinPigeonhole α` unconditionally for every
   `[DecidableEq α]` covered by a finite list (including `Fin 1 .. Fin 5`).
2. Right-cancellativity (`e20911_finite_right_cancel`): `mul u1 z = mul u2 z → u1 = u2`.
3. Universal finite unipotence (`e20911_finite_unipotent`): `mul y1 y1 = mul y2 y2`.
4. Right-identity law (`e20911_finite_right_identity`): `mul v (mul a a) = v`.
5. Shift identities (`e20911_finite_mul_sigma`, `e20911_finite_step2_identity`) and universal
   1-, 2-, and 3-cycle impossibility (`e20911_finite_no_1cycle`, `e20911_finite_no_2cycle`,
   `e20911_finite_no_3cycle`) for `sigma(x) = ((a * x) * x) * a`.
6. Isolated 5-element 4-cycle column contradiction (`e20911_isolated_4cycle_contradiction`) and
   unconditional deductive triviality (`IsTrivial α`) for all magmas of size `<= 5`
   (`e20911_cover_le_five_trivial`, `e25087_cover_le_five_trivial`, `e20911_fin5_trivial`).

Pure-Init Lean 4.36.0: zero `sorry`, zero `decide`, zero `native_decide`, zero `Classical.choice`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace EqOrder5E20911

universe u

def op {α : Type u} (mul : α → α → α) (a b : α) : α := mul b a

def E20911 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y y) (mul (mul (mul z x) x) z)

def E25087 {α : Type u} (mul : α → α → α) : Prop :=
  ∀ x y z : α, x = mul (mul y (mul x (mul x y))) (mul z z)

def IsTrivial (α : Type u) : Prop := ∀ x y : α, x = y

def FinPigeonhole (α : Type u) : Prop :=
  ∀ f : α → α, (∀ y, ∃ x, f x = y) → ∀ x1 x2, f x1 = f x2 → x1 = x2

def f20911 {α : Type u} (mul : α → α → α) (z x : α) : α :=
  mul (mul (mul z x) x) z

def sigma {α : Type u} (mul : α → α → α) (a x : α) : α :=
  f20911 mul a x

def tau {α : Type u} (mul : α → α → α) (a w : α) : α :=
  mul (mul a a) w

theorem dual_E20911_iff_E25087 {α : Type u} (mul : α → α → α) :
    E20911 (op mul) ↔ E25087 mul := by
  constructor
  · intro h x y z; exact h x z y
  · intro h x y z; exact h x z y

-- Section 1: Pure-Init List-Erasure Finite Pigeonhole & Linear Cover Shrinkage

theorem erase_len_succ_and_mem {α : Type u} [DecidableEq α] : ∀ (L : List α) (a : α),
    a ∈ L → (L.erase a).length + 1 = L.length ∧ ∀ x, x ∈ L → x = a ∨ x ∈ L.erase a
  | [], _, ha => by cases ha
  | b :: bs, a, ha => by
    by_cases hab : b = a
    · subst hab
      have her : (b :: bs).erase b = bs := by simp [List.erase]
      rw [her]
      refine ⟨rfl, ?_⟩
      intro x hx
      cases hx with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr hm
    · have hmem_bs : a ∈ bs := by
        cases ha with
        | head => exact False.elim (hab rfl)
        | tail _ hm => exact hm
      have hbeq : (b == a) = false := beq_false_of_ne hab
      have her : (b :: bs).erase a = b :: bs.erase a := by simp [List.erase, hbeq]
      rcases erase_len_succ_and_mem bs a hmem_bs with ⟨hlen, hsub⟩
      rw [her]
      refine ⟨congrArg Nat.succ hlen, ?_⟩
      intro x hx
      cases hx with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ hm =>
        cases hsub x hm with
        | inl heq => exact Or.inl heq
        | inr hrest => exact Or.inr (List.Mem.tail b hrest)

theorem surj_noninj_no_bounded_cover {α : Type u} [DecidableEq α]
    (f : α → α) (hsurj : ∀ y, ∃ x, f x = y)
    (x1 x2 : α) (hne : x1 ≠ x2) (heq : f x1 = f x2) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → (∀ z : α, z ∈ L) → False
  | 0, L, hlen, hcov => by
    cases L with
    | nil => cases hcov x1
    | cons _ _ => cases hlen
  | n + 1, L, hlen, hcov => by
    rcases erase_len_succ_and_mem L x2 (hcov x2) with ⟨her_len, her_mem⟩
    let S := L.erase x2
    have hS_le : S.length ≤ n := by
      have h1 : S.length + 1 ≤ n + 1 := Nat.le_trans (Nat.le_of_eq her_len) hlen
      exact Nat.le_of_succ_le_succ h1
    have hmap_len : (S.map f).length ≤ n := by
      rw [List.length_map]
      exact hS_le
    have hmap_cov : ∀ y : α, y ∈ S.map f := by
      intro y
      rcases hsurj y with ⟨x, hfx⟩
      cases her_mem x (hcov x) with
      | inl hx2 =>
        have hx1_mem : x1 ∈ S := by
          cases her_mem x1 (hcov x1) with
          | inl hx12 => exact False.elim (hne hx12)
          | inr hm => exact hm
        have hfy : f x1 = y := by rw [heq, ← hx2, hfx]
        rw [← hfy]
        exact List.mem_map_of_mem hx1_mem
      | inr hxS =>
        rw [← hfx]
        exact List.mem_map_of_mem hxS
    exact surj_noninj_no_bounded_cover f hsurj x1 x2 hne heq n (S.map f) hmap_len hmap_cov

theorem finPigeonhole_of_list_cover {α : Type u} [DecidableEq α]
    (L : List α) (hcov : ∀ z : α, z ∈ L) : FinPigeonhole α := by
  intro f hsurj x1 x2 heq
  by_cases h12 : x1 = x2
  · exact h12
  · exact False.elim
      (surj_noninj_no_bounded_cover f hsurj x1 x2 h12 heq L.length L (Nat.le_refl _) hcov)

-- Section 2: Base Surjectivity/Injectivity & Universal Finite Unipotence + Right Identity

theorem e20911_left_sq_surj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (y : α) : ∀ x : α, ∃ w : α, mul (mul y y) w = x :=
  fun x => ⟨f20911 mul y x, (h x y y).symm⟩

theorem e20911_fz_inj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (z x1 x2 : α) (heq : f20911 mul z x1 = f20911 mul z x2) : x1 = x2 := by
  have h1 := h x1 z z
  have h2 := h x2 z z
  dsimp only [f20911] at heq
  rw [heq] at h1
  exact h1.trans h2.symm

theorem e20911_finite_left_sq_inj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y w1 w2 : α)
    (heq : mul (mul y y) w1 = mul (mul y y) w2) : w1 = w2 :=
  hfin (fun w => mul (mul y y) w) (e20911_left_sq_surj h y) w1 w2 heq

theorem e20911_finite_fz_indep {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (z1 z2 x : α) :
    f20911 mul z1 x = f20911 mul z2 x := by
  apply e20911_finite_left_sq_inj h hfin z1
  dsimp only [f20911]
  exact (h x z1 z1).symm.trans (h x z1 z2)

theorem e20911_finite_two_sided_inv {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y z w : α) :
    f20911 mul z (mul (mul y y) w) = w := by
  apply e20911_finite_left_sq_inj h hfin y
  dsimp only [f20911]
  exact (h (mul (mul y y) w) y z).symm

theorem e20911_finite_left_sq_indep {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y1 y2 w : α) :
    mul (mul y1 y1) w = mul (mul y2 y2) w := by
  apply e20911_fz_inj h y1
  rw [e20911_finite_two_sided_inv h hfin y1 y1 w,
      e20911_finite_two_sided_inv h hfin y2 y1 w]

theorem e20911_finite_right_surj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (z : α) :
    ∀ w : α, ∃ u : α, mul u z = w := by
  intro w
  refine ⟨mul (mul z (mul (mul z z) w)) (mul (mul z z) w), ?_⟩
  exact e20911_finite_two_sided_inv h hfin z z w

theorem e20911_finite_right_cancel {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (z u1 u2 : α)
    (heq : mul u1 z = mul u2 z) : u1 = u2 :=
  hfin (fun u => mul u z) (e20911_finite_right_surj h hfin z) u1 u2 heq

theorem e20911_finite_unipotent {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (y1 y2 : α) :
    mul y1 y1 = mul y2 y2 :=
  e20911_finite_right_cancel h hfin y1 (mul y1 y1) (mul y2 y2)
    (e20911_finite_left_sq_indep h hfin y1 y2 y1)

theorem e20911_finite_sigma_sq {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a : α) :
    sigma mul a (mul a a) = mul a a := by
  have hidem : mul (mul a a) (mul a a) = mul a a :=
    e20911_finite_unipotent h hfin (mul a a) a
  have hinv : sigma mul a (mul (mul a a) (mul a a)) = mul a a :=
    e20911_finite_two_sided_inv h hfin a a (mul a a)
  rw [hidem] at hinv
  exact hinv

theorem e20911_finite_tau_mul_self {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a x : α) :
    mul (tau mul a x) x = sigma mul a x := by
  have hind : sigma mul a x = f20911 mul x x :=
    e20911_finite_fz_indep h hfin a x x
  have huni : mul x x = mul a a := e20911_finite_unipotent h hfin x a
  dsimp only [f20911, tau] at hind ⊢
  rw [huni] at hind
  exact hind.symm

theorem e20911_finite_mul_sigma {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u : α) :
    mul u (sigma mul a u) = sigma mul a (sigma mul a u) := by
  have hts : tau mul a (sigma mul a u) = u := (h u a a).symm
  have htm := e20911_finite_tau_mul_self h hfin a (sigma mul a u)
  rw [hts] at htm
  exact htm

theorem e20911_finite_right_identity {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a v : α) :
    mul v (mul a a) = v := by
  let x := tau mul a v
  have hst : sigma mul a x = v := e20911_finite_two_sided_inv h hfin a a v
  have hind : sigma mul a x = f20911 mul (mul a a) x :=
    e20911_finite_fz_indep h hfin a (mul a a) x
  have htm : mul (mul (mul a a) x) x = sigma mul a x :=
    e20911_finite_tau_mul_self h hfin a x
  dsimp only [f20911] at hind
  rw [htm, hst] at hind
  exact hind.symm

theorem e20911_finite_step2_identity {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u : α) :
    mul (mul (sigma mul a (sigma mul a u)) (sigma mul a u)) u =
      sigma mul a (sigma mul a u) := by
  have hind : sigma mul a (sigma mul a u) = f20911 mul u (sigma mul a u) :=
    e20911_finite_fz_indep h hfin a u (sigma mul a u)
  dsimp only [f20911] at hind
  rw [e20911_finite_mul_sigma h hfin a u] at hind
  exact hind.symm

-- Section 3: Universal 1-, 2-, and 3-Cycle Obstructions on sigma

theorem e20911_finite_sigma_inj {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (a x1 x2 : α) (heq : sigma mul a x1 = sigma mul a x2) : x1 = x2 :=
  e20911_fz_inj h a x1 x2 heq

theorem e20911_finite_eq_sq_of_sigma_eq_sq {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u : α)
    (hs : sigma mul a u = mul a a) : u = mul a a :=
  e20911_finite_sigma_inj h a u (mul a a)
    (hs.trans (e20911_finite_sigma_sq h hfin a).symm)

theorem e20911_finite_no_1cycle {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u : α)
    (hc1 : sigma mul a u = u) : u = mul a a := by
  have hm := e20911_finite_mul_sigma h hfin a u
  rw [hc1, hc1] at hm
  exact hm.symm.trans (e20911_finite_unipotent h hfin u a)

theorem e20911_finite_no_2cycle {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u : α)
    (hc2 : sigma mul a (sigma mul a u) = u) : u = mul a a := by
  have hm := e20911_finite_mul_sigma h hfin a u
  rw [hc2] at hm
  have hs2 := e20911_finite_step2_identity h hfin a u
  rw [hc2, hm] at hs2
  exact hs2.symm.trans (e20911_finite_unipotent h hfin u a)

theorem e20911_finite_no_3cycle {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u : α)
    (hc3 : sigma mul a (sigma mul a (sigma mul a u)) = u) : u = mul a a := by
  let u1 := sigma mul a u
  let u2 := sigma mul a u1
  have htau_u : mul (mul a a) u = u2 := by
    have hts : mul (mul a a) (sigma mul a u2) = u2 := (h u2 a a).symm
    dsimp only [u2, u1] at hc3 hts ⊢
    rw [hc3] at hts
    exact hts
  have hs2 : mul (mul u2 u1) u = u2 := e20911_finite_step2_identity h hfin a u
  have hcol_u : mul (mul u2 u1) u = mul (mul a a) u := hs2.trans htau_u.symm
  have h_u2_u1 : mul u2 u1 = mul a a :=
    e20911_finite_right_cancel h hfin u (mul u2 u1) (mul a a) hcol_u
  have h_u1_u1 : mul u1 u1 = mul a a := e20911_finite_unipotent h hfin u1 a
  have hu2_eq_u1 : u2 = u1 :=
    e20911_finite_right_cancel h hfin u1 u2 u1 (h_u2_u1.trans h_u1_u1.symm)
  have hu1_sq : u1 = mul a a := e20911_finite_no_1cycle h hfin a u1 hu2_eq_u1
  exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u hu1_sq

-- Section 4: Isolated 4-Cycle Column Obstruction & Deductive Collapse for |M| <= 5

theorem e20911_4cycle_col_exhaustion {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u0 : α)
    (hc4 : sigma mul a (sigma mul a (sigma mul a (sigma mul a u0))) = u0)
    (hw : mul (sigma mul a (sigma mul a u0)) (sigma mul a u0) = mul a a ∨
          mul (sigma mul a (sigma mul a u0)) (sigma mul a u0) = u0 ∨
          mul (sigma mul a (sigma mul a u0)) (sigma mul a u0) = sigma mul a u0 ∨
          mul (sigma mul a (sigma mul a u0)) (sigma mul a u0) = sigma mul a (sigma mul a u0) ∨
          mul (sigma mul a (sigma mul a u0)) (sigma mul a u0) =
            sigma mul a (sigma mul a (sigma mul a u0))) :
    u0 = mul a a ∨
      mul (sigma mul a (sigma mul a u0)) (sigma mul a u0) = sigma mul a u0 := by
  let u1 := sigma mul a u0
  let u2 := sigma mul a u1
  let u3 := sigma mul a u2
  rcases hw with h_e | h_0 | h_1 | h_2 | h_3
  · left
    have hu1_sq : mul u1 u1 = mul a a := e20911_finite_unipotent h hfin u1 a
    have hu21 : u2 = u1 :=
      e20911_finite_right_cancel h hfin u1 u2 u1 (h_e.trans hu1_sq.symm)
    have hu1_e : u1 = mul a a := e20911_finite_no_1cycle h hfin a u1 hu21
    exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u0 hu1_e
  · left
    have he_u1 : mul (mul a a) u1 = u0 := (h u0 a a).symm
    have hu2_e : u2 = mul a a :=
      e20911_finite_right_cancel h hfin u1 u2 (mul a a) (h_0.trans he_u1.symm)
    have hu1_e : u1 = mul a a := e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u1 hu2_e
    exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u0 hu1_e
  · exact Or.inr h_1
  · left
    have hu0_u1 : mul u0 u1 = u2 := e20911_finite_mul_sigma h hfin a u0
    have hu20 : u2 = u0 :=
      e20911_finite_right_cancel h hfin u1 u2 u0 (h_2.trans hu0_u1.symm)
    exact e20911_finite_no_2cycle h hfin a u0 hu20
  · left
    have hs2 : mul (mul u2 u1) u0 = u2 := e20911_finite_step2_identity h hfin a u0
    dsimp only [u2, u1] at hs2
    rw [h_3] at hs2
    have hm3 : mul u3 (sigma mul a u3) = sigma mul a (sigma mul a u3) :=
      e20911_finite_mul_sigma h hfin a u3
    dsimp only [u3, u2, u1] at hm3
    rw [hc4] at hm3
    have hu21 : u2 = u1 := hs2.symm.trans hm3
    have hu1_e : u1 = mul a a := e20911_finite_no_1cycle h hfin a u1 hu21
    exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u0 hu1_e

theorem e20911_isolated_4cycle_contradiction {α : Type u} {mul : α → α → α}
    (h : E20911 mul) (hfin : FinPigeonhole α) (a u0 : α)
    (hc4 : sigma mul a (sigma mul a (sigma mul a (sigma mul a u0))) = u0)
    (hcov : ∀ x : α,
      x = mul a a ∨ x = u0 ∨ x = sigma mul a u0 ∨
      x = sigma mul a (sigma mul a u0) ∨
      x = sigma mul a (sigma mul a (sigma mul a u0))) :
    u0 = mul a a := by
  let u1 := sigma mul a u0
  let u2 := sigma mul a u1
  let u3 := sigma mul a u2
  cases e20911_4cycle_col_exhaustion h hfin a u0 hc4 (hcov (mul u2 u1)) with
  | inl heq => exact heq
  | inr hm21 =>
    have hs2 : mul (mul u2 u1) u0 = u2 := e20911_finite_step2_identity h hfin a u0
    dsimp only [u2, u1] at hs2
    rw [hm21] at hs2
    -- Now apply shifted 4-cycle exhaustion at base u3: (u3, u0, u1, u2)
    have hc4_shift : sigma mul a (sigma mul a (sigma mul a (sigma mul a u3))) = u3 := by
      dsimp only [u3, u2, u1]
      exact congrArg (sigma mul a) (congrArg (sigma mul a) (congrArg (sigma mul a) hc4))
    have hw_shift :
        mul (sigma mul a (sigma mul a u3)) (sigma mul a u3) = mul a a ∨
        mul (sigma mul a (sigma mul a u3)) (sigma mul a u3) = u3 ∨
        mul (sigma mul a (sigma mul a u3)) (sigma mul a u3) = sigma mul a u3 ∨
        mul (sigma mul a (sigma mul a u3)) (sigma mul a u3) = sigma mul a (sigma mul a u3) ∨
        mul (sigma mul a (sigma mul a u3)) (sigma mul a u3) =
          sigma mul a (sigma mul a (sigma mul a u3)) := by
      have h1 : sigma mul a u3 = u0 := hc4
      rw [h1]
      rcases hcov (mul u1 u0) with r1 | r2 | r3 | r4 | r5
      · exact Or.inl r1
      · exact Or.inr (Or.inr (Or.inl r2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl r3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr r4)))
      · exact Or.inr (Or.inl r5)
    cases e20911_4cycle_col_exhaustion h hfin a u3 hc4_shift hw_shift with
    | inl hu3_e =>
      have hu2_e : u2 = mul a a := e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u2 hu3_e
      have hu1_e : u1 = mul a a := e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u1 hu2_e
      exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin a u0 hu1_e
    | inr hm_shift =>
      have h1 : sigma mul a u3 = u0 := hc4
      rw [h1] at hm_shift
      have hu2_eq_u0 : u2 = u0 := hs2.symm.trans hm_shift
      exact e20911_finite_no_2cycle h hfin a u0 hu2_eq_u0

theorem e20911_cover_le_five_trivial {α : Type u} [DecidableEq α] {mul : α → α → α}
    (h : E20911 mul) (L : List α) (hlen : L.length ≤ 5) (hcov : ∀ x : α, x ∈ L) :
    IsTrivial α := by
  have hfin : FinPigeonhole α := finPigeonhole_of_list_cover L hcov
  intro x y
  suffices hall : ∀ u : α, u = mul x x by
    exact (hall x).trans (hall y).symm
  intro u0
  let e := mul x x
  let u1 := sigma mul x u0
  let u2 := sigma mul x u1
  let u3 := sigma mul x u2
  let u4 := sigma mul x u3
  rcases erase_len_succ_and_mem L e (hcov e) with ⟨hl1, hm1⟩
  let L1 := L.erase e
  have hlen1 : L1.length ≤ 4 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq hl1) hlen)
  cases hm1 u0 (hcov u0) with
  | inl h0 => exact h0
  | inr hu0_in =>
    rcases erase_len_succ_and_mem L1 u0 hu0_in with ⟨hl2, hm2⟩
    let L2 := L1.erase u0
    have hlen2 : L2.length ≤ 3 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq hl2) hlen1)
    cases hm1 u1 (hcov u1) with
    | inl h1e => exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
    | inr hu1_L1 =>
      cases hm2 u1 hu1_L1 with
      | inl h10 => exact e20911_finite_no_1cycle h hfin x u0 h10
      | inr hu1_in =>
        rcases erase_len_succ_and_mem L2 u1 hu1_in with ⟨hl3, hm3⟩
        let L3 := L2.erase u1
        have hlen3 : L3.length ≤ 2 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq hl3) hlen2)
        cases hm1 u2 (hcov u2) with
        | inl h2e =>
          have h1e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u1 h2e
          exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
        | inr hu2_L1 =>
          cases hm2 u2 hu2_L1 with
          | inl h20 => exact e20911_finite_no_2cycle h hfin x u0 h20
          | inr hu2_L2 =>
            cases hm3 u2 hu2_L2 with
            | inl h21 =>
              have h1e := e20911_finite_no_1cycle h hfin x u1 h21
              exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
            | inr hu2_in =>
              rcases erase_len_succ_and_mem L3 u2 hu2_in with ⟨hl4, hm4⟩
              let L4 := L3.erase u2
              have hlen4 : L4.length ≤ 1 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq hl4) hlen3)
              cases hm1 u3 (hcov u3) with
              | inl h3e =>
                have h2e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u2 h3e
                have h1e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u1 h2e
                exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
              | inr hu3_L1 =>
                cases hm2 u3 hu3_L1 with
                | inl h30 => exact e20911_finite_no_3cycle h hfin x u0 h30
                | inr hu3_L2 =>
                  cases hm3 u3 hu3_L2 with
                  | inl h31 =>
                    have h1e := e20911_finite_no_2cycle h hfin x u1 h31
                    exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
                  | inr hu3_L3 =>
                    cases hm4 u3 hu3_L3 with
                    | inl h32 =>
                      have h2e := e20911_finite_no_1cycle h hfin x u2 h32
                      have h1e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u1 h2e
                      exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
                    | inr hu3_in =>
                      rcases erase_len_succ_and_mem L4 u3 hu3_in with ⟨hl5, hm5⟩
                      let L5 := L4.erase u3
                      have hlen5 : L5.length ≤ 0 :=
                        Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq hl5) hlen4)
                      have hcov5 : ∀ z : α, z = e ∨ z = u0 ∨ z = u1 ∨ z = u2 ∨ z = u3 := by
                        intro z
                        cases hm1 z (hcov z) with
                        | inl ze => exact Or.inl ze
                        | inr z1 =>
                          cases hm2 z z1 with
                          | inl z0 => exact Or.inr (Or.inl z0)
                          | inr z2 =>
                            cases hm3 z z2 with
                            | inl zu1 => exact Or.inr (Or.inr (Or.inl zu1))
                            | inr z3 =>
                              cases hm4 z z3 with
                              | inl zu2 => exact Or.inr (Or.inr (Or.inr (Or.inl zu2)))
                              | inr z4 =>
                                cases hm5 z z4 with
                                | inl zu3 => exact Or.inr (Or.inr (Or.inr (Or.inr zu3)))
                                | inr z5 =>
                                  cases hk : L5 with
                                  | nil =>
                                    change z ∈ L5 at z5
                                    rw [hk] at z5
                                    cases z5
                                  | cons _ _ => rw [hk] at hlen5; cases hlen5
                      rcases hcov5 u4 with h4e | h40 | h41 | h42 | h43
                      · have h3e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u3 h4e
                        have h2e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u2 h3e
                        have h1e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u1 h2e
                        exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
                      · exact e20911_isolated_4cycle_contradiction h hfin x u0 h40 hcov5
                      · have h30 : u3 = u0 := e20911_finite_sigma_inj h x u3 u0 h41
                        exact e20911_finite_no_3cycle h hfin x u0 h30
                      · have h31 : u3 = u1 := e20911_finite_sigma_inj h x u3 u1 h42
                        have h1e := e20911_finite_no_2cycle h hfin x u1 h31
                        exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e
                      · have h3e := e20911_finite_no_1cycle h hfin x u3 h43
                        have h2e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u2 h3e
                        have h1e := e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u1 h2e
                        exact e20911_finite_eq_sq_of_sigma_eq_sq h hfin x u0 h1e

theorem e25087_cover_le_five_trivial {α : Type u} [DecidableEq α] {mul : α → α → α}
    (h : E25087 mul) (L : List α) (hlen : L.length ≤ 5) (hcov : ∀ x : α, x ∈ L) :
    IsTrivial α :=
  e20911_cover_le_five_trivial ((dual_E20911_iff_E25087 mul).mpr h) L hlen hcov

theorem e25087_finite_unipotent_and_left_identity {α : Type u} {mul : α → α → α}
    (h : E25087 mul) (hfin : FinPigeonhole α) :
    (∀ y1 y2 : α, mul y1 y1 = mul y2 y2) ∧
    (∀ a v : α, mul (mul a a) v = v) ∧
    (∀ z u1 u2 : α, mul z u1 = mul z u2 → u1 = u2) := by
  have hop : E20911 (op mul) := (dual_E20911_iff_E25087 mul).mpr h
  refine ⟨?_, ?_, ?_⟩
  · intro y1 y2; exact e20911_finite_unipotent hop hfin y1 y2
  · intro a v; exact e20911_finite_right_identity hop hfin a v
  · intro z u1 u2 heq; exact e20911_finite_right_cancel hop hfin z u1 u2 heq


-- Section 5: Explicit Unconditional Non-Existence on Fin 5 (and Fin 2..5) with Zero decide

def fin5Cover : List (Fin 5) :=
  [⟨0, by exact Nat.zero_lt_succ 4⟩,
   ⟨1, by exact Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩,
   ⟨2, by exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩,
   ⟨3, by exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩,
   ⟨4, by exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩]

theorem mem_fin5Cover (k : Fin 5) : k ∈ fin5Cover := by
  rcases k with ⟨v, hv⟩
  cases v with
  | zero => exact List.Mem.head _
  | succ v1 =>
    cases v1 with
    | zero => exact List.Mem.tail _ (List.Mem.head _)
    | succ v2 =>
      cases v2 with
      | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | succ v3 =>
        cases v3 with
        | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        | succ v4 =>
          cases v4 with
          | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          | succ _ =>
            cases Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

theorem e20911_no_model_fin5 (mul : Fin 5 → Fin 5 → Fin 5) : ¬ E20911 mul := by
  intro h
  have htriv : IsTrivial (Fin 5) :=
    e20911_cover_le_five_trivial h fin5Cover (Nat.le_refl 5) mem_fin5Cover
  have h01 : (⟨0, Nat.zero_lt_succ 4⟩ : Fin 5) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩ :=
    htriv _ _
  injection h01 with hval
  cases hval

theorem e25087_no_model_fin5 (mul : Fin 5 → Fin 5 → Fin 5) : ¬ E25087 mul := by
  intro h
  exact e20911_no_model_fin5 (op mul) ((dual_E20911_iff_E25087 mul).mpr h)


#print axioms dual_E20911_iff_E25087
#print axioms erase_len_succ_and_mem
#print axioms surj_noninj_no_bounded_cover
#print axioms finPigeonhole_of_list_cover
#print axioms e20911_left_sq_surj
#print axioms e20911_fz_inj
#print axioms e20911_finite_left_sq_inj
#print axioms e20911_finite_fz_indep
#print axioms e20911_finite_two_sided_inv
#print axioms e20911_finite_left_sq_indep
#print axioms e20911_finite_right_surj
#print axioms e20911_finite_right_cancel
#print axioms e20911_finite_unipotent
#print axioms e20911_finite_sigma_sq
#print axioms e20911_finite_tau_mul_self
#print axioms e20911_finite_mul_sigma
#print axioms e20911_finite_right_identity
#print axioms e20911_finite_step2_identity
#print axioms e20911_finite_sigma_inj
#print axioms e20911_finite_eq_sq_of_sigma_eq_sq
#print axioms e20911_finite_no_1cycle
#print axioms e20911_finite_no_2cycle
#print axioms e20911_finite_no_3cycle
#print axioms e20911_4cycle_col_exhaustion
#print axioms e20911_isolated_4cycle_contradiction
#print axioms e20911_cover_le_five_trivial
#print axioms e25087_cover_le_five_trivial
#print axioms e25087_finite_unipotent_and_left_identity
#print axioms mem_fin5Cover
#print axioms e20911_no_model_fin5
#print axioms e25087_no_model_fin5

end EqOrder5E20911
