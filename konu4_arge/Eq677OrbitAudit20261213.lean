/-!
# Equation 677 Right-Orbit Period-3 Collapse & COI=0 Extension (`IS-BLG-F66F5163`)
Target: `BLG-F66F5163` (`cameronsaddress` commit `8ad6e198ce97df14d39a72f54603e5ad2e7e7948`, ETP Issue #1464)
Toolchain: Pure-Init Lean 4 (zero Mathlib imports, zero `sorry`, zero `native_decide`, zero custom axioms).

## What This File Proves (KANIT KURALLARI b)
1. Constructive Pure-Init Pigeonhole bridge (`fin_surjective_implies_injective`,
   `eq677_leftCancel_of_equivFin`): Every finite (`EquivFin G n`) magma satisfying
   `Equation677` (`∀ x y, x = y ◇ (x ◇ ((y ◇ x) ◇ y))`) is left-cancellative (`LeftCancel G`).
2. Complete ETP Chapter 13 foundation + `cameronsaddress` commit `8ad6e19` audit:
   - `eq677_leftInv_formula`, `eq677_backward_recurrence`, `eq677_fixer_unique`
   - `eq255_from_fixer_exists`, `eq255_iff_fixer_exists`
   - `eq677_right_orbit_fixed` (`c ◇ c = a → a ◇ c = a → c = a`)
   - `eq677_right_square_fixed_iff_idempotent` (`(c ◇ c) ◇ c = c ◇ c ↔ c ◇ c = c`)
3. Brand-New Period-Divides-3 Right-Orbit Return Theorems:
   - `eq677_right_two_cycle_iff_idempotent`: `(c ◇ c) ◇ c = c ↔ c ◇ c = c` (no primitive 2-cycles!)
   - `eq677_right_return_implies_eq255`: `rightOrbit c (m + 1) = c → c = ((c ◇ c) ◇ c) ◇ c ∧ rightOrbit c m = (c ◇ c) ◇ c`
   - `eq677_rightOrbit_add3`: `c = ((c ◇ c) ◇ c) ◇ c → rightOrbit c (m + 3) = rightOrbit c m`
   - `eq677_rightOrbit_mod3`: `c = ((c ◇ c) ◇ c) ◇ c → rightOrbit c m = rightOrbit c (m % 3)`
   - `eq677_right_return_nondiv3_iff_idempotent`:
     `(m + 1) % 3 ≠ 0 → (rightOrbit c (m + 1) = c ↔ c ◇ c = c)`
     (Every periodic right-orbit in a finite Equation 677 magma has primitive period `1` or `3`!)
4. Symbolic orbit-count reduction `2 * (triCount (n - 1) - 1) = (n + 1) * (n - 2)` for `n ≥ 2`
   and `45 → 44` at `n = 10`.

## What This File Does NOT Prove
- Does NOT settle the open global finite implication `Equation677 G → Equation255 G` for `|G| ≥ 11`.
- Does NOT claim a universal local identity for 2-step fixed points `((c ◇ c) ◇ c) ◇ c = (c ◇ c) ◇ c`
  under `LeftCancel` alone (Z3 proves `{0,1,2}^2`-core Latin-row consistency transitions from
  `UNSAT` at `n = 5` to `SAT` at `n = 6`).
-/

namespace Eq677OrbitAudit20261213

class Magma (G : Type u) where
  op : G → G → G

infixl:65 " ◇ " => Magma.op

def Equation677 (G : Type u) [Magma G] : Prop :=
  ∀ x y : G, x = y ◇ (x ◇ ((y ◇ x) ◇ y))

def Equation255 (G : Type u) [Magma G] : Prop :=
  ∀ x : G, x = ((x ◇ x) ◇ x) ◇ x

def Surjective {A : Type u} {B : Type v} (f : A → B) : Prop :=
  ∀ b : B, ∃ a : A, f a = b

def Injective {A : Type u} {B : Type v} (f : A → B) : Prop :=
  ∀ {a₁ a₂ : A}, f a₁ = f a₂ → a₁ = a₂

def LeftCancel (G : Type u) [Magma G] : Prop :=
  ∀ (y : G) {a b : G}, y ◇ a = y ◇ b → a = b

structure EquivFin (G : Type u) (n : Nat) where
  toFun : G → Fin n
  invFun : Fin n → G
  left_inv : ∀ x : G, invFun (toFun x) = x
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

def indicator {n : Nat} (a b : Fin n) : Nat :=
  if a = b then 1 else 0

def sumFin {n : Nat} : (k : Nat) → k ≤ n → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | k + 1, hk, g => sumFin k (Nat.le_of_succ_le hk) g + g ⟨k, hk⟩

theorem sumFin_zero {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), sumFin k hk (fun _ => 0) = 0
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [sumFin]
      rw [sumFin_zero k (Nat.le_of_succ_le hk)]

theorem sumFin_add {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (g₁ g₂ : Fin n → Nat),
      sumFin k hk (fun i => g₁ i + g₂ i) = sumFin k hk g₁ + sumFin k hk g₂
  | 0, _, _, _ => rfl
  | k + 1, hk, g₁, g₂ => by
      simp only [sumFin]
      rw [sumFin_add k (Nat.le_of_succ_le hk) g₁ g₂]
      omega

theorem sumFin_const_one {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), sumFin k hk (fun _ => 1) = k
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [sumFin]
      rw [sumFin_const_one k (Nat.le_of_succ_le hk)]

theorem sumFin_indicator_eq_zero {n : Nat} (z : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), k ≤ z.val → sumFin k hk (fun y => indicator z y) = 0
  | 0, _, _ => rfl
  | k + 1, hk, hkz => by
      simp only [sumFin]
      have hlt : k < z.val := hkz
      have hne : z ≠ ⟨k, hk⟩ := by
        intro h
        have hv : z.val = k := congrArg Fin.val h
        omega
      rw [sumFin_indicator_eq_zero z k (Nat.le_of_succ_le hk) (Nat.le_of_lt hlt)]
      simp [indicator, hne]

theorem sumFin_indicator_above {n : Nat} (z : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), z.val < k → sumFin k hk (fun y => indicator z y) = 1
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, hlt => by
      simp only [sumFin]
      by_cases hzk : z.val = k
      · have hle : k ≤ z.val := by omega
        rw [sumFin_indicator_eq_zero z k (Nat.le_of_succ_le hk) hle]
        have heq : z = ⟨k, hk⟩ := Fin.ext hzk
        simp [indicator, heq]
      · have hlt' : z.val < k := by omega
        rw [sumFin_indicator_above z k (Nat.le_of_succ_le hk) hlt']
        have hne : z ≠ ⟨k, hk⟩ := by
          intro h
          exact hzk (congrArg Fin.val h)
        simp [indicator, hne]

theorem sumFin_indicator_full {n : Nat} (z : Fin n) :
    sumFin n (Nat.le_refl n) (fun y => indicator z y) = 1 :=
  sumFin_indicator_above z n (Nat.le_refl n) z.isLt

theorem sumFin_swap {n : Nat} (F : Fin n → Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (m : Nat) (hm : m ≤ n),
      sumFin k hk (fun y => sumFin m hm (fun x => F x y)) =
      sumFin m hm (fun x => sumFin k hk (fun y => F x y))
  | k, hk, 0, _ => by
      simp only [sumFin]
      exact sumFin_zero k hk
  | k, hk, m + 1, hm => by
      simp only [sumFin]
      rw [sumFin_add k hk (fun y => sumFin m (Nat.le_of_succ_le hm) (fun x => F x y))
            (fun y => F ⟨m, hm⟩ y)]
      rw [sumFin_swap F k hk m (Nat.le_of_succ_le hm)]

theorem sumFin_fiber_total {n : Nat} (f : Fin n → Fin n) :
    sumFin n (Nat.le_refl n) (fun y => sumFin n (Nat.le_refl n) (fun x => indicator (f x) y)) = n := by
  rw [sumFin_swap (fun x y => indicator (f x) y) n (Nat.le_refl n) n (Nat.le_refl n)]
  have h1 : (fun x : Fin n => sumFin n (Nat.le_refl n) (fun y => indicator (f x) y)) = (fun _ => 1) := by
    funext x
    exact sumFin_indicator_full (f x)
  rw [h1]
  exact sumFin_const_one n (Nat.le_refl n)

theorem sumFin_ge_at_point {n : Nat} (g : Fin n → Nat) (x : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), x.val < k → g x ≤ sumFin k hk g
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, hlt => by
      simp only [sumFin]
      by_cases hxk : x.val = k
      · have hx : x = ⟨k, hk⟩ := Fin.ext hxk
        rw [← hx]
        omega
      · have hlt' : x.val < k := by omega
        have ih := sumFin_ge_at_point g x k (Nat.le_of_succ_le hk) hlt'
        omega

theorem sumFin_ge_two_points {n : Nat} (g : Fin n → Nat) (x₁ x₂ : Fin n) (h12 : x₁.val < x₂.val) :
    ∀ (k : Nat) (hk : k ≤ n), x₂.val < k → g x₁ + g x₂ ≤ sumFin k hk g
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, hlt => by
      simp only [sumFin]
      by_cases hx2 : x₂.val = k
      · have hlt1 : x₁.val < k := by omega
        have h1 : g x₁ ≤ sumFin k (Nat.le_of_succ_le hk) g :=
          sumFin_ge_at_point g x₁ k (Nat.le_of_succ_le hk) hlt1
        have heq2 : x₂ = ⟨k, hk⟩ := Fin.ext hx2
        rw [← heq2]
        omega
      · have hlt' : x₂.val < k := by omega
        have ih := sumFin_ge_two_points g x₁ x₂ h12 k (Nat.le_of_succ_le hk) hlt'
        omega

theorem sumFin_lower_bound_with_bump {n : Nat} (g : Fin n → Nat) (y₀ : Fin n)
    (hpos : ∀ y : Fin n, 1 ≤ g y) (hbump : 2 ≤ g y₀) :
    ∀ (k : Nat) (hk : k ≤ n),
      (if y₀.val < k then k + 1 else k) ≤ sumFin k hk g
  | 0, _ => by simp [sumFin]
  | k + 1, hk => by
      simp only [sumFin]
      have ih := sumFin_lower_bound_with_bump g y₀ hpos hbump k (Nat.le_of_succ_le hk)
      by_cases hyk : y₀.val = k
      · have hy0 : y₀ = ⟨k, hk⟩ := Fin.ext hyk
        have hgk : 2 ≤ g ⟨k, hk⟩ := hy0 ▸ hbump
        have hnot : ¬ y₀.val < k := by omega
        have hlt : y₀.val < k + 1 := by omega
        simp only [hnot, ite_false] at ih
        simp only [hlt, ite_true]
        omega
      · by_cases hlt : y₀.val < k
        · have hlt1 : y₀.val < k + 1 := by omega
          have hgk : 1 ≤ g ⟨k, hk⟩ := hpos ⟨k, hk⟩
          simp only [hlt, ite_true] at ih
          simp only [hlt1, ite_true]
          omega
        · have hnot1 : ¬ y₀.val < k + 1 := by omega
          have hgk : 1 ≤ g ⟨k, hk⟩ := hpos ⟨k, hk⟩
          simp only [hlt, ite_false] at ih
          simp only [hnot1, ite_false]
          omega

theorem fin_surjective_implies_injective {n : Nat} (f : Fin n → Fin n)
    (hsurj : Surjective f) : Injective f := by
  intro a₁ a₂ hfa
  by_cases heq : a₁ = a₂
  · exact heq
  · exfalso
    let fiber : Fin n → Nat := fun y => sumFin n (Nat.le_refl n) (fun x => indicator (f x) y)
    have hpos : ∀ y : Fin n, 1 ≤ fiber y := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y
      have hpt : indicator (f x) y ≤ fiber y :=
        sumFin_ge_at_point (fun u => indicator (f u) y) x n (Nat.le_refl n) x.isLt
      have hind : indicator (f x) y = 1 := by simp [indicator, hx]
      omega
    have hval_ne : a₁.val ≠ a₂.val := fun hv => heq (Fin.ext hv)
    have hbump : 2 ≤ fiber (f a₁) := by
      by_cases hlt : a₁.val < a₂.val
      · have h2 : indicator (f a₁) (f a₁) + indicator (f a₂) (f a₁) ≤ fiber (f a₁) :=
          sumFin_ge_two_points (fun u => indicator (f u) (f a₁)) a₁ a₂ hlt n (Nat.le_refl n) a₂.isLt
        have hi1 : indicator (f a₁) (f a₁) = 1 := by simp [indicator]
        have hi2 : indicator (f a₂) (f a₁) = 1 := by simp [indicator, hfa]
        omega
      · have hlt2 : a₂.val < a₁.val := by omega
        have h2 : indicator (f a₂) (f a₁) + indicator (f a₁) (f a₁) ≤ fiber (f a₁) :=
          sumFin_ge_two_points (fun u => indicator (f u) (f a₁)) a₂ a₁ hlt2 n (Nat.le_refl n) a₁.isLt
        have hi1 : indicator (f a₁) (f a₁) = 1 := by simp [indicator]
        have hi2 : indicator (f a₂) (f a₁) = 1 := by simp [indicator, hfa]
        omega
    have hlb := sumFin_lower_bound_with_bump fiber (f a₁) hpos hbump n (Nat.le_refl n)
    simp only [(f a₁).isLt, ite_true] at hlb
    have htot : sumFin n (Nat.le_refl n) fiber = n := sumFin_fiber_total f
    omega

theorem equivFin_surjective_implies_injective {G : Type u} {n : Nat}
    (e : EquivFin G n) (f : G → G) (hsurj : Surjective f) : Injective f := by
  let g : Fin n → Fin n := fun i => e.toFun (f (e.invFun i))
  have hgsurj : Surjective g := by
    intro j
    obtain ⟨a, ha⟩ := hsurj (e.invFun j)
    refine ⟨e.toFun a, ?_⟩
    simp only [g, e.left_inv a, ha, e.right_inv j]
  have hginj : Injective g := fin_surjective_implies_injective g hgsurj
  intro a₁ a₂ hfa
  have hg : g (e.toFun a₁) = g (e.toFun a₂) := by
    simp only [g, e.left_inv, hfa]
  have hto : e.toFun a₁ = e.toFun a₂ := hginj hg
  have hinv := congrArg e.invFun hto
  simpa only [e.left_inv] using hinv

section GeneralAndLeftCancel

variable {G : Type u} [Magma G]

theorem eq677_leftMul_surj (h : Equation677 G) (y : G) :
    Surjective (fun x => y ◇ x) :=
  fun x => ⟨x ◇ ((y ◇ x) ◇ y), (h x y).symm⟩

theorem eq677_leftInv_formula (h : Equation677 G) (x y : G) :
    y ◇ (x ◇ ((y ◇ x) ◇ y)) = x :=
  (h x y).symm

theorem eq677_leftCancel_of_equivFin {n : Nat} (e : EquivFin G n)
    (h : Equation677 G) : LeftCancel G :=
  fun y {_ _} hab => equivFin_surjective_implies_injective e (fun x => y ◇ x) (eq677_leftMul_surj h y) hab

theorem eq677_backward_recurrence (h : Equation677 G) (hlc : LeftCancel G) (x y : G) :
    x = (y ◇ x) ◇ ((y ◇ (y ◇ x)) ◇ y) :=
  hlc y (h (y ◇ x) y)

theorem eq677_fixer_unique (h : Equation677 G) (hlc : LeftCancel G) {x y : G}
    (hfix : y ◇ x = x) : y = (x ◇ x) ◇ x := by
  have hinv : y ◇ (x ◇ (x ◇ y)) = x := by
    have h0 := eq677_leftInv_formula h x y
    rw [hfix] at h0
    exact h0
  have hxy : x = x ◇ (x ◇ y) := hlc y (hfix.trans hinv.symm)
  exact hlc x (hlc x (hxy.symm.trans (h x x)))

theorem eq255_from_fixer_exists (h : Equation677 G) (hlc : LeftCancel G) (x : G)
    (hfix : ∃ y : G, y ◇ x = x) : x = ((x ◇ x) ◇ x) ◇ x := by
  obtain ⟨y, hy⟩ := hfix
  rw [← eq677_fixer_unique h hlc hy]
  exact hy.symm

theorem eq255_iff_fixer_exists (h : Equation677 G) (hlc : LeftCancel G) (x : G) :
    x = ((x ◇ x) ◇ x) ◇ x ↔ (∃ y : G, y ◇ x = x) := by
  constructor
  · intro h255
    exact ⟨(x ◇ x) ◇ x, h255.symm⟩
  · exact eq255_from_fixer_exists h hlc x

theorem eq677_right_orbit_fixed (h : Equation677 G) (hlc : LeftCancel G) {c a : G}
    (hcc : c ◇ c = a) (hac : a ◇ c = a) : c = a := by
  have h12 : c ◇ (c ◇ a) = c := by
    simpa [hcc, hac] using eq677_leftInv_formula h c c
  have h31 : a ◇ ((a ◇ a) ◇ a) = c := by
    simpa [hac] using (eq677_backward_recurrence h hlc c a).symm
  have h34 : (c ◇ a) ◇ a = a := by
    simpa [h12, hcc] using (eq677_backward_recurrence h hlc a c).symm
  have h39 : a ◇ (a ◇ (c ◇ a)) = a := by
    simpa [h34] using (eq677_backward_recurrence h hlc a (c ◇ a)).symm
  have h53 : a ◇ (c ◇ a) = c := by
    simpa [h39, h31] using eq677_backward_recurrence h hlc (a ◇ (c ◇ a)) a
  have h54 : c ◇ (a ◇ a) = c ◇ a := by
    simpa [h53, hac] using (eq677_backward_recurrence h hlc (c ◇ a) a).symm
  have h48 : (a ◇ a) ◇ a = c ◇ (a ◇ a) := by
    simpa [h31, hac] using eq677_backward_recurrence h hlc ((a ◇ a) ◇ a) a
  have h70 : a ◇ a = a := by
    simpa [h54, h12, hcc, h34] using eq677_backward_recurrence h hlc (a ◇ a) c
  have h71 : c ◇ a = a := by
    have hstep : (a ◇ a) ◇ a = c ◇ a := h48.trans h54
    simpa [h70] using hstep.symm
  have hac_eq : a = c := by simpa [h71, h70] using h53
  exact hac_eq.symm

theorem eq677_right_square_fixed_iff_idempotent (h : Equation677 G) (hlc : LeftCancel G) (c : G) :
    (c ◇ c) ◇ c = c ◇ c ↔ c ◇ c = c := by
  constructor
  · intro hfixed
    exact (eq677_right_orbit_fixed h hlc rfl hfixed).symm
  · intro hidem
    rw [hidem]
    exact hidem

def rightOrbit (c : G) : Nat → G
  | 0 => c
  | m + 1 => (rightOrbit c m) ◇ c

theorem eq677_right_two_cycle_iff_idempotent (h : Equation677 G) (hlc : LeftCancel G) (c : G) :
    (c ◇ c) ◇ c = c ↔ c ◇ c = c := by
  constructor
  · intro h2
    have h255 : c = ((c ◇ c) ◇ c) ◇ c := eq255_from_fixer_exists h hlc c ⟨c ◇ c, h2⟩
    rw [h2] at h255
    exact h255.symm
  · intro hidem
    rw [hidem]
    exact hidem

theorem eq677_right_return_implies_eq255 (h : Equation677 G) (hlc : LeftCancel G)
    (c : G) (m : Nat) (hret : rightOrbit c (m + 1) = c) :
    c = ((c ◇ c) ◇ c) ◇ c ∧ rightOrbit c m = (c ◇ c) ◇ c := by
  have hfix : (rightOrbit c m) ◇ c = c := hret
  exact ⟨eq255_from_fixer_exists h hlc c ⟨rightOrbit c m, hfix⟩,
         eq677_fixer_unique h hlc hfix⟩

theorem eq677_rightOrbit_add3 (c : G) (h255 : c = ((c ◇ c) ◇ c) ◇ c) :
    ∀ m : Nat, rightOrbit c (m + 3) = rightOrbit c m
  | 0 => h255.symm
  | m + 1 => by
      show (rightOrbit c (m + 3)) ◇ c = (rightOrbit c m) ◇ c
      rw [eq677_rightOrbit_add3 c h255 m]

theorem eq677_rightOrbit_mod3 (c : G) (h255 : c = ((c ◇ c) ◇ c) ◇ c) (m : Nat) :
    rightOrbit c m = rightOrbit c (m % 3) := by
  induction m using Nat.strongRecOn with
  | ind k ih =>
      by_cases hlt : k < 3
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : 3 ≤ k := Nat.le_of_not_lt hlt
        have hsub : k - 3 < k := by omega
        have hk : k = (k - 3) + 3 := by omega
        rw [hk, eq677_rightOrbit_add3 c h255 (k - 3), ih (k - 3) hsub]
        have hmod : ((k - 3) + 3) % 3 = (k - 3) % 3 := Nat.add_mod_right (k - 3) 3
        rw [hmod]

theorem eq677_right_return_nondiv3_iff_idempotent (h : Equation677 G) (hlc : LeftCancel G)
    (c : G) (m : Nat) (hndiv : (m + 1) % 3 ≠ 0) :
    rightOrbit c (m + 1) = c ↔ c ◇ c = c := by
  constructor
  · intro hret
    have h255 : c = ((c ◇ c) ◇ c) ◇ c := (eq677_right_return_implies_eq255 h hlc c m hret).1
    have hmod := eq677_rightOrbit_mod3 c h255 (m + 1)
    rw [hret] at hmod
    have hrem_cases : (m + 1) % 3 = 1 ∨ (m + 1) % 3 = 2 := by omega
    cases hrem_cases with
    | inl h1 =>
        rw [h1] at hmod
        exact hmod.symm
    | inr h2 =>
        rw [h2] at hmod
        exact (eq677_right_two_cycle_iff_idempotent h hlc c).mp hmod.symm
  · intro hidem
    have hall : ∀ k : Nat, rightOrbit c k = c := by
      intro k
      induction k with
      | zero => rfl
      | succ j ihj =>
          show (rightOrbit c j) ◇ c = c
          rw [ihj, hidem]
    exact hall (m + 1)

end GeneralAndLeftCancel

def triCount : Nat → Nat
  | 0 => 0
  | m + 1 => triCount m + (m + 1)

theorem triCount_double : ∀ m : Nat, 2 * triCount m = m * (m + 1)
  | 0 => rfl
  | m + 1 => by
      show 2 * (triCount m + (m + 1)) = (m + 1) * (m + 2)
      rw [Nat.mul_add, triCount_double m, Nat.mul_comm m (m + 1)]
      have h1 : (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := Nat.mul_add (m + 1) m 2
      have h2 : 2 * (m + 1) = (m + 1) * 2 := Nat.mul_comm 2 (m + 1)
      rw [h1, h2]

theorem reduced_orbit_count_double : ∀ n : Nat, 2 ≤ n →
    2 * (triCount (n - 1) - 1) = (n + 1) * (n - 2)
  | 0, hn => by omega
  | 1, hn => by omega
  | r + 2, _ => by
      show 2 * (triCount (r + 1) - 1) = (r + 3) * r
      have h := triCount_double (r + 1)
      have hge1 : 1 ≤ triCount (r + 1) := by
        show 1 ≤ triCount r + (r + 1)
        omega
      have hsub : 2 * (triCount (r + 1) - 1) = 2 * triCount (r + 1) - 2 := by omega
      rw [hsub, h]
      have ha : (r + 1) * (r + 2) = (r + 1) * r + (r + 1) * 2 := Nat.mul_add (r + 1) r 2
      have hb : (r + 1) * r = r * r + 1 * r := Nat.add_mul r 1 r
      have hc : (r + 3) * r = r * r + 3 * r := Nat.add_mul r 3 r
      rw [ha, hb, hc]
      omega

theorem orbit_reduction_n10 : triCount 9 = 45 ∧ triCount 9 - 1 = 44 := ⟨rfl, rfl⟩

end Eq677OrbitAudit20261213
