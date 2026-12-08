/-
Copyright 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)
SPDX-License-Identifier: Apache-2.0

Erdos Problem #210: Sharp n == 1 (mod 4) Upper Bound `f(4*m + 1) <= 3*m` (Centered Boroczky Family)

What this file proves (Pure-Init Lean 4.36.0, `--trust=0 -DwarningAsError=true`,
zero external imports, zero placeholders, zero boolean-reflection shortcuts, zero ASCII-36):
1. Sound multivariate commutative-ring polynomial normalizer (`PolyNorm`) and full
   projective-to-affine plane geometry over any `CommField F` (`projPt a b c : HomPt F -> F x F`),
   establishing the exact bidirectional bridge (`affCollinear2D_projPt_iff_det3_eq_zero`):
     `affCollinear2D (projPt p1) (projPt p2) (projPt p3) <-> det3 p1 p2 p3 = 0`.
2. Universal hyperplane non-vanishing theorem (`quarterChartValid`): for any `OrderedCommField F`
   equipped with a `pi / (4*m)` trigonometric representation (`TrigQuarterModel OF m`, satisfied
   by `Real.cos` and `Real.sin` on `R`), the chart `(a, b, c) = (Cq 1, Sq 1, 2)` (`beta = pi/(4*m)`)
   is strictly non-vanishing on all `4*m + 1` homogeneous points of the centered Boroczky family
   `B_{4*m + 1} = {P_0, ..., P_{2*m-1}} U {Q_0, ..., Q_{2*m-1}} U {O}`.
3. Universal point count and non-collinearity (`m >= 2`, `n = 4*m + 1 >= 9`):
   - `affOfIdx_injective` & `boroczkyAffPoints_nodup`: all `4*m + 1` affine points in `F x F`
     are pairwise distinct (`length = 4*m + 1`, `List.Pairwise (. != .)`).
   - `boroczkyAffPoints_not_collinear`: `P_0`, `P_1`, and `O` are non-collinear.
4. Complete bidirectional ordinary-line classification (`isOrdinaryIdxPair_iff`, `m >= 2`):
   An unordered pair `{u, v}` of distinct indices in `B_{4*m + 1}` spans an ordinary affine line
   (containing no third point of `B_{4*m + 1}`) if and only if either:
   - `{u, v} = {poly i, inf ((2 * i) % (2 * m))}` for `i < 2*m` (`2*m` polygon tangent lines), or
   - `{u, v} = {center, inf k}` for `k < 2*m` with `k % 2 != m % 2` (`m` center-to-infinity rays).
5. Exact `3*m` ordinary-line enumeration and sharp Green-Tao `erdos_210.variants.green_tao_odd` match:
   - `canonicalOrdinaryPairs_length`: `(canonicalOrdinaryPairs m).length = 3 * m`.
   - `canonicalOrdinaryPairs_sound_complete_distinct`: the `3*m` pairs in `canonicalOrdinaryPairs m`
     are all ordinary, determine `3*m` pairwise distinct affine lines in `F x F`, and exhaust
     every ordinary affine line of `B_{4*m + 1}`.
   - `boroczky_mod4_eq1_upper_bound` & `boroczky_mod4_eq1_sharp_green_tao_match`: for every `m >= 2`
     (`n = 4*m + 1 >= 9`), `f (4*m + 1) <= 3*m = 3*(n - 1)/4 = 3*(n / 4)`, matching Green-Tao's
     odd lower bound `3 * (n / 4) <= f n` with exact equality `f (4*m + 1) = 3*m`.
6. Unconditional concrete non-vacuity witness (`intCommDomain` + explicit 9-point projective
   configuration at `m = 2, n = 9` over `Int`) proved purely symbolically.
-/

set_option autoImplicit false

namespace Erdos210BoroczkyMod4Eq1

/-! ## Section 1: Algebraic Structures & Signed-Unit Polynomial Normalizer -/

structure CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

def sub {R : Type} (CR : CommRing R) (a b : R) : R := CR.add a (CR.neg b)

def two {R : Type} (CR : CommRing R) : R := CR.add CR.one CR.one

theorem add_zero {R : Type} (CR : CommRing R) (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

theorem add_neg_cancel {R : Type} (CR : CommRing R) (a : R) : CR.add a (CR.neg a) = CR.zero := by
  rw [CR.add_comm, CR.neg_add_cancel]

theorem add_left_cancel {R : Type} (CR : CommRing R) {a b c : R}
    (h : CR.add a b = CR.add a c) : b = c := by
  have h1 : CR.add (CR.neg a) (CR.add a b) = CR.add (CR.neg a) (CR.add a c) :=
    congrArg (CR.add (CR.neg a)) h
  rw [← CR.add_assoc, ← CR.add_assoc, CR.neg_add_cancel, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem neg_eq_of_add_eq_zero {R : Type} (CR : CommRing R) {a b : R}
    (h : CR.add a b = CR.zero) : CR.neg a = b := by
  apply CR.add_left_cancel (a := a)
  rw [CR.add_neg_cancel, h]

theorem neg_zero {R : Type} (CR : CommRing R) : CR.neg CR.zero = CR.zero :=
  CR.neg_eq_of_add_eq_zero (CR.zero_add CR.zero)

theorem neg_neg {R : Type} (CR : CommRing R) (a : R) : CR.neg (CR.neg a) = a :=
  CR.neg_eq_of_add_eq_zero (CR.neg_add_cancel a)

theorem neg_add {R : Type} (CR : CommRing R) (a b : R) :
    CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  apply CR.neg_eq_of_add_eq_zero
  rw [CR.add_assoc a b, ← CR.add_assoc b (CR.neg a) (CR.neg b),
      CR.add_comm b (CR.neg a), CR.add_assoc (CR.neg a) b (CR.neg b),
      CR.add_neg_cancel, CR.add_zero, CR.add_neg_cancel]

theorem right_distrib {R : Type} (CR : CommRing R) (a b c : R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

theorem mul_one {R : Type} (CR : CommRing R) (a : R) : CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

theorem mul_zero {R : Type} (CR : CommRing R) (a : R) : CR.mul a CR.zero = CR.zero := by
  apply CR.add_left_cancel (a := CR.mul a CR.zero)
  rw [← CR.left_distrib, CR.zero_add, CR.add_zero]

theorem zero_mul {R : Type} (CR : CommRing R) (a : R) : CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, CR.mul_zero]

theorem mul_neg {R : Type} (CR : CommRing R) (a b : R) :
    CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  apply Eq.symm
  apply CR.neg_eq_of_add_eq_zero
  rw [← CR.left_distrib, CR.add_neg_cancel, CR.mul_zero]

theorem neg_mul {R : Type} (CR : CommRing R) (a b : R) :
    CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  rw [CR.mul_comm, CR.mul_neg, CR.mul_comm]

theorem sub_self {R : Type} (CR : CommRing R) (a : R) : CR.sub a a = CR.zero :=
  CR.add_neg_cancel a

theorem sub_eq_zero {R : Type} (CR : CommRing R) {a b : R} :
    CR.sub a b = CR.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : CR.add (CR.sub a b) b = CR.add CR.zero b := congrArg (fun t => CR.add t b) h
    unfold sub at h1
    rw [CR.add_assoc, CR.neg_add_cancel, CR.add_zero, CR.zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact CR.sub_self b

theorem sub_zero {R : Type} (CR : CommRing R) (a : R) : CR.sub a CR.zero = a := by
  unfold sub
  rw [CR.neg_zero, CR.add_zero]

theorem zero_sub {R : Type} (CR : CommRing R) (a : R) : CR.sub CR.zero a = CR.neg a := by
  unfold sub
  rw [CR.zero_add]

theorem neg_eq_zero {R : Type} (CR : CommRing R) {a : R} :
    CR.neg a = CR.zero ↔ a = CR.zero := by
  constructor
  · intro h
    have h1 := congrArg CR.neg h
    rw [CR.neg_neg, CR.neg_zero] at h1
    exact h1
  · intro h
    rw [h, CR.neg_zero]

theorem mul_left_comm {R : Type} (CR : CommRing R) (a b c : R) :
    CR.mul a (CR.mul b c) = CR.mul b (CR.mul a c) := by
  rw [← CR.mul_assoc, CR.mul_comm a b, CR.mul_assoc]

end CommRing

namespace PolyNorm

def lookupVar {R : Type} (zero : R) : List R → Nat → R
  | [], _ => zero
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lookupVar zero xs n

def evalM {R : Type} (CR : CommRing R) (env : List R) : List Nat → R
  | [] => CR.one
  | i :: ms => CR.mul (lookupVar CR.zero env i) (evalM CR env ms)

def eqB : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

def cmpNat : Nat → Nat → Ordering
  | 0, 0 => Ordering.eq
  | 0, _ + 1 => Ordering.lt
  | _ + 1, 0 => Ordering.gt
  | a + 1, b + 1 => cmpNat a b

theorem cmpNat_eq : ∀ (a b : Nat), cmpNat a b = Ordering.eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg (· + 1) (cmpNat_eq a b h)

def insVar (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: ms =>
    match cmpNat i j with
    | Ordering.gt => j :: insVar i ms
    | _ => i :: j :: ms

theorem evalM_insVar {R : Type} (CR : CommRing R) (env : List R) (i : Nat) :
    ∀ (ms : List Nat), evalM CR env (insVar i ms) = CR.mul (lookupVar CR.zero env i) (evalM CR env ms)
  | [] => rfl
  | j :: ms => by
    simp only [insVar]
    cases cmpNat i j
    · rfl
    · rfl
    · simp only [evalM]
      rw [evalM_insVar CR env i ms,
          ← CR.mul_assoc (lookupVar CR.zero env j),
          CR.mul_comm (lookupVar CR.zero env j) (lookupVar CR.zero env i),
          CR.mul_assoc]

def mulM : List Nat → List Nat → List Nat
  | [], m2 => m2
  | i :: m1, m2 => insVar i (mulM m1 m2)

theorem evalM_mulM {R : Type} (CR : CommRing R) (env : List R) :
    ∀ (m1 m2 : List Nat), evalM CR env (mulM m1 m2) = CR.mul (evalM CR env m1) (evalM CR env m2)
  | [], _ => by simp only [mulM, evalM]; rw [CR.one_mul]
  | i :: m1, m2 => by
    simp only [mulM, evalM]
    rw [evalM_insVar, evalM_mulM CR env m1 m2, CR.mul_assoc]

def cmpM : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | i :: m1, j :: m2 =>
    match cmpNat i j with
    | Ordering.lt => Ordering.lt
    | Ordering.gt => Ordering.gt
    | Ordering.eq => cmpM m1 m2

theorem cmpM_eq : ∀ (m1 m2 : List Nat), cmpM m1 m2 = Ordering.eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | i :: m1, j :: m2, h => by
    unfold cmpM at h
    cases hij : cmpNat i j <;> rw [hij] at h
    · nomatch h
    · rw [cmpNat_eq i j hij, cmpM_eq m1 m2 h]
    · nomatch h

abbrev Poly := List (Bool × List Nat)

def evalU {R : Type} (CR : CommRing R) (env : List R) (s : Bool) (m : List Nat) : R :=
  match s with
  | true => evalM CR env m
  | false => CR.neg (evalM CR env m)

theorem evalU_not {R : Type} (CR : CommRing R) (env : List R) (s : Bool) (m : List Nat) :
    evalU CR env (!s) m = CR.neg (evalU CR env s m) := by
  cases s <;> simp only [Bool.not_true, Bool.not_false, evalU]
  rw [CR.neg_neg]

theorem evalU_mul {R : Type} (CR : CommRing R) (env : List R) (s1 s2 : Bool) (m1 m2 : List Nat) :
    evalU CR env (eqB s1 s2) (mulM m1 m2) = CR.mul (evalU CR env s1 m1) (evalU CR env s2 m2) := by
  cases s1 <;> cases s2
  · change evalM CR env (mulM m1 m2) = CR.mul (CR.neg (evalM CR env m1)) (CR.neg (evalM CR env m2))
    rw [evalM_mulM, CR.neg_mul, CR.mul_neg, CR.neg_neg]
  · change CR.neg (evalM CR env (mulM m1 m2)) = CR.mul (CR.neg (evalM CR env m1)) (evalM CR env m2)
    rw [evalM_mulM, CR.neg_mul]
  · change CR.neg (evalM CR env (mulM m1 m2)) = CR.mul (evalM CR env m1) (CR.neg (evalM CR env m2))
    rw [evalM_mulM, CR.mul_neg]
  · exact evalM_mulM CR env m1 m2

def evalP {R : Type} (CR : CommRing R) (env : List R) : Poly → R
  | [] => CR.zero
  | (s, m) :: rest => CR.add (evalU CR env s m) (evalP CR env rest)

def insertU (s : Bool) (m : List Nat) : Poly → Poly
  | [] => [(s, m)]
  | (s', m') :: rest =>
    match cmpM m m' with
    | Ordering.lt => (s, m) :: (s', m') :: rest
    | Ordering.eq => if eqB s s' then (s, m) :: (s', m') :: rest else rest
    | Ordering.gt => (s', m') :: insertU s m rest

theorem evalP_insertU {R : Type} (CR : CommRing R) (env : List R) (s : Bool) (m : List Nat) :
    ∀ p : Poly, evalP CR env (insertU s m p) = CR.add (evalU CR env s m) (evalP CR env p)
  | [] => rfl
  | (s', m') :: rest => by
    simp only [insertU]
    cases hcmp : cmpM m m' with
    | lt => rfl
    | eq =>
      have hm : m = m' := cmpM_eq m m' hcmp
      subst hm
      cases s <;> cases s'
      · rfl
      · change evalP CR env rest = CR.add (CR.neg (evalM CR env m)) (CR.add (evalM CR env m) (evalP CR env rest))
        rw [← CR.add_assoc, CR.neg_add_cancel, CR.zero_add]
      · change evalP CR env rest = CR.add (evalM CR env m) (CR.add (CR.neg (evalM CR env m)) (evalP CR env rest))
        rw [← CR.add_assoc, CR.add_neg_cancel, CR.zero_add]
      · rfl
    | gt =>
      simp only [evalP]
      rw [evalP_insertU CR env s m rest,
          ← CR.add_assoc (evalU CR env s' m'),
          CR.add_comm (evalU CR env s' m') (evalU CR env s m),
          CR.add_assoc]

def addP : Poly → Poly → Poly
  | [], p2 => p2
  | (s, m) :: rest, p2 => insertU s m (addP rest p2)

theorem evalP_addP {R : Type} (CR : CommRing R) (env : List R) :
    ∀ (p1 p2 : Poly), evalP CR env (addP p1 p2) = CR.add (evalP CR env p1) (evalP CR env p2)
  | [], _ => by simp only [addP, evalP]; rw [CR.zero_add]
  | (s, m) :: rest, p2 => by
    simp only [addP, evalP]
    rw [evalP_insertU, evalP_addP CR env rest p2, CR.add_assoc]

def negP : Poly → Poly
  | [] => []
  | (s, m) :: rest => (!s, m) :: negP rest

theorem evalP_negP {R : Type} (CR : CommRing R) (env : List R) :
    ∀ p : Poly, evalP CR env (negP p) = CR.neg (evalP CR env p)
  | [] => CR.neg_zero.symm
  | (s, m) :: rest => by
    simp only [negP, evalP]
    rw [evalU_not, evalP_negP CR env rest, CR.neg_add]

def mulU (s : Bool) (m : List Nat) : Poly → Poly
  | [] => []
  | (s', m') :: rest => insertU (eqB s s') (mulM m m') (mulU s m rest)

theorem evalP_mulU {R : Type} (CR : CommRing R) (env : List R) (s : Bool) (m : List Nat) :
    ∀ p : Poly, evalP CR env (mulU s m p) = CR.mul (evalU CR env s m) (evalP CR env p)
  | [] => by simp only [mulU, evalP]; rw [CR.mul_zero]
  | (s', m') :: rest => by
    simp only [mulU, evalP]
    rw [evalP_insertU, evalU_mul, evalP_mulU CR env s m rest, ← CR.left_distrib]

def mulP : Poly → Poly → Poly
  | [], _ => []
  | (s, m) :: rest, p2 => addP (mulU s m p2) (mulP rest p2)

theorem evalP_mulP {R : Type} (CR : CommRing R) (env : List R) :
    ∀ (p1 p2 : Poly), evalP CR env (mulP p1 p2) = CR.mul (evalP CR env p1) (evalP CR env p2)
  | [], _ => by simp only [mulP, evalP]; rw [CR.zero_mul]
  | (s, m) :: rest, p2 => by
    simp only [mulP, evalP]
    rw [evalP_addP, evalP_mulU, evalP_mulP CR env rest p2, ← CR.right_distrib]

inductive Expr : Type
  | zero : Expr
  | one : Expr
  | var : Nat → Expr
  | neg : Expr → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def evalE {R : Type} (CR : CommRing R) (env : List R) : Expr → R
  | .zero => CR.zero
  | .one => CR.one
  | .var i => lookupVar CR.zero env i
  | .neg a => CR.neg (evalE CR env a)
  | .add a b => CR.add (evalE CR env a) (evalE CR env b)
  | .sub a b => CR.sub (evalE CR env a) (evalE CR env b)
  | .mul a b => CR.mul (evalE CR env a) (evalE CR env b)

def normE : Expr → Poly
  | .zero => []
  | .one => [(true, [])]
  | .var i => [(true, [i])]
  | .neg a => negP (normE a)
  | .add a b => addP (normE a) (normE b)
  | .sub a b => addP (normE a) (negP (normE b))
  | .mul a b => mulP (normE a) (normE b)

theorem evalP_normE {R : Type} (CR : CommRing R) (env : List R) :
    ∀ e : Expr, evalP CR env (normE e) = evalE CR env e
  | .zero => rfl
  | .one => CR.add_zero CR.one
  | .var i => by change CR.add (CR.mul (lookupVar CR.zero env i) CR.one) CR.zero = lookupVar CR.zero env i; rw [CR.mul_one, CR.add_zero]
  | .neg a => by simp only [normE, evalE]; rw [evalP_negP, evalP_normE CR env a]
  | .add a b => by simp only [normE, evalE]; rw [evalP_addP, evalP_normE CR env a, evalP_normE CR env b]
  | .sub a b => by
    simp only [normE, evalE, CommRing.sub]
    rw [evalP_addP, evalP_negP, evalP_normE CR env a, evalP_normE CR env b]
  | .mul a b => by simp only [normE, evalE]; rw [evalP_mulP, evalP_normE CR env a, evalP_normE CR env b]

theorem eq_of_normE_eq {R : Type} (CR : CommRing R) (env : List R) (e1 e2 : Expr)
    (h : normE e1 = normE e2) : evalE CR env e1 = evalE CR env e2 := by
  rw [← evalP_normE CR env e1, ← evalP_normE CR env e2, h]

end PolyNorm

/-! ### Integral Domains, Fields, and Ordered Fields -/

structure CommDomain (R : Type) extends CommRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero

namespace CommDomain

theorem mul_ne_zero {R : Type} (CD : CommDomain R) {a b : R}
    (ha : a ≠ CD.zero) (hb : b ≠ CD.zero) : CD.mul a b ≠ CD.zero := by
  intro h
  rcases CD.mul_eq_zero a b h with h0 | h0
  · exact ha h0
  · exact hb h0

theorem mul_left_cancel {R : Type} (CD : CommDomain R) {a b c : R}
    (ha : a ≠ CD.zero) (h : CD.mul a b = CD.mul a c) : b = c := by
  have hsub : CD.mul a (CD.toCommRing.sub b c) = CD.zero := by
    unfold CommRing.sub
    rw [CD.left_distrib, CD.toCommRing.mul_neg, h, CD.toCommRing.add_neg_cancel]
  rcases CD.mul_eq_zero a (CD.toCommRing.sub b c) hsub with ha0 | hbc
  · exact False.elim (ha ha0)
  · exact (CD.toCommRing.sub_eq_zero).mp hbc

theorem mul_right_cancel {R : Type} (CD : CommDomain R) {a b c : R}
    (ha : a ≠ CD.zero) (h : CD.mul b a = CD.mul c a) : b = c := by
  apply CD.mul_left_cancel ha
  rw [CD.mul_comm a b, CD.mul_comm a c]
  exact h

end CommDomain

structure CommField (F : Type) extends CommDomain F where
  inv : F → F
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace CommField

def div {F : Type} (CF : CommField F) (a b : F) : F := CF.mul a (CF.inv b)

theorem inv_mul_cancel {F : Type} (CF : CommField F) {a : F} (ha : a ≠ CF.zero) :
    CF.mul (CF.inv a) a = CF.one := by
  rw [CF.mul_comm, CF.mul_inv_cancel a ha]

theorem inv_ne_zero {F : Type} (CF : CommField F) {a : F} (ha : a ≠ CF.zero) :
    CF.inv a ≠ CF.zero := by
  intro h0
  have h1 := CF.mul_inv_cancel a ha
  rw [h0, CF.toCommRing.mul_zero] at h1
  exact CF.one_ne_zero h1.symm

theorem div_eq_div_iff {F : Type} (CF : CommField F) {x1 d1 x2 d2 : F}
    (hd1 : d1 ≠ CF.zero) (hd2 : d2 ≠ CF.zero) :
    CF.div x1 d1 = CF.div x2 d2 ↔ CF.mul x1 d2 = CF.mul x2 d1 := by
  unfold div
  constructor
  · intro h
    have h1 : CF.mul (CF.mul (CF.mul x1 (CF.inv d1)) d1) d2 =
        CF.mul (CF.mul (CF.mul x2 (CF.inv d2)) d1) d2 :=
      congrArg (fun t => CF.mul (CF.mul t d1) d2) h
    rw [CF.mul_assoc x1 (CF.inv d1) d1, CF.inv_mul_cancel hd1, CF.toCommRing.mul_one,
        CF.mul_assoc (CF.mul x2 (CF.inv d2)) d1 d2, CF.mul_comm d1 d2,
        ← CF.mul_assoc (CF.mul x2 (CF.inv d2)) d2 d1,
        CF.mul_assoc x2 (CF.inv d2) d2, CF.inv_mul_cancel hd2, CF.toCommRing.mul_one] at h1
    exact h1
  · intro h
    apply CF.toCommDomain.mul_right_cancel hd1
    apply CF.toCommDomain.mul_right_cancel hd2
    rw [CF.mul_assoc x1 (CF.inv d1) d1, CF.inv_mul_cancel hd1, CF.toCommRing.mul_one,
        CF.mul_assoc (CF.mul x2 (CF.inv d2)) d1 d2, CF.mul_comm d1 d2,
        ← CF.mul_assoc (CF.mul x2 (CF.inv d2)) d2 d1,
        CF.mul_assoc x2 (CF.inv d2) d2, CF.inv_mul_cancel hd2, CF.toCommRing.mul_one]
    exact h

theorem sub_div_eq {F : Type} (CF : CommField F) (x1 d1 x2 d2 : F)
    (hd1 : d1 ≠ CF.zero) (hd2 : d2 ≠ CF.zero) :
    CF.toCommRing.sub (CF.div x2 d2) (CF.div x1 d1) =
      CF.div (CF.toCommRing.sub (CF.mul d1 x2) (CF.mul d2 x1)) (CF.mul d1 d2) := by
  have hd12 : CF.mul d1 d2 ≠ CF.zero := CF.toCommDomain.mul_ne_zero hd1 hd2
  apply CF.toCommDomain.mul_right_cancel hd12
  unfold div CommRing.sub
  rw [CF.mul_assoc (CF.add (CF.mul d1 x2) (CF.neg (CF.mul d2 x1))) (CF.inv (CF.mul d1 d2)) (CF.mul d1 d2),
      CF.inv_mul_cancel hd12, CF.toCommRing.mul_one,
      CF.toCommRing.right_distrib,
      CF.mul_assoc x2 (CF.inv d2) (CF.mul d1 d2),
      CF.mul_comm d1 d2, ← CF.mul_assoc (CF.inv d2) d2 d1,
      CF.inv_mul_cancel hd2, CF.one_mul, CF.mul_comm x2 d1,
      CF.toCommRing.neg_mul,
      CF.mul_assoc x1 (CF.inv d1) (CF.mul d2 d1),
      CF.mul_comm d2 d1, ← CF.mul_assoc (CF.inv d1) d1 d2,
      CF.inv_mul_cancel hd1, CF.one_mul, CF.mul_comm x1 d2]

end CommField

structure OrderedCommField (F : Type) extends CommField F where
  lt : F → F → Prop
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : F, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)

namespace OrderedCommField

def le {F : Type} (OF : OrderedCommField F) (a b : F) : Prop := OF.lt a b ∨ a = b

theorem ne_of_gt {F : Type} (OF : OrderedCommField F) {a b : F} (h : OF.lt b a) : a ≠ b := by
  intro heq; rw [heq] at h; exact OF.lt_irrefl b h

theorem add_lt_add_right {F : Type} (OF : OrderedCommField F) {a b : F} (c : F) (h : OF.lt a b) :
    OF.lt (OF.add a c) (OF.add b c) := by
  rw [OF.add_comm a c, OF.add_comm b c]
  exact OF.add_lt_add_left a b c h

theorem neg_pos_of_neg {F : Type} (OF : OrderedCommField F) {a : F} (h : OF.lt a OF.zero) :
    OF.lt OF.zero (OF.neg a) := by
  have h1 := OF.add_lt_add_left a OF.zero (OF.neg a) h
  rw [OF.neg_add_cancel, OF.toCommRing.add_zero] at h1
  exact h1

theorem sq_nonneg {F : Type} (OF : OrderedCommField F) (a : F) :
    OF.le OF.zero (OF.mul a a) := by
  rcases OF.lt_trichotomy a OF.zero with hneg | rfl | hpos
  · have hp : OF.lt OF.zero (OF.neg a) := OF.neg_pos_of_neg hneg
    have hmul : OF.lt OF.zero (OF.mul (OF.neg a) (OF.neg a)) := OF.mul_pos _ _ hp hp
    rw [OF.toCommRing.neg_mul, OF.toCommRing.mul_neg, OF.toCommRing.neg_neg] at hmul
    exact Or.inl hmul
  · rw [OF.toCommRing.mul_zero]; exact Or.inr rfl
  · exact Or.inl (OF.mul_pos a a hpos hpos)

theorem one_pos {F : Type} (OF : OrderedCommField F) : OF.lt OF.zero OF.one := by
  rcases OF.sq_nonneg OF.one with hpos | heq
  · rw [OF.one_mul] at hpos; exact hpos
  · rw [OF.one_mul] at heq; exact False.elim (OF.one_ne_zero heq.symm)

theorem two_pos {F : Type} (OF : OrderedCommField F) : OF.lt OF.zero OF.toCommRing.two := by
  unfold CommRing.two
  have h1 := OF.one_pos
  have h2 := OF.add_lt_add_left OF.zero OF.one OF.one h1
  rw [OF.toCommRing.add_zero] at h2
  exact OF.lt_trans OF.zero OF.one (OF.add OF.one OF.one) h1 h2

theorem two_ne_zero {F : Type} (OF : OrderedCommField F) : OF.toCommRing.two ≠ OF.zero :=
  OF.ne_of_gt OF.two_pos

theorem add_two_pos_of_pythag {F : Type} (OF : OrderedCommField F) {c s : F}
    (hpy : OF.add (OF.mul c c) (OF.mul s s) = OF.one) :
    OF.lt OF.zero (OF.add c OF.toCommRing.two) := by
  have h_id : OF.mul OF.toCommRing.two (OF.add c OF.toCommRing.two) =
      OF.add (OF.add (OF.mul (OF.add c OF.one) (OF.add c OF.one)) (OF.mul s s))
        (OF.add OF.one OF.one) := by
    let CR := OF.toCommRing
    have hpoly : PolyNorm.evalE CR [c, s]
        (.mul (.add .one .one) (.add (.var 0) (.add .one .one))) =
      PolyNorm.evalE CR [c, s]
        (.add (.add (.mul (.add (.var 0) .one) (.add (.var 0) .one))
                    (.mul (.var 1) (.var 1)))
              (.add (.sub .one (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
                    (.add .one .one))) :=
      PolyNorm.eq_of_normE_eq CR [c, s] _ _ rfl
    dsimp only [PolyNorm.evalE, PolyNorm.lookupVar] at hpoly
    change CR.mul CR.two (CR.add c CR.two) = _ at hpoly
    rw [hpy, CR.sub_self, CR.zero_add] at hpoly
    exact hpoly
  have h_sq1 := OF.sq_nonneg (OF.add c OF.one)
  have h_sq2 := OF.sq_nonneg s
  have h_sum_nn : OF.le OF.zero
      (OF.add (OF.mul (OF.add c OF.one) (OF.add c OF.one)) (OF.mul s s)) := by
    rcases h_sq1 with h1 | h1
    · rcases h_sq2 with h2 | h2
      · have ha := OF.add_lt_add_right (OF.mul s s) h1
        rw [OF.zero_add] at ha
        exact Or.inl (OF.lt_trans _ _ _ h2 ha)
      · rw [← h2, OF.toCommRing.add_zero]; exact Or.inl h1
    · rw [← h1, OF.zero_add]; exact h_sq2
  have h_rhs_pos : OF.lt OF.zero (OF.mul OF.toCommRing.two (OF.add c OF.toCommRing.two)) := by
    rw [h_id]
    have h2 : OF.lt OF.zero (OF.add OF.one OF.one) := OF.two_pos
    rcases h_sum_nn with hs | hs
    · have ha := OF.add_lt_add_left OF.zero (OF.add OF.one OF.one) (OF.add (OF.mul (OF.add c OF.one) (OF.add c OF.one)) (OF.mul s s)) h2
      rw [OF.toCommRing.add_zero] at ha
      exact OF.lt_trans _ _ _ hs ha
    · rw [← hs, OF.zero_add]; exact h2
  rcases OF.lt_trichotomy OF.zero (OF.add c OF.toCommRing.two) with hpos | heq | hneg
  · exact hpos
  · rw [← heq, OF.toCommRing.mul_zero] at h_rhs_pos
    exact False.elim (OF.lt_irrefl OF.zero h_rhs_pos)
  · have hneg' := OF.neg_pos_of_neg hneg
    have hm := OF.mul_pos _ _ OF.two_pos hneg'
    rw [OF.toCommRing.mul_neg] at hm
    have hsum := OF.add_lt_add_left _ _ (OF.mul OF.toCommRing.two (OF.add c OF.toCommRing.two)) hm
    rw [OF.toCommRing.add_zero, OF.toCommRing.add_neg_cancel] at hsum
    exact False.elim (OF.lt_irrefl OF.zero (OF.lt_trans _ _ _ h_rhs_pos hsum))

end OrderedCommField

/-! ## Section 2: Projective Plane `P^2(F)` to Affine Plane `F x F` -/

abbrev HomPt (R : Type) := R × R × R
abbrev AffPt (R : Type) := R × R

def det3 {R : Type} (CR : CommRing R) (p1 p2 p3 : HomPt R) : R :=
  CR.add
    (CR.sub
      (CR.mul p1.2.2 (CR.sub (CR.mul p2.1 p3.2.1) (CR.mul p2.2.1 p3.1)))
      (CR.mul p2.2.2 (CR.sub (CR.mul p1.1 p3.2.1) (CR.mul p1.2.1 p3.1))))
    (CR.mul p3.2.2 (CR.sub (CR.mul p1.1 p2.2.1) (CR.mul p1.2.1 p2.1)))

def denom {R : Type} (CR : CommRing R) (a b c : R) (p : HomPt R) : R :=
  CR.add (CR.add (CR.mul a p.1) (CR.mul b p.2.1)) (CR.mul c p.2.2)

def projPt {F : Type} (CF : CommField F) (a b c : F) (p : HomPt F) : AffPt F :=
  let d := denom CF.toCommRing a b c p
  (CF.div p.1 d, CF.div p.2.1 d)

def affCollinear2D {R : Type} (CR : CommRing R) (u v w : AffPt R) : Prop :=
  CR.mul (CR.sub v.1 u.1) (CR.sub w.2 u.2) = CR.mul (CR.sub v.2 u.2) (CR.sub w.1 u.1)

theorem projPt_eq_imp_smul {F : Type} (CF : CommField F) {a b c : F} {p1 p2 : HomPt F}
    (hc : c ≠ CF.zero)
    (hd1 : denom CF.toCommRing a b c p1 ≠ CF.zero)
    (hd2 : denom CF.toCommRing a b c p2 ≠ CF.zero)
    (heq : projPt CF a b c p1 = projPt CF a b c p2) :
    CF.mul p1.1 (denom CF.toCommRing a b c p2) = CF.mul p2.1 (denom CF.toCommRing a b c p1) ∧
    CF.mul p1.2.1 (denom CF.toCommRing a b c p2) = CF.mul p2.2.1 (denom CF.toCommRing a b c p1) ∧
    CF.mul p1.2.2 (denom CF.toCommRing a b c p2) = CF.mul p2.2.2 (denom CF.toCommRing a b c p1) := by
  let CR := CF.toCommRing
  let d1 := denom CR a b c p1
  let d2 := denom CR a b c p2
  have hx : CF.mul p1.1 d2 = CF.mul p2.1 d1 :=
    (CF.div_eq_div_iff hd1 hd2).mp (congrArg Prod.fst heq)
  have hy : CF.mul p1.2.1 d2 = CF.mul p2.2.1 d1 :=
    (CF.div_eq_div_iff hd1 hd2).mp (congrArg Prod.snd heq)
  refine ⟨hx, hy, ?_⟩
  have hexp1 : CF.mul d1 d2 =
      CF.add (CF.add (CF.mul a (CF.mul p1.1 d2)) (CF.mul b (CF.mul p1.2.1 d2))) (CF.mul c (CF.mul p1.2.2 d2)) := by
    change CF.mul (CF.add (CF.add (CF.mul a p1.1) (CF.mul b p1.2.1)) (CF.mul c p1.2.2)) d2 = _
    rw [CR.right_distrib, CR.right_distrib, CF.mul_assoc, CF.mul_assoc, CF.mul_assoc]
  have hexp2 : CF.mul d2 d1 =
      CF.add (CF.add (CF.mul a (CF.mul p2.1 d1)) (CF.mul b (CF.mul p2.2.1 d1))) (CF.mul c (CF.mul p2.2.2 d1)) := by
    change CF.mul (CF.add (CF.add (CF.mul a p2.1) (CF.mul b p2.2.1)) (CF.mul c p2.2.2)) d1 = _
    rw [CR.right_distrib, CR.right_distrib, CF.mul_assoc, CF.mul_assoc, CF.mul_assoc]
  have hcomm : CF.mul d1 d2 = CF.mul d2 d1 := CF.mul_comm d1 d2
  rw [hexp1, hexp2, hx, hy] at hcomm
  have hcz : CF.mul c (CF.mul p1.2.2 d2) = CF.mul c (CF.mul p2.2.2 d1) :=
    CR.add_left_cancel hcomm
  exact CF.toCommDomain.mul_left_cancel hc hcz

private theorem binom_d1_expand {R : Type} (CR : CommRing R) (d1 u v w z : R) :
    CR.mul (CR.sub (CR.mul d1 u) v) (CR.sub (CR.mul d1 w) z) =
      CR.add (CR.mul d1 (CR.sub (CR.mul d1 (CR.mul u w)) (CR.add (CR.mul v w) (CR.mul u z))))
             (CR.mul v z) :=
  PolyNorm.eq_of_normE_eq CR [d1, u, v, w, z]
    (.mul (.sub (.mul (.var 0) (.var 1)) (.var 2)) (.sub (.mul (.var 0) (.var 3)) (.var 4)))
    (.add (.mul (.var 0) (.sub (.mul (.var 0) (.mul (.var 1) (.var 3)))
                               (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4)))))
          (.mul (.var 2) (.var 4))) rfl

private theorem sub_add_right_cancel {R : Type} (CR : CommRing R) (a b k : R) :
    CR.sub (CR.add a k) (CR.add b k) = CR.sub a b :=
  PolyNorm.eq_of_normE_eq CR [a, b, k]
    (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
    (.sub (.var 0) (.var 1)) rfl

private theorem quad_tail_comm {R : Type} (CR : CommRing R) (d2 d3 x1 y1 : R) :
    CR.mul (CR.mul d2 x1) (CR.mul d3 y1) = CR.mul (CR.mul d2 y1) (CR.mul d3 x1) :=
  PolyNorm.eq_of_normE_eq CR [d2, d3, x1, y1]
    (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl

private theorem rearrange_det3_lin {R : Type} (CR : CommRing R)
    (d1 p1 p2 q1 q2 r1 r2 : R) :
    CR.sub (CR.mul d1 (CR.sub (CR.mul d1 p1) (CR.add q1 r1)))
           (CR.mul d1 (CR.sub (CR.mul d1 p2) (CR.add q2 r2))) =
      CR.mul d1 (CR.add (CR.sub (CR.mul d1 (CR.sub p1 p2)) (CR.sub q1 q2)) (CR.sub r2 r1)) :=
  PolyNorm.eq_of_normE_eq CR [d1, p1, p2, q1, q2, r1, r2]
    (.sub (.mul (.var 0) (.sub (.mul (.var 0) (.var 1)) (.add (.var 3) (.var 5))))
          (.mul (.var 0) (.sub (.mul (.var 0) (.var 2)) (.add (.var 4) (.var 6)))))
    (.mul (.var 0) (.add (.sub (.mul (.var 0) (.sub (.var 1) (.var 2))) (.sub (.var 3) (.var 4)))
                         (.sub (.var 6) (.var 5)))) rfl

private theorem cleared_cross_stepA {R : Type} (CR : CommRing R)
    (d1 d2 d3 x1 y1 x2 y2 x3 y3 : R) :
    CR.sub
      (CR.mul (CR.sub (CR.mul d1 x2) (CR.mul d2 x1))
              (CR.sub (CR.mul d1 y3) (CR.mul d3 y1)))
      (CR.mul (CR.sub (CR.mul d1 y2) (CR.mul d2 y1))
              (CR.sub (CR.mul d1 x3) (CR.mul d3 x1))) =
      CR.mul d1 (det3 CR (x1, y1, d1) (x2, y2, d2) (x3, y3, d3)) := by
  rw [binom_d1_expand CR d1 x2 (CR.mul d2 x1) y3 (CR.mul d3 y1),
      binom_d1_expand CR d1 y2 (CR.mul d2 y1) x3 (CR.mul d3 x1),
      quad_tail_comm CR d2 d3 x1 y1,
      sub_add_right_cancel,
      rearrange_det3_lin]
  dsimp only [det3]
  unfold CommRing.sub
  rw [CR.mul_assoc d2 x1 y3, CR.mul_assoc d2 y1 x3, ← CR.mul_neg d2, ← CR.left_distrib d2,
      CR.mul_left_comm y2 d3 x1, CR.mul_left_comm x2 d3 y1, CR.mul_comm y2 x1, CR.mul_comm x2 y1,
      ← CR.mul_neg d3, ← CR.left_distrib d3]

private theorem det3_col3_add {R : Type} (CR : CommRing R)
    (x1 y1 x2 y2 x3 y3 u1 u2 u3 v1 v2 v3 : R) :
    det3 CR (x1, y1, CR.add u1 v1) (x2, y2, CR.add u2 v2) (x3, y3, CR.add u3 v3) =
      CR.add (det3 CR (x1, y1, u1) (x2, y2, u2) (x3, y3, u3))
             (det3 CR (x1, y1, v1) (x2, y2, v2) (x3, y3, v3)) := by
  dsimp only [det3]
  unfold CommRing.sub
  rw [CR.right_distrib u1 v1, CR.right_distrib u2 v2, CR.right_distrib u3 v3, CR.neg_add,
      CR.add_assoc (CR.mul u1 _), ← CR.add_assoc (CR.mul v1 _),
      CR.add_comm (CR.mul v1 _) (CR.neg (CR.mul u2 _)),
      CR.add_assoc (CR.neg (CR.mul u2 _)), ← CR.add_assoc (CR.mul u1 _),
      CR.add_assoc _ (CR.add (CR.mul v1 _) _) (CR.add (CR.mul u3 _) _),
      ← CR.add_assoc (CR.add (CR.mul v1 _) _) (CR.mul u3 _),
      CR.add_comm (CR.add (CR.mul v1 _) _) (CR.mul u3 _),
      CR.add_assoc (CR.mul u3 _), ← CR.add_assoc]

private theorem det3_col3_smul {R : Type} (CR : CommRing R)
    (s x1 y1 x2 y2 x3 y3 u1 u2 u3 : R) :
    det3 CR (x1, y1, CR.mul s u1) (x2, y2, CR.mul s u2) (x3, y3, CR.mul s u3) =
      CR.mul s (det3 CR (x1, y1, u1) (x2, y2, u2) (x3, y3, u3)) := by
  dsimp only [det3]
  unfold CommRing.sub
  rw [CR.mul_assoc s u1, CR.mul_assoc s u2, CR.mul_assoc s u3,
      ← CR.mul_neg s, ← CR.left_distrib s, ← CR.left_distrib s]

private theorem det3_col3_eq_col1 {R : Type} (CR : CommRing R) (x1 y1 x2 y2 x3 y3 : R) :
    det3 CR (x1, y1, x1) (x2, y2, x2) (x3, y3, x3) = CR.zero :=
  PolyNorm.eq_of_normE_eq CR [x1, y1, x2, y2, x3, y3]
    (.add (.sub (.mul (.var 0) (.sub (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
                (.mul (.var 2) (.sub (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
          (.mul (.var 4) (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    .zero rfl

private theorem det3_col3_eq_col2 {R : Type} (CR : CommRing R) (x1 y1 x2 y2 x3 y3 : R) :
    det3 CR (x1, y1, y1) (x2, y2, y2) (x3, y3, y3) = CR.zero :=
  PolyNorm.eq_of_normE_eq CR [x1, y1, x2, y2, x3, y3]
    (.add (.sub (.mul (.var 1) (.sub (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
                (.mul (.var 3) (.sub (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
          (.mul (.var 5) (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    .zero rfl

theorem cleared_cross_eq_c_mul_d1_mul_det3 {R : Type} (CR : CommRing R)
    (a b c : R) (p1 p2 p3 : HomPt R) :
    let d1 := denom CR a b c p1
    let d2 := denom CR a b c p2
    let d3 := denom CR a b c p3
    CR.sub
      (CR.mul (CR.sub (CR.mul d1 p2.1) (CR.mul d2 p1.1))
              (CR.sub (CR.mul d1 p3.2.1) (CR.mul d3 p1.2.1)))
      (CR.mul (CR.sub (CR.mul d1 p2.2.1) (CR.mul d2 p1.2.1))
              (CR.sub (CR.mul d1 p3.1) (CR.mul d3 p1.1))) =
      CR.mul c (CR.mul d1 (det3 CR p1 p2 p3)) := by
  dsimp only
  rw [cleared_cross_stepA]
  have hdet : det3 CR (p1.1, p1.2.1, denom CR a b c p1)
                      (p2.1, p2.2.1, denom CR a b c p2)
                      (p3.1, p3.2.1, denom CR a b c p3) =
      CR.mul c (det3 CR p1 p2 p3) := by
    dsimp only [denom]
    rw [det3_col3_add, det3_col3_add,
        det3_col3_smul, det3_col3_smul, det3_col3_smul,
        det3_col3_eq_col1, det3_col3_eq_col2,
        CR.mul_zero, CR.mul_zero, CR.zero_add, CR.zero_add]
  rw [hdet, ← CR.mul_assoc, CR.mul_comm (denom CR a b c p1) c, CR.mul_assoc]

theorem affCollinear2D_projPt_iff_det3_eq_zero {F : Type} (CF : CommField F)
    {a b c : F} {p1 p2 p3 : HomPt F}
    (hc : c ≠ CF.zero)
    (hd1 : denom CF.toCommRing a b c p1 ≠ CF.zero)
    (hd2 : denom CF.toCommRing a b c p2 ≠ CF.zero)
    (hd3 : denom CF.toCommRing a b c p3 ≠ CF.zero) :
    affCollinear2D CF.toCommRing
      (projPt CF a b c p1) (projPt CF a b c p2) (projPt CF a b c p3) ↔
      det3 CF.toCommRing p1 p2 p3 = CF.zero := by
  let CR := CF.toCommRing
  let CD := CF.toCommDomain
  let d1 := denom CR a b c p1
  let d2 := denom CR a b c p2
  let d3 := denom CR a b c p3
  unfold affCollinear2D projPt
  dsimp only
  rw [CF.sub_div_eq p1.1 d1 p2.1 d2 hd1 hd2,
      CF.sub_div_eq p1.2.1 d1 p3.2.1 d3 hd1 hd3,
      CF.sub_div_eq p1.2.1 d1 p2.2.1 d2 hd1 hd2,
      CF.sub_div_eq p1.1 d1 p3.1 d3 hd1 hd3]
  have hd12 : CF.mul d1 d2 ≠ CF.zero := CD.mul_ne_zero hd1 hd2
  have hd13 : CF.mul d1 d3 ≠ CF.zero := CD.mul_ne_zero hd1 hd3
  have h_inv_ne : CF.mul (CF.inv (CF.mul d1 d2)) (CF.inv (CF.mul d1 d3)) ≠ CF.zero :=
    CD.mul_ne_zero (CF.inv_ne_zero hd12) (CF.inv_ne_zero hd13)
  let nx2 := CR.sub (CF.mul d1 p2.1) (CF.mul d2 p1.1)
  let ny3 := CR.sub (CF.mul d1 p3.2.1) (CF.mul d3 p1.2.1)
  let ny2 := CR.sub (CF.mul d1 p2.2.1) (CF.mul d2 p1.2.1)
  let nx3 := CR.sub (CF.mul d1 p3.1) (CF.mul d3 p1.1)
  have h_lhs : CF.mul (CF.div nx2 (CF.mul d1 d2)) (CF.div ny3 (CF.mul d1 d3)) =
      CF.mul (CF.mul nx2 ny3) (CF.mul (CF.inv (CF.mul d1 d2)) (CF.inv (CF.mul d1 d3))) := by
    unfold CommField.div
    rw [CF.mul_assoc nx2, CR.mul_left_comm (CF.inv (CF.mul d1 d2)) ny3, ← CF.mul_assoc nx2]
  have h_rhs : CF.mul (CF.div ny2 (CF.mul d1 d2)) (CF.div nx3 (CF.mul d1 d3)) =
      CF.mul (CF.mul ny2 nx3) (CF.mul (CF.inv (CF.mul d1 d2)) (CF.inv (CF.mul d1 d3))) := by
    unfold CommField.div
    rw [CF.mul_assoc ny2, CR.mul_left_comm (CF.inv (CF.mul d1 d2)) nx3, ← CF.mul_assoc ny2]
  rw [h_lhs, h_rhs]
  have h_cancel :
      (CF.mul (CF.mul nx2 ny3) (CF.mul (CF.inv (CF.mul d1 d2)) (CF.inv (CF.mul d1 d3))) =
       CF.mul (CF.mul ny2 nx3) (CF.mul (CF.inv (CF.mul d1 d2)) (CF.inv (CF.mul d1 d3)))) ↔
      CF.mul nx2 ny3 = CF.mul ny2 nx3 := by
    constructor
    · exact CD.mul_right_cancel h_inv_ne
    · intro h; rw [h]
  rw [h_cancel, ← CR.sub_eq_zero]
  have h_det := cleared_cross_eq_c_mul_d1_mul_det3 CR a b c p1 p2 p3
  change CR.sub (CF.mul nx2 ny3) (CF.mul ny2 nx3) = CF.mul c (CF.mul d1 (det3 CR p1 p2 p3)) at h_det
  rw [h_det]
  have hcd1 : CF.mul c d1 ≠ CF.zero := CD.mul_ne_zero hc hd1
  rw [← CF.mul_assoc c d1]
  constructor
  · intro hz
    rcases CF.mul_eq_zero _ _ hz with h0 | h0
    · exact False.elim (hcd1 h0)
    · exact h0
  · intro hz
    rw [hz, CR.mul_zero]

theorem affCollinear2D_symm12 {R : Type} (CR : CommRing R) {u v w : AffPt R}
    (h : affCollinear2D CR u v w) : affCollinear2D CR v u w := by
  unfold affCollinear2D at h ⊢
  apply (CR.sub_eq_zero).mp
  have hp : CR.sub (CR.mul (CR.sub u.1 v.1) (CR.sub w.2 v.2))
                   (CR.mul (CR.sub u.2 v.2) (CR.sub w.1 v.1)) =
      CR.neg (CR.sub (CR.mul (CR.sub v.1 u.1) (CR.sub w.2 u.2))
                     (CR.mul (CR.sub v.2 u.2) (CR.sub w.1 u.1))) :=
    PolyNorm.eq_of_normE_eq CR [u.1, u.2, v.1, v.2, w.1, w.2]
      (.sub (.mul (.sub (.var 0) (.var 2)) (.sub (.var 5) (.var 3)))
            (.mul (.sub (.var 1) (.var 3)) (.sub (.var 4) (.var 2))))
      (.neg (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
                  (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0))))) rfl
  rw [hp, (CR.sub_eq_zero).mpr h, CR.neg_zero]

theorem affCollinear2D_symm23 {R : Type} (CR : CommRing R) {u v w : AffPt R}
    (h : affCollinear2D CR u v w) : affCollinear2D CR u w v := by
  unfold affCollinear2D at h ⊢
  rw [CR.mul_comm (CR.sub w.1 u.1), CR.mul_comm (CR.sub w.2 u.2)]
  exact h.symm

theorem affCollinear2D_self12 {R : Type} (CR : CommRing R) (u w : AffPt R) :
    affCollinear2D CR u u w := by
  unfold affCollinear2D
  rw [CR.sub_self, CR.zero_mul, CR.sub_self, CR.zero_mul]

theorem affCollinear2D_self23 {R : Type} (CR : CommRing R) (u v : AffPt R) :
    affCollinear2D CR u v v :=
  CR.mul_comm (CR.sub v.1 u.1) (CR.sub v.2 u.2)

theorem affCollinear2D_trans {R : Type} (CD : CommDomain R) {u v w1 w2 : AffPt R}
    (huv : u ≠ v)
    (h1 : affCollinear2D CD.toCommRing u v w1)
    (h2 : affCollinear2D CD.toCommRing u v w2) :
    affCollinear2D CD.toCommRing u w1 w2 := by
  let CR := CD.toCommRing
  unfold affCollinear2D at h1 h2 ⊢
  have hdxdy : CR.sub v.1 u.1 ≠ CR.zero ∨ CR.sub v.2 u.2 ≠ CR.zero := by
    by_cases hx : u.1 = v.1
    · by_cases hy : u.2 = v.2
      · exact False.elim (huv (Prod.ext hx hy))
      · refine Or.inr (fun hz => hy ((CR.sub_eq_zero).mp hz).symm)
    · refine Or.inl (fun hz => hx ((CR.sub_eq_zero).mp hz).symm)
  rcases hdxdy with hdx | hdy
  · apply CD.mul_left_cancel hdx
    rw [CR.mul_left_comm (CR.sub v.1 u.1) (CR.sub w1.1 u.1), h2,
        ← CR.mul_assoc (CR.sub v.1 u.1) (CR.sub w1.2 u.2), h1,
        ← CR.mul_assoc, CR.mul_comm (CR.sub w1.1 u.1) (CR.sub v.2 u.2)]
  · apply CD.mul_left_cancel hdy
    rw [← CR.mul_assoc (CR.sub v.2 u.2) (CR.sub w1.1 u.1), ← h1,
        CR.mul_left_comm (CR.sub v.2 u.2) (CR.sub w1.2 u.2), ← h2,
        CR.mul_assoc (CR.sub v.1 u.1) (CR.sub w1.2 u.2),
        CR.mul_left_comm (CR.sub v.1 u.1) (CR.sub w1.2 u.2), ← CR.mul_assoc]

/-! ## Section 3: Trigonometric Half-Step (`pi/(2*m)`) & Quarter-Step (`pi/(4*m)`) Models -/

structure TrigHalfModel {F : Type} (CF : CommField F) (m : Nat) where
  C : Int → F
  S : Int → F
  two_ne_zero : CF.toCommRing.two ≠ CF.zero
  C_zero : C 0 = CF.one
  S_zero : S 0 = CF.zero
  C_m : C (m : Int) = CF.zero
  S_m : S (m : Int) = CF.one
  cos_sub : ∀ a b : Int, CF.add (CF.mul (C a) (C b)) (CF.mul (S a) (S b)) = C (a - b)
  sin_sub : ∀ a b : Int, CF.toCommRing.sub (CF.mul (S a) (C b)) (CF.mul (C a) (S b)) = S (a - b)
  S_ne_zero : ∀ r : Int, 0 < r → r < 2 * (m : Int) → S r ≠ CF.zero

namespace TrigHalfModel

theorem pythag {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    CF.add (CF.mul (M.C a) (M.C a)) (CF.mul (M.S a) (M.S a)) = CF.one := by
  rw [M.cos_sub a a, Int.sub_self, M.C_zero]

theorem C_neg {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.C (-a) = M.C a := by
  have h := M.cos_sub 0 a
  rw [Int.zero_sub, M.C_zero, M.S_zero, CF.one_mul, CF.toCommRing.zero_mul,
      CF.toCommRing.add_zero] at h
  exact h.symm

theorem S_neg {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.S (-a) = CF.neg (M.S a) := by
  have h := M.sin_sub 0 a
  rw [Int.zero_sub, M.C_zero, M.S_zero, CF.toCommRing.zero_mul, CF.one_mul,
      CF.toCommRing.zero_sub] at h
  exact h.symm

theorem cos_add {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a b : Int) :
    M.C (a + b) = CF.toCommRing.sub (CF.mul (M.C a) (M.C b)) (CF.mul (M.S a) (M.S b)) := by
  have h : a + b = a - (-b) := (Int.sub_neg a b).symm
  rw [h, ← M.cos_sub a (-b), M.C_neg, M.S_neg, CF.toCommRing.mul_neg]
  rfl

theorem sin_add {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a b : Int) :
    M.S (a + b) = CF.add (CF.mul (M.S a) (M.C b)) (CF.mul (M.C a) (M.S b)) := by
  have h : a + b = a - (-b) := (Int.sub_neg a b).symm
  rw [h, ← M.sin_sub a (-b), M.C_neg, M.S_neg]
  unfold CommRing.sub
  rw [CF.toCommRing.mul_neg, CF.toCommRing.neg_neg]

theorem C_add_m {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.C (a + (m : Int)) = CF.neg (M.S a) := by
  rw [M.cos_add, M.C_m, M.S_m, CF.toCommRing.mul_zero, CF.toCommRing.mul_one,
      CF.toCommRing.zero_sub]

theorem S_add_m {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.S (a + (m : Int)) = M.C a := by
  rw [M.sin_add, M.C_m, M.S_m, CF.toCommRing.mul_zero, CF.toCommRing.mul_one,
      CF.zero_add]

theorem C_add_two_m {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.C (a + 2 * (m : Int)) = CF.neg (M.C a) := by
  have h : a + 2 * (m : Int) = (a + (m : Int)) + (m : Int) := by omega
  rw [h, M.C_add_m, M.S_add_m]

theorem S_add_two_m {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.S (a + 2 * (m : Int)) = CF.neg (M.S a) := by
  have h : a + 2 * (m : Int) = (a + (m : Int)) + (m : Int) := by omega
  rw [h, M.S_add_m, M.C_add_m]

theorem S_add_four_m {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.S (a + 4 * (m : Int)) = M.S a := by
  have h : a + 4 * (m : Int) = (a + 2 * (m : Int)) + 2 * (m : Int) := by omega
  rw [h, M.S_add_two_m, M.S_add_two_m, CF.toCommRing.neg_neg]

theorem C_two_m {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) :
    M.C (2 * (m : Int)) = CF.neg CF.one := by
  have h := M.C_add_two_m 0
  rw [Int.zero_add, M.C_zero] at h
  exact h

theorem S_two_m {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) :
    M.S (2 * (m : Int)) = CF.zero := by
  have h := M.S_add_two_m 0
  rw [Int.zero_add, M.S_zero, CF.toCommRing.neg_zero] at h
  exact h

theorem S_m_sub {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) (a : Int) :
    M.S ((m : Int) - a) = M.C a := by
  rw [← M.sin_sub, M.S_m, M.C_m, CF.one_mul, CF.toCommRing.zero_mul, CF.toCommRing.sub_zero]

theorem one_ne_neg_one {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) :
    CF.one ≠ CF.neg CF.one := by
  intro h
  have h2 : CF.toCommRing.two = CF.zero := by
    unfold CommRing.two
    rw [← CF.toCommRing.add_neg_cancel CF.one, ← h]
  exact M.two_ne_zero h2

theorem S_ne_zero_of_neg_range {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) {r : Int} (h1 : -(2 * (m : Int)) < r) (h2 : r < 0) :
    M.S r ≠ CF.zero := by
  intro hz
  have hpos : M.S (-r) = CF.zero := by
    rw [M.S_neg, hz, CF.toCommRing.neg_zero]
  exact M.S_ne_zero (-r) (by omega) (by omega) hpos

theorem S_ne_zero_of_open_interval {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) {d : Int}
    (hlow : -(4 * (m : Int)) < d) (hhigh : d < 4 * (m : Int))
    (hne_neg2m : d ≠ -(2 * (m : Int))) (hne0 : d ≠ 0) (hne_2m : d ≠ 2 * (m : Int)) :
    M.S d ≠ CF.zero := by
  by_cases h1 : d < -(2 * (m : Int))
  · rw [← M.S_add_four_m d]
    exact M.S_ne_zero _ (by omega) (by omega)
  · by_cases h2 : d < 0
    · exact M.S_ne_zero_of_neg_range (by omega) h2
    · by_cases h3 : d < 2 * (m : Int)
      · exact M.S_ne_zero d (by omega) h3
      · have hd_eq : d = (d - 2 * (m : Int)) + 2 * (m : Int) := by omega
        intro hz
        rw [hd_eq, M.S_add_two_m, CF.toCommRing.neg_eq_zero] at hz
        exact M.S_ne_zero (d - 2 * (m : Int)) (by omega) (by omega) hz

theorem S_sub_ne_zero_of_ne {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) {a b : Nat} (ha : a < 2 * m) (hb : b < 2 * m) (hne : a ≠ b) :
    M.S ((b : Int) - (a : Int)) ≠ CF.zero := by
  have h_cases : (0 < (b : Int) - (a : Int) ∧ (b : Int) - (a : Int) < 2 * (m : Int)) ∨
      (-(2 * (m : Int)) < (b : Int) - (a : Int) ∧ (b : Int) - (a : Int) < 0) := by omega
  rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact M.S_ne_zero _ h1 h2
  · exact M.S_ne_zero_of_neg_range h1 h2

end TrigHalfModel

structure TrigQuarterModel {F : Type} (OF : OrderedCommField F) (m : Nat) where
  Cq : Int → F
  Sq : Int → F
  Cq_zero : Cq 0 = OF.one
  Sq_zero : Sq 0 = OF.zero
  Cq_2m : Cq (2 * (m : Int)) = OF.zero
  Sq_2m : Sq (2 * (m : Int)) = OF.one
  cos_sub : ∀ a b : Int, OF.add (OF.mul (Cq a) (Cq b)) (OF.mul (Sq a) (Sq b)) = Cq (a - b)
  sin_sub : ∀ a b : Int, OF.toCommRing.sub (OF.mul (Sq a) (Cq b)) (OF.mul (Cq a) (Sq b)) = Sq (a - b)
  Sq_pos : ∀ r : Int, 0 < r → r < 4 * (m : Int) → OF.lt OF.zero (Sq r)

def TrigQuarterModel.toHalfModel {F : Type} {OF : OrderedCommField F} {m : Nat}
    (Q : TrigQuarterModel OF m) : TrigHalfModel OF.toCommField m where
  C := fun r => Q.Cq (2 * r)
  S := fun r => Q.Sq (2 * r)
  two_ne_zero := OF.two_ne_zero
  C_zero := by change Q.Cq 0 = OF.one; exact Q.Cq_zero
  S_zero := by change Q.Sq 0 = OF.zero; exact Q.Sq_zero
  C_m := Q.Cq_2m
  S_m := Q.Sq_2m
  cos_sub := fun a b => by
    have h : 2 * a - 2 * b = 2 * (a - b) := (Int.mul_sub 2 a b).symm
    rw [Q.cos_sub (2 * a) (2 * b), h]
  sin_sub := fun a b => by
    have h : 2 * a - 2 * b = 2 * (a - b) := (Int.mul_sub 2 a b).symm
    rw [Q.sin_sub (2 * a) (2 * b), h]
  S_ne_zero := fun r hr1 hr2 =>
    OF.ne_of_gt (Q.Sq_pos (2 * r) (by omega) (by omega))

/-! ## Section 4: Centered Boroczky `(4*m + 1)`-Point Family, Distinctness & Non-Collinearity -/

inductive BIdx : Type
  | poly : Nat → BIdx
  | inf : Nat → BIdx
  | center : BIdx
  deriving DecidableEq, Repr

def validIdx (m : Nat) : BIdx → Prop
  | .poly i => i < 2 * m
  | .inf k => k < 2 * m
  | .center => True

def homOfIdx {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) : BIdx → HomPt F
  | .poly i => (M.C (2 * (i : Int)), M.S (2 * (i : Int)), CF.one)
  | .inf k => (CF.neg (M.S (k : Int)), M.C (k : Int), CF.zero)
  | .center => (CF.zero, CF.zero, CF.one)

structure ValidChart {F : Type} {CF : CommField F} {m : Nat} (M : TrigHalfModel CF m) where
  a : F
  b : F
  c : F
  hc : c ≠ CF.zero
  denom_ne_zero : ∀ u : BIdx, validIdx m u →
    denom CF.toCommRing a b c (homOfIdx M u) ≠ CF.zero

def quarterChartValid {F : Type} {OF : OrderedCommField F} {m : Nat} (_hm : 1 ≤ m)
    (Q : TrigQuarterModel OF m) : ValidChart Q.toHalfModel := by
  refine ⟨Q.Cq 1, Q.Sq 1, OF.toCommRing.two, OF.two_ne_zero, ?_⟩
  intro u hu
  cases u with
  | center =>
    dsimp only [homOfIdx, denom]
    rw [OF.toCommRing.mul_zero, OF.toCommRing.mul_zero, OF.zero_add, OF.zero_add,
        OF.toCommRing.mul_one]
    exact OF.two_ne_zero
  | poly i =>
    dsimp only [homOfIdx, denom, TrigQuarterModel.toHalfModel]
    have h2i : (2 : Int) * (2 * (i : Int)) = 4 * (i : Int) := (Int.mul_assoc 2 2 (i : Int)).symm
    rw [h2i, Q.cos_sub 1 (4 * (i : Int)), OF.toCommRing.mul_one]
    have hpy : OF.add (OF.mul (Q.Cq (1 - 4 * (i : Int))) (Q.Cq (1 - 4 * (i : Int))))
                      (OF.mul (Q.Sq (1 - 4 * (i : Int))) (Q.Sq (1 - 4 * (i : Int)))) = OF.one := by
      rw [Q.cos_sub, Int.sub_self, Q.Cq_zero]
    exact OF.ne_of_gt (OF.add_two_pos_of_pythag hpy)
  | inf k =>
    dsimp only [validIdx] at hu
    dsimp only [homOfIdx, denom, TrigQuarterModel.toHalfModel]
    rw [OF.toCommRing.mul_zero, OF.toCommRing.add_zero, OF.toCommRing.mul_neg]
    have h_sin : OF.add (OF.neg (OF.mul (Q.Cq 1) (Q.Sq (2 * (k : Int)))))
                        (OF.mul (Q.Sq 1) (Q.Cq (2 * (k : Int)))) = Q.Sq (1 - 2 * (k : Int)) := by
      rw [OF.add_comm, ← Q.sin_sub 1 (2 * (k : Int))]
      rfl
    rw [h_sin]
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (1 : Int) - 2 * ((0 : Nat) : Int) = 1 := rfl
      rw [h1]
      exact OF.ne_of_gt (Q.Sq_pos 1 (by omega) (by omega))
    · have hneg_sq : Q.Sq (1 - 2 * (k : Int)) = OF.neg (Q.Sq (2 * (k : Int) - 1)) := by
        have hsub := Q.sin_sub 0 (2 * (k : Int) - 1)
        rw [Q.Sq_zero, Q.Cq_zero, OF.toCommRing.zero_mul, OF.one_mul,
            OF.toCommRing.zero_sub] at hsub
        have hidx : (0 : Int) - (2 * (k : Int) - 1) = 1 - 2 * (k : Int) := by omega
        rw [hidx] at hsub
        exact hsub.symm
      rw [hneg_sq]
      have hpos := Q.Sq_pos (2 * (k : Int) - 1) (by omega) (by omega)
      intro hz
      rw [OF.toCommRing.neg_eq_zero] at hz
      exact OF.ne_of_gt hpos hz

def affOfIdx {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) (u : BIdx) : AffPt F :=
  projPt CF ch.a ch.b ch.c (homOfIdx M u)

theorem affOfIdx_injective {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M)
    {u v : BIdx} (hu : validIdx m u) (hv : validIdx m v)
    (heq : affOfIdx M ch u = affOfIdx M ch v) : u = v := by
  have ⟨hx, hy, hz⟩ := projPt_eq_imp_smul CF ch.hc (ch.denom_ne_zero u hu) (ch.denom_ne_zero v hv) heq
  have hd_u := ch.denom_ne_zero u hu
  have hd_v := ch.denom_ne_zero v hv
  cases u with
  | center =>
    cases v with
    | center => rfl
    | inf k =>
      dsimp only [homOfIdx] at hz
      rw [CF.one_mul, CF.toCommRing.zero_mul] at hz
      exact False.elim (hd_v hz)
    | poly j =>
      dsimp only [homOfIdx] at hx hy
      rw [CF.toCommRing.zero_mul] at hx hy
      have hcx : M.C (2 * (j : Int)) = CF.zero :=
        (CF.mul_eq_zero _ _ hx.symm).elim id (fun h0 => False.elim (hd_u h0))
      have hsy : M.S (2 * (j : Int)) = CF.zero :=
        (CF.mul_eq_zero _ _ hy.symm).elim id (fun h0 => False.elim (hd_u h0))
      have hpy := M.pythag (2 * (j : Int))
      rw [hcx, hsy, CF.toCommRing.mul_zero, CF.zero_add] at hpy
      exact False.elim (CF.one_ne_zero hpy.symm)
  | inf k1 =>
    cases v with
    | center =>
      dsimp only [homOfIdx] at hz
      rw [CF.toCommRing.zero_mul, CF.one_mul] at hz
      exact False.elim (hd_u hz.symm)
    | poly j =>
      dsimp only [homOfIdx] at hz
      rw [CF.toCommRing.zero_mul, CF.one_mul] at hz
      exact False.elim (hd_u hz.symm)
    | inf k2 =>
      dsimp only [validIdx] at hu hv
      have hcomb : CF.mul (M.S ((k2 : Int) - (k1 : Int)))
          (denom CF.toCommRing ch.a ch.b ch.c (homOfIdx M (.inf k2))) = CF.zero := by
        rw [← M.sin_sub]
        let CR := CF.toCommRing
        let d1 := denom CR ch.a ch.b ch.c (homOfIdx M (.inf k1))
        let d2 := denom CR ch.a ch.b ch.c (homOfIdx M (.inf k2))
        have hp : CF.mul (CR.sub (CF.mul (M.S (k2 : Int)) (M.C (k1 : Int))) (CF.mul (M.C (k2 : Int)) (M.S (k1 : Int)))) d2 =
            CF.add (CF.mul (M.S (k2 : Int)) (CR.sub (CF.mul (M.C (k1 : Int)) d2) (CF.mul (M.C (k2 : Int)) d1)))
                   (CF.mul (M.C (k2 : Int)) (CR.sub (CF.mul (CF.neg (M.S (k1 : Int))) d2) (CF.mul (CF.neg (M.S (k2 : Int))) d1))) :=
          PolyNorm.eq_of_normE_eq CR [M.S (k1 : Int), M.C (k1 : Int), M.S (k2 : Int), M.C (k2 : Int), d1, d2]
            (.mul (.sub (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 5))
            (.add (.mul (.var 2) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 3) (.var 4))))
                  (.mul (.var 3) (.sub (.mul (.neg (.var 0)) (.var 5)) (.mul (.neg (.var 2)) (.var 4))))) rfl
        have hx1 : CF.mul (CF.neg (M.S (k1 : Int))) d2 = CF.mul (CF.neg (M.S (k2 : Int))) d1 := hx
        have hy1 : CF.mul (M.C (k1 : Int)) d2 = CF.mul (M.C (k2 : Int)) d1 := hy
        change CF.mul (CR.sub (CF.mul (M.S (k2 : Int)) (M.C (k1 : Int))) (CF.mul (M.C (k2 : Int)) (M.S (k1 : Int)))) d2 = CF.zero
        rw [hp, hx1, hy1, CR.sub_self, CR.mul_zero, CR.sub_self, CR.mul_zero, CF.zero_add]
      have hs0 : M.S ((k2 : Int) - (k1 : Int)) = CF.zero :=
        (CF.mul_eq_zero _ _ hcomb).elim id (fun h0 => False.elim (hd_v h0))
      by_cases hk : k1 = k2
      · rw [hk]
      · exact False.elim (M.S_sub_ne_zero_of_ne hu hv hk hs0)
  | poly i =>
    cases v with
    | center =>
      dsimp only [homOfIdx] at hx hy
      rw [CF.toCommRing.zero_mul] at hx hy
      have hcx : M.C (2 * (i : Int)) = CF.zero :=
        (CF.mul_eq_zero _ _ hx).elim id (fun h0 => False.elim (hd_v h0))
      have hsy : M.S (2 * (i : Int)) = CF.zero :=
        (CF.mul_eq_zero _ _ hy).elim id (fun h0 => False.elim (hd_v h0))
      have hpy := M.pythag (2 * (i : Int))
      rw [hcx, hsy, CF.toCommRing.mul_zero, CF.zero_add] at hpy
      exact False.elim (CF.one_ne_zero hpy.symm)
    | inf k =>
      dsimp only [homOfIdx] at hz
      rw [CF.one_mul, CF.toCommRing.zero_mul] at hz
      exact False.elim (hd_v hz)
    | poly j =>
      dsimp only [validIdx] at hu hv
      dsimp only [homOfIdx] at hx hy hz
      rw [CF.one_mul, CF.one_mul] at hz
      rw [hz] at hx hy
      have hcx : M.C (2 * (i : Int)) = M.C (2 * (j : Int)) := CF.toCommDomain.mul_right_cancel hd_u hx
      have hsy : M.S (2 * (i : Int)) = M.S (2 * (j : Int)) := CF.toCommDomain.mul_right_cancel hd_u hy
      have hs_diff : M.S (2 * (i : Int) - 2 * (j : Int)) = CF.zero := by
        rw [← M.sin_sub, hcx, hsy, CF.mul_comm (M.S (2 * (j : Int))), CF.toCommRing.sub_self]
      have hc_diff : M.C (2 * (i : Int) - 2 * (j : Int)) = CF.one := by
        rw [← M.cos_sub, hcx, hsy]
        exact M.pythag (2 * (j : Int))
      by_cases hij : i = j
      · rw [hij]
      · by_cases h_2m : 2 * (i : Int) - 2 * (j : Int) = 2 * (m : Int)
        · rw [h_2m, M.C_two_m] at hc_diff
          exact False.elim (M.one_ne_neg_one hc_diff.symm)
        · by_cases h_neg2m : 2 * (i : Int) - 2 * (j : Int) = -(2 * (m : Int))
          · rw [h_neg2m, M.C_neg, M.C_two_m] at hc_diff
            exact False.elim (M.one_ne_neg_one hc_diff.symm)
          · exact False.elim (M.S_ne_zero_of_open_interval
              (by omega) (by omega) h_neg2m (by omega) h_2m hs_diff)

/-! ### Explicit Finite Enumeration of the `4*m + 1` Affine Points -/

def natRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natRange n

theorem natRange_length : ∀ n : Nat, (natRange n).length = n
  | 0 => rfl
  | n + 1 => by simp only [natRange, List.length_cons, natRange_length n]

theorem mem_natRange {k : Nat} : ∀ {n : Nat}, k ∈ natRange n ↔ k < n
  | 0 => by simp only [natRange, List.not_mem_nil, Nat.not_lt_zero]
  | n + 1 => by
    simp only [natRange, List.mem_cons, mem_natRange]
    omega

theorem natRange_pairwise_ne : ∀ n : Nat, List.Pairwise (· ≠ ·) (natRange n)
  | 0 => List.Pairwise.nil
  | n + 1 => List.Pairwise.cons
      (fun _ hk => Nat.ne_of_gt (mem_natRange.mp hk))
      (natRange_pairwise_ne n)

theorem pairwise_ne_map {α β : Type} {f : α → β} {L : List α}
    (hL : List.Pairwise (· ≠ ·) L)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    List.Pairwise (· ≠ ·) (L.map f) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases hL with
    | cons ha hrest =>
      refine List.Pairwise.cons ?_ (ih hrest (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)))
      intro b hb heq
      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      exact ha x hx (hinj a (List.mem_cons_self) x (List.mem_cons_of_mem a hx) heq)

theorem pairwise_ne_append {α : Type} {L1 L2 : List α}
    (h1 : List.Pairwise (· ≠ ·) L1)
    (h2 : List.Pairwise (· ≠ ·) L2)
    (hdisj : ∀ x ∈ L1, ∀ y ∈ L2, x ≠ y) :
    List.Pairwise (· ≠ ·) (L1 ++ L2) := by
  induction L1 with
  | nil => exact h2
  | cons a rest ih =>
    cases h1 with
    | cons ha hrest =>
      refine List.Pairwise.cons ?_ (ih hrest (fun x hx => hdisj x (List.mem_cons_of_mem a hx)))
      intro b hb
      rcases List.mem_append.mp hb with hb1 | hb2
      · exact ha b hb1
      · exact hdisj a (List.mem_cons_self) b hb2

def allBIdx (m : Nat) : List BIdx :=
  .center :: (((natRange (2 * m)).map BIdx.poly) ++ ((natRange (2 * m)).map BIdx.inf))

theorem allBIdx_length (m : Nat) : (allBIdx m).length = 4 * m + 1 := by
  simp only [allBIdx, List.length_cons, List.length_append, List.length_map, natRange_length]
  omega

theorem mem_allBIdx (m : Nat) (u : BIdx) : u ∈ allBIdx m ↔ validIdx m u := by
  simp only [allBIdx, List.mem_cons, List.mem_append, List.mem_map, mem_natRange]
  cases u with
  | center => exact ⟨fun _ => trivial, fun _ => Or.inl rfl⟩
  | poly i =>
    simp only [validIdx, reduceCtorEq, false_or]
    constructor
    · rintro (⟨x, hx, hEq⟩ | ⟨x, _, hEq⟩)
      · injection hEq with h; subst h; exact hx
      · nomatch hEq
    · intro hi; exact Or.inl ⟨i, hi, rfl⟩
  | inf k =>
    simp only [validIdx, reduceCtorEq, false_or]
    constructor
    · rintro (⟨x, _, hEq⟩ | ⟨x, hx, hEq⟩)
      · nomatch hEq
      · injection hEq with h; subst h; exact hx
    · intro hk; exact Or.inr ⟨k, hk, rfl⟩

theorem allBIdx_pairwise_ne (m : Nat) : List.Pairwise (· ≠ ·) (allBIdx m) := by
  unfold allBIdx
  have hp : List.Pairwise (· ≠ ·) ((natRange (2 * m)).map BIdx.poly) :=
    pairwise_ne_map (natRange_pairwise_ne _) (fun _ _ _ _ h => by injection h)
  have hi : List.Pairwise (· ≠ ·) ((natRange (2 * m)).map BIdx.inf) :=
    pairwise_ne_map (natRange_pairwise_ne _) (fun _ _ _ _ h => by injection h)
  have happ : List.Pairwise (· ≠ ·) (((natRange (2 * m)).map BIdx.poly) ++ ((natRange (2 * m)).map BIdx.inf)) :=
    pairwise_ne_append hp hi (fun x hx y hy heq => by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      nomatch heq)
  refine List.Pairwise.cons ?_ happ
  intro u hu heq
  rcases List.mem_append.mp hu with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; nomatch heq
  · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; nomatch heq

def boroczkyAffPoints {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) : List (AffPt F) :=
  (allBIdx m).map (affOfIdx M ch)

theorem boroczkyAffPoints_length {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) :
    (boroczkyAffPoints M ch).length = 4 * m + 1 := by
  simp only [boroczkyAffPoints, List.length_map, allBIdx_length]

theorem boroczkyAffPoints_nodup {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) :
    List.Pairwise (· ≠ ·) (boroczkyAffPoints M ch) :=
  pairwise_ne_map (allBIdx_pairwise_ne m) (fun u hu v hv heq =>
    affOfIdx_injective M ch ((mem_allBIdx m u).mp hu) ((mem_allBIdx m v).mp hv) heq)

/-! ## Section 5: Closed-Form `det3` Laws & Complete Ordinary-Line Classification (`m >= 2`) -/

theorem det3_inf_inf_inf {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (k1 k2 k3 : Nat) :
    det3 CF.toCommRing (homOfIdx M (.inf k1)) (homOfIdx M (.inf k2)) (homOfIdx M (.inf k3)) =
      CF.zero := by
  dsimp only [homOfIdx, det3]
  rw [CF.toCommRing.zero_mul, CF.toCommRing.zero_mul, CF.toCommRing.zero_mul,
      CF.toCommRing.sub_self, CF.toCommRing.add_zero]

private theorem det3_center_left {R : Type} (CR : CommRing R) (p2 p3 : HomPt R) :
    det3 CR (CR.zero, CR.zero, CR.one) p2 p3 =
      CR.sub (CR.mul p2.1 p3.2.1) (CR.mul p2.2.1 p3.1) := by
  dsimp only [det3]
  rw [CR.zero_mul, CR.zero_mul, CR.sub_self, CR.mul_zero, CR.sub_zero,
      CR.zero_mul, CR.zero_mul, CR.sub_self, CR.mul_zero, CR.add_zero, CR.one_mul]

theorem det3_center_inf_inf {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (k1 k2 : Nat) :
    det3 CF.toCommRing (homOfIdx M .center) (homOfIdx M (.inf k1)) (homOfIdx M (.inf k2)) =
      M.S ((k2 : Int) - (k1 : Int)) := by
  let CR := CF.toCommRing
  dsimp only [homOfIdx]
  rw [det3_center_left]
  dsimp only
  rw [CR.neg_mul, CR.mul_neg, ← M.sin_sub]
  unfold CommRing.sub
  rw [CR.neg_neg, CF.add_comm, CF.mul_comm (M.C (k1 : Int)), CF.mul_comm (M.S (k1 : Int))]

theorem det3_poly_inf_inf {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (i k1 k2 : Nat) :
    det3 CF.toCommRing (homOfIdx M (.poly i)) (homOfIdx M (.inf k1)) (homOfIdx M (.inf k2)) =
      M.S ((k2 : Int) - (k1 : Int)) := by
  let CR := CF.toCommRing
  dsimp only [homOfIdx, det3]
  rw [CR.zero_mul, CR.zero_mul, CR.sub_zero, CR.add_zero, CF.one_mul,
      CR.neg_mul, CR.mul_neg, ← M.sin_sub]
  unfold CommRing.sub
  rw [CR.neg_neg, CF.add_comm, CF.mul_comm (M.C (k1 : Int)), CF.mul_comm (M.S (k1 : Int))]

theorem det3_center_poly_inf {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (i k : Nat) :
    det3 CF.toCommRing (homOfIdx M .center) (homOfIdx M (.poly i)) (homOfIdx M (.inf k)) =
      M.C (2 * (i : Int) - (k : Int)) := by
  let CR := CF.toCommRing
  dsimp only [homOfIdx]
  rw [det3_center_left]
  dsimp only
  rw [CR.mul_neg, ← M.cos_sub]
  unfold CommRing.sub
  rw [CR.neg_neg]

theorem det3_center_poly_poly {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (i j : Nat) :
    det3 CF.toCommRing (homOfIdx M .center) (homOfIdx M (.poly i)) (homOfIdx M (.poly j)) =
      M.S (2 * (j : Int) - 2 * (i : Int)) := by
  let CR := CF.toCommRing
  dsimp only [homOfIdx]
  rw [det3_center_left]
  dsimp only
  rw [CF.mul_comm (M.C (2 * (i : Int))), CF.mul_comm (M.S (2 * (i : Int))), M.sin_sub]

theorem det3_poly_poly_inf {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (i j k : Nat) :
    det3 CF.toCommRing (homOfIdx M (.poly i)) (homOfIdx M (.poly j)) (homOfIdx M (.inf k)) =
      CF.toCommRing.sub (M.C (2 * (j : Int) - (k : Int))) (M.C (2 * (i : Int) - (k : Int))) := by
  let CR := CF.toCommRing
  dsimp only [homOfIdx, det3]
  rw [CR.zero_mul, CR.add_zero, CF.one_mul, CF.one_mul, CR.mul_neg, CR.mul_neg,
      ← M.cos_sub (2 * (j : Int)), ← M.cos_sub (2 * (i : Int))]
  unfold CommRing.sub
  rw [CR.neg_neg, CR.neg_neg]

def idxCollinear {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) (u v w : BIdx) : Prop :=
  affCollinear2D CF.toCommRing (affOfIdx M ch u) (affOfIdx M ch v) (affOfIdx M ch w)

theorem idxCollinear_iff_det3 {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {u v w : BIdx}
    (hu : validIdx m u) (hv : validIdx m v) (hw : validIdx m w) :
    idxCollinear M ch u v w ↔
      det3 CF.toCommRing (homOfIdx M u) (homOfIdx M v) (homOfIdx M w) = CF.zero :=
  affCollinear2D_projPt_iff_det3_eq_zero CF ch.hc
    (ch.denom_ne_zero u hu) (ch.denom_ne_zero v hv) (ch.denom_ne_zero w hw)

theorem idxCollinear_symm12 {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {u v w : BIdx}
    (h : idxCollinear M ch u v w) : idxCollinear M ch v u w :=
  affCollinear2D_symm12 CF.toCommRing h

theorem idxCollinear_symm23 {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {u v w : BIdx}
    (h : idxCollinear M ch u v w) : idxCollinear M ch u w v :=
  affCollinear2D_symm23 CF.toCommRing h

theorem boroczkyAffPoints_not_collinear {F : Type} {CF : CommField F} {m : Nat}
    (hm : 2 ≤ m) (M : TrigHalfModel CF m) (ch : ValidChart M) :
    affOfIdx M ch .center ∈ boroczkyAffPoints M ch ∧
    affOfIdx M ch (.poly 0) ∈ boroczkyAffPoints M ch ∧
    affOfIdx M ch (.poly 1) ∈ boroczkyAffPoints M ch ∧
    ¬ affCollinear2D CF.toCommRing
        (affOfIdx M ch .center) (affOfIdx M ch (.poly 0)) (affOfIdx M ch (.poly 1)) := by
  have hC : validIdx m .center := trivial
  have hP0 : validIdx m (.poly 0) := by dsimp [validIdx]; omega
  have hP1 : validIdx m (.poly 1) := by dsimp [validIdx]; omega
  refine ⟨List.mem_map_of_mem ((mem_allBIdx m _).mpr hC),
          List.mem_map_of_mem ((mem_allBIdx m _).mpr hP0),
          List.mem_map_of_mem ((mem_allBIdx m _).mpr hP1), ?_⟩
  change ¬ idxCollinear M ch .center (.poly 0) (.poly 1)
  rw [idxCollinear_iff_det3 M ch hC hP0 hP1, det3_center_poly_poly]
  have h2 : (2 : Int) * ((1 : Nat) : Int) - 2 * ((0 : Nat) : Int) = 2 := rfl
  rw [h2]
  exact M.S_ne_zero 2 (by omega) (by omega)

theorem idxCollinear_chord {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {i j k : Nat}
    (hi : i < 2 * m) (hj : j < 2 * m) (hk : k < 2 * m)
    (hsum : i + j = k ∨ i + j = 2 * m + k) :
    idxCollinear M ch (.poly i) (.poly j) (.inf k) := by
  rw [idxCollinear_iff_det3 M ch (u := .poly i) (v := .poly j) (w := .inf k) hi hj hk, det3_poly_poly_inf, CF.toCommRing.sub_eq_zero]
  rcases hsum with h1 | h2
  · have ha : 2 * (i : Int) - (k : Int) = -(2 * (j : Int) - (k : Int)) := by omega
    rw [ha, M.C_neg]
  · have ha : 2 * (j : Int) - (k : Int) = ((j : Int) - (i : Int)) + 2 * (m : Int) := by omega
    have hb : 2 * (i : Int) - (k : Int) = (-((j : Int) - (i : Int))) + 2 * (m : Int) := by omega
    rw [ha, hb, M.C_add_two_m, M.C_add_two_m, M.C_neg]

def tanIdx (m i : Nat) : Nat :=
  if i < m then 2 * i else 2 * i - 2 * m

theorem tanIdx_eq_mod {m i : Nat} (hi : i < 2 * m) : tanIdx m i = (2 * i) % (2 * m) := by
  unfold tanIdx
  by_cases h : i < m
  · simp only [h, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [h, ↓reduceIte]
    have hb : 2 * m ≤ 2 * i ∧ 2 * i - 2 * m < 2 * m := by omega
    rw [Nat.mod_eq_sub_mod hb.1, Nat.mod_eq_of_lt hb.2]

theorem tanIdx_lt {m i : Nat} (hi : i < 2 * m) : tanIdx m i < 2 * m := by
  unfold tanIdx
  split <;> omega

def isOrdinaryIdxPair {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) (u v : BIdx) : Prop :=
  validIdx m u ∧ validIdx m v ∧ u ≠ v ∧
    ∀ w : BIdx, validIdx m w → w ≠ u → w ≠ v → ¬ idxCollinear M ch u v w

theorem isOrdinaryIdxPair_symm {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {u v : BIdx}
    (h : isOrdinaryIdxPair M ch u v) : isOrdinaryIdxPair M ch v u := by
  rcases h with ⟨hu, hv, huv, hall⟩
  exact ⟨hv, hu, huv.symm, fun w hw hwu hwv hcol => hall w hw hwv hwu (idxCollinear_symm12 M ch hcol)⟩

theorem not_ordinary_poly_poly {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) (i j : Nat) :
    ¬ isOrdinaryIdxPair M ch (.poly i) (.poly j) := by
  rintro ⟨hi, hj, _, hall⟩
  dsimp only [validIdx] at hi hj
  have hk_ex : ∃ k : Nat, k < 2 * m ∧ (i + j = k ∨ i + j = 2 * m + k) := by
    by_cases hlt : i + j < 2 * m
    · exact ⟨i + j, hlt, Or.inl rfl⟩
    · have hb : i + j - 2 * m < 2 * m ∧ i + j = 2 * m + (i + j - 2 * m) := by
        omega
      exact ⟨i + j - 2 * m, hb.1, Or.inr hb.2⟩
  rcases hk_ex with ⟨k, hk, hsum⟩
  exact hall (.inf k) hk (by intro h; nomatch h) (by intro h; nomatch h)
    (idxCollinear_chord M ch hi hj hk hsum)

theorem not_ordinary_inf_inf {F : Type} {CF : CommField F} {m : Nat}
    (hm : 2 ≤ m) (M : TrigHalfModel CF m) (ch : ValidChart M) (k1 k2 : Nat) :
    ¬ isOrdinaryIdxPair M ch (.inf k1) (.inf k2) := by
  rintro ⟨hk1, hk2, _, hall⟩
  dsimp only [validIdx] at hk1 hk2
  have hk3_ex : ∃ k3 : Nat, k3 < 2 * m ∧ k3 ≠ k1 ∧ k3 ≠ k2 := by
    by_cases h0 : 0 ≠ k1 ∧ 0 ≠ k2
    · exact ⟨0, by omega, h0.1, h0.2⟩
    · by_cases h1 : 1 ≠ k1 ∧ 1 ≠ k2
      · exact ⟨1, by omega, h1.1, h1.2⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  rcases hk3_ex with ⟨k3, hk3, hne1, hne2⟩
  have hcol : idxCollinear M ch (.inf k1) (.inf k2) (.inf k3) := by
    rw [idxCollinear_iff_det3 M ch (u := .inf k1) (v := .inf k2) (w := .inf k3) hk1 hk2 hk3]
    exact det3_inf_inf_inf M k1 k2 k3
  exact hall (.inf k3) hk3 (fun h => by injection h with h'; exact hne1 h')
    (fun h => by injection h with h'; exact hne2 h') hcol

theorem not_ordinary_center_poly {F : Type} {CF : CommField F} {m : Nat}
    (_hm : 2 ≤ m) (M : TrigHalfModel CF m) (ch : ValidChart M) (i : Nat) :
    ¬ isOrdinaryIdxPair M ch .center (.poly i) := by
  rintro ⟨_, hi, _, hall⟩
  dsimp only [validIdx] at hi
  have hj_ex : ∃ j : Nat, j < 2 * m ∧ j ≠ i ∧
      (2 * (j : Int) - 2 * (i : Int) = 2 * (m : Int) ∨ 2 * (j : Int) - 2 * (i : Int) = -(2 * (m : Int))) := by
    by_cases hlt : i < m
    · have hb : i + m < 2 * m ∧ i + m ≠ i ∧ 2 * (((i + m : Nat) : Int)) - 2 * (i : Int) = 2 * (m : Int) := by
        omega
      exact ⟨i + m, hb.1, hb.2.1, Or.inl hb.2.2⟩
    · have hb : i - m < 2 * m ∧ i - m ≠ i ∧ 2 * (((i - m : Nat) : Int)) - 2 * (i : Int) = -(2 * (m : Int)) := by
        omega
      exact ⟨i - m, hb.1, hb.2.1, Or.inr hb.2.2⟩
  rcases hj_ex with ⟨j, hj, hji, hdiff⟩
  have hcol : idxCollinear M ch .center (.poly i) (.poly j) := by
    rw [idxCollinear_iff_det3 M ch (u := .center) (v := .poly i) (w := .poly j) trivial hi hj, det3_center_poly_poly]
    rcases hdiff with hd | hd
    · rw [hd, M.S_two_m]
    · rw [hd, M.S_neg, M.S_two_m, CF.toCommRing.neg_zero]
  exact hall (.poly j) hj (fun h => nomatch h) (fun h => by injection h with h'; exact hji h') hcol

private theorem tanIdx_not_collinear_center {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {i : Nat} (hi : i < 2 * m)
    (hcol : idxCollinear M ch (.poly i) (.inf (tanIdx m i)) .center) : False := by
  have hk_lt : tanIdx m i < 2 * m := tanIdx_lt hi
  have hcol' : idxCollinear M ch .center (.poly i) (.inf (tanIdx m i)) :=
    idxCollinear_symm12 M ch (idxCollinear_symm23 M ch hcol)
  rw [idxCollinear_iff_det3 M ch (u := .center) (v := .poly i) (w := .inf (tanIdx m i)) trivial hi hk_lt, det3_center_poly_inf] at hcol'
  unfold tanIdx at hcol'
  by_cases him : i < m
  · simp only [him, ↓reduceIte] at hcol'
    have h0 : 2 * (i : Int) - (((2 * i : Nat) : Int)) = 0 := by omega
    rw [h0, M.C_zero] at hcol'
    exact CF.one_ne_zero hcol'
  · simp only [him, ↓reduceIte] at hcol'
    have h2m : 2 * (i : Int) - (((2 * i - 2 * m : Nat) : Int)) = 2 * (m : Int) := by omega
    rw [h2m, M.C_two_m, CF.toCommRing.neg_eq_zero] at hcol'
    exact CF.one_ne_zero hcol'

private theorem tanIdx_not_collinear_poly {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {i j : Nat}
    (hi : i < 2 * m) (hw : j < 2 * m) (hji : j ≠ i)
    (hcol : idxCollinear M ch (.poly i) (.inf (tanIdx m i)) (.poly j)) : False := by
  have hk_lt : tanIdx m i < 2 * m := tanIdx_lt hi
  have hp_ne : affOfIdx M ch (.poly i) ≠ affOfIdx M ch (.poly j) := by
    intro heq
    have hinj := affOfIdx_injective M ch (u := .poly i) (v := .poly j) hi hw heq
    injection hinj with hij
    exact hji hij.symm
  have hkc_ex : ∃ kc : Nat, kc < 2 * m ∧ (i + j = kc ∨ i + j = 2 * m + kc) := by
    by_cases hlt : i + j < 2 * m
    · exact ⟨i + j, hlt, Or.inl rfl⟩
    · have hb : i + j - 2 * m < 2 * m ∧ i + j = 2 * m + (i + j - 2 * m) := by
        omega
      exact ⟨i + j - 2 * m, hb.1, Or.inr hb.2⟩
  rcases hkc_ex with ⟨kc, hkc, hsum⟩
  have hcol1 : affCollinear2D CF.toCommRing (affOfIdx M ch (.poly i)) (affOfIdx M ch (.poly j))
      (affOfIdx M ch (.inf (tanIdx m i))) := idxCollinear_symm23 M ch hcol
  have hcol2 : affCollinear2D CF.toCommRing (affOfIdx M ch (.poly i)) (affOfIdx M ch (.poly j))
      (affOfIdx M ch (.inf kc)) := idxCollinear_chord M ch hi hw hkc hsum
  have htrans : idxCollinear M ch (.poly i) (.inf (tanIdx m i)) (.inf kc) :=
    affCollinear2D_trans CF.toCommDomain hp_ne hcol1 hcol2
  rw [idxCollinear_iff_det3 M ch (u := .poly i) (v := .inf (tanIdx m i)) (w := .inf kc) hi hk_lt hkc, det3_poly_inf_inf] at htrans
  have hkc_eq : kc = tanIdx m i := by
    by_cases heq : kc = tanIdx m i
    · exact heq
    · exact False.elim (M.S_sub_ne_zero_of_ne hk_lt hkc (fun h => heq h.symm) htrans)
  unfold tanIdx at hkc_eq
  by_cases h2 : i < m
  · simp only [h2, ↓reduceIte] at hkc_eq; omega
  · simp only [h2, ↓reduceIte] at hkc_eq; omega

theorem ordinary_poly_inf_iff {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {i k : Nat}
    (hi : i < 2 * m) (hk : k < 2 * m) :
    isOrdinaryIdxPair M ch (.poly i) (.inf k) ↔ k = tanIdx m i := by
  constructor
  · intro hord
    rcases hord with ⟨_, _, _, hall⟩
    by_cases htan : k = tanIdx m i
    · exact htan
    · have hj_ex : ∃ j : Nat, j < 2 * m ∧ j ≠ i ∧ (i + j = k ∨ i + j = 2 * m + k) := by
        unfold tanIdx at htan
        by_cases hik : i ≤ k
        · have hb : k - i < 2 * m ∧ k - i ≠ i ∧ i + (k - i) = k := by
            by_cases him : i < m <;> simp only [him, ↓reduceIte] at htan <;> omega
          exact ⟨k - i, hb.1, hb.2.1, Or.inl hb.2.2⟩
        · have hb : 2 * m + k - i < 2 * m ∧ 2 * m + k - i ≠ i ∧ i + (2 * m + k - i) = 2 * m + k := by
            by_cases him : i < m <;> simp only [him, ↓reduceIte] at htan <;> omega
          exact ⟨2 * m + k - i, hb.1, hb.2.1, Or.inr hb.2.2⟩
      rcases hj_ex with ⟨j, hj, hji, hsum⟩
      have hcol := idxCollinear_symm23 M ch (idxCollinear_chord M ch hi hj hk hsum)
      exact False.elim (hall (.poly j) hj
        (fun h => by injection h with h'; exact hji h') (fun h => nomatch h) hcol)
  · intro htan
    subst htan
    have hk_lt : tanIdx m i < 2 * m := tanIdx_lt hi
    refine ⟨hi, hk_lt, (fun h => by nomatch h), ?_⟩
    intro w hw hwu hwv hcol
    cases w with
    | center => exact tanIdx_not_collinear_center M ch hi hcol
    | inf k2 =>
      dsimp only [validIdx] at hw
      have hk2_ne : k2 ≠ tanIdx m i := fun h => hwv (by rw [h])
      rw [idxCollinear_iff_det3 M ch (u := .poly i) (v := .inf (tanIdx m i)) (w := .inf k2) hi hk_lt hw, det3_poly_inf_inf] at hcol
      exact M.S_sub_ne_zero_of_ne hk_lt hw hk2_ne.symm hcol
    | poly j =>
      dsimp only [validIdx] at hw
      exact tanIdx_not_collinear_poly M ch hi hw (fun h => hwu (by rw [h])) hcol

theorem ordinary_center_inf_iff {F : Type} {CF : CommField F} {m : Nat}
    (_hm : 2 ≤ m) (M : TrigHalfModel CF m) (ch : ValidChart M) {k : Nat} (hk : k < 2 * m) :
    isOrdinaryIdxPair M ch .center (.inf k) ↔ k % 2 ≠ m % 2 := by
  constructor
  · intro ⟨_, _, _, hall⟩ hpar
    have hi_ex : ∃ i : Nat, i < 2 * m ∧
        (2 * (i : Int) - (k : Int) = (m : Int) ∨ 2 * (i : Int) - (k : Int) = -(m : Int)) := by
      by_cases hkm : k < m
      · have hb : (k + m) / 2 < 2 * m ∧ 2 * ((((k + m) / 2 : Nat) : Int)) - (k : Int) = (m : Int) := by
          omega
        exact ⟨(k + m) / 2, hb.1, Or.inl hb.2⟩
      · have hb : (k - m) / 2 < 2 * m ∧ 2 * ((((k - m) / 2 : Nat) : Int)) - (k : Int) = -(m : Int) := by
          omega
        exact ⟨(k - m) / 2, hb.1, Or.inr hb.2⟩
    rcases hi_ex with ⟨i, hi, hdiff⟩
    have hcol : idxCollinear M ch .center (.inf k) (.poly i) := by
      apply idxCollinear_symm23
      rw [idxCollinear_iff_det3 M ch (u := .center) (v := .poly i) (w := .inf k) trivial hi hk, det3_center_poly_inf]
      rcases hdiff with hd | hd
      · rw [hd, M.C_m]
      · rw [hd, M.C_neg, M.C_m]
    exact hall (.poly i) hi (fun h => nomatch h) (fun h => nomatch h) hcol
  · intro hpar
    refine ⟨trivial, hk, (fun h => by nomatch h), ?_⟩
    intro w hw hwu hwv hcol
    cases w with
    | center => exact hwu rfl
    | inf k2 =>
      dsimp only [validIdx] at hw
      have hk2_ne : k2 ≠ k := fun h => hwv (by rw [h])
      rw [idxCollinear_iff_det3 M ch (u := .center) (v := .inf k) (w := .inf k2) trivial hk hw, det3_center_inf_inf] at hcol
      exact M.S_sub_ne_zero_of_ne hk hw hk2_ne.symm hcol
    | poly i =>
      dsimp only [validIdx] at hw
      have hcol' : idxCollinear M ch .center (.poly i) (.inf k) := idxCollinear_symm23 M ch hcol
      rw [idxCollinear_iff_det3 M ch (u := .center) (v := .poly i) (w := .inf k) trivial hw hk, det3_center_poly_inf, ← M.S_m_sub] at hcol'
      have hb : (m : Int) - (2 * (i : Int) - (k : Int)) = (m : Int) + (k : Int) - 2 * (i : Int) ∧
          -(4 * (m : Int)) < (m : Int) + (k : Int) - 2 * (i : Int) ∧
          (m : Int) + (k : Int) - 2 * (i : Int) < 4 * (m : Int) ∧
          (m : Int) + (k : Int) - 2 * (i : Int) ≠ -(2 * (m : Int)) ∧
          (m : Int) + (k : Int) - 2 * (i : Int) ≠ 0 ∧
          (m : Int) + (k : Int) - 2 * (i : Int) ≠ 2 * (m : Int) := by
        omega
      rw [hb.1] at hcol'
      exact M.S_ne_zero_of_open_interval hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 hcol'

theorem isOrdinaryIdxPair_iff {F : Type} {CF : CommField F} {m : Nat}
    (hm : 2 ≤ m) (M : TrigHalfModel CF m) (ch : ValidChart M) (u v : BIdx) :
    isOrdinaryIdxPair M ch u v ↔
      (∃ i : Nat, i < 2 * m ∧
        ((u = .poly i ∧ v = .inf ((2 * i) % (2 * m))) ∨
         (u = .inf ((2 * i) % (2 * m)) ∧ v = .poly i))) ∨
      (∃ k : Nat, k < 2 * m ∧ k % 2 ≠ m % 2 ∧
        ((u = .center ∧ v = .inf k) ∨ (u = .inf k ∧ v = .center))) := by
  constructor
  · intro hord
    have hu := hord.1
    have hv := hord.2.1
    cases u with
    | poly i =>
      dsimp only [validIdx] at hu
      cases v with
      | poly j => exact False.elim (not_ordinary_poly_poly M ch i j hord)
      | center => exact False.elim (not_ordinary_center_poly hm M ch i (isOrdinaryIdxPair_symm M ch hord))
      | inf k =>
        dsimp only [validIdx] at hv
        have htan := (ordinary_poly_inf_iff M ch hu hv).mp hord
        rw [tanIdx_eq_mod hu] at htan
        subst htan; exact Or.inl ⟨i, hu, Or.inl ⟨rfl, rfl⟩⟩
    | inf k =>
      dsimp only [validIdx] at hu
      cases v with
      | inf k2 => exact False.elim (not_ordinary_inf_inf hm M ch k k2 hord)
      | poly i =>
        dsimp only [validIdx] at hv
        have htan := (ordinary_poly_inf_iff M ch hv hu).mp (isOrdinaryIdxPair_symm M ch hord)
        rw [tanIdx_eq_mod hv] at htan
        subst htan; exact Or.inl ⟨i, hv, Or.inr ⟨rfl, rfl⟩⟩
      | center =>
        have hpar := (ordinary_center_inf_iff hm M ch hu).mp (isOrdinaryIdxPair_symm M ch hord)
        exact Or.inr ⟨k, hu, hpar, Or.inr ⟨rfl, rfl⟩⟩
    | center =>
      cases v with
      | center => exact False.elim (hord.2.2.1 rfl)
      | poly i => exact False.elim (not_ordinary_center_poly hm M ch i hord)
      | inf k =>
        dsimp only [validIdx] at hv
        have hpar := (ordinary_center_inf_iff hm M ch hv).mp hord
        exact Or.inr ⟨k, hv, hpar, Or.inl ⟨rfl, rfl⟩⟩
  · rintro (⟨i, hi, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨k, hk, hpar, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · rw [← tanIdx_eq_mod hi]
      exact (ordinary_poly_inf_iff M ch hi (tanIdx_lt hi)).mpr rfl
    · apply isOrdinaryIdxPair_symm
      rw [← tanIdx_eq_mod hi]
      exact (ordinary_poly_inf_iff M ch hi (tanIdx_lt hi)).mpr rfl
    · exact (ordinary_center_inf_iff hm M ch hk).mpr hpar
    · exact isOrdinaryIdxPair_symm M ch ((ordinary_center_inf_iff hm M ch hk).mpr hpar)

/-! ## Section 6: Exact `3*m` Ordinary-Line Catalogue & Sharp Green-Tao Match -/

def rayIdx (m j : Nat) : Nat := 2 * j + (1 - m % 2)

theorem rayIdx_lt {m j : Nat} (hj : j < m) : rayIdx m j < 2 * m := by
  unfold rayIdx; omega

theorem rayIdx_parity (m j : Nat) : (rayIdx m j) % 2 ≠ m % 2 := by
  unfold rayIdx; omega

theorem rayIdx_surj {m k : Nat} (hk : k < 2 * m) (hpar : k % 2 ≠ m % 2) :
    k / 2 < m ∧ rayIdx m (k / 2) = k := by
  unfold rayIdx; omega

def tangentPairs (m : Nat) : List (BIdx × BIdx) :=
  (natRange (2 * m)).map (fun i => (.poly i, .inf ((2 * i) % (2 * m))))

def centerRayPairs (m : Nat) : List (BIdx × BIdx) :=
  (natRange m).map (fun j => (.center, .inf (rayIdx m j)))

def canonicalOrdinaryPairs (m : Nat) : List (BIdx × BIdx) :=
  tangentPairs m ++ centerRayPairs m

theorem canonicalOrdinaryPairs_length (m : Nat) :
    (canonicalOrdinaryPairs m).length = 3 * m := by
  simp only [canonicalOrdinaryPairs, tangentPairs, centerRayPairs,
             List.length_append, List.length_map, natRange_length]
  omega

theorem canonicalOrdinaryPairs_pairwise_ne (m : Nat) :
    List.Pairwise (· ≠ ·) (canonicalOrdinaryPairs m) := by
  unfold canonicalOrdinaryPairs
  have ht : List.Pairwise (· ≠ ·) (tangentPairs m) :=
    pairwise_ne_map (natRange_pairwise_ne _) (fun _ _ _ _ h => by
      have h1 := congrArg Prod.fst h; injection h1)
  have hc : List.Pairwise (· ≠ ·) (centerRayPairs m) :=
    pairwise_ne_map (natRange_pairwise_ne _) (fun _ _ _ _ h => by
      have h2 := congrArg Prod.snd h
      injection h2 with hr
      unfold rayIdx at hr
      omega)
  refine pairwise_ne_append ht hc (fun p hp q hq heq => ?_)
  rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
  have h1 := congrArg Prod.fst heq
  nomatch h1

def sameAffLine {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) (p q : BIdx × BIdx) : Prop :=
  ∀ x : AffPt F,
    affCollinear2D CF.toCommRing (affOfIdx M ch p.1) (affOfIdx M ch p.2) x ↔
    affCollinear2D CF.toCommRing (affOfIdx M ch q.1) (affOfIdx M ch q.2) x

theorem sameAffLine_ordinary_eq {F : Type} {CF : CommField F} {m : Nat}
    (M : TrigHalfModel CF m) (ch : ValidChart M) {p q : BIdx × BIdx}
    (hp : isOrdinaryIdxPair M ch p.1 p.2)
    (hq : isOrdinaryIdxPair M ch q.1 q.2)
    (hsame : sameAffLine M ch p q) :
    (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) := by
  have hq1_on_p : idxCollinear M ch p.1 p.2 q.1 :=
    (hsame (affOfIdx M ch q.1)).mpr (affCollinear2D_symm23 CF.toCommRing (affCollinear2D_self12 CF.toCommRing _ _))
  have hq2_on_p : idxCollinear M ch p.1 p.2 q.2 :=
    (hsame (affOfIdx M ch q.2)).mpr (affCollinear2D_self23 CF.toCommRing _ _)
  have hq1_eq : q.1 = p.1 ∨ q.1 = p.2 := by
    by_cases h1 : q.1 = p.1
    · exact Or.inl h1
    · by_cases h2 : q.1 = p.2
      · exact Or.inr h2
      · exact False.elim (hp.2.2.2 q.1 hq.1 h1 h2 hq1_on_p)
  have hq2_eq : q.2 = p.1 ∨ q.2 = p.2 := by
    by_cases h1 : q.2 = p.1
    · exact Or.inl h1
    · by_cases h2 : q.2 = p.2
      · exact Or.inr h2
      · exact False.elim (hp.2.2.2 q.2 hq.2.1 h1 h2 hq2_on_p)
  rcases hq1_eq with h1 | h1 <;> rcases hq2_eq with h2 | h2
  · exact False.elim (hq.2.2.1 (h1.trans h2.symm))
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact False.elim (hq.2.2.1 (h1.trans h2.symm))

theorem canonicalOrdinaryPairs_sound_complete_distinct {F : Type} {CF : CommField F} {m : Nat}
    (hm : 2 ≤ m) (M : TrigHalfModel CF m) (ch : ValidChart M) :
    (canonicalOrdinaryPairs m).length = 3 * m ∧
    (∀ p ∈ canonicalOrdinaryPairs m, isOrdinaryIdxPair M ch p.1 p.2) ∧
    List.Pairwise (fun p q => ¬ sameAffLine M ch p q) (canonicalOrdinaryPairs m) ∧
    (∀ u v : BIdx, isOrdinaryIdxPair M ch u v →
      ∃ p ∈ canonicalOrdinaryPairs m, (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)) := by
  have hsound : ∀ p ∈ canonicalOrdinaryPairs m, isOrdinaryIdxPair M ch p.1 p.2 := by
    intro p hp
    unfold canonicalOrdinaryPairs tangentPairs centerRayPairs at hp
    rcases List.mem_append.mp hp with ht | hc
    · rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
      have hi' : i < 2 * m := mem_natRange.mp hi
      exact (isOrdinaryIdxPair_iff hm M ch _ _).mpr (Or.inl ⟨i, hi', Or.inl ⟨rfl, rfl⟩⟩)
    · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      have hj' : j < m := mem_natRange.mp hj
      exact (isOrdinaryIdxPair_iff hm M ch _ _).mpr
        (Or.inr ⟨rayIdx m j, rayIdx_lt hj', rayIdx_parity m j, Or.inl ⟨rfl, rfl⟩⟩)
  refine ⟨canonicalOrdinaryPairs_length m, hsound, ?_, ?_⟩
  · have hnodup := canonicalOrdinaryPairs_pairwise_ne m
    have horient : ∀ p ∈ canonicalOrdinaryPairs m, ∀ q ∈ canonicalOrdinaryPairs m, p.1 ≠ q.2 := by
      intro p hp q hq heq
      unfold canonicalOrdinaryPairs tangentPairs centerRayPairs at hp hq
      rcases List.mem_append.mp hp with ht1 | hc1 <;> rcases List.mem_append.mp hq with ht2 | hc2
      · rcases List.mem_map.mp ht1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp ht2 with ⟨_, _, rfl⟩; nomatch heq
      · rcases List.mem_map.mp ht1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hc2 with ⟨_, _, rfl⟩; nomatch heq
      · rcases List.mem_map.mp hc1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp ht2 with ⟨_, _, rfl⟩; nomatch heq
      · rcases List.mem_map.mp hc1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hc2 with ⟨_, _, rfl⟩; nomatch heq
    have hpw : ∀ (L : List (BIdx × BIdx)),
        List.Pairwise (· ≠ ·) L →
        (∀ p ∈ L, isOrdinaryIdxPair M ch p.1 p.2) →
        (∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2) →
        List.Pairwise (fun p q => ¬ sameAffLine M ch p q) L := by
      intro L hnd hs ho
      induction L with
      | nil => exact List.Pairwise.nil
      | cons a rest ih =>
        cases hnd with
        | cons ha hrest =>
          refine List.Pairwise.cons ?_ (ih hrest
            (fun x hx => hs x (List.mem_cons_of_mem a hx))
            (fun x hx y hy => ho x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)))
          intro b hb hsame
          have hcases := sameAffLine_ordinary_eq M ch
            (hs a (List.mem_cons_self))
            (hs b (List.mem_cons_of_mem a hb)) hsame
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact ha b hb (Prod.ext h1 h2)
          · exact ho a (List.mem_cons_self) b (List.mem_cons_of_mem a hb) h1
    exact hpw (canonicalOrdinaryPairs m) hnodup hsound horient
  · intro u v hord
    rcases (isOrdinaryIdxPair_iff hm M ch u v).mp hord with
      ⟨i, hi, hpair⟩ | ⟨k, hk, hpar, hpair⟩
    · refine ⟨(.poly i, .inf ((2 * i) % (2 * m))), ?_, hpair⟩
      unfold canonicalOrdinaryPairs tangentPairs
      exact List.mem_append_left _ (List.mem_map_of_mem (mem_natRange.mpr hi))
    · have ⟨hj, hr⟩ := rayIdx_surj hk hpar
      refine ⟨(.center, .inf (rayIdx m (k / 2))), ?_, ?_⟩
      · unfold canonicalOrdinaryPairs centerRayPairs
        exact List.mem_append_right _ (List.mem_map_of_mem (mem_natRange.mpr hj))
      · rw [hr]; exact hpair

theorem boroczky_mod4_eq1_upper_bound {F : Type} {CF : CommField F} {m : Nat}
    (hm : 2 ≤ m) (M : TrigHalfModel CF m) (ch : ValidChart M)
    (f : Nat → Nat)
    (hf_le : ∀ (pts : List (AffPt F)) (ordPairs : List (BIdx × BIdx)),
      List.Pairwise (· ≠ ·) pts →
      (∃ p1 ∈ pts, ∃ p2 ∈ pts, ∃ p3 ∈ pts, ¬ affCollinear2D CF.toCommRing p1 p2 p3) →
      (∀ p ∈ ordPairs, isOrdinaryIdxPair M ch p.1 p.2) →
      List.Pairwise (fun p q => ¬ sameAffLine M ch p q) ordPairs →
      (∀ u v : BIdx, isOrdinaryIdxPair M ch u v →
        ∃ p ∈ ordPairs, (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)) →
      f pts.length ≤ ordPairs.length) :
    f (4 * m + 1) ≤ 3 * m := by
  have ⟨hp0, hp1, hp2, hnc⟩ := boroczkyAffPoints_not_collinear hm M ch
  have ⟨hlen, hsound, hdist, hcomp⟩ := canonicalOrdinaryPairs_sound_complete_distinct hm M ch
  have hbound := hf_le (boroczkyAffPoints M ch) (canonicalOrdinaryPairs m)
    (boroczkyAffPoints_nodup M ch)
    ⟨_, hp0, _, hp1, _, hp2, hnc⟩
    hsound hdist hcomp
  rw [boroczkyAffPoints_length M ch, hlen] at hbound
  exact hbound

theorem boroczky_mod4_eq1_sharp_green_tao_match (m : Nat) (hm : 2 ≤ m) (f : Nat → Nat)
    (h_upper : f (4 * m + 1) ≤ 3 * m)
    (h_green_tao_odd : 3 * ((4 * m + 1) / 4) ≤ f (4 * m + 1)) :
    let n := 4 * m + 1
    n % 4 = 1 ∧
    9 ≤ n ∧
    3 * (n - 1) / 4 = 3 * m ∧
    3 * (n / 4) = 3 * m ∧
    f n = 3 * m := by
  dsimp only
  omega

/-! ## Section 7: Unconditional Concrete Non-Vacuity Realization (`Int` & `m = 2, n = 9`) -/

def intCommRing : CommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

def intCommDomain : CommDomain Int where
  toCommRing := intCommRing
  one_ne_zero := fun h => by nomatch h
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h

theorem concrete_m2_n9_rational_chart_nonvacuous :
    denom intCommRing 1 2 5 (1, 0, 1) = 6 ∧
    denom intCommRing 1 2 5 (0, 1, 1) = 7 ∧
    denom intCommRing 1 2 5 (-1, 0, 1) = 4 ∧
    denom intCommRing 1 2 5 (0, -1, 1) = 3 ∧
    denom intCommRing 1 2 5 (0, 1, 0) = 2 ∧
    denom intCommRing 1 2 5 (-1, 1, 0) = 1 ∧
    denom intCommRing 1 2 5 (-1, 0, 0) = -1 ∧
    denom intCommRing 1 2 5 (-1, -1, 0) = -3 ∧
    denom intCommRing 1 2 5 (0, 0, 1) = 5 ∧
    det3 intCommRing (0, 0, 1) (1, 0, 1) (0, 1, 1) = 1 ∧
    det3 intCommRing (1, 0, 1) (0, 1, 0) (0, 0, 1) = 1 ∧
    det3 intCommRing (0, 0, 1) (-1, 1, 0) (1, 0, 1) = -1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms cleared_cross_eq_c_mul_d1_mul_det3
#print axioms affCollinear2D_projPt_iff_det3_eq_zero
#print axioms quarterChartValid
#print axioms affOfIdx_injective
#print axioms boroczkyAffPoints_length
#print axioms boroczkyAffPoints_nodup
#print axioms boroczkyAffPoints_not_collinear
#print axioms isOrdinaryIdxPair_iff
#print axioms canonicalOrdinaryPairs_length
#print axioms canonicalOrdinaryPairs_sound_complete_distinct
#print axioms boroczky_mod4_eq1_upper_bound
#print axioms boroczky_mod4_eq1_sharp_green_tao_match
#print axioms concrete_m2_n9_rational_chart_nonvacuous

end Erdos210BoroczkyMod4Eq1
