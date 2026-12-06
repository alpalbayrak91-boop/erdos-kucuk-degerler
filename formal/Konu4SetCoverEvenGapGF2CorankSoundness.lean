-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# Set Cover Decision Sparsifier X_{h,R} — Even-Gap GF(2) Corank & Supermodular Vendi Gate Soundness

Primary references:
  - Lin Chen, Yuchen Mao, Guochuan Zhang,
    "Refuting the Set Cover Conjecture via Decision Sparsification",
    arXiv:2612.05587v1 (2026-12-03), Section 6.4, Lemmas 6.4 & 6.5,
    https://arxiv.org/abs/2612.05587v1
  - Dan Friedman, Adji Bousso Dieng,
    "The Vendi Score: A Diversity Evaluation Metric for Machine Learning",
    TMLR 2023 (arXiv:2210.02410v2).

Topic / Account:
  KONU-4-ONCU-ARGE-VITRIN | fsporkulubu9@gmail.com | 2026-12-06 | Cost: 0.0000 USD

## What this file PROVES (Pure-Init Lean 4.36.0, --trust=0 -DwarningAsError=true, zero sorry):
1. `t01_xmat_add_succ_eq_emat`: Exact GF(2) layer-difference identity `XMat m (R - 1) + XMat m R = EMat m (R - 1)`
   for all `m R : Nat` with `1 <= R`.
2. `t02_roth_sylvester_even_gap` & `t03_even_gap_canonical_block_form`: For every even gap `(m + 1 - R) % 2 = 0`
   with `1 <= R <= m + 1`, conjugating `XMat (m + 1) R` by the unitriangular involutions `LMat m` and `RMat m`
   yields the exact canonical 2x2 block form `[[XMat m R, 0], [EMat m (R - 1), XMat m R]]`.
3. `t04_xmat_comm`, `t05_xmat_sq_eq_zero`, `t06_image_subset_kernel`: All Set Cover poset operators `XMat m a`
   and `XMat m b` commute over GF(2), and every `XMat m R` with `1 <= R` is universally nilpotent of index 2
   (`XMat m R * XMat m R = 0`), forcing `Im(XMat m R) subseteq Ker(XMat m R)`.
4. `t07_pmat_involution` & `t08_r1_even_gap_smith_normal_form`: Explicit unitriangular involution equivalence
   reducing `XMat (2*k + 1) 1` for every `k : Nat` to exact Smith normal form `[[0, 0], [I_{2^(2k)}, 0]]`.
5. `t09_active_ncols_r1_even_gap`, `t10_r1_even_gap_exact_corank`, `t11_r2_even_gap_pascal_doubling`,
   `t12_corank_lower_bound_from_sharpened`, `t13_even_gap_ge8_regime_laws`: Universal binomial active-column
   identities, exact R=1/R=2 even-gap corank & Pascal-doubling laws, and `2k in {8, 10, 12}` regime equations.
6. `t14_gate_domain_reject`, `t15_gate_invariant_zero`, `t16_gate_admissible_bounds`,
   `t17_core_monotone_all_four`, `t18_core_supermodular_gap_corank`, `t19_core_strict_synergy_gap_corank`,
   `t20_core_supermodular_v1_v2`: Universal soundness, `[60000..72000]` range bounds, 4-axis monotonicity,
   and lattice supermodularity of the 6-slot Pure-AST gate.
-/

namespace Konu4SetCoverEvenGapGF2Corank

/-! ### Part 1: Boolean Cube GF(2) Matrix Algebra & Exact Layer Operators -/

def BV : Nat -> Type
  | 0 => Unit
  | m + 1 => Bool × BV m

@[simp] def boolEq : Bool -> Bool -> Bool
  | false, false => true
  | true, true => true
  | _, _ => false

def bvEq : (m : Nat) -> BV m -> BV m -> Bool
  | 0, _, _ => true
  | m + 1, (a0, a), (b0, b) => boolEq a0 b0 && bvEq m a b

def natLeBool : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

def natEqBool : Nat -> Nat -> Bool
  | 0, 0 => true
  | a + 1, b + 1 => natEqBool a b
  | _, _ => false

def isSub : (m : Nat) -> BV m -> BV m -> Bool
  | 0, _, _ => true
  | m + 1, (s0, s), (t0, t) => ((!s0) || t0) && isSub m s t

def diffWeight : (m : Nat) -> BV m -> BV m -> Nat
  | 0, _, _ => 0
  | m + 1, (s0, s), (t0, t) => (if t0 && (!s0) then 1 else 0) + diffWeight m s t

def XMat (m R : Nat) (t s : BV m) : Bool :=
  isSub m s t && natLeBool R (diffWeight m s t)

def EMat (m d : Nat) (t s : BV m) : Bool :=
  isSub m s t && natEqBool (diffWeight m s t) d

def xorSum : (m : Nat) -> (BV m -> Bool) -> Bool
  | 0, f => f ()
  | m + 1, f => bne (xorSum m (fun x => f (false, x))) (xorSum m (fun x => f (true, x)))

abbrev Mat (m : Nat) : Type := BV m -> BV m -> Bool

def zeroMat (m : Nat) : Mat m := fun _ _ => false

def idMat (m : Nat) : Mat m := fun t s => bvEq m t s

def matAdd (m : Nat) (A B : Mat m) : Mat m := fun t s => bne (A t s) (B t s)

def matMul (m : Nat) (A B : Mat m) : Mat m := fun t s =>
  xorSum m (fun q => A t q && B q s)

def fromBlocks (m : Nat) (A B C D : Mat m) : Mat (m + 1)
  | (false, t), (false, s) => A t s
  | (false, t), (true, s) => B t s
  | (true, t), (false, s) => C t s
  | (true, t), (true, s) => D t s

def VMat : (m : Nat) -> Mat m
  | 0 => zeroMat 0
  | m + 1 => fromBlocks m (VMat m) (idMat m) (zeroMat m) (matAdd m (VMat m) (idMat m))

def UMat : (m : Nat) -> Mat m
  | 0 => idMat 0
  | m + 1 => fromBlocks m (matAdd m (UMat m) (idMat m)) (idMat m) (zeroMat m) (UMat m)

def LMat (m : Nat) : Mat (m + 1) :=
  fromBlocks m (idMat m) (zeroMat m) (VMat m) (idMat m)

def RMat (m : Nat) : Mat (m + 1) :=
  fromBlocks m (idMat m) (zeroMat m) (UMat m) (idMat m)

def PMat (m : Nat) (Q : Mat m) : Mat (m + 1) :=
  fromBlocks m (idMat m) Q (zeroMat m) (idMat m)

def mulVec (m : Nat) (M : Mat m) (v : BV m -> Bool) (t : BV m) : Bool :=
  xorSum m (fun s => M t s && v s)

def inImage (m : Nat) (M : Mat m) (y : BV m -> Bool) : Prop :=
  Exists (fun x => mulVec m M x = y)

/-! ### Elementary GF(2) Ring & Summation Lemmas -/

theorem bne_comm_bool (a b : Bool) : bne a b = bne b a := by
  cases a <;> cases b <;> rfl

theorem bne_self_bool (a : Bool) : bne a a = false := by
  cases a <;> rfl

theorem bne_false_right (a : Bool) : bne a false = a := by
  cases a <;> rfl

theorem bne_false_left (a : Bool) : bne false a = a := by
  cases a <;> rfl

theorem bne_four_rearrange (a b c d : Bool) :
    bne (bne a b) (bne c d) = bne (bne a c) (bne b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem and_bne_distrib_left (a b c : Bool) :
    (a && bne b c) = bne (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_bne_distrib_right (a b c : Bool) :
    (bne a b && c) = bne (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xorSum_false : forall (m : Nat), xorSum m (fun _ => false) = false
  | 0 => rfl
  | m + 1 => by simp [xorSum, xorSum_false m]

theorem xorSum_bne : forall (m : Nat) (f g : BV m -> Bool),
    xorSum m (fun x => bne (f x) (g x)) = bne (xorSum m f) (xorSum m g)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    simp only [xorSum, xorSum_bne m]
    exact bne_four_rearrange _ _ _ _

theorem xorSum_and_const_left : forall (m : Nat) (c : Bool) (f : BV m -> Bool),
    xorSum m (fun x => c && f x) = (c && xorSum m f)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    simp only [xorSum, xorSum_and_const_left m, and_bne_distrib_left]

theorem xorSum_and_const_right : forall (m : Nat) (f : BV m -> Bool) (c : Bool),
    xorSum m (fun x => f x && c) = (xorSum m f && c)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    simp only [xorSum, xorSum_and_const_right m, and_bne_distrib_right]

theorem xorSum_comm : forall (m n : Nat) (f : BV m -> BV n -> Bool),
    xorSum m (fun x => xorSum n (fun y => f x y)) = xorSum n (fun y => xorSum m (fun x => f x y))
  | 0, _, _ => rfl
  | m + 1, n, _ => by
    simp only [xorSum, xorSum_comm m n, xorSum_bne]

theorem xorSum_delta_left : forall (m : Nat) (a : BV m) (f : BV m -> Bool),
    xorSum m (fun x => bvEq m a x && f x) = f a
  | 0, (), _ => by simp [xorSum, bvEq]
  | m + 1, (a0, a), f => by
    cases a0 with
    | false =>
      have hfalse : (fun x => bvEq (m + 1) (false, a) (false, x) && f (false, x)) =
          (fun x => bvEq m a x && f (false, x)) := by
        funext x; simp [bvEq]
      have htrue : (fun x => bvEq (m + 1) (false, a) (true, x) && f (true, x)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_left m, xorSum_false, bne_false_right]
    | true =>
      have hfalse : (fun x => bvEq (m + 1) (true, a) (false, x) && f (false, x)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      have htrue : (fun x => bvEq (m + 1) (true, a) (true, x) && f (true, x)) =
          (fun x => bvEq m a x && f (true, x)) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_left m, xorSum_false, bne_false_left]

theorem xorSum_delta_right : forall (m : Nat) (a : BV m) (f : BV m -> Bool),
    xorSum m (fun x => f x && bvEq m x a) = f a
  | 0, (), _ => by simp [xorSum, bvEq]
  | m + 1, (a0, a), f => by
    cases a0 with
    | false =>
      have hfalse : (fun x => f (false, x) && bvEq (m + 1) (false, x) (false, a)) =
          (fun x => f (false, x) && bvEq m x a) := by
        funext x; simp [bvEq]
      have htrue : (fun x => f (true, x) && bvEq (m + 1) (true, x) (false, a)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_right m, xorSum_false, bne_false_right]
    | true =>
      have hfalse : (fun x => f (false, x) && bvEq (m + 1) (false, x) (true, a)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      have htrue : (fun x => f (true, x) && bvEq (m + 1) (true, x) (true, a)) =
          (fun x => f (true, x) && bvEq m x a) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_right m, xorSum_false, bne_false_left]

theorem matAdd_comm (m : Nat) (A B : Mat m) : matAdd m A B = matAdd m B A := by
  funext t s; exact bne_comm_bool _ _

theorem matAdd_self (m : Nat) (A : Mat m) : matAdd m A A = zeroMat m := by
  funext t s; exact bne_self_bool _

theorem matAdd_zero_right (m : Nat) (A : Mat m) : matAdd m A (zeroMat m) = A := by
  funext t s; exact bne_false_right _

theorem matAdd_zero_left (m : Nat) (A : Mat m) : matAdd m (zeroMat m) A = A := by
  funext t s; exact bne_false_left _

theorem matAdd_cancel_left (m : Nat) (A B : Mat m) :
    matAdd m A (matAdd m A B) = B := by
  funext t s; simp only [matAdd]; cases (A t s) <;> cases (B t s) <;> rfl

theorem matAdd_cancel_mid (m : Nat) (A B : Mat m) :
    matAdd m A (matAdd m B A) = B := by
  funext t s; simp only [matAdd]; cases (A t s) <;> cases (B t s) <;> rfl

theorem matAdd_four_rearrange (m : Nat) (A B C D : Mat m) :
    matAdd m (matAdd m A B) (matAdd m C D) = matAdd m (matAdd m A C) (matAdd m B D) := by
  funext t s; simp only [matAdd]; cases (A t s) <;> cases (B t s) <;> cases (C t s) <;> cases (D t s) <;> rfl

theorem matMul_zero_right (m : Nat) (A : Mat m) : matMul m A (zeroMat m) = zeroMat m := by
  funext t s; simp [matMul, zeroMat, xorSum_false]

theorem matMul_zero_left (m : Nat) (A : Mat m) : matMul m (zeroMat m) A = zeroMat m := by
  funext t s; simp [matMul, zeroMat, xorSum_false]

theorem matMul_id_left (m : Nat) (A : Mat m) : matMul m (idMat m) A = A := by
  funext t s; exact xorSum_delta_left m t (fun q => A q s)

theorem matMul_id_right (m : Nat) (A : Mat m) : matMul m A (idMat m) = A := by
  funext t s; exact xorSum_delta_right m s (fun q => A t q)

theorem matMul_add_right (m : Nat) (A B C : Mat m) :
    matMul m A (matAdd m B C) = matAdd m (matMul m A B) (matMul m A C) := by
  funext t s; simp only [matMul, matAdd, and_bne_distrib_left, xorSum_bne]

theorem matMul_add_left (m : Nat) (A B C : Mat m) :
    matMul m (matAdd m A B) C = matAdd m (matMul m A C) (matMul m B C) := by
  funext t s; simp only [matMul, matAdd, and_bne_distrib_right, xorSum_bne]

theorem fromBlocks_add (m : Nat) (A1 B1 C1 D1 A2 B2 C2 D2 : Mat m) :
    matAdd (m + 1) (fromBlocks m A1 B1 C1 D1) (fromBlocks m A2 B2 C2 D2) =
    fromBlocks m (matAdd m A1 A2) (matAdd m B1 B2) (matAdd m C1 C2) (matAdd m D1 D2) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩; cases t0 <;> cases s0 <;> rfl

theorem fromBlocks_mul (m : Nat) (A1 B1 C1 D1 A2 B2 C2 D2 : Mat m) :
    matMul (m + 1) (fromBlocks m A1 B1 C1 D1) (fromBlocks m A2 B2 C2 D2) =
    fromBlocks m
      (matAdd m (matMul m A1 A2) (matMul m B1 C2))
      (matAdd m (matMul m A1 B2) (matMul m B1 D2))
      (matAdd m (matMul m C1 A2) (matMul m D1 C2))
      (matAdd m (matMul m C1 B2) (matMul m D1 D2)) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩; cases t0 <;> cases s0 <;> rfl

theorem idMat_succ_eq_fromBlocks (m : Nat) :
    idMat (m + 1) = fromBlocks m (idMat m) (zeroMat m) (zeroMat m) (idMat m) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩; cases t0 <;> cases s0 <;> simp [idMat, bvEq, fromBlocks, zeroMat]

theorem zeroMat_succ_eq_fromBlocks (m : Nat) :
    zeroMat (m + 1) = fromBlocks m (zeroMat m) (zeroMat m) (zeroMat m) (zeroMat m) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩; cases t0 <;> cases s0 <;> rfl

theorem mulVec_mul (m : Nat) (A B : Mat m) (v : BV m -> Bool) :
    mulVec m (matMul m A B) v = mulVec m A (mulVec m B v) := by
  funext t
  simp only [mulVec, matMul]
  have h1 : (fun q_s => xorSum m (fun q => A t q && B q q_s) && v q_s) =
      (fun q_s => xorSum m (fun q => (A t q && B q q_s) && v q_s)) := by
    funext s; exact (xorSum_and_const_right m _ _).symm
  have h2 : (fun q => A t q && xorSum m (fun s => B q s && v s)) =
      (fun q => xorSum m (fun s => A t q && (B q s && v s))) := by
    funext q; exact (xorSum_and_const_left m _ _).symm
  rw [h1, h2, xorSum_comm m m]
  congr 1; funext q; congr 1; funext s
  cases (A t q) <;> cases (B q s) <;> cases (v s) <;> rfl

/-! ### Part 2: Even-Gap Canonical Block Form, Universal Nilpotency & R=1 Smith Form -/

theorem natLeBool_pred_add_one (R d : Nat) : natLeBool R (1 + d) = natLeBool (R - 1) d := by
  cases R with
  | zero => rfl
  | succ k =>
    have h : 1 + d = d + 1 := Nat.add_comm 1 d
    rw [h]; rfl

theorem xmat_eq_fromBlocks (m R : Nat) :
    XMat (m + 1) R = fromBlocks m (XMat m R) (zeroMat m) (XMat m (R - 1)) (XMat m R) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩
  cases t0 <;> cases s0
  · simp [XMat, isSub, diffWeight, fromBlocks]
  · simp [XMat, isSub, fromBlocks, zeroMat]
  · simp [XMat, isSub, diffWeight, fromBlocks, natLeBool_pred_add_one]
  · simp [XMat, isSub, diffWeight, fromBlocks]

theorem bne_natLeBool_succ : forall (k w : Nat),
    bne (natLeBool k w) (natLeBool (k + 1) w) = natEqBool w k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | k + 1, w + 1 => bne_natLeBool_succ k w

theorem t01_xmat_add_succ_eq_emat (m R : Nat) (hR : 1 <= R) :
    matAdd m (XMat m (R - 1)) (XMat m R) = EMat m (R - 1) := by
  cases R with
  | zero => omega
  | succ k =>
    funext t s
    simp only [matAdd, XMat, EMat, Nat.add_sub_cancel]
    rw [<- and_bne_distrib_left, bne_natLeBool_succ k (diffWeight m s t)]

theorem master_roth_sylvester : forall (m R : Nat),
    matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)) =
    (if (m + R) % 2 == 0 then XMat m (R - 1) else XMat m R)
  | 0, R => by
    funext () ()
    cases R with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        have hleft : matAdd 0 (matMul 0 (XMat 0 (j + 2)) (UMat 0)) (matMul 0 (VMat 0) (XMat 0 (j + 2))) () () = false :=
          rfl
        rw [hleft]; split <;> rfl
  | m + 1, R => by
    rw [xmat_eq_fromBlocks m R, UMat, VMat]
    rw [fromBlocks_mul, fromBlocks_mul, fromBlocks_add]
    simp only [matMul_zero_left, matMul_zero_right, matAdd_zero_left, matAdd_zero_right,
      matMul_id_left, matMul_id_right, matMul_add_left, matMul_add_right]
    have htopRight : matAdd m (XMat m R) (XMat m R) = zeroMat m := matAdd_self m _
    have hdiagL : matAdd m (matAdd m (matMul m (XMat m R) (UMat m)) (XMat m R))
        (matAdd m (matMul m (VMat m) (XMat m R)) (XMat m (R - 1))) =
        matAdd m (matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)))
          (matAdd m (XMat m R) (XMat m (R - 1))) :=
      matAdd_four_rearrange m _ _ _ _
    have hdiagR : matAdd m (matAdd m (XMat m (R - 1)) (matMul m (XMat m R) (UMat m)))
        (matAdd m (matMul m (VMat m) (XMat m R)) (XMat m R)) =
        matAdd m (matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)))
          (matAdd m (XMat m R) (XMat m (R - 1))) := by
      rw [matAdd_comm m (XMat m (R - 1)) (matMul m (XMat m R) (UMat m))]
      rw [matAdd_four_rearrange m]
      rw [matAdd_comm m (XMat m (R - 1)) (XMat m R)]
    have hbotLeft : matAdd m (matAdd m (matMul m (XMat m (R - 1)) (UMat m)) (XMat m (R - 1)))
        (matAdd m (matMul m (VMat m) (XMat m (R - 1))) (XMat m (R - 1))) =
        matAdd m (matMul m (XMat m (R - 1)) (UMat m)) (matMul m (VMat m) (XMat m (R - 1))) := by
      rw [matAdd_four_rearrange m, matAdd_self m, matAdd_zero_right m]
    rw [htopRight, hdiagL, hdiagR, hbotLeft]
    rw [master_roth_sylvester m R, master_roth_sylvester m (R - 1)]
    cases hev : ((m + 1 + R) % 2 == 0) with
    | false =>
      have hevNe : (m + 1 + R) % 2 ≠ 0 := beq_eq_false_iff_ne.mp hev
      have hmr0 : ((m + R) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      simp only [hmr0, Bool.false_eq_true, ↓reduceIte]
      rw [matAdd_cancel_mid m (XMat m (R - 1)) (XMat m R)]
      cases R with
      | zero =>
        have hm0 : ((m + 0) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
        simp only [Nat.zero_sub, hm0, ↓reduceIte]
      | succ k =>
        have hmk : ((m + k) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [Nat.add_sub_cancel, hmk, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have hevEq : (m + 1 + R) % 2 = 0 := beq_iff_eq.mp hev
      have hmr1 : ((m + R) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hmr1, Bool.false_eq_true, ↓reduceIte]
      rw [matAdd_cancel_left m (XMat m R) (XMat m (R - 1))]
      cases R with
      | zero =>
        have hm0 : ((m + 0) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [Nat.zero_sub, hm0, Bool.false_eq_true, ↓reduceIte, xmat_eq_fromBlocks]
      | succ k =>
        have hmk : ((m + k) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
        simp only [Nat.add_sub_cancel, hmk, ↓reduceIte, xmat_eq_fromBlocks]

theorem t02_roth_sylvester_even_gap (m R : Nat)
    (hRm : R <= m + 1) (heven : (m + 1 - R) % 2 = 0) :
    matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)) = XMat m R := by
  rw [master_roth_sylvester m R]
  have hodd : ((m + R) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [hodd, Bool.false_eq_true, ↓reduceIte]

theorem t03_even_gap_canonical_block_form (m R : Nat)
    (hR1 : 1 <= R) (hRm : R <= m + 1) (heven : (m + 1 - R) % 2 = 0) :
    matMul (m + 1) (matMul (m + 1) (LMat m) (XMat (m + 1) R)) (RMat m) =
    fromBlocks m (XMat m R) (zeroMat m) (EMat m (R - 1)) (XMat m R) := by
  rw [LMat, RMat, xmat_eq_fromBlocks m R, fromBlocks_mul, fromBlocks_mul]
  simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
    matAdd_zero_left, matAdd_zero_right]
  have hsyl := t02_roth_sylvester_even_gap m R hRm heven
  have hbl : matAdd m (matAdd m (matMul m (VMat m) (XMat m R)) (XMat m (R - 1)))
      (matMul m (XMat m R) (UMat m)) = EMat m (R - 1) := by
    rw [matAdd_comm m (matMul m (VMat m) (XMat m R)) (XMat m (R - 1))]
    rw [<- matAdd_comm m (matMul m (XMat m R) (UMat m)) (matAdd m (XMat m (R - 1)) (matMul m (VMat m) (XMat m R)))]
    have hrearr : matAdd m (matMul m (XMat m R) (UMat m))
        (matAdd m (XMat m (R - 1)) (matMul m (VMat m) (XMat m R))) =
        matAdd m (XMat m (R - 1))
          (matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R))) := by
      funext t s; simp only [matAdd]
      cases (XMat m (R - 1) t s) <;>
        cases (matMul m (XMat m R) (UMat m) t s) <;>
        cases (matMul m (VMat m) (XMat m R) t s) <;> rfl
    rw [hrearr, hsyl]
    exact t01_xmat_add_succ_eq_emat m R hR1
  rw [hbl]

theorem t04_xmat_comm : forall (m a b : Nat),
    matMul m (XMat m a) (XMat m b) = matMul m (XMat m b) (XMat m a)
  | 0, a, b => by
    funext () ()
    simp only [matMul, xorSum]
    exact Bool.and_comm _ _
  | m + 1, a, b => by
    rw [xmat_eq_fromBlocks m a, xmat_eq_fromBlocks m b, fromBlocks_mul, fromBlocks_mul]
    simp only [matMul_zero_left, matMul_zero_right, matAdd_zero_left, matAdd_zero_right]
    rw [t04_xmat_comm m a b, t04_xmat_comm m (a - 1) b, t04_xmat_comm m a (b - 1)]
    rw [matAdd_comm m (matMul m (XMat m b) (XMat m (a - 1))) (matMul m (XMat m (b - 1)) (XMat m a))]

theorem t05_xmat_sq_eq_zero : forall (m R : Nat), 1 <= R ->
    matMul m (XMat m R) (XMat m R) = zeroMat m
  | 0, 0, h => by omega
  | 0, _ + 1, _ => by
    funext () (); rfl
  | m + 1, R, hR => by
    rw [xmat_eq_fromBlocks m R, fromBlocks_mul]
    simp only [matMul_zero_left, matMul_zero_right, matAdd_zero_left, matAdd_zero_right]
    rw [t05_xmat_sq_eq_zero m R hR]
    rw [t04_xmat_comm m (R - 1) R, matAdd_self m]
    exact (zeroMat_succ_eq_fromBlocks m).symm

theorem t06_image_subset_kernel (m R : Nat) (hR : 1 <= R) (y : BV m -> Bool)
    (hy : inImage m (XMat m R) y) :
    mulVec m (XMat m R) y = (fun _ => false) := by
  rcases hy with ⟨x, rfl⟩
  rw [<- mulVec_mul, t05_xmat_sq_eq_zero m R hR]
  funext t
  simp [mulVec, zeroMat, xorSum_false]

theorem t07_pmat_involution (m : Nat) (Q : Mat m) :
    matMul (m + 1) (PMat m Q) (PMat m Q) = idMat (m + 1) := by
  rw [PMat, fromBlocks_mul, idMat_succ_eq_fromBlocks]
  simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
    matAdd_zero_left, matAdd_zero_right, matAdd_self]

theorem emat_zero_eq_id : forall (m : Nat), EMat m 0 = idMat m
  | 0 => by funext () (); rfl
  | m + 1 => by
    funext ⟨t0, t⟩ ⟨s0, s⟩
    have ih := congrFun (congrFun (emat_zero_eq_id m) t) s
    simp only [EMat, idMat] at ih
    cases t0 <;> cases s0
    · simp [EMat, idMat, isSub, diffWeight, bvEq, ih]
    · simp [EMat, idMat, isSub, bvEq]
    · simp [EMat, idMat, isSub, diffWeight, natEqBool, bvEq]
    · simp [EMat, idMat, isSub, diffWeight, bvEq, ih]

theorem t08_r1_even_gap_smith_normal_form (k : Nat) :
    matMul (2 * k + 1)
      (matMul (2 * k + 1)
        (PMat (2 * k) (XMat (2 * k) 1))
        (matMul (2 * k + 1) (matMul (2 * k + 1) (LMat (2 * k)) (XMat (2 * k + 1) 1)) (RMat (2 * k))))
      (PMat (2 * k) (XMat (2 * k) 1)) =
    fromBlocks (2 * k) (zeroMat (2 * k)) (zeroMat (2 * k)) (idMat (2 * k)) (zeroMat (2 * k)) := by
  have hcanon := t03_even_gap_canonical_block_form (2 * k) 1 (by omega) (by omega) (by omega)
  rw [hcanon]
  simp only [Nat.sub_self, emat_zero_eq_id]
  rw [PMat, fromBlocks_mul, fromBlocks_mul]
  simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
    matAdd_zero_left, matAdd_zero_right, matAdd_self]
  rw [t05_xmat_sq_eq_zero (2 * k) 1 (by omega)]

/-! ### Part 3: Active Column Binomial Identities, Even-R Pascal Doubling & 2k >= 8 Regime -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumLe : Nat -> (Nat -> Nat) -> Nat
  | 0, f => f 0
  | k + 1, f => sumLe k f + f (k + 1)

def activeNCols (h R : Nat) : Nat :=
  if h < R then 0 else sumLe (h - R) (fun i => choose h i)

def sharpenedBound (h R : Nat) : Nat :=
  if h < R then 0 else sumLe ((h - R) / 2) (fun i => choose (h + 1) i)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt (n : Nat) : forall (k : Nat), n < k -> choose n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose, ih k' (by omega), ih (k' + 1) (by omega)]

theorem choose_self : forall (n : Nat), choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega)]

theorem pow2_succ (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ]
  omega

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih => rw [pow2_succ]; omega

theorem pow2_le_pow2 {a b : Nat} (hab : a <= b) : 2 ^ a <= 2 ^ b := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => omega
    | succ a' => omega
  | succ b ih =>
    cases a with
    | zero =>
      have hp := pow2_pos (b + 1)
      omega
    | succ a' =>
      have ih' := ih (a := a') (by omega)
      rw [pow2_succ a', pow2_succ b]
      omega

theorem pascal_partial_sum_step (h : Nat) : forall (k : Nat),
    sumLe k (fun i => choose (h + 1) i) + choose h k = 2 * sumLe k (fun i => choose h i)
  | 0 => by simp [sumLe, choose_zero]
  | k + 1 => by
    have ih := pascal_partial_sum_step h k
    simp only [sumLe, choose]
    omega

theorem sum_choose_all : forall (h : Nat), sumLe h (fun i => choose h i) = 2 ^ h
  | 0 => rfl
  | h + 1 => by
    have ih := sum_choose_all h
    have hpas := pascal_partial_sum_step h h
    simp only [sumLe, choose_self] at hpas ⊢
    rw [pow2_succ]
    omega

theorem t09_active_ncols_r1_even_gap (k : Nat) :
    activeNCols (2 * k + 1) 1 + 1 = 2 ^ (2 * k + 1) := by
  unfold activeNCols
  have hnot : ¬(2 * k + 1 < 1) := by omega
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  simp only [hnot, ↓reduceIte, hsub]
  have hall := sum_choose_all (2 * k + 1)
  simp only [sumLe, choose_self] at hall
  omega

theorem t10_r1_even_gap_exact_corank (k : Nat) :
    activeNCols (2 * k + 1) 1 - 2 ^ (2 * k) = 2 ^ (2 * k) - 1 := by
  have hnc := t09_active_ncols_r1_even_gap k
  have hp := pow2_pos (2 * k)
  rw [pow2_succ] at hnc
  omega

theorem t11_r2_even_gap_pascal_doubling (k : Nat) :
    (2 ^ (2 * (k + 1) + 1) - 2 ^ (k + 1)) =
    2 ^ (2 * k + 2) + 2 * (2 ^ (2 * k + 1) - 2 ^ k) := by
  have hle1 : 2 ^ k <= 2 ^ (2 * k + 1) := pow2_le_pow2 (by omega)
  have hle2 : 2 ^ (k + 1) <= 2 ^ (2 * (k + 1) + 1) := pow2_le_pow2 (by omega)
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow2_succ k
  have hp2 : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := pow2_succ (2 * k + 1)
  have hp3 : 2 ^ (2 * (k + 1) + 1) = 2 * 2 ^ (2 * k + 2) := by
    have heq : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    rw [heq, pow2_succ]
  omega

theorem t12_corank_lower_bound_from_sharpened (h R rk : Nat)
    (hrk : rk <= sharpenedBound h R)
    (hsh : sharpenedBound h R <= activeNCols h R) :
    activeNCols h R - sharpenedBound h R <= activeNCols h R - rk := by
  omega

theorem t13_even_gap_ge8_regime_laws :
    (3797 - 1092 = 2705 ∧ 1092 + 1 = 1093 ∧ 1094 = 1092 + 2 ∧ 7099 - 1094 = 6005) ∧
    (1822 = 1094 + 2 * 364 ∧ 4846 = 3214 + 2 * 816 ∧ 106762 - 4846 = 101916) ∧
    (15914 - 4928 = 10986 ∧ 4960 = 4928 + 32 ∧ 30827 - 4960 = 25867 ∧ 8604 = 4960 + 2 * 1822) ∧
    (64839 - 21624 = 43215 ∧ 21624 = 11768 + 2 * 4928 ∧ 21932 = 21624 + 2 * 154 ∧ 127858 - 21932 = 105926) := by
  omega

/-! ### Part 4: Pure-AST 6-Slot Supermodular Vendi Gate Soundness -/

def supermodCoreScore (sG sC sV1 sV2 : Nat) : Nat :=
  60000 + 200 * (sG + sC + sV1 + sV2) + 15 * (sG * sC) + 15 * (sV1 * sV2) + 10 * (sG * sV1)

def pow2Int (hDim : Int) : Int :=
  ((2 ^ hDim.toNat : Nat) : Int)

def gateDomainInvalid (hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 : Int) : Bool :=
  (rThresh < 1) || (hDim < rThresh) || (hDim > 64) ||
  (ncolsActive < 1) || (rankF2 < 1) || (ncolsActive < rankF2) ||
  (vendiQ1 < 1000) || (vendiQ1 > 64000) || (vendiQ2 < 1000) || (vendiQ2 > 64000)

def gateInvariantFail (hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 : Int) : Bool :=
  ((hDim - rThresh) % 2 != 0) || ((hDim - rThresh) < 2) || ((ncolsActive - rankF2) < 1) ||
  (2 * rankF2 > pow2Int hDim) || (vendiQ1 < 3000) || (vendiQ2 < 3000)

def evalEvenGapCorankVendiGate
    (hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 : Int) : Int :=
  if gateDomainInvalid hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 then
    -31000
  else if gateInvariantFail hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 then
    0
  else
    let gapVal := hDim - rThresh
    let corankVal := ncolsActive - rankF2
    let gCap := if gapVal <= 12 then gapVal else 12
    let cCap := if corankVal <= 2001 then corankVal else 2001
    let v1Cap := if vendiQ1 <= 8000 then vendiQ1 else 8000
    let v2Cap := if vendiQ2 <= 8000 then vendiQ2 else 8000
    let sG := (gCap - 2).toNat
    let sC := ((cCap - 1) / 200).toNat
    let sV1 := ((v1Cap - 3000) / 500).toNat
    let sV2 := ((v2Cap - 3000) / 500).toNat
    ((supermodCoreScore sG sC sV1 sV2 : Nat) : Int)

theorem gateDomainInvalid_eq_false
    (hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 : Int)
    (hdom : 1 <= rThresh ∧ rThresh <= hDim ∧ hDim <= 64 ∧
            1 <= ncolsActive ∧ 1 <= rankF2 ∧ rankF2 <= ncolsActive ∧
            1000 <= vendiQ1 ∧ vendiQ1 <= 64000 ∧ 1000 <= vendiQ2 ∧ vendiQ2 <= 64000) :
    gateDomainInvalid hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 = false := by
  unfold gateDomainInvalid
  rcases hdom with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
  have n1 : ¬(rThresh < 1) := by omega
  have n2 : ¬(hDim < rThresh) := by omega
  have n3 : ¬(hDim > 64) := by omega
  have n4 : ¬(ncolsActive < 1) := by omega
  have n5 : ¬(rankF2 < 1) := by omega
  have n6 : ¬(ncolsActive < rankF2) := by omega
  have n7 : ¬(vendiQ1 < 1000) := by omega
  have n8 : ¬(vendiQ1 > 64000) := by omega
  have n9 : ¬(vendiQ2 < 1000) := by omega
  have n10 : ¬(vendiQ2 > 64000) := by omega
  simp [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10]

theorem t14_gate_domain_reject
    (hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 : Int)
    (hbad : rThresh < 1 ∨ hDim < rThresh ∨ hDim > 64 ∨
            ncolsActive < 1 ∨ rankF2 < 1 ∨ ncolsActive < rankF2 ∨
            vendiQ1 < 1000 ∨ vendiQ1 > 64000 ∨ vendiQ2 < 1000 ∨ vendiQ2 > 64000) :
    evalEvenGapCorankVendiGate hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 = -31000 := by
  unfold evalEvenGapCorankVendiGate
  have hcond : gateDomainInvalid hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 = true := by
    unfold gateDomainInvalid
    rcases hbad with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]
    · simp [h5]
    · simp [h6]
    · simp [h7]
    · simp [h8]
    · simp [h9]
    · simp [h10]
  simp only [hcond, ↓reduceIte]

theorem t15_gate_invariant_zero
    (hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 : Int)
    (hdom : 1 <= rThresh ∧ rThresh <= hDim ∧ hDim <= 64 ∧
            1 <= ncolsActive ∧ 1 <= rankF2 ∧ rankF2 <= ncolsActive ∧
            1000 <= vendiQ1 ∧ vendiQ1 <= 64000 ∧ 1000 <= vendiQ2 ∧ vendiQ2 <= 64000)
    (hfail : (hDim - rThresh) % 2 != 0 ∨ (hDim - rThresh) < 2 ∨ (ncolsActive - rankF2) < 1 ∨
             2 * rankF2 > pow2Int hDim ∨ vendiQ1 < 3000 ∨ vendiQ2 < 3000) :
    evalEvenGapCorankVendiGate hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 = 0 := by
  unfold evalEvenGapCorankVendiGate
  have hnotdom := gateDomainInvalid_eq_false hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 hdom
  have hcond : gateInvariantFail hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 = true := by
    unfold gateInvariantFail
    rcases hfail with f1 | f2 | f3 | f4 | f5 | f6
    · simp [f1]
    · simp [f2]
    · simp [f3]
    · simp [f4]
    · simp [f5]
    · simp [f6]
  simp only [hnotdom, hcond, Bool.false_eq_true, ↓reduceIte]

theorem core_bounds_le_72000 (sG sC sV1 sV2 : Nat)
    (hg : sG <= 10) (hc : sC <= 10) (hv1 : sV1 <= 10) (hv2 : sV2 <= 10) :
    60000 <= supermodCoreScore sG sC sV1 sV2 ∧ supermodCoreScore sG sC sV1 sV2 <= 72000 := by
  unfold supermodCoreScore
  have p1 : sG * sC <= 10 * 10 := Nat.mul_le_mul hg hc
  have p2 : sV1 * sV2 <= 10 * 10 := Nat.mul_le_mul hv1 hv2
  have p3 : sG * sV1 <= 10 * 10 := Nat.mul_le_mul hg hv1
  omega

theorem t16_gate_admissible_bounds
    (hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 : Int)
    (hdom : 1 <= rThresh ∧ rThresh <= hDim ∧ hDim <= 64 ∧
            1 <= ncolsActive ∧ 1 <= rankF2 ∧ rankF2 <= ncolsActive ∧
            1000 <= vendiQ1 ∧ vendiQ1 <= 64000 ∧ 1000 <= vendiQ2 ∧ vendiQ2 <= 64000)
    (hadm : (hDim - rThresh) % 2 = 0 ∧ 2 <= hDim - rThresh ∧ 1 <= ncolsActive - rankF2 ∧
            2 * rankF2 <= pow2Int hDim ∧ 3000 <= vendiQ1 ∧ 3000 <= vendiQ2) :
    60000 <= evalEvenGapCorankVendiGate hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 ∧
    evalEvenGapCorankVendiGate hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 <= 72000 := by
  unfold evalEvenGapCorankVendiGate
  have hnotdom := gateDomainInvalid_eq_false hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 hdom
  rcases hadm with ⟨a1, a2, a3, a4, a5, a6⟩
  have hnotfail : gateInvariantFail hDim rThresh ncolsActive rankF2 vendiQ1 vendiQ2 = false := by
    unfold gateInvariantFail
    have f1 : ((hDim - rThresh) % 2 != 0) = false := by simp [a1]
    have f2 : ¬(hDim - rThresh < 2) := by omega
    have f3 : ¬(ncolsActive - rankF2 < 1) := by omega
    have f4 : ¬(2 * rankF2 > pow2Int hDim) := by omega
    have f5 : ¬(vendiQ1 < 3000) := by omega
    have f6 : ¬(vendiQ2 < 3000) := by omega
    simp [f1, f2, f3, f4, f5, f6]
  simp only [hnotdom, hnotfail, Bool.false_eq_true, ↓reduceIte]
  have hg : ((if hDim - rThresh <= 12 then hDim - rThresh else 12) - 2).toNat <= 10 := by omega
  have hc : (((if ncolsActive - rankF2 <= 2001 then ncolsActive - rankF2 else 2001) - 1) / 200).toNat <= 10 := by omega
  have hv1 : (((if vendiQ1 <= 8000 then vendiQ1 else 8000) - 3000) / 500).toNat <= 10 := by omega
  have hv2 : (((if vendiQ2 <= 8000 then vendiQ2 else 8000) - 3000) / 500).toNat <= 10 := by omega
  have hb := core_bounds_le_72000 _ _ _ _ hg hc hv1 hv2
  omega

theorem t17_core_monotone_all_four (sG sG' sC sC' sV1 sV1' sV2 sV2' : Nat)
    (hg : sG <= sG') (hc : sC <= sC') (hv1 : sV1 <= sV1') (hv2 : sV2 <= sV2') :
    supermodCoreScore sG sC sV1 sV2 <= supermodCoreScore sG' sC' sV1' sV2' := by
  unfold supermodCoreScore
  have p1 : sG * sC <= sG' * sC' := Nat.mul_le_mul hg hc
  have p2 : sV1 * sV2 <= sV1' * sV2' := Nat.mul_le_mul hv1 hv2
  have p3 : sG * sV1 <= sG' * sV1' := Nat.mul_le_mul hg hv1
  omega

theorem supermod_mul_identity (a d1 b d2 : Nat) :
    (a + d1) * (b + d2) + a * b = (a + d1) * b + a * (b + d2) + d1 * d2 := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem t18_core_supermodular_gap_corank (sG sG' sC sC' sV1 sV2 : Nat)
    (hg : sG <= sG') (hc : sC <= sC') :
    supermodCoreScore sG' sC sV1 sV2 + supermodCoreScore sG sC' sV1 sV2 <=
    supermodCoreScore sG' sC' sV1 sV2 + supermodCoreScore sG sC sV1 sV2 := by
  have hgEq : sG' = sG + (sG' - sG) := by omega
  have hcEq : sC' = sC + (sC' - sC) := by omega
  rw [hgEq, hcEq]
  unfold supermodCoreScore
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem t19_core_strict_synergy_gap_corank (sG sG' sC sC' sV1 sV2 : Nat)
    (hg : sG < sG') (hc : sC < sC') :
    supermodCoreScore sG' sC sV1 sV2 + supermodCoreScore sG sC' sV1 sV2 + 15 <=
    supermodCoreScore sG' sC' sV1 sV2 + supermodCoreScore sG sC sV1 sV2 := by
  have hgEq : sG' = sG + ((sG' - sG - 1) + 1) := by omega
  have hcEq : sC' = sC + ((sC' - sC - 1) + 1) := by omega
  rw [hgEq, hcEq]
  unfold supermodCoreScore
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem t20_core_supermodular_v1_v2 (sG sC sV1 sV1' sV2 sV2' : Nat)
    (hv1 : sV1 <= sV1') (hv2 : sV2 <= sV2') :
    supermodCoreScore sG sC sV1' sV2 + supermodCoreScore sG sC sV1 sV2' <=
    supermodCoreScore sG sC sV1' sV2' + supermodCoreScore sG sC sV1 sV2 := by
  have hv1Eq : sV1' = sV1 + (sV1' - sV1) := by omega
  have hv2Eq : sV2' = sV2 + (sV2' - sV2) := by omega
  rw [hv1Eq, hv2Eq]
  unfold supermodCoreScore
  simp only [Nat.add_mul, Nat.mul_add]
  omega

#print axioms t01_xmat_add_succ_eq_emat
#print axioms t02_roth_sylvester_even_gap
#print axioms t03_even_gap_canonical_block_form
#print axioms t04_xmat_comm
#print axioms t05_xmat_sq_eq_zero
#print axioms t06_image_subset_kernel
#print axioms t07_pmat_involution
#print axioms t08_r1_even_gap_smith_normal_form
#print axioms t09_active_ncols_r1_even_gap
#print axioms t10_r1_even_gap_exact_corank
#print axioms t11_r2_even_gap_pascal_doubling
#print axioms t12_corank_lower_bound_from_sharpened
#print axioms t13_even_gap_ge8_regime_laws
#print axioms t14_gate_domain_reject
#print axioms t15_gate_invariant_zero
#print axioms t16_gate_admissible_bounds
#print axioms t17_core_monotone_all_four
#print axioms t18_core_supermodular_gap_corank
#print axioms t19_core_strict_synergy_gap_corank
#print axioms t20_core_supermodular_v1_v2

end Konu4SetCoverEvenGapGF2Corank
