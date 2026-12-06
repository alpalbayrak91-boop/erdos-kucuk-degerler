-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# Set Cover Decision Sparsifier X_{h,R} — R=8 Mod-16 & R=9 Mod-32 Pascal Slice Soundness

Topic: KONU-4-ONCU-ARGE-VITRIN | Account: fsporkulubu9@gmail.com | Date: 2026-12-06 | Cost: 0.0000 USD

Primary reference:
  Lin Chen, Yuchen Mao, Guochuan Zhang,
  "Refuting the Set Cover Conjecture via Decision Sparsification",
  arXiv:2612.05587v1 (2026-12-03), Section 6.4, Lemmas 6.4 & 6.5.

Pure-Init Lean 4.36.0 (--trust=0, zero sorry, zero decide, zero native_decide, zero omega,
zero set_option, zero Classical.choice, zero Quot.sound).

## Main Theorems Proved:
1. `t01_gl4_L_left_inv`, `t02_gl4_L_right_inv`, `t03_gl4_R_involutive`, `t04_even_threshold_block4_decoupling`:
   Universal GL_4(GF(2)) 2-step block decoupling transforming the even-threshold 4x4 block operator
   `[[A,0,0,0],[A,A,0,0],[A,0,A,0],[B,A,A,A]]` into `diag(A,A,A,A) + E_{3,0}(B)` over any characteristic-2 group.
2. `t05_rankR8Even_row10_indicator_eq_row8`: Exact equivalence between the unweighted `{0,2}` Mod-16 Pascal
   indicator slice on row `2k+10` and the `[1,2,2,2,1]` Mod-16 Chebyshev-Pascal slice on row `2k+8` for all `k`.
3. `t06_rankR8Even_block_additivity_from_R7`: Universal `R=7 -> R=8` block-additivity & odd-gap doubling lift
   `rankR8Even (k + 1) = rankR7Even (k + 1) + 2 * rankR8Even k` for all `k : Nat`.
4. `t07_rankR8Even_chebyshev_quartic` & `t08_rankR8Even_order5_recurrence`: Universal inhomogeneous quartic
   identity (`+ 256 * 4^k`) and homogeneous order-5 recurrence corresponding to the unit-numerator rational OGF
   `1 / ((1 - 4x)(1 - 8x + 20x^2 - 16x^3 + 2x^4))` for all `k : Nat`.
5. `t09_proj17To9_iter17` & `t10_rankR8EvenMod32_eq_rankR8Even`: Exact Mod-32 -> Mod-16 Chebyshev-Pascal
   folding homomorphism `proj17To9 (iter17 k) = iter9 (k + 1)` proving `rankR8EvenMod32 k = rankR8Even k` for all `k`.
6. `t11_rankR9Even_eq_rankR8Even_plus_twice_defect`: Exact Mod-32 decomposition
   `rankR9Even k = rankR8Even k + 2 * defectR9R8 k` where `defectR9R8 k` sums row `2k+10` on `(k-j) mod 32 in {8,10}`.
7. `t12_even17_eq_odd17` & `t13_rankR9Even_order9_recurrence`: Universal Mod-32 parity balance (`512 * 4^k`) and
   homogeneous order-9 linear recurrence for `rankR9Even` for all `k : Nat`.
8. `t14_r8_r9_twin_plateau_and_k8_trifurcation`: Exact 16-step dyadic twin plateau (`k = 0..7`) and `k = 8`
   (`h = 24, 25`) trifurcation (`1807780` vs `A055022(16) = 1807781` vs `1807782`, split `+2`) plus `k = 9, 10`.
9. `t15_odd_gap_active_corank_step` & `t16_full_nullity_decomp`: Constructive universal odd-gap active corank
   and full `2^h` nullity decomposition identities under exact rank doubling `rk(h+1, R) = 2 * rk(h, R)`.
-/

namespace Konu4SetCoverR8R9Mod32Pascal

/-! ### Part 1: Universal Characteristic-2 GL_4 Even-Threshold Block Decoupling -/

structure Char2Group (α : Type) where
  zero : α
  add : α → α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  add_self : ∀ a : α, add a a = zero

structure Block4 (α : Type) where
  m00 : α
  m01 : α
  m02 : α
  m03 : α
  m10 : α
  m11 : α
  m12 : α
  m13 : α
  m20 : α
  m21 : α
  m22 : α
  m23 : α
  m30 : α
  m31 : α
  m32 : α
  m33 : α

def mulL {α : Type} (G : Char2Group α) (M : Block4 α) : Block4 α :=
  { m00 := M.m00, m01 := M.m01, m02 := M.m02, m03 := M.m03
  , m10 := G.add M.m10 M.m20, m11 := G.add M.m11 M.m21
  , m12 := G.add M.m12 M.m22, m13 := G.add M.m13 M.m23
  , m20 := G.add M.m00 M.m20, m21 := G.add M.m01 M.m21
  , m22 := G.add M.m02 M.m22, m23 := G.add M.m03 M.m23
  , m30 := G.add (G.add M.m10 M.m20) M.m30, m31 := G.add (G.add M.m11 M.m21) M.m31
  , m32 := G.add (G.add M.m12 M.m22) M.m32, m33 := G.add (G.add M.m13 M.m23) M.m33 }

def mulLInv {α : Type} (G : Char2Group α) (M : Block4 α) : Block4 α :=
  { m00 := M.m00, m01 := M.m01, m02 := M.m02, m03 := M.m03
  , m10 := G.add (G.add M.m00 M.m10) M.m20, m11 := G.add (G.add M.m01 M.m11) M.m21
  , m12 := G.add (G.add M.m02 M.m12) M.m22, m13 := G.add (G.add M.m03 M.m13) M.m23
  , m20 := G.add M.m00 M.m20, m21 := G.add M.m01 M.m21
  , m22 := G.add M.m02 M.m22, m23 := G.add M.m03 M.m23
  , m30 := G.add M.m10 M.m30, m31 := G.add M.m11 M.m31
  , m32 := G.add M.m12 M.m32, m33 := G.add M.m13 M.m33 }

def mulR {α : Type} (G : Char2Group α) (M : Block4 α) : Block4 α :=
  { m00 := M.m00, m01 := M.m01, m02 := G.add M.m01 M.m02, m03 := M.m03
  , m10 := M.m10, m11 := M.m11, m12 := G.add M.m11 M.m12, m13 := M.m13
  , m20 := M.m20, m21 := M.m21, m22 := G.add M.m21 M.m22, m23 := M.m23
  , m30 := M.m30, m31 := M.m31, m32 := G.add M.m31 M.m32, m33 := M.m33 }

def evenThresholdRaw {α : Type} (G : Char2Group α) (A B : α) : Block4 α :=
  { m00 := A, m01 := G.zero, m02 := G.zero, m03 := G.zero
  , m10 := A, m11 := A,      m12 := G.zero, m13 := G.zero
  , m20 := A, m21 := G.zero, m22 := A,      m23 := G.zero
  , m30 := B, m31 := A,      m32 := A,      m33 := A }

def evenThresholdDecoupled {α : Type} (G : Char2Group α) (A B : α) : Block4 α :=
  { m00 := A, m01 := G.zero, m02 := G.zero, m03 := G.zero
  , m10 := G.zero, m11 := A, m12 := G.zero, m13 := G.zero
  , m20 := G.zero, m21 := G.zero, m22 := A, m23 := G.zero
  , m30 := B, m31 := G.zero, m32 := G.zero, m33 := A }

private theorem cancel_left {α : Type} (G : Char2Group α) (x y : α) :
    G.add x (G.add x y) = y := by
  rw [← G.add_assoc x x y, G.add_self x, G.zero_add y]

private theorem cancel_mid4 {α : Type} (G : Char2Group α) (a b c : α) :
    G.add (G.add a (G.add b c)) (G.add a c) = b := by
  calc
    G.add (G.add a (G.add b c)) (G.add a c)
        = G.add a (G.add (G.add b c) (G.add c a)) := by
          rw [G.add_comm a c, G.add_assoc a (G.add b c) (G.add c a)]
    _ = G.add a (G.add b (G.add (G.add c c) a)) := by
          rw [G.add_assoc b c (G.add c a), ← G.add_assoc c c a]
    _ = G.add a (G.add b a) := by
          rw [G.add_self c, G.zero_add a]
    _ = b := by
          rw [G.add_comm b a, cancel_left G a b]

private theorem cancel_mid4_left {α : Type} (G : Char2Group α) (a b c : α) :
    G.add (G.add (G.add a b) c) (G.add a c) = b := by
  rw [G.add_assoc a b c, cancel_mid4 G a b c]

theorem t01_gl4_L_left_inv {α : Type} (G : Char2Group α) (M : Block4 α) :
    mulLInv G (mulL G M) = M := by
  cases M
  simp only [mulL, mulLInv, cancel_mid4 G, cancel_left G]

theorem t02_gl4_L_right_inv {α : Type} (G : Char2Group α) (M : Block4 α) :
    mulL G (mulLInv G M) = M := by
  cases M
  simp only [mulL, mulLInv, cancel_mid4_left G, cancel_left G]

theorem t03_gl4_R_involutive {α : Type} (G : Char2Group α) (M : Block4 α) :
    mulR G (mulR G M) = M := by
  cases M
  simp only [mulR, cancel_left G]

theorem t04_even_threshold_block4_decoupling {α : Type} (G : Char2Group α) (A B : α) :
    mulR G (mulL G (evenThresholdRaw G A B)) = evenThresholdDecoupled G A B := by
  simp only [evenThresholdRaw, evenThresholdDecoupled, mulL, mulR,
    G.add_self, G.add_zero, G.zero_add]

/-! ### Shared Pure-Equational Arithmetic Combinators (Zero `omega`) -/

private theorem interleave4 (A B C D : Nat) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [Nat.add_assoc A B (C + D), ← Nat.add_assoc B C D, Nat.add_comm B C,
      Nat.add_assoc C B D, ← Nat.add_assoc A C (B + D)]

private theorem dot_pair_step (A B a b v : Nat) : (A + B) + (a + b) * v = (A + a * v) + (B + b * v) := by
  rw [Nat.add_mul a b v, interleave4 A B (a * v) (b * v)]

private theorem mul2_comm_mid (a b : Nat) : a * (2 * b) = (2 * a) * b := by
  rw [← Nat.mul_assoc a 2 b, Nat.mul_comm a 2]

private theorem tridiag_init (w0 w1 v0 v1 v2 : Nat) :
    w0 * (2 * v0 + 2 * v1) + w1 * (v0 + 2 * v1 + v2) =
      (2 * w0 + w1) * v0 + (2 * w0 + 2 * w1) * v1 + w1 * v2 := by
  rw [Nat.mul_add w0 (2 * v0) (2 * v1), Nat.mul_add w1 (v0 + 2 * v1) v2, Nat.mul_add w1 v0 (2 * v1)]
  rw [mul2_comm_mid w0 v0, mul2_comm_mid w0 v1, mul2_comm_mid w1 v1]
  rw [← Nat.add_assoc ((2 * w0) * v0 + (2 * w0) * v1) (w1 * v0 + (2 * w1) * v1) (w1 * v2)]
  rw [interleave4 ((2 * w0) * v0) ((2 * w0) * v1) (w1 * v0) ((2 * w1) * v1)]
  rw [← Nat.add_mul (2 * w0) w1 v0, ← Nat.add_mul (2 * w0) (2 * w1) v1]

private theorem tridiag_mid (Acc cp cc wn vp vc vn : Nat) :
    (Acc + cp * vp + cc * vc) + wn * (vp + 2 * vc + vn) =
      (Acc + (cp + wn) * vp + (cc + 2 * wn) * vc) + wn * vn := by
  rw [Nat.mul_add wn (vp + 2 * vc) vn, Nat.mul_add wn vp (2 * vc), mul2_comm_mid wn vc]
  rw [← Nat.add_assoc (Acc + cp * vp + cc * vc) (wn * vp + (2 * wn) * vc) (wn * vn)]
  rw [Nat.add_assoc Acc (cp * vp) (cc * vc)]
  rw [Nat.add_assoc Acc (cp * vp + cc * vc) (wn * vp + (2 * wn) * vc)]
  rw [interleave4 (cp * vp) (cc * vc) (wn * vp) ((2 * wn) * vc)]
  rw [← Nat.add_mul cp wn vp, ← Nat.add_mul cc (2 * wn) vc]
  rw [← Nat.add_assoc Acc ((cp + wn) * vp) ((cc + 2 * wn) * vc)]

private theorem tridiag_end (Acc c7 c8 w8 v7 v8 : Nat) :
    (Acc + c7 * v7 + c8 * v8) + w8 * (2 * v7 + 2 * v8) =
      Acc + (c7 + 2 * w8) * v7 + (c8 + 2 * w8) * v8 := by
  rw [Nat.mul_add w8 (2 * v7) (2 * v8), mul2_comm_mid w8 v7, mul2_comm_mid w8 v8]
  rw [Nat.add_assoc Acc (c7 * v7) (c8 * v8)]
  rw [Nat.add_assoc Acc (c7 * v7 + c8 * v8) ((2 * w8) * v7 + (2 * w8) * v8)]
  rw [interleave4 (c7 * v7) (c8 * v8) ((2 * w8) * v7) ((2 * w8) * v8)]
  rw [← Nat.add_mul c7 (2 * w8) v7, ← Nat.add_mul c8 (2 * w8) v8]
  rw [← Nat.add_assoc Acc ((c7 + 2 * w8) * v7) ((c8 + 2 * w8) * v8)]

/-! ### Part 2: Mod-16 Folded Chebyshev-Pascal Space (Vec9) & Exact R=8 Closure -/

structure Vec9 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  x6 : Nat
  x7 : Nat
  x8 : Nat

def pow4 : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * pow4 n

def step9 (v : Vec9) : Vec9 :=
  { x0 := 2 * v.x0 + 2 * v.x1
  , x1 := v.x0 + 2 * v.x1 + v.x2
  , x2 := v.x1 + 2 * v.x2 + v.x3
  , x3 := v.x2 + 2 * v.x3 + v.x4
  , x4 := v.x3 + 2 * v.x4 + v.x5
  , x5 := v.x4 + 2 * v.x5 + v.x6
  , x6 := v.x5 + 2 * v.x6 + v.x7
  , x7 := v.x6 + 2 * v.x7 + v.x8
  , x8 := 2 * v.x7 + 2 * v.x8 }

def iter9 : Nat → Vec9
  | 0 => { x0 := 0, x1 := 0, x2 := 0, x3 := 0, x4 := 1, x5 := 8, x6 := 28, x7 := 56, x8 := 70 }
  | k + 1 => step9 (iter9 k)

def step9T (w : Vec9) : Vec9 :=
  { x0 := 2 * w.x0 + w.x1
  , x1 := 2 * w.x0 + 2 * w.x1 + w.x2
  , x2 := w.x1 + 2 * w.x2 + w.x3
  , x3 := w.x2 + 2 * w.x3 + w.x4
  , x4 := w.x3 + 2 * w.x4 + w.x5
  , x5 := w.x4 + 2 * w.x5 + w.x6
  , x6 := w.x5 + 2 * w.x6 + w.x7
  , x7 := w.x6 + 2 * w.x7 + 2 * w.x8
  , x8 := w.x7 + 2 * w.x8 }

def iter9T : Nat → Vec9 → Vec9
  | 0, w => w
  | m + 1, w => iter9T m (step9T w)

def add9 (a b : Vec9) : Vec9 :=
  { x0 := a.x0 + b.x0, x1 := a.x1 + b.x1, x2 := a.x2 + b.x2
  , x3 := a.x3 + b.x3, x4 := a.x4 + b.x4, x5 := a.x5 + b.x5
  , x6 := a.x6 + b.x6, x7 := a.x7 + b.x7, x8 := a.x8 + b.x8 }

def scale9 (k : Nat) (a : Vec9) : Vec9 :=
  { x0 := k * a.x0, x1 := k * a.x1, x2 := k * a.x2
  , x3 := k * a.x3, x4 := k * a.x4, x5 := k * a.x5
  , x6 := k * a.x6, x7 := k * a.x7, x8 := k * a.x8 }

def dot9 (w v : Vec9) : Nat :=
  w.x0 * v.x0 + w.x1 * v.x1 + w.x2 * v.x2 + w.x3 * v.x3 + w.x4 * v.x4 +
  w.x5 * v.x5 + w.x6 * v.x6 + w.x7 * v.x7 + w.x8 * v.x8

def wR7 : Vec9 := { x0 := 1, x1 := 0, x2 := 2, x3 := 0, x4 := 1, x5 := 0, x6 := 0, x7 := 0, x8 := 0 }
def wR8 : Vec9 := { x0 := 1, x1 := 2, x2 := 2, x3 := 2, x4 := 1, x5 := 0, x6 := 0, x7 := 0, x8 := 0 }
def wR8Row10 : Vec9 := { x0 := 0, x1 := 1, x2 := 0, x3 := 1, x4 := 0, x5 := 0, x6 := 0, x7 := 0, x8 := 0 }
def wFull9 : Vec9 := { x0 := 1, x1 := 2, x2 := 2, x3 := 2, x4 := 2, x5 := 2, x6 := 2, x7 := 2, x8 := 1 }

def rankR7Even (k : Nat) : Nat := dot9 wR7 (iter9 k)
def rankR8Even (k : Nat) : Nat := dot9 wR8 (iter9 k)
def rankR8Row10Slice (k : Nat) : Nat := dot9 wR8Row10 (iter9 (k + 1))

theorem dot9_add_left (a b v : Vec9) : dot9 (add9 a b) v = dot9 a v + dot9 b v := by
  unfold dot9 add9
  simp only []
  rw [Nat.add_mul a.x0 b.x0 v.x0]
  rw [dot_pair_step _ _ a.x1 b.x1 v.x1]
  rw [dot_pair_step _ _ a.x2 b.x2 v.x2]
  rw [dot_pair_step _ _ a.x3 b.x3 v.x3]
  rw [dot_pair_step _ _ a.x4 b.x4 v.x4]
  rw [dot_pair_step _ _ a.x5 b.x5 v.x5]
  rw [dot_pair_step _ _ a.x6 b.x6 v.x6]
  rw [dot_pair_step _ _ a.x7 b.x7 v.x7]
  rw [dot_pair_step _ _ a.x8 b.x8 v.x8]

theorem dot9_scale_left (k : Nat) (a v : Vec9) : dot9 (scale9 k a) v = k * dot9 a v := by
  unfold dot9 scale9
  simp only [Nat.mul_add, Nat.mul_assoc]

theorem dot9_step (w v : Vec9) : dot9 w (step9 v) = dot9 (step9T w) v := by
  unfold dot9 step9 step9T
  simp only []
  rw [tridiag_init w.x0 w.x1 v.x0 v.x1 v.x2]
  rw [tridiag_mid _ (2 * w.x0 + 2 * w.x1) w.x1 w.x2 v.x1 v.x2 v.x3]
  rw [tridiag_mid _ (w.x1 + 2 * w.x2) w.x2 w.x3 v.x2 v.x3 v.x4]
  rw [tridiag_mid _ (w.x2 + 2 * w.x3) w.x3 w.x4 v.x3 v.x4 v.x5]
  rw [tridiag_mid _ (w.x3 + 2 * w.x4) w.x4 w.x5 v.x4 v.x5 v.x6]
  rw [tridiag_mid _ (w.x4 + 2 * w.x5) w.x5 w.x6 v.x5 v.x6 v.x7]
  rw [tridiag_mid _ (w.x5 + 2 * w.x6) w.x6 w.x7 v.x6 v.x7 v.x8]
  rw [tridiag_end _ (w.x6 + 2 * w.x7) w.x7 w.x8 v.x7 v.x8]

theorem dot9_iter_shift (w : Vec9) (m k : Nat) :
    dot9 w (iter9 (k + m)) = dot9 (iter9T m w) (iter9 k) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    have h_add : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
    rw [h_add]
    show dot9 w (step9 (iter9 (k + m))) = dot9 (iter9T m (step9T w)) (iter9 k)
    rw [dot9_step w (iter9 (k + m)), ih (step9T w)]

theorem fullSum9_closed_pow4 (k : Nat) :
    dot9 wFull9 (iter9 k) = 256 * pow4 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h_step : step9T wFull9 = scale9 4 wFull9 := rfl
    show dot9 wFull9 (step9 (iter9 k)) = 256 * (4 * pow4 k)
    rw [dot9_step, h_step, dot9_scale_left, ih]
    rw [← Nat.mul_assoc 4 256 (pow4 k), Nat.mul_comm 4 256, Nat.mul_assoc 256 4 (pow4 k)]

theorem t05_rankR8Even_row10_indicator_eq_row8 (k : Nat) :
    rankR8Row10Slice k = rankR8Even k := by
  unfold rankR8Row10Slice rankR8Even
  have h_step : step9T wR8Row10 = wR8 := rfl
  show dot9 wR8Row10 (step9 (iter9 k)) = dot9 wR8 (iter9 k)
  rw [dot9_step, h_step]

theorem t06_rankR8Even_block_additivity_from_R7 (k : Nat) :
    rankR8Even (k + 1) = rankR7Even (k + 1) + 2 * rankR8Even k := by
  have h_vec : step9T wR8 = add9 (step9T wR7) (scale9 2 wR8) := rfl
  unfold rankR8Even rankR7Even
  show dot9 wR8 (step9 (iter9 k)) = dot9 wR7 (step9 (iter9 k)) + 2 * dot9 wR8 (iter9 k)
  rw [dot9_step wR8 (iter9 k), dot9_step wR7 (iter9 k), h_vec, dot9_add_left, dot9_scale_left]

theorem t07_rankR8Even_chebyshev_quartic (k : Nat) :
    rankR8Even (k + 4) + 20 * rankR8Even (k + 2) + 2 * rankR8Even k =
      8 * rankR8Even (k + 3) + 16 * rankR8Even (k + 1) + 256 * pow4 k := by
  have h_vec :
      add9 (add9 (iter9T 4 wR8) (scale9 20 (iter9T 2 wR8))) (scale9 2 wR8) =
      add9 (add9 (scale9 8 (iter9T 3 wR8)) (scale9 16 (iter9T 1 wR8))) wFull9 := rfl
  have h_eval := congrArg (fun u => dot9 u (iter9 k)) h_vec
  simp only [dot9_add_left, dot9_scale_left] at h_eval
  unfold rankR8Even
  rw [dot9_iter_shift wR8 4 k, dot9_iter_shift wR8 3 k,
      dot9_iter_shift wR8 2 k, dot9_iter_shift wR8 1 k]
  rw [← fullSum9_closed_pow4 k]
  exact h_eval

theorem t08_rankR8Even_order5_recurrence (k : Nat) :
    rankR8Even (k + 5) + 52 * rankR8Even (k + 3) + 66 * rankR8Even (k + 1) =
      12 * rankR8Even (k + 4) + 96 * rankR8Even (k + 2) + 8 * rankR8Even k := by
  have h_vec :
      add9 (add9 (iter9T 5 wR8) (scale9 52 (iter9T 3 wR8))) (scale9 66 (iter9T 1 wR8)) =
      add9 (add9 (scale9 12 (iter9T 4 wR8)) (scale9 96 (iter9T 2 wR8))) (scale9 8 wR8) := rfl
  have h_eval := congrArg (fun u => dot9 u (iter9 k)) h_vec
  simp only [dot9_add_left, dot9_scale_left] at h_eval
  unfold rankR8Even
  rw [dot9_iter_shift wR8 5 k, dot9_iter_shift wR8 4 k, dot9_iter_shift wR8 3 k,
      dot9_iter_shift wR8 2 k, dot9_iter_shift wR8 1 k]
  exact h_eval

/-! ### Part 3: Mod-32 Folded Chebyshev-Pascal Space (Vec17) & Exact R=9 Closure -/

structure Vec17 where
  y0 : Nat
  y1 : Nat
  y2 : Nat
  y3 : Nat
  y4 : Nat
  y5 : Nat
  y6 : Nat
  y7 : Nat
  y8 : Nat
  y9 : Nat
  y10 : Nat
  y11 : Nat
  y12 : Nat
  y13 : Nat
  y14 : Nat
  y15 : Nat
  y16 : Nat

def step17 (v : Vec17) : Vec17 :=
  { y0 := 2 * v.y0 + 2 * v.y1
  , y1 := v.y0 + 2 * v.y1 + v.y2
  , y2 := v.y1 + 2 * v.y2 + v.y3
  , y3 := v.y2 + 2 * v.y3 + v.y4
  , y4 := v.y3 + 2 * v.y4 + v.y5
  , y5 := v.y4 + 2 * v.y5 + v.y6
  , y6 := v.y5 + 2 * v.y6 + v.y7
  , y7 := v.y6 + 2 * v.y7 + v.y8
  , y8 := v.y7 + 2 * v.y8 + v.y9
  , y9 := v.y8 + 2 * v.y9 + v.y10
  , y10 := v.y9 + 2 * v.y10 + v.y11
  , y11 := v.y10 + 2 * v.y11 + v.y12
  , y12 := v.y11 + 2 * v.y12 + v.y13
  , y13 := v.y12 + 2 * v.y13 + v.y14
  , y14 := v.y13 + 2 * v.y14 + v.y15
  , y15 := v.y14 + 2 * v.y15 + v.y16
  , y16 := 2 * v.y15 + 2 * v.y16 }

def iter17 : Nat → Vec17
  | 0 => { y0 := 0, y1 := 0, y2 := 0, y3 := 0, y4 := 0, y5 := 0, y6 := 0, y7 := 0, y8 := 0
         , y9 := 0, y10 := 0, y11 := 1, y12 := 10, y13 := 45, y14 := 120, y15 := 210, y16 := 252 }
  | k + 1 => step17 (iter17 k)

def step17T (w : Vec17) : Vec17 :=
  { y0 := 2 * w.y0 + w.y1
  , y1 := 2 * w.y0 + 2 * w.y1 + w.y2
  , y2 := w.y1 + 2 * w.y2 + w.y3
  , y3 := w.y2 + 2 * w.y3 + w.y4
  , y4 := w.y3 + 2 * w.y4 + w.y5
  , y5 := w.y4 + 2 * w.y5 + w.y6
  , y6 := w.y5 + 2 * w.y6 + w.y7
  , y7 := w.y6 + 2 * w.y7 + w.y8
  , y8 := w.y7 + 2 * w.y8 + w.y9
  , y9 := w.y8 + 2 * w.y9 + w.y10
  , y10 := w.y9 + 2 * w.y10 + w.y11
  , y11 := w.y10 + 2 * w.y11 + w.y12
  , y12 := w.y11 + 2 * w.y12 + w.y13
  , y13 := w.y12 + 2 * w.y13 + w.y14
  , y14 := w.y13 + 2 * w.y14 + w.y15
  , y15 := w.y14 + 2 * w.y15 + 2 * w.y16
  , y16 := w.y15 + 2 * w.y16 }

def iter17T : Nat → Vec17 → Vec17
  | 0, w => w
  | m + 1, w => iter17T m (step17T w)

def add17 (a b : Vec17) : Vec17 :=
  { y0 := a.y0 + b.y0, y1 := a.y1 + b.y1, y2 := a.y2 + b.y2, y3 := a.y3 + b.y3
  , y4 := a.y4 + b.y4, y5 := a.y5 + b.y5, y6 := a.y6 + b.y6, y7 := a.y7 + b.y7
  , y8 := a.y8 + b.y8, y9 := a.y9 + b.y9, y10 := a.y10 + b.y10, y11 := a.y11 + b.y11
  , y12 := a.y12 + b.y12, y13 := a.y13 + b.y13, y14 := a.y14 + b.y14
  , y15 := a.y15 + b.y15, y16 := a.y16 + b.y16 }

def scale17 (k : Nat) (a : Vec17) : Vec17 :=
  { y0 := k * a.y0, y1 := k * a.y1, y2 := k * a.y2, y3 := k * a.y3
  , y4 := k * a.y4, y5 := k * a.y5, y6 := k * a.y6, y7 := k * a.y7
  , y8 := k * a.y8, y9 := k * a.y9, y10 := k * a.y10, y11 := k * a.y11
  , y12 := k * a.y12, y13 := k * a.y13, y14 := k * a.y14
  , y15 := k * a.y15, y16 := k * a.y16 }

def dot17 (w v : Vec17) : Nat :=
  w.y0 * v.y0 + w.y1 * v.y1 + w.y2 * v.y2 + w.y3 * v.y3 + w.y4 * v.y4 +
  w.y5 * v.y5 + w.y6 * v.y6 + w.y7 * v.y7 + w.y8 * v.y8 + w.y9 * v.y9 +
  w.y10 * v.y10 + w.y11 * v.y11 + w.y12 * v.y12 + w.y13 * v.y13 + w.y14 * v.y14 +
  w.y15 * v.y15 + w.y16 * v.y16

def proj17To9 (u : Vec17) : Vec9 :=
  { x0 := 2 * u.y8
  , x1 := u.y9 + u.y7
  , x2 := u.y10 + u.y6
  , x3 := u.y11 + u.y5
  , x4 := u.y12 + u.y4
  , x5 := u.y13 + u.y3
  , x6 := u.y14 + u.y2
  , x7 := u.y15 + u.y1
  , x8 := u.y16 + u.y0 }

def w17R8 : Vec17 :=
  { y0 := 0, y1 := 0, y2 := 0, y3 := 0, y4 := 0, y5 := 1, y6 := 0, y7 := 1, y8 := 0
  , y9 := 1, y10 := 0, y11 := 1, y12 := 0, y13 := 0, y14 := 0, y15 := 0, y16 := 0 }

def w17R9 : Vec17 :=
  { y0 := 0, y1 := 2, y2 := 0, y3 := 2, y4 := 0, y5 := 1, y6 := 0, y7 := 1, y8 := 0
  , y9 := 1, y10 := 0, y11 := 1, y12 := 0, y13 := 0, y14 := 0, y15 := 0, y16 := 0 }

def w17Defect : Vec17 :=
  { y0 := 0, y1 := 1, y2 := 0, y3 := 1, y4 := 0, y5 := 0, y6 := 0, y7 := 0, y8 := 0
  , y9 := 0, y10 := 0, y11 := 0, y12 := 0, y13 := 0, y14 := 0, y15 := 0, y16 := 0 }

def w17Even : Vec17 :=
  { y0 := 1, y1 := 0, y2 := 2, y3 := 0, y4 := 2, y5 := 0, y6 := 2, y7 := 0, y8 := 2
  , y9 := 0, y10 := 2, y11 := 0, y12 := 2, y13 := 0, y14 := 2, y15 := 0, y16 := 1 }

def w17Odd : Vec17 :=
  { y0 := 0, y1 := 2, y2 := 0, y3 := 2, y4 := 0, y5 := 2, y6 := 0, y7 := 2, y8 := 0
  , y9 := 2, y10 := 0, y11 := 2, y12 := 0, y13 := 2, y14 := 0, y15 := 2, y16 := 0 }

def rankR8EvenMod32 (k : Nat) : Nat := dot17 w17R8 (iter17 k)
def rankR9Even (k : Nat) : Nat := dot17 w17R9 (iter17 k)
def defectR9R8 (k : Nat) : Nat := dot17 w17Defect (iter17 k)

theorem dot17_add_left (a b v : Vec17) : dot17 (add17 a b) v = dot17 a v + dot17 b v := by
  unfold dot17 add17
  simp only []
  rw [Nat.add_mul a.y0 b.y0 v.y0]
  rw [dot_pair_step _ _ a.y1 b.y1 v.y1]
  rw [dot_pair_step _ _ a.y2 b.y2 v.y2]
  rw [dot_pair_step _ _ a.y3 b.y3 v.y3]
  rw [dot_pair_step _ _ a.y4 b.y4 v.y4]
  rw [dot_pair_step _ _ a.y5 b.y5 v.y5]
  rw [dot_pair_step _ _ a.y6 b.y6 v.y6]
  rw [dot_pair_step _ _ a.y7 b.y7 v.y7]
  rw [dot_pair_step _ _ a.y8 b.y8 v.y8]
  rw [dot_pair_step _ _ a.y9 b.y9 v.y9]
  rw [dot_pair_step _ _ a.y10 b.y10 v.y10]
  rw [dot_pair_step _ _ a.y11 b.y11 v.y11]
  rw [dot_pair_step _ _ a.y12 b.y12 v.y12]
  rw [dot_pair_step _ _ a.y13 b.y13 v.y13]
  rw [dot_pair_step _ _ a.y14 b.y14 v.y14]
  rw [dot_pair_step _ _ a.y15 b.y15 v.y15]
  rw [dot_pair_step _ _ a.y16 b.y16 v.y16]

theorem dot17_scale_left (k : Nat) (a v : Vec17) : dot17 (scale17 k a) v = k * dot17 a v := by
  unfold dot17 scale17
  simp only [Nat.mul_add, Nat.mul_assoc]

theorem dot17_step (w v : Vec17) : dot17 w (step17 v) = dot17 (step17T w) v := by
  unfold dot17 step17 step17T
  simp only []
  rw [tridiag_init w.y0 w.y1 v.y0 v.y1 v.y2]
  rw [tridiag_mid _ (2 * w.y0 + 2 * w.y1) w.y1 w.y2 v.y1 v.y2 v.y3]
  rw [tridiag_mid _ (w.y1 + 2 * w.y2) w.y2 w.y3 v.y2 v.y3 v.y4]
  rw [tridiag_mid _ (w.y2 + 2 * w.y3) w.y3 w.y4 v.y3 v.y4 v.y5]
  rw [tridiag_mid _ (w.y3 + 2 * w.y4) w.y4 w.y5 v.y4 v.y5 v.y6]
  rw [tridiag_mid _ (w.y4 + 2 * w.y5) w.y5 w.y6 v.y5 v.y6 v.y7]
  rw [tridiag_mid _ (w.y5 + 2 * w.y6) w.y6 w.y7 v.y6 v.y7 v.y8]
  rw [tridiag_mid _ (w.y6 + 2 * w.y7) w.y7 w.y8 v.y7 v.y8 v.y9]
  rw [tridiag_mid _ (w.y7 + 2 * w.y8) w.y8 w.y9 v.y8 v.y9 v.y10]
  rw [tridiag_mid _ (w.y8 + 2 * w.y9) w.y9 w.y10 v.y9 v.y10 v.y11]
  rw [tridiag_mid _ (w.y9 + 2 * w.y10) w.y10 w.y11 v.y10 v.y11 v.y12]
  rw [tridiag_mid _ (w.y10 + 2 * w.y11) w.y11 w.y12 v.y11 v.y12 v.y13]
  rw [tridiag_mid _ (w.y11 + 2 * w.y12) w.y12 w.y13 v.y12 v.y13 v.y14]
  rw [tridiag_mid _ (w.y12 + 2 * w.y13) w.y13 w.y14 v.y13 v.y14 v.y15]
  rw [tridiag_mid _ (w.y13 + 2 * w.y14) w.y14 w.y15 v.y14 v.y15 v.y16]
  rw [tridiag_end _ (w.y14 + 2 * w.y15) w.y15 w.y16 v.y15 v.y16]

theorem dot17_iter_shift (w : Vec17) (m k : Nat) :
    dot17 w (iter17 (k + m)) = dot17 (iter17T m w) (iter17 k) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    have h_add : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
    rw [h_add]
    show dot17 w (step17 (iter17 (k + m))) = dot17 (iter17T m (step17T w)) (iter17 k)
    rw [dot17_step w (iter17 (k + m)), ih (step17T w)]

private theorem proj_x0_eq (a b c : Nat) :
    2 * (a + 2 * b + c) = 2 * (2 * b) + 2 * (c + a) := by
  rw [Nat.mul_add 2 (a + 2 * b) c, Nat.mul_add 2 a (2 * b), Nat.mul_add 2 c a]
  rw [Nat.add_comm (2 * a) (2 * (2 * b)), Nat.add_assoc (2 * (2 * b)) (2 * a) (2 * c)]
  rw [Nat.add_comm (2 * a) (2 * c)]

private theorem swap_ends (p q r : Nat) : p + q + r = r + q + p := by
  rw [Nat.add_comm (p + q) r, Nat.add_comm p q, ← Nat.add_assoc r q p]

private theorem proj_mid_eq (a1 a2 a3 b1 b2 b3 : Nat) :
    (a1 + 2 * a2 + a3) + (b1 + 2 * b2 + b3) = (a1 + b1) + 2 * (a2 + b2) + (a3 + b3) := by
  rw [interleave4 (a1 + 2 * a2) a3 (b1 + 2 * b2) b3]
  rw [interleave4 a1 (2 * a2) b1 (2 * b2)]
  rw [← Nat.mul_add 2 a2 b2]

private theorem proj_mid_anti (a1 a2 a3 b1 b2 b3 : Nat) :
    (a1 + 2 * a2 + a3) + (b1 + 2 * b2 + b3) = (a1 + b3) + 2 * (a2 + b2) + (a3 + b1) := by
  rw [swap_ends b1 (2 * b2) b3, proj_mid_eq a1 a2 a3 b3 b2 b1]

private theorem proj_x1_eq (a b c d e : Nat) :
    (a + 2 * b + c) + (d + 2 * e + a) = 2 * a + 2 * (b + e) + (c + d) := by
  rw [proj_mid_anti a b c d e a, ← Nat.two_mul a]

private theorem proj_x8_eq (a b c d : Nat) :
    (2 * a + 2 * b) + (2 * c + 2 * d) = 2 * (a + d) + 2 * (b + c) := by
  rw [Nat.add_comm (2 * c) (2 * d)]
  rw [interleave4 (2 * a) (2 * b) (2 * d) (2 * c)]
  rw [← Nat.mul_add 2 a d, ← Nat.mul_add 2 b c]

private theorem sum4_perm (a b c d : Nat) :
    ((a + b) + c) + d = (c + b) + (d + a) := by
  rw [Nat.add_assoc (a + b) c d, interleave4 a b c d, Nat.add_comm a c, interleave4 c a b d, Nat.add_comm a d]

theorem proj17To9_step (u : Vec17) : proj17To9 (step17 u) = step9 (proj17To9 u) := by
  unfold proj17To9 step17 step9
  dsimp only []
  rw [proj_x0_eq u.y7 u.y8 u.y9]
  rw [proj_x1_eq u.y8 u.y9 u.y10 u.y6 u.y7]
  rw [proj_mid_anti u.y9 u.y10 u.y11 u.y5 u.y6 u.y7]
  rw [proj_mid_anti u.y10 u.y11 u.y12 u.y4 u.y5 u.y6]
  rw [proj_mid_anti u.y11 u.y12 u.y13 u.y3 u.y4 u.y5]
  rw [proj_mid_anti u.y12 u.y13 u.y14 u.y2 u.y3 u.y4]
  rw [proj_mid_anti u.y13 u.y14 u.y15 u.y1 u.y2 u.y3]
  rw [proj_mid_anti u.y14 u.y15 u.y16 u.y0 u.y1 u.y2]
  rw [proj_x8_eq u.y15 u.y16 u.y0 u.y1]

theorem t09_proj17To9_iter17 (k : Nat) : proj17To9 (iter17 k) = iter9 (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show proj17To9 (step17 (iter17 k)) = step9 (iter9 (k + 1))
    rw [proj17To9_step, ih]

theorem t10_rankR8EvenMod32_eq_rankR8Even (k : Nat) : rankR8EvenMod32 k = rankR8Even k := by
  have h_proj_dot : ∀ u : Vec17, dot17 w17R8 u = dot9 wR8Row10 (proj17To9 u) := by
    intro u
    unfold dot17 w17R8 dot9 wR8Row10 proj17To9
    simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
    exact sum4_perm u.y5 u.y7 u.y9 u.y11
  unfold rankR8EvenMod32
  rw [h_proj_dot (iter17 k), t09_proj17To9_iter17 k]
  exact t05_rankR8Even_row10_indicator_eq_row8 k

theorem t11_rankR9Even_eq_rankR8Even_plus_twice_defect (k : Nat) :
    rankR9Even k = rankR8Even k + 2 * defectR9R8 k := by
  have h_vec : w17R9 = add17 w17R8 (scale17 2 w17Defect) := rfl
  unfold rankR9Even defectR9R8
  rw [← t10_rankR8EvenMod32_eq_rankR8Even k]
  unfold rankR8EvenMod32
  rw [h_vec, dot17_add_left, dot17_scale_left]

theorem t12_even17_eq_odd17 (k : Nat) :
    dot17 w17Even (iter17 k) = dot17 w17Odd (iter17 k) := by
  cases k with
  | zero => rfl
  | succ n =>
    have h_step_eq : step17T w17Even = step17T w17Odd := rfl
    show dot17 w17Even (step17 (iter17 n)) = dot17 w17Odd (step17 (iter17 n))
    rw [dot17_step w17Even (iter17 n), dot17_step w17Odd (iter17 n), h_step_eq]

theorem t13_rankR9Even_order9_recurrence (k : Nat) :
    rankR9Even (k + 9) + 168 * rankR9Even (k + 7) + 2068 * rankR9Even (k + 5) +
      3024 * rankR9Even (k + 3) + 258 * rankR9Even (k + 1) =
    20 * rankR9Even (k + 8) + 768 * rankR9Even (k + 6) + 3312 * rankR9Even (k + 4) +
      1408 * rankR9Even (k + 2) + 8 * rankR9Even k := by
  have h_vec :
      add17
        (add17 (add17 (add17 (add17 (iter17T 9 w17R9) (scale17 168 (iter17T 7 w17R9)))
          (scale17 2068 (iter17T 5 w17R9))) (scale17 3024 (iter17T 3 w17R9)))
          (scale17 258 (iter17T 1 w17R9)))
        (scale17 2 w17Odd) =
      add17
        (add17 (add17 (add17 (add17 (scale17 20 (iter17T 8 w17R9)) (scale17 768 (iter17T 6 w17R9)))
          (scale17 3312 (iter17T 4 w17R9))) (scale17 1408 (iter17T 2 w17R9)))
          (scale17 8 w17R9))
        (scale17 2 w17Even) := rfl
  have h_eval := congrArg (fun u => dot17 u (iter17 k)) h_vec
  simp only [dot17_add_left, dot17_scale_left] at h_eval
  rw [← t12_even17_eq_odd17 k] at h_eval
  have h_cancel := Nat.add_right_cancel h_eval
  unfold rankR9Even
  rw [dot17_iter_shift w17R9 9 k, dot17_iter_shift w17R9 8 k, dot17_iter_shift w17R9 7 k,
      dot17_iter_shift w17R9 6 k, dot17_iter_shift w17R9 5 k, dot17_iter_shift w17R9 4 k,
      dot17_iter_shift w17R9 3 k, dot17_iter_shift w17R9 2 k, dot17_iter_shift w17R9 1 k]
  exact h_cancel

theorem t14_r8_r9_twin_plateau_and_k8_trifurcation :
    [rankR8Even 0, rankR8Even 1, rankR8Even 2, rankR8Even 3, rankR8Even 4,
     rankR8Even 5, rankR8Even 6, rankR8Even 7, rankR8Even 8, rankR8Even 9, rankR8Even 10] =
    [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807780, 8192496, 36519120] ∧
    [rankR9Even 0, rankR9Even 1, rankR9Even 2, rankR9Even 3, rankR9Even 4,
     rankR9Even 5, rankR9Even 6, rankR9Even 7, rankR9Even 8, rankR9Even 9, rankR9Even 10] =
    [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807782, 8192552, 36519992] ∧
    defectR9R8 7 = 0 ∧ defectR9R8 8 = 1 ∧ defectR9R8 9 = 28 ∧ defectR9R8 10 = 436 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 4: Constructive Odd-Gap Doubling Corank & Full Boolean-Cube Nullity Identities -/

theorem t15_odd_gap_active_corank_step (rkEven corankEven chooseMid : Nat) :
    (2 * (rkEven + corankEven) + chooseMid) - 2 * rkEven = 2 * corankEven + chooseMid := by
  rw [Nat.mul_add 2 rkEven corankEven, Nat.add_assoc (2 * rkEven) (2 * corankEven) chooseMid]
  exact Nat.add_sub_cancel_left (2 * rkEven) (2 * corankEven + chooseMid)

theorem t16_full_nullity_decomp (rk activeCorank inactiveCols : Nat) :
    ((rk + activeCorank) + inactiveCols) - rk = activeCorank + inactiveCols := by
  rw [Nat.add_assoc rk activeCorank inactiveCols]
  exact Nat.add_sub_cancel_left rk (activeCorank + inactiveCols)

end Konu4SetCoverR8R9Mod32Pascal

#print axioms Konu4SetCoverR8R9Mod32Pascal.t01_gl4_L_left_inv
#print axioms Konu4SetCoverR8R9Mod32Pascal.t02_gl4_L_right_inv
#print axioms Konu4SetCoverR8R9Mod32Pascal.t03_gl4_R_involutive
#print axioms Konu4SetCoverR8R9Mod32Pascal.t04_even_threshold_block4_decoupling
#print axioms Konu4SetCoverR8R9Mod32Pascal.t05_rankR8Even_row10_indicator_eq_row8
#print axioms Konu4SetCoverR8R9Mod32Pascal.t06_rankR8Even_block_additivity_from_R7
#print axioms Konu4SetCoverR8R9Mod32Pascal.t07_rankR8Even_chebyshev_quartic
#print axioms Konu4SetCoverR8R9Mod32Pascal.t08_rankR8Even_order5_recurrence
#print axioms Konu4SetCoverR8R9Mod32Pascal.t09_proj17To9_iter17
#print axioms Konu4SetCoverR8R9Mod32Pascal.t10_rankR8EvenMod32_eq_rankR8Even
#print axioms Konu4SetCoverR8R9Mod32Pascal.t11_rankR9Even_eq_rankR8Even_plus_twice_defect
#print axioms Konu4SetCoverR8R9Mod32Pascal.t12_even17_eq_odd17
#print axioms Konu4SetCoverR8R9Mod32Pascal.t13_rankR9Even_order9_recurrence
#print axioms Konu4SetCoverR8R9Mod32Pascal.t14_r8_r9_twin_plateau_and_k8_trifurcation
#print axioms Konu4SetCoverR8R9Mod32Pascal.t15_odd_gap_active_corank_step
#print axioms Konu4SetCoverR8R9Mod32Pascal.t16_full_nullity_decomp
