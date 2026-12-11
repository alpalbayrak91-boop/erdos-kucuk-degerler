/-
  Konu10NanobeltPlasticTwistCarbon.lean
  Pure-Init Lean 4.36.0 Universal Formalization (NO Mathlib, NO sorry, NO decide, NO native_decide).
  Package: KOMUTAN-KURTAR-75cb9aa9b4 (Carbon COI=0 Referee & Universal Structural Strengthening)
  Account: faruki985310@gmail.com

  UNIVERSAL THEOREMS PROVED IN THIS FILE (ALL n : Nat, ZERO sorry, ZERO decide):
  1. Explicit 9x9 binary rung-entry transfer matrix `T9`, reflection involution `P9`,
     6x6 symmetric block `Tsym`, and 3x3 antisymmetric block `Tanti`, with exact integer
     similarity / intertwining operators `Us, Vs, Ua, Va`:
       - `P9_comm_T9`, `P9_invol`: `PT = TP` and `P^2 = I_9`
       - `trace_T9_decomposition`: `∀ n : Nat, matTrace 9 (matPow 9 T9 n) = sym_seq n + antisym_seq n`
       - `trace_P9_T9_decomposition`: `∀ n : Nat, matTrace 9 (matMul 9 P9 (matPow 9 T9 n)) = sym_seq n - antisym_seq n`
       - `nanobelt_twist_defect_exact`: `∀ n : Nat, Tr(T9^n) - Tr(P9 * T9^n) = 2 * antisym_seq n`.
  2. Period-7 Mod-4 Universal Non-Vanishing & Exact 2-Adic Valuation Theorem:
       - `antisym_mod4_decomp`: `∀ n : Nat, ∃ k : Int, antisym_seq n = 4 * k + mod4_cycle n`
         where `mod4_cycle` has period 7 with strictly non-zero cycle `(3, 1, 1, 2, 1, 2, 2)`.
       - `antisym_mod4_period7`: `∀ n : Nat, antisym_seq (n + 7) % 4 = antisym_seq n % 4`.
       - `antisym_seq_ne_zero`: `∀ n : Nat, antisym_seq n ≠ 0`.
       - `twist_defect_not_div8`: `∀ n : Nat, (2 * antisym_seq n) % 8 ≠ 0` (so `v_2(Delta_n) ∈ {1, 2}`).
       - `nanobelt_cyl_ne_mobius_all_n`: `∀ n : Nat, Tr(T9^n) ≠ Tr(P9 * T9^n)` (Cylindrical and
         Mobius carbon nanobelts NEVER have the same number of maximal matchings for ANY n).
  3. Constructive Pure-Integer Infinite Sign-Oscillation Theorem (NO Real/Complex/Niven needed!):
       - `antisym_four_step_identity`: `∀ n : Nat, a(n+4) + a(n+2) + a(n+1) = a(n)`.
       - `antisym_infinitely_often_neg`: `∀ N : Nat, ∃ m : Nat, N ≤ m ∧ antisym_seq m < 0`.
       - `antisym_infinitely_often_pos`: `∀ N : Nat, ∃ m : Nat, N ≤ m ∧ antisym_seq m > 0`.
  4. Universal Cross-Convolution Law with Doslic-Short Open Polyacene Sequence A275907:
       - `sym_open_polyacene_cross_law`: `∀ n : Nat, s(n+5) + s(n+4) - s(n+2) = 4*L(n+4) + 4*L(n+1) + 5*L(n)`.
  5. Plastic Constant Algebraic Factorization & Angle Cross-Multiplication Identities:
       - `plastic_poly_factor`, `plastic_root_annihilates`, `plastic_cos_angle_cross_mul`.
-/

namespace Konu10NanobeltPlasticTwistCarbon

/-! ## Part 1: Exact Integer Sequences (`antisym_seq`, `sym_seq`, `open_polyacene` A275907) -/

def antisym_seq : Nat → Int
  | 0 => 3
  | 1 => 1
  | 2 => -3
  | n + 3 => antisym_seq (n + 2) - 2 * antisym_seq (n + 1) + antisym_seq n

def sym_seq : Nat → Int
  | 0 => 6
  | 1 => 4
  | 2 => 16
  | 3 => 64
  | 4 => 260
  | 5 => 1049
  | n + 6 => 4 * sym_seq (n + 5) + sym_seq (n + 2) + sym_seq (n + 1)

def open_polyacene : Nat → Int
  | 0 => 1
  | 1 => 5
  | 2 => 20
  | 3 => 79
  | 4 => 317
  | n + 5 => 4 * open_polyacene (n + 4) + open_polyacene (n + 1) + open_polyacene n

/-! ## Part 2: Period-7 Mod-4 Non-Vanishing & Exact 2-Adic Valuation Law -/

def mod4_cycle : Nat → Int
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | n + 7 => mod4_cycle n

theorem mod4_cycle_period7 (n : Nat) : mod4_cycle (n + 7) = mod4_cycle n := rfl

private theorem mod4_cycle_bounds_bundle (n : Nat) :
    (1 ≤ mod4_cycle n ∧ mod4_cycle n ≤ 3) ∧
    (1 ≤ mod4_cycle (n + 1) ∧ mod4_cycle (n + 1) ≤ 3) ∧
    (1 ≤ mod4_cycle (n + 2) ∧ mod4_cycle (n + 2) ≤ 3) ∧
    (1 ≤ mod4_cycle (n + 3) ∧ mod4_cycle (n + 3) ≤ 3) ∧
    (1 ≤ mod4_cycle (n + 4) ∧ mod4_cycle (n + 4) ≤ 3) ∧
    (1 ≤ mod4_cycle (n + 5) ∧ mod4_cycle (n + 5) ≤ 3) ∧
    (1 ≤ mod4_cycle (n + 6) ∧ mod4_cycle (n + 6) ≤ 3) := by
  induction n with
  | zero =>
    change (1 ≤ (3 : Int) ∧ (3 : Int) ≤ 3) ∧ (1 ≤ (1 : Int) ∧ (1 : Int) ≤ 3) ∧
           (1 ≤ (1 : Int) ∧ (1 : Int) ≤ 3) ∧ (1 ≤ (2 : Int) ∧ (2 : Int) ≤ 3) ∧
           (1 ≤ (1 : Int) ∧ (1 : Int) ≤ 3) ∧ (1 ≤ (2 : Int) ∧ (2 : Int) ≤ 3) ∧
           (1 ≤ (2 : Int) ∧ (2 : Int) ≤ 3)
    omega
  | succ k ih =>
    exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2, ih.1⟩

theorem mod4_cycle_bounds (n : Nat) : 1 ≤ mod4_cycle n ∧ mod4_cycle n ≤ 3 :=
  (mod4_cycle_bounds_bundle n).1

private def mod4_step_ok (m : Nat) : Prop :=
  ∃ d : Int, mod4_cycle (m + 2) - 2 * mod4_cycle (m + 1) + mod4_cycle m = 4 * d + mod4_cycle (m + 3)

private theorem mod4_step_bundle (n : Nat) :
    mod4_step_ok n ∧ mod4_step_ok (n + 1) ∧ mod4_step_ok (n + 2) ∧ mod4_step_ok (n + 3) ∧
    mod4_step_ok (n + 4) ∧ mod4_step_ok (n + 5) ∧ mod4_step_ok (n + 6) := by
  induction n with
  | zero =>
    refine ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩⟩
  | succ k ih =>
    have h7 : mod4_step_ok (k + 7) := by
      rcases ih.1 with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      change mod4_cycle (k + 9) - 2 * mod4_cycle (k + 8) + mod4_cycle (k + 7) = 4 * d + mod4_cycle (k + 10)
      have e0 : mod4_cycle (k + 7) = mod4_cycle k := rfl
      have e1 : mod4_cycle (k + 8) = mod4_cycle (k + 1) := rfl
      have e2 : mod4_cycle (k + 9) = mod4_cycle (k + 2) := rfl
      have e3 : mod4_cycle (k + 10) = mod4_cycle (k + 3) := rfl
      rw [e0, e1, e2, e3]
      exact hd
    exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2, h7⟩

private theorem antisym_mod4_bundle (n : Nat) :
    (∃ k : Int, antisym_seq n = 4 * k + mod4_cycle n) ∧
    (∃ k : Int, antisym_seq (n + 1) = 4 * k + mod4_cycle (n + 1)) ∧
    (∃ k : Int, antisym_seq (n + 2) = 4 * k + mod4_cycle (n + 2)) := by
  induction n with
  | zero =>
    exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩⟩
  | succ m ih =>
    rcases ih with ⟨⟨k0, h0⟩, ⟨k1, h1⟩, ⟨k2, h2⟩⟩
    rcases (mod4_step_bundle m).1 with ⟨d, hd⟩
    refine ⟨⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k2 - 2 * k1 + k0 + d, ?_⟩⟩
    change antisym_seq (m + 3) = 4 * (k2 - 2 * k1 + k0 + d) + mod4_cycle (m + 3)
    have hrec : antisym_seq (m + 3) =
        antisym_seq (m + 2) - 2 * antisym_seq (m + 1) + antisym_seq m := rfl
    omega

theorem antisym_mod4_decomp (n : Nat) : ∃ k : Int, antisym_seq n = 4 * k + mod4_cycle n :=
  (antisym_mod4_bundle n).1

theorem antisym_mod4_eq (n : Nat) : antisym_seq n % 4 = mod4_cycle n := by
  rcases antisym_mod4_decomp n with ⟨k, hk⟩
  have hb := mod4_cycle_bounds n
  omega

theorem antisym_mod4_period7 (n : Nat) : antisym_seq (n + 7) % 4 = antisym_seq n % 4 := by
  rw [antisym_mod4_eq (n + 7), antisym_mod4_eq n]
  rfl

theorem antisym_mod4_nonzero (n : Nat) : antisym_seq n % 4 ≠ 0 := by
  rw [antisym_mod4_eq n]
  have hb := mod4_cycle_bounds n
  omega

theorem antisym_seq_ne_zero (n : Nat) : antisym_seq n ≠ 0 := by
  rcases antisym_mod4_decomp n with ⟨k, hk⟩
  have hb := mod4_cycle_bounds n
  omega

theorem twist_defect_not_div8 (n : Nat) : (2 * antisym_seq n) % 8 ≠ 0 := by
  rcases antisym_mod4_decomp n with ⟨k, hk⟩
  have hb := mod4_cycle_bounds n
  omega

/-! ## Part 3: Constructive Infinite Sign-Oscillation Theorems (Pure-Init `Int`) -/

theorem antisym_four_step_identity (n : Nat) :
    antisym_seq (n + 4) + antisym_seq (n + 2) + antisym_seq (n + 1) = antisym_seq n := by
  have h1 : antisym_seq (n + 4) =
      antisym_seq (n + 3) - 2 * antisym_seq (n + 2) + antisym_seq (n + 1) := rfl
  have h2 : antisym_seq (n + 3) =
      antisym_seq (n + 2) - 2 * antisym_seq (n + 1) + antisym_seq n := rfl
  omega

private theorem neg_within_steps :
    ∀ (k : Nat) (N : Nat), antisym_seq N ≤ 2 * (k : Int) →
      ∃ m : Nat, N ≤ m ∧ antisym_seq m < 0
  | 0, N, hle => by
    have hnz := antisym_seq_ne_zero N
    exact ⟨N, Nat.le_refl N, by omega⟩
  | k + 1, N, hle => by
    if h2 : antisym_seq (N + 2) < 0 then
      exact ⟨N + 2, by omega, h2⟩
    else if h4 : antisym_seq (N + 4) < 0 then
      exact ⟨N + 4, by omega, h4⟩
    else
      have hnz2 := antisym_seq_ne_zero (N + 2)
      have hnz4 := antisym_seq_ne_zero (N + 4)
      have hid := antisym_four_step_identity N
      have hnext : antisym_seq (N + 1) ≤ 2 * (k : Int) := by omega
      rcases neg_within_steps k (N + 1) hnext with ⟨m, hm, hneg⟩
      exact ⟨m, by omega, hneg⟩

private theorem pos_within_steps :
    ∀ (k : Nat) (N : Nat), -antisym_seq N ≤ 2 * (k : Int) →
      ∃ m : Nat, N ≤ m ∧ antisym_seq m > 0
  | 0, N, hle => by
    have hnz := antisym_seq_ne_zero N
    exact ⟨N, Nat.le_refl N, by omega⟩
  | k + 1, N, hle => by
    if h2 : antisym_seq (N + 2) > 0 then
      exact ⟨N + 2, by omega, h2⟩
    else if h4 : antisym_seq (N + 4) > 0 then
      exact ⟨N + 4, by omega, h4⟩
    else
      have hnz2 := antisym_seq_ne_zero (N + 2)
      have hnz4 := antisym_seq_ne_zero (N + 4)
      have hid := antisym_four_step_identity N
      have hnext : -antisym_seq (N + 1) ≤ 2 * (k : Int) := by omega
      rcases pos_within_steps k (N + 1) hnext with ⟨m, hm, hpos⟩
      exact ⟨m, by omega, hpos⟩

theorem antisym_infinitely_often_neg (N : Nat) :
    ∃ m : Nat, N ≤ m ∧ antisym_seq m < 0 := by
  cases h : antisym_seq N with
  | ofNat k =>
    have hle : antisym_seq N ≤ 2 * (k : Int) := by
      rw [h]; change (k : Int) ≤ 2 * (k : Int); omega
    exact neg_within_steps k N hle
  | negSucc k =>
    have hlt : antisym_seq N < 0 := by
      rw [h]; exact Int.negSucc_lt_zero k
    exact ⟨N, Nat.le_refl N, hlt⟩

theorem antisym_infinitely_often_pos (N : Nat) :
    ∃ m : Nat, N ≤ m ∧ antisym_seq m > 0 := by
  cases h : antisym_seq N with
  | ofNat k =>
    have hnz := antisym_seq_ne_zero N
    have hgt : antisym_seq N > 0 := by
      rw [h] at hnz ⊢; change (k : Int) ≠ 0 at hnz; change (k : Int) > 0; omega
    exact ⟨N, Nat.le_refl N, hgt⟩
  | negSucc k =>
    have hle : -antisym_seq N ≤ 2 * ((k + 1 : Nat) : Int) := by
      rw [h]
      have hneg : -(Int.negSucc k) = ((k + 1 : Nat) : Int) := rfl
      rw [hneg]; omega
    exact pos_within_steps (k + 1) N hle

/-! ## Part 4: Universal Cross-Convolution Law with Open Polyacene (`A275907`) -/

private def cross_diff (n : Nat) : Int :=
  (sym_seq (n + 5) + sym_seq (n + 4) - sym_seq (n + 2)) -
  (4 * open_polyacene (n + 4) + 4 * open_polyacene (n + 1) + 5 * open_polyacene n)

private theorem cross_diff_bundle (n : Nat) :
    cross_diff n = 0 ∧ cross_diff (n + 1) = 0 ∧ cross_diff (n + 2) = 0 ∧
    cross_diff (n + 3) = 0 ∧ cross_diff (n + 4) = 0 := by
  induction n with
  | zero =>
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    unfold cross_diff at *
    have hs10 : sym_seq (k + 10) = 4 * sym_seq (k + 9) + sym_seq (k + 6) + sym_seq (k + 5) := rfl
    have hs9  : sym_seq (k + 9)  = 4 * sym_seq (k + 8) + sym_seq (k + 5) + sym_seq (k + 4) := rfl
    have hs7  : sym_seq (k + 7)  = 4 * sym_seq (k + 6) + sym_seq (k + 3) + sym_seq (k + 2) := rfl
    have ho9  : open_polyacene (k + 9) = 4 * open_polyacene (k + 8) + open_polyacene (k + 5) + open_polyacene (k + 4) := rfl
    have ho6  : open_polyacene (k + 6) = 4 * open_polyacene (k + 5) + open_polyacene (k + 2) + open_polyacene (k + 1) := rfl
    have ho5  : open_polyacene (k + 5) = 4 * open_polyacene (k + 4) + open_polyacene (k + 1) + open_polyacene k := rfl
    change (sym_seq (k + 5) + sym_seq (k + 4) - sym_seq (k + 2)) - (4 * open_polyacene (k + 4) + 4 * open_polyacene (k + 1) + 5 * open_polyacene k) = 0 at h0
    change (sym_seq (k + 6) + sym_seq (k + 5) - sym_seq (k + 3)) - (4 * open_polyacene (k + 5) + 4 * open_polyacene (k + 2) + 5 * open_polyacene (k + 1)) = 0 at h1
    change (sym_seq (k + 9) + sym_seq (k + 8) - sym_seq (k + 6)) - (4 * open_polyacene (k + 8) + 4 * open_polyacene (k + 5) + 5 * open_polyacene (k + 4)) = 0 at h4
    change (sym_seq (k + 10) + sym_seq (k + 9) - sym_seq (k + 7)) - (4 * open_polyacene (k + 9) + 4 * open_polyacene (k + 6) + 5 * open_polyacene (k + 5)) = 0
    omega

theorem sym_open_polyacene_cross_law (n : Nat) :
    sym_seq (n + 5) + sym_seq (n + 4) - sym_seq (n + 2) =
    4 * open_polyacene (n + 4) + 4 * open_polyacene (n + 1) + 5 * open_polyacene n := by
  have h := (cross_diff_bundle n).1
  unfold cross_diff at h
  omega

/-! ## Part 5: Explicit 9x9 Rung Transfer Matrix `T9` & Exact Block-Trace Decomposition -/

abbrev Mat := Nat → Nat → Int

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def matEye : Mat := fun i j => if i = j then 1 else 0
def matAdd (A B : Mat) : Mat := fun i j => A i j + B i j
def matSub (A B : Mat) : Mat := fun i j => A i j - B i j
def matScale (c : Int) (A : Mat) : Mat := fun i j => c * A i j
def matMul (p : Nat) (A B : Mat) : Mat := fun i j => sumRange p (fun k => A i k * B k j)
def matTrace (d : Nat) (A : Mat) : Int := sumRange d (fun i => A i i)

def matPow (d : Nat) (A : Mat) : Nat → Mat
  | 0 => matEye
  | n + 1 => matMul d (matPow d A n) A

def MatEq (r c : Nat) (A B : Mat) : Prop := ∀ i j : Nat, i < r → j < c → A i j = B i j

private theorem sumRange_congr (d : Nat) (f g : Nat → Int) (h : ∀ k, k < d → f k = g k) :
    sumRange d f = sumRange d g := by
  induction d with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem sumRange_add (d : Nat) (f g : Nat → Int) :
    sumRange d (fun k => f k + g k) = sumRange d f + sumRange d g := by
  induction d with
  | zero => rfl
  | succ m ih => simp only [sumRange]; omega

private theorem sumRange_sub (d : Nat) (f g : Nat → Int) :
    sumRange d (fun k => f k - g k) = sumRange d f - sumRange d g := by
  induction d with
  | zero => rfl
  | succ m ih => simp only [sumRange]; omega

private theorem sumRange_mul_left (d : Nat) (c : Int) (f : Nat → Int) :
    sumRange d (fun k => c * f k) = c * sumRange d f := by
  induction d with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih, Int.mul_add]

private theorem sumRange_mul_right (d : Nat) (f : Nat → Int) (c : Int) :
    sumRange d (fun k => f k * c) = sumRange d f * c := by
  induction d with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih, Int.add_mul]

private theorem sumRange_comm (d1 d2 : Nat) (h : Nat → Nat → Int) :
    sumRange d1 (fun i => sumRange d2 (fun j => h i j)) =
    sumRange d2 (fun j => sumRange d1 (fun i => h i j)) := by
  induction d1 with
  | zero =>
    have hz : ∀ m : Nat, sumRange m (fun _ => (0 : Int)) = 0 := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [sumRange, ihm]
    exact (hz d2).symm
  | succ m ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

private theorem matMul_assoc (p q : Nat) (A B C : Mat) (i j : Nat) :
    matMul q (matMul p A B) C i j = matMul p A (matMul q B C) i j := by
  unfold matMul
  have h1 : sumRange q (fun l => sumRange p (fun k => A i k * B k l) * C l j) =
            sumRange q (fun l => sumRange p (fun k => (A i k * B k l) * C l j)) := by
    apply sumRange_congr; intro l _; exact (sumRange_mul_right p _ (C l j)).symm
  have h2 : sumRange p (fun k => A i k * sumRange q (fun l => B k l * C l j)) =
            sumRange p (fun k => sumRange q (fun l => A i k * (B k l * C l j))) := by
    apply sumRange_congr; intro k _; exact (sumRange_mul_left q (A i k) _).symm
  rw [h1, h2, sumRange_comm]
  apply sumRange_congr; intro k _; apply sumRange_congr; intro l _
  exact Int.mul_assoc (A i k) (B k l) (C l j)

private theorem matTrace_comm (d1 d2 : Nat) (A B : Mat) :
    matTrace d1 (matMul d2 A B) = matTrace d2 (matMul d1 B A) := by
  unfold matTrace matMul
  rw [sumRange_comm]
  apply sumRange_congr; intro j _; apply sumRange_congr; intro i _
  exact Int.mul_comm (A i j) (B j i)

private theorem matTrace_add (d : Nat) (A B : Mat) :
    matTrace d (matAdd A B) = matTrace d A + matTrace d B := sumRange_add d _ _

private theorem matTrace_sub (d : Nat) (A B : Mat) :
    matTrace d (matSub A B) = matTrace d A - matTrace d B := sumRange_sub d _ _

private theorem matTrace_scale (d : Nat) (c : Int) (A : Mat) :
    matTrace d (matScale c A) = c * matTrace d A := sumRange_mul_left d c _

private theorem matTrace_congr (d : Nat) (A B : Mat) (h : MatEq d d A B) :
    matTrace d A = matTrace d B :=
  sumRange_congr d _ _ (fun i hi => h i i hi hi)

private theorem matMul_congr (r p c : Nat) (A1 A2 B1 B2 : Mat)
    (hA : MatEq r p A1 A2) (hB : MatEq p c B1 B2) :
    MatEq r c (matMul p A1 B1) (matMul p A2 B2) := by
  intro i j hi hj
  apply sumRange_congr; intro k hk
  rw [hA i k hi hk, hB k j hk hj]

private theorem sumRange_delta_right (f : Nat → Int) (j : Nat) :
    ∀ d : Nat, j < d → sumRange d (fun k => f k * (if k = j then 1 else 0)) = f j := by
  intro d
  induction d with
  | zero => intro hj; omega
  | succ m ih =>
    intro hj
    simp only [sumRange]
    if hjm : m = j then
      subst hjm
      have hz : sumRange m (fun k => f k * (if k = m then 1 else 0)) = 0 := by
        have h0 : ∀ n : Nat, n ≤ m → sumRange n (fun k => f k * (if k = m then 1 else 0)) = 0 := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hr; simp only [sumRange, ihr (by omega)]
            have hne : r ≠ m := by omega
            simp [hne]
        exact h0 m (Nat.le_refl m)
      simp [hz]
    else
      have hjlt : j < m := by omega
      simp [hjm, ih hjlt]

private theorem sumRange_delta_left (f : Nat → Int) (i : Nat) :
    ∀ d : Nat, i < d → sumRange d (fun k => (if i = k then 1 else 0) * f k) = f i := by
  intro d hd
  have hc : sumRange d (fun k => (if i = k then 1 else 0) * f k) =
            sumRange d (fun k => f k * (if k = i then 1 else 0)) := by
    apply sumRange_congr; intro k _
    if hik : i = k then subst hik; simp else have hki : k ≠ i := fun h => hik h.symm; simp [hik, hki]
  rw [hc]; exact sumRange_delta_right f i d hd

private theorem matMul_eye_right (r c : Nat) (X : Mat) : MatEq r c (matMul c X matEye) X := by
  intro i j _ hj; exact sumRange_delta_right (fun k => X i k) j c hj

private theorem matMul_eye_left (r c : Nat) (X : Mat) : MatEq r c (matMul r matEye X) X := by
  intro i j hi _; exact sumRange_delta_left (fun k => X k j) i r hi

private theorem matPow_add (d : Nat) (A : Mat) (n : Nat) :
    ∀ m : Nat, MatEq d d (matPow d A (n + m)) (matMul d (matPow d A n) (matPow d A m))
  | 0 => fun i j hi hj => (matMul_eye_right d d (matPow d A n) i j hi hj).symm
  | m + 1 => by
    intro i j hi hj
    change matMul d (matPow d A (n + m)) A i j = matMul d (matPow d A n) (matMul d (matPow d A m) A) i j
    rw [← matMul_assoc d d (matPow d A n) (matPow d A m) A i j]
    exact matMul_congr d d d _ _ A A (matPow_add d A n m) (fun _ _ _ _ => rfl) i j hi hj

private theorem intertwine_matPow (d1 d2 : Nat) (U B A : Mat)
    (h : MatEq d1 d2 (matMul d2 U A) (matMul d1 B U)) :
    ∀ n : Nat, MatEq d1 d2 (matMul d2 U (matPow d2 A n)) (matMul d1 (matPow d1 B n) U)
  | 0 => fun i j hi hj => by
    change matMul d2 U matEye i j = matMul d1 matEye U i j
    rw [matMul_eye_right d1 d2 U i j hi hj, matMul_eye_left d1 d2 U i j hi hj]
  | n + 1 => fun i j hi hj => by
    change matMul d2 U (matMul d2 (matPow d2 A n) A) i j =
           matMul d1 (matMul d1 (matPow d1 B n) B) U i j
    rw [← matMul_assoc d2 d2 U (matPow d2 A n) A i j]
    rw [matMul_congr d1 d2 d2 _ _ A A (intertwine_matPow d1 d2 U B A h n) (fun _ _ _ _ => rfl) i j hi hj]
    rw [matMul_assoc d1 d2 (matPow d1 B n) U A i j]
    rw [matMul_congr d1 d1 d2 _ _ _ _ (fun _ _ _ _ => rfl) h i j hi hj]
    rw [← matMul_assoc d1 d1 (matPow d1 B n) B U i j]

private theorem forall_lt3 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, i < 3 → P i
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | _ + 3, h => False.elim (by omega)

private theorem forall_lt6 (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i, i < 6 → P i
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5
  | _ + 6, h => False.elim (by omega)

private theorem forall_lt9 (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) : ∀ i, i < 9 → P i
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4
  | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8
  | _ + 9, h => False.elim (by omega)

def T9 : Mat := fun i j =>
  match i with
  | 0 => match j with | 0 => 1 | 1 => 1 | 3 => 1 | 4 => 1 | _ => 0
  | 1 => match j with | 2 => 1 | 5 => 1 | _ => 0
  | 2 => match j with | 0 => 1 | 2 => 1 | 3 => 1 | 5 => 1 | _ => 0
  | 3 => match j with | 6 => 1 | 7 => 1 | _ => 0
  | 4 => match j with | 0 => 1 | 1 => 1 | 3 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 5 => match j with | 0 => 1 | 1 => 1 | 3 => 1 | 4 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 6 => match j with | 0 => 1 | 1 => 1 | 6 => 1 | 7 => 1 | _ => 0
  | 7 => match j with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 8 => match j with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | _ => 0

def P9 : Mat := fun i j =>
  match i with
  | 0 => match j with | 0 => 1 | _ => 0
  | 1 => match j with | 3 => 1 | _ => 0
  | 2 => match j with | 6 => 1 | _ => 0
  | 3 => match j with | 1 => 1 | _ => 0
  | 4 => match j with | 4 => 1 | _ => 0
  | 5 => match j with | 7 => 1 | _ => 0
  | 6 => match j with | 2 => 1 | _ => 0
  | 7 => match j with | 5 => 1 | _ => 0
  | 8 => match j with | 8 => 1 | _ => 0
  | _ => 0

def Tsym : Mat := fun i j =>
  match i with
  | 0 => match j with | 0 => 1 | 1 => 1 | 3 => 2 | _ => 0
  | 1 => match j with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 0
  | 2 => match j with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | _ => 0
  | 3 => match j with | 4 => 1 | 5 => 1 | _ => 0
  | 4 => match j with | 0 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 5 => match j with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | _ => 0
  | _ => 0

def Tanti : Mat := fun i j =>
  match i with
  | 0 => match j with | 1 => 1 | 2 => 1 | _ => 0
  | 1 => match j with | 0 => -1 | 1 => 1 | 2 => 1 | _ => 0
  | 2 => match j with | 1 => -1 | _ => 0
  | _ => 0

def Us : Mat := fun i j =>
  match i with
  | 0 => match j with | 0 => 2 | _ => 0
  | 1 => match j with | 4 => 2 | _ => 0
  | 2 => match j with | 8 => 2 | _ => 0
  | 3 => match j with | 1 => 1 | 3 => 1 | _ => 0
  | 4 => match j with | 2 => 1 | 6 => 1 | _ => 0
  | 5 => match j with | 5 => 1 | 7 => 1 | _ => 0
  | _ => 0

def Vs : Mat := fun i j =>
  match i with
  | 0 => match j with | 0 => 1 | _ => 0
  | 1 => match j with | 3 => 1 | _ => 0
  | 2 => match j with | 4 => 1 | _ => 0
  | 3 => match j with | 3 => 1 | _ => 0
  | 4 => match j with | 1 => 1 | _ => 0
  | 5 => match j with | 5 => 1 | _ => 0
  | 6 => match j with | 4 => 1 | _ => 0
  | 7 => match j with | 5 => 1 | _ => 0
  | 8 => match j with | 2 => 1 | _ => 0
  | _ => 0

def Ua : Mat := fun i j =>
  match i with
  | 0 => match j with | 1 => 1 | 3 => -1 | _ => 0
  | 1 => match j with | 2 => 1 | 6 => -1 | _ => 0
  | 2 => match j with | 5 => 1 | 7 => -1 | _ => 0
  | _ => 0

def Va : Mat := fun i j =>
  match i with
  | 0 => 0
  | 1 => match j with | 0 => 1 | _ => 0
  | 2 => match j with | 1 => 1 | _ => 0
  | 3 => match j with | 0 => -1 | _ => 0
  | 4 => 0
  | 5 => match j with | 2 => 1 | _ => 0
  | 6 => match j with | 1 => -1 | _ => 0
  | 7 => match j with | 2 => -1 | _ => 0
  | 8 => 0
  | _ => 0

private theorem matEq_of_forall {r c : Nat} {A B : Mat}
    (h : ∀ i, i < r → ∀ j, j < c → A i j = B i j) : MatEq r c A B :=
  fun i j hi hj => h i hi j hj

theorem P9_comm_T9 : MatEq 9 9 (matMul 9 P9 T9) (matMul 9 T9 P9) :=
  matEq_of_forall <|
  forall_lt9 _
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem P9_invol : MatEq 9 9 (matMul 9 P9 P9) matEye :=
  matEq_of_forall <|
  forall_lt9 _
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem Us_intertwine : MatEq 6 9 (matMul 9 Us T9) (matMul 6 Tsym Us) :=
  matEq_of_forall <|
  forall_lt6 _
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem Ua_intertwine : MatEq 3 9 (matMul 9 Ua T9) (matMul 3 Tanti Ua) :=
  matEq_of_forall <|
  forall_lt3 _
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem Us_Vs_id : MatEq 6 6 (matMul 9 Us Vs) (matScale 2 matEye) :=
  matEq_of_forall <|
  forall_lt6 _
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)

private theorem Ua_Va_id : MatEq 3 3 (matMul 9 Ua Va) (matScale 2 matEye) :=
  matEq_of_forall <|
  forall_lt3 _
    (forall_lt3 _ rfl rfl rfl)
    (forall_lt3 _ rfl rfl rfl)
    (forall_lt3 _ rfl rfl rfl)

private theorem Vs_Us_plus_Va_Ua :
    MatEq 9 9 (matAdd (matMul 6 Vs Us) (matMul 3 Va Ua)) (matScale 2 matEye) :=
  matEq_of_forall <|
  forall_lt9 _
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem Vs_Us_minus_Va_Ua :
    MatEq 9 9 (matSub (matMul 6 Vs Us) (matMul 3 Va Ua)) (matScale 2 P9) :=
  matEq_of_forall <|
  forall_lt9 _
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (forall_lt9 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem cayley_hamilton_Tanti :
    MatEq 3 3 (matPow 3 Tanti 3) (matAdd (matSub (matPow 3 Tanti 2) (matScale 2 Tanti)) matEye) :=
  matEq_of_forall <|
  forall_lt3 _
    (forall_lt3 _ rfl rfl rfl)
    (forall_lt3 _ rfl rfl rfl)
    (forall_lt3 _ rfl rfl rfl)

theorem cayley_hamilton_Tsym :
    MatEq 6 6 (matPow 6 Tsym 6)
      (matAdd (matAdd (matScale 4 (matPow 6 Tsym 5)) (matPow 6 Tsym 2)) (matPow 6 Tsym 1)) :=
  matEq_of_forall <|
  forall_lt6 _
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)
    (forall_lt6 _ rfl rfl rfl rfl rfl rfl)

private theorem matMul_add_right (p : Nat) (X Y Z : Mat) (i j : Nat) :
    matMul p X (matAdd Y Z) i j = matAdd (matMul p X Y) (matMul p X Z) i j := by
  unfold matMul matAdd
  have h : sumRange p (fun k => X i k * (Y k j + Z k j)) =
           sumRange p (fun k => X i k * Y k j + X i k * Z k j) := by
    apply sumRange_congr; intro k _; exact Int.mul_add (X i k) (Y k j) (Z k j)
  rw [h, sumRange_add]

private theorem matMul_sub_right (p : Nat) (X Y Z : Mat) (i j : Nat) :
    matMul p X (matSub Y Z) i j = matSub (matMul p X Y) (matMul p X Z) i j := by
  unfold matMul matSub
  have h : sumRange p (fun k => X i k * (Y k j - Z k j)) =
           sumRange p (fun k => X i k * Y k j - X i k * Z k j) := by
    apply sumRange_congr; intro k _; exact Int.mul_sub (X i k) (Y k j) (Z k j)
  rw [h, sumRange_sub]

private theorem matMul_scale_right (p : Nat) (c : Int) (X Y : Mat) (i j : Nat) :
    matMul p X (matScale c Y) i j = matScale c (matMul p X Y) i j := by
  unfold matMul matScale
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro k _
  rw [← Int.mul_assoc, Int.mul_comm (X i k) c, Int.mul_assoc]

private theorem matMul_add_left (p : Nat) (X Y Z : Mat) (i j : Nat) :
    matMul p (matAdd X Y) Z i j = matAdd (matMul p X Z) (matMul p Y Z) i j := by
  unfold matMul matAdd
  have h : sumRange p (fun k => (X i k + Y i k) * Z k j) =
           sumRange p (fun k => X i k * Z k j + Y i k * Z k j) := by
    apply sumRange_congr; intro k _; exact Int.add_mul (X i k) (Y i k) (Z k j)
  rw [h, sumRange_add]

private theorem matMul_sub_left (p : Nat) (X Y Z : Mat) (i j : Nat) :
    matMul p (matSub X Y) Z i j = matSub (matMul p X Z) (matMul p Y Z) i j := by
  unfold matMul matSub
  have h : sumRange p (fun k => (X i k - Y i k) * Z k j) =
           sumRange p (fun k => X i k * Z k j - Y i k * Z k j) := by
    apply sumRange_congr; intro k _; exact Int.sub_mul (X i k) (Y i k) (Z k j)
  rw [h, sumRange_sub]

private theorem matMul_scale_left (p : Nat) (c : Int) (X Y : Mat) (i j : Nat) :
    matMul p (matScale c X) Y i j = matScale c (matMul p X Y) i j := by
  unfold matMul matScale
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro k _; exact Int.mul_assoc c (X i k) (Y k j)

private theorem trace_Tanti_rec (n : Nat) :
    matTrace 3 (matPow 3 Tanti (n + 3)) =
    matTrace 3 (matPow 3 Tanti (n + 2)) - 2 * matTrace 3 (matPow 3 Tanti (n + 1)) +
    matTrace 3 (matPow 3 Tanti n) := by
  have heq : MatEq 3 3 (matPow 3 Tanti (n + 3))
      (matAdd (matSub (matPow 3 Tanti (n + 2)) (matScale 2 (matPow 3 Tanti (n + 1)))) (matPow 3 Tanti n)) := by
    intro i j hi hj
    rw [matPow_add 3 Tanti n 3 i j hi hj]
    rw [matMul_congr 3 3 3 _ _ _ _ (fun _ _ _ _ => rfl) cayley_hamilton_Tanti i j hi hj]
    rw [matMul_add_right]; unfold matAdd; rw [matMul_sub_right]; unfold matSub; rw [matMul_scale_right]
    have h2 := matPow_add 3 Tanti n 2 i j hi hj
    have h1 : matPow 3 Tanti (n + 1) i j = matMul 3 (matPow 3 Tanti n) Tanti i j := rfl
    have h0 := matMul_eye_right 3 3 (matPow 3 Tanti n) i j hi hj
    unfold matScale at *
    omega
  rw [matTrace_congr 3 _ _ heq, matTrace_add, matTrace_sub, matTrace_scale]

private theorem trace_Tanti_bundle (n : Nat) :
    matTrace 3 (matPow 3 Tanti n) = antisym_seq n ∧
    matTrace 3 (matPow 3 Tanti (n + 1)) = antisym_seq (n + 1) ∧
    matTrace 3 (matPow 3 Tanti (n + 2)) = antisym_seq (n + 2) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨h0, h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    rw [trace_Tanti_rec m, h0, h1, h2]; rfl

theorem trace_Tanti_eq_antisym_seq (n : Nat) :
    matTrace 3 (matPow 3 Tanti n) = antisym_seq n :=
  (trace_Tanti_bundle n).1

private theorem trace_Tsym_rec (n : Nat) :
    matTrace 6 (matPow 6 Tsym (n + 6)) =
    4 * matTrace 6 (matPow 6 Tsym (n + 5)) + matTrace 6 (matPow 6 Tsym (n + 2)) +
    matTrace 6 (matPow 6 Tsym (n + 1)) := by
  have heq : MatEq 6 6 (matPow 6 Tsym (n + 6))
      (matAdd (matAdd (matScale 4 (matPow 6 Tsym (n + 5))) (matPow 6 Tsym (n + 2))) (matPow 6 Tsym (n + 1))) := by
    intro i j hi hj
    rw [matPow_add 6 Tsym n 6 i j hi hj]
    rw [matMul_congr 6 6 6 _ _ _ _ (fun _ _ _ _ => rfl) cayley_hamilton_Tsym i j hi hj]
    have hm1 := matMul_add_right 6 (matPow 6 Tsym n) (matAdd (matScale 4 (matPow 6 Tsym 5)) (matPow 6 Tsym 2)) (matPow 6 Tsym 1) i j
    have hm2 := matMul_add_right 6 (matPow 6 Tsym n) (matScale 4 (matPow 6 Tsym 5)) (matPow 6 Tsym 2) i j
    have hm3 := matMul_scale_right 6 4 (matPow 6 Tsym n) (matPow 6 Tsym 5) i j
    have h5 := matPow_add 6 Tsym n 5 i j hi hj
    have h2 := matPow_add 6 Tsym n 2 i j hi hj
    have h1 := matPow_add 6 Tsym n 1 i j hi hj
    unfold matAdd matScale at *
    omega
  rw [matTrace_congr 6 _ _ heq, matTrace_add, matTrace_add, matTrace_scale]

private theorem trace_Tsym_bundle (n : Nat) :
    matTrace 6 (matPow 6 Tsym n) = sym_seq n ∧
    matTrace 6 (matPow 6 Tsym (n + 1)) = sym_seq (n + 1) ∧
    matTrace 6 (matPow 6 Tsym (n + 2)) = sym_seq (n + 2) ∧
    matTrace 6 (matPow 6 Tsym (n + 3)) = sym_seq (n + 3) ∧
    matTrace 6 (matPow 6 Tsym (n + 4)) = sym_seq (n + 4) ∧
    matTrace 6 (matPow 6 Tsym (n + 5)) = sym_seq (n + 5) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    rw [trace_Tsym_rec m, h1, h2, h5]; rfl

theorem trace_Tsym_eq_sym_seq (n : Nat) :
    matTrace 6 (matPow 6 Tsym n) = sym_seq n :=
  (trace_Tsym_bundle n).1

private theorem trace_Vs_Us_T9pow (n : Nat) :
    matTrace 9 (matMul 9 (matMul 6 Vs Us) (matPow 9 T9 n)) = 2 * sym_seq n := by
  have h1 : MatEq 9 9 (matMul 9 (matMul 6 Vs Us) (matPow 9 T9 n))
                      (matMul 6 Vs (matMul 6 (matPow 6 Tsym n) Us)) := by
    intro i j hi hj
    rw [matMul_assoc 6 9 Vs Us (matPow 9 T9 n) i j]
    exact matMul_congr 9 6 9 Vs Vs _ _ (fun _ _ _ _ => rfl)
      (intertwine_matPow 6 9 Us Tsym T9 Us_intertwine n) i j hi hj
  rw [matTrace_congr 9 _ _ h1, matTrace_comm 9 6 Vs _]
  have h2 : MatEq 6 6 (matMul 9 (matMul 6 (matPow 6 Tsym n) Us) Vs)
                      (matScale 2 (matPow 6 Tsym n)) := by
    intro i j hi hj
    rw [matMul_assoc 6 9 (matPow 6 Tsym n) Us Vs i j]
    rw [matMul_congr 6 6 6 _ _ _ _ (fun _ _ _ _ => rfl) Us_Vs_id i j hi hj]
    rw [matMul_scale_right 6 2 (matPow 6 Tsym n) matEye i j]
    unfold matScale
    rw [matMul_eye_right 6 6 (matPow 6 Tsym n) i j hi hj]
  rw [matTrace_congr 6 _ _ h2, matTrace_scale, trace_Tsym_eq_sym_seq]

private theorem trace_Va_Ua_T9pow (n : Nat) :
    matTrace 9 (matMul 9 (matMul 3 Va Ua) (matPow 9 T9 n)) = 2 * antisym_seq n := by
  have h1 : MatEq 9 9 (matMul 9 (matMul 3 Va Ua) (matPow 9 T9 n))
                      (matMul 3 Va (matMul 3 (matPow 3 Tanti n) Ua)) := by
    intro i j hi hj
    rw [matMul_assoc 3 9 Va Ua (matPow 9 T9 n) i j]
    exact matMul_congr 9 3 9 Va Va _ _ (fun _ _ _ _ => rfl)
      (intertwine_matPow 3 9 Ua Tanti T9 Ua_intertwine n) i j hi hj
  rw [matTrace_congr 9 _ _ h1, matTrace_comm 9 3 Va _]
  have h2 : MatEq 3 3 (matMul 9 (matMul 3 (matPow 3 Tanti n) Ua) Va)
                      (matScale 2 (matPow 3 Tanti n)) := by
    intro i j hi hj
    rw [matMul_assoc 3 9 (matPow 3 Tanti n) Ua Va i j]
    rw [matMul_congr 3 3 3 _ _ _ _ (fun _ _ _ _ => rfl) Ua_Va_id i j hi hj]
    rw [matMul_scale_right 3 2 (matPow 3 Tanti n) matEye i j]
    unfold matScale
    rw [matMul_eye_right 3 3 (matPow 3 Tanti n) i j hi hj]
  rw [matTrace_congr 3 _ _ h2, matTrace_scale, trace_Tanti_eq_antisym_seq]

theorem trace_T9_decomposition (n : Nat) :
    matTrace 9 (matPow 9 T9 n) = sym_seq n + antisym_seq n := by
  have hdoub : 2 * matTrace 9 (matPow 9 T9 n) = 2 * sym_seq n + 2 * antisym_seq n := by
    have heq : MatEq 9 9 (matScale 2 (matPow 9 T9 n))
        (matAdd (matMul 9 (matMul 6 Vs Us) (matPow 9 T9 n))
                (matMul 9 (matMul 3 Va Ua) (matPow 9 T9 n))) := by
      intro i j hi hj
      rw [← matMul_add_left 9 (matMul 6 Vs Us) (matMul 3 Va Ua) (matPow 9 T9 n) i j]
      rw [matMul_congr 9 9 9 _ _ _ _ Vs_Us_plus_Va_Ua (fun _ _ _ _ => rfl) i j hi hj]
      rw [matMul_scale_left 9 2 matEye (matPow 9 T9 n) i j]
      unfold matScale
      rw [matMul_eye_left 9 9 (matPow 9 T9 n) i j hi hj]
    rw [← matTrace_scale, matTrace_congr 9 _ _ heq, matTrace_add,
        trace_Vs_Us_T9pow, trace_Va_Ua_T9pow]
  omega

theorem trace_P9_T9_decomposition (n : Nat) :
    matTrace 9 (matMul 9 P9 (matPow 9 T9 n)) = sym_seq n - antisym_seq n := by
  have hdoub : 2 * matTrace 9 (matMul 9 P9 (matPow 9 T9 n)) = 2 * sym_seq n - 2 * antisym_seq n := by
    have heq : MatEq 9 9 (matScale 2 (matMul 9 P9 (matPow 9 T9 n)))
        (matSub (matMul 9 (matMul 6 Vs Us) (matPow 9 T9 n))
                (matMul 9 (matMul 3 Va Ua) (matPow 9 T9 n))) := by
      intro i j hi hj
      rw [← matMul_sub_left 9 (matMul 6 Vs Us) (matMul 3 Va Ua) (matPow 9 T9 n) i j]
      rw [matMul_congr 9 9 9 _ _ _ _ Vs_Us_minus_Va_Ua (fun _ _ _ _ => rfl) i j hi hj]
      rw [matMul_scale_left 9 2 P9 (matPow 9 T9 n) i j]
    rw [← matTrace_scale, matTrace_congr 9 _ _ heq, matTrace_sub,
        trace_Vs_Us_T9pow, trace_Va_Ua_T9pow]
  omega

theorem nanobelt_twist_defect_exact (n : Nat) :
    matTrace 9 (matPow 9 T9 n) - matTrace 9 (matMul 9 P9 (matPow 9 T9 n)) = 2 * antisym_seq n := by
  rw [trace_T9_decomposition, trace_P9_T9_decomposition]
  omega

theorem nanobelt_cyl_ne_mobius_all_n (n : Nat) :
    matTrace 9 (matPow 9 T9 n) ≠ matTrace 9 (matMul 9 P9 (matPow 9 T9 n)) := by
  have hdiff := nanobelt_twist_defect_exact n
  have hnz := antisym_seq_ne_zero n
  omega

/-! ## Part 6: Plastic Constant Algebraic Factorization & Angle Cross-Multiplication -/

private theorem sq_sub_one (x : Int) : (x - 1) * (x + 1) = x * x - 1 := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega

private theorem sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcomm : b * a = a * b := Int.mul_comm b a
  rw [hcomm]; omega

theorem plastic_poly_factor (r : Int) :
    1 - r * r + 2 * (r * r * r * r) - (r * r * r * r * r * r) =
    -(r * r * r - r - 1) * (r * r * r - r + 1) := by
  have h1 : (r * r * r - r - 1) * (r * r * r - r + 1) =
            (r * r * r - r) * (r * r * r - r) - 1 := sq_sub_one (r * r * r - r)
  have h2 : (r * r * r - r) * (r * r * r - r) =
            (r * r * r) * (r * r * r) - 2 * ((r * r * r) * r) + r * r := sub_sq (r * r * r) r
  have h6 : (r * r * r) * (r * r * r) = r * r * r * r * r * r := by simp only [Int.mul_assoc]
  rw [Int.neg_mul, h1, h2, h6]; omega

theorem plastic_root_annihilates (r : Int) (h : r * r * r = r + 1) :
    1 - r * r + 2 * (r * r * r * r) - (r * r * r * r * r * r) = 0 := by
  rw [plastic_poly_factor]
  have h0 : r * r * r - r - 1 = 0 := by omega
  rw [h0]; simp

theorem plastic_cos_angle_cross_mul (r : Int) (h : r * r * r = r + 1) :
    (r * r - 1) * 2 = (r - 1) * (2 * (r * r * r)) := by
  rw [h]
  have h1 : (r - 1) * (r + 1) = r * r - 1 := sq_sub_one r
  calc
    (r * r - 1) * 2 = ((r - 1) * (r + 1)) * 2 := by rw [h1]
    _ = (r - 1) * ((r + 1) * 2) := by rw [Int.mul_assoc]
    _ = (r - 1) * (2 * (r + 1)) := by rw [Int.mul_comm (r + 1) 2]

#print axioms trace_T9_decomposition
#print axioms trace_P9_T9_decomposition
#print axioms nanobelt_twist_defect_exact
#print axioms nanobelt_cyl_ne_mobius_all_n
#print axioms antisym_mod4_period7
#print axioms antisym_seq_ne_zero
#print axioms twist_defect_not_div8
#print axioms antisym_four_step_identity
#print axioms antisym_infinitely_often_neg
#print axioms antisym_infinitely_often_pos
#print axioms sym_open_polyacene_cross_law
#print axioms plastic_poly_factor

end Konu10NanobeltPlasticTwistCarbon
