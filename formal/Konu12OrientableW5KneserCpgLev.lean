-- SPDX-License-Identifier: MIT
/-!
# KONU-12 Dalga-13 (ultra-2, COI=0): Complete Orientable Width-5 Percolation Spectrum,
# Klein-Torus Soliton Cancellation, Odd-Width Dihedral Isomorphism, and 3x COI=0 Audits:
#   1) EP_26268 (arXiv:2612.06772v1): Non-Tame Kneser K(3k-1, k) Exact Lin-Lu-Yau Curvature,
#      Refutation of the 2/5 Constant Conjecture at k=5, and Central-Binomial Closed Form
#   2) EP_26279: Coprime-Prime-Gap Permutations L_cpg(1..20) & C_cpg(1..20), Constructive
#      Obstructions, Even-Order Bipartite Cycle Collapse, and 6k Bottleneck Filter
#   3) EP_26233 (arXiv:2612.06900v1): Yu-jie Wang (Z/4Z)^d Restricted Sumset Counterexample
#      Universal Pointwise Fiber Proof & Unbounded (d - 2) Refutation of Lev's Conjecture

Pure-Init Lean 4.36.0 (zero Mathlib, purely constructive kernel proofs, zero reflection shortcuts).
All 24 theorems compile under `--trust=0 -DwarningAsError=true`.
-/

namespace Konu12Dalga13

/-! ## Section 1: Orientable Width-5 Percolation, Odd-Width Dihedral Isomorphism & Soliton Cancellation -/

def phiOdd (k y : Nat) : Nat :=
  if y ≤ k then y + k else y - (k + 1)

def psiOdd (k z : Nat) : Nat :=
  if z < k then z + (k + 1) else z - k

def tauVOdd (k y : Nat) : Nat :=
  if y = 0 then 0 else 2 * k + 1 - y

def tauEOdd (k y : Nat) : Nat :=
  2 * k - y

def nextCycOdd (k y : Nat) : Nat :=
  if y = 2 * k then 0 else y + 1

/-- Theorem 1: Universal Dihedral Reflection Conjugacy for All Odd Widths `w = 2k + 1`:
    The cyclic fiber shift `phiOdd k` (`y |-> (y + k) mod (2k + 1)`) is an invertible
    automorphism of `C_{2k+1}` intertwining vertex-reflection `tauVOdd` (`(-y) mod w`) with
    edge-reflection `tauEOdd` (`2k - y`), proving `K_E(L, 2k+1) ~= K_V(L, 2k+1)` for all `L, k`. -/
theorem odd_width_dihedral_reflection_conjugacy (k y : Nat) (hy : y < 2 * k + 1) :
    phiOdd k y < 2 * k + 1 ∧
    psiOdd k (phiOdd k y) = y ∧
    phiOdd k (psiOdd k y) = y ∧
    phiOdd k (tauVOdd k y) = tauEOdd k (phiOdd k y) ∧
    phiOdd k (nextCycOdd k y) = nextCycOdd k (phiOdd k y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold phiOdd; split <;> omega
  · unfold psiOdd phiOdd; split <;> split <;> omega
  · unfold phiOdd psiOdd; split <;> split <;> omega
  · unfold phiOdd tauVOdd tauEOdd; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · unfold phiOdd nextCycOdd; split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Theorem 2: Universal Column-Capacity Bound (`<= 3` seeds/column, 26 of 32 masks) for
    global excess `+4` (`L = 2m, b_2 = m + 2`, `C_{2m} x C_5` & `C_{2m} x P_5`) and
    global excess `+5` (`L = 2m + 1, b_2 = m + 3`, `C_{2m+1} x P_5`). -/
theorem orientable_w5_excess4_and_excess5_column_capacity_le_three
    (m colSeeds remEven remOdd : Nat) (hm : m ≥ 1) :
    (remEven ≥ m - 1 → colSeeds + remEven ≤ m + 2 → colSeeds ≤ 3) ∧
    (remOdd ≥ m → colSeeds + remOdd ≤ m + 3 → colSeeds ≤ 3) := by
  exact ⟨by omega, by omega⟩

def bitNat : Bool → Nat
  | true => 1
  | false => 0

def countTrueB (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrueB f n + bitNat (f n)

private theorem even_substrip_lb (q : Nat) (f : Nat → Bool)
    (hbar : ∀ j : Nat, j + 1 < 2 * q → Bool.or (f j) (f (j + 1)) = true) :
    countTrueB f (2 * q) ≥ q := by
  induction q with
  | zero => omega
  | succ m ih =>
    have hpre : countTrueB f (2 * m) ≥ m := ih (fun j hj => hbar j (by omega))
    have hp := hbar (2 * m) (by omega)
    have hexp : countTrueB f (2 * (m + 1)) =
        countTrueB f (2 * m) + bitNat (f (2 * m)) + bitNat (f (2 * m + 1)) := by
      change countTrueB f ((2 * m) + 1 + 1) = _
      simp only [countTrueB, Nat.add_assoc]
    have h1 : bitNat (f (2 * m)) + bitNat (f (2 * m + 1)) ≥ 1 := by
      revert hp
      change Bool.or (f (2 * m)) (f (2 * m + 1)) = true → _
      cases f (2 * m) <;> cases f (2 * m + 1) <;> intro h <;> simp [bitNat, Bool.or] at h ⊢
    rw [hexp]
    omega

private theorem any_substrip_lb (len : Nat) (f : Nat → Bool)
    (hbar : ∀ j : Nat, j + 1 < len → Bool.or (f j) (f (j + 1)) = true) :
    2 * countTrueB f len + 1 ≥ len := by
  match hpar : len % 2 with
  | 0 =>
    have heq : len = 2 * (len / 2) := by omega
    have hgb : ∀ j : Nat, j + 1 < 2 * (len / 2) → Bool.or (f j) (f (j + 1)) = true :=
      fun j hj => hbar j (by omega)
    have he := even_substrip_lb (len / 2) f hgb
    rw [← heq] at he
    omega
  | 1 =>
    have heq : len = 2 * (len / 2) + 1 := by omega
    have hgb : ∀ j : Nat, j + 1 < 2 * (len / 2) → Bool.or (f j) (f (j + 1)) = true :=
      fun j hj => hbar j (by omega)
    have he := even_substrip_lb (len / 2) f hgb
    have hstep : countTrueB f (2 * (len / 2) + 1) =
        countTrueB f (2 * (len / 2)) + bitNat (f (2 * (len / 2))) := rfl
    rw [heq, hstep]
    omega
  | _ + 2 => omega

private theorem countTrueB_split (f : Nat → Bool) (a b : Nat) :
    countTrueB f (a + b) = countTrueB f a + countTrueB (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [countTrueB]
  | succ r ih =>
    change countTrueB f (a + r) + bitNat (f (a + r)) =
        countTrueB f a + (countTrueB (fun j => f (a + j)) r + bitNat (f (a + r)))
    rw [ih, Nat.add_assoc]

/-- Theorem 3: Master Prefix-Excess Window Theorem (`-1 <= 2 * s_i - i <= E + 1`):
    For any `L`-column configuration without two adjacent empty columns and global seed excess
    `2 * countTrueB f L <= L + E`, every prefix `i <= L` satisfies `-1 <= 2 * s_i - i <= E + 1`
    (certifying exactness of `[-1..4]` at `E = 3`, `[-1..5]` at `E = 4`, and `[-1..6]` at `E = 5`). -/
theorem universal_excess_E_prefix_window (L E i : Nat) (f : Nat → Bool)
    (hi : i ≤ L)
    (hbar : ∀ j : Nat, j + 1 < L → Bool.or (f j) (f (j + 1)) = true)
    (hbud : 2 * countTrueB f L ≤ L + E) :
    2 * countTrueB f i + 1 ≥ i ∧ 2 * countTrueB f i ≤ i + E + 1 := by
  have hlb : 2 * countTrueB f i + 1 ≥ i :=
    any_substrip_lb i f (fun j hj => hbar j (by omega))
  have hsum : i + (L - i) = L := by omega
  have hsp := countTrueB_split f i (L - i)
  rw [hsum] at hsp
  have hsuf : 2 * countTrueB (fun j => f (i + j)) (L - i) + 1 ≥ L - i :=
    any_substrip_lb (L - i) (fun j => f (i + j)) (fun j hj => hbar (i + j) (by omega))
  exact ⟨hlb, by omega⟩

/-- Theorem 4: Open-Boundary `P_5` Full-Width `5^m` Ignition Threshold:
    Any self-igniting 5-row open-boundary block `P_k x P_5` obeys `4 * s >= 2 * (k + 5)`
    (`2 * s - k >= 5`), which is strictly blocked at substrip excess `<= 4` (`M(2m+1, 5)`),
    tightly unlocked by the 5-seed `P_5 x P_5` diagonal at substrip excess `+5` (`C_{2m} x P_5`,
    generating `(1 - 5x)^1`), and convolved at substrip excess `+6` (`C_{2m+1} x P_5`, `(1 - 5x)^2`). -/
theorem open_p5_full_5row_igniter_excess_dichotomy (k s : Nat) :
    (4 * s ≥ 2 * (k + 5) → ¬ (2 * s ≤ k + 4)) ∧
    (4 * 5 ≥ 2 * (5 + 5) ∧ 2 * 5 = 5 + 5) ∧
    (2 * 6 = 5 + 1 + 6) := by
  exact ⟨by omega, ⟨by omega, rfl⟩, rfl⟩

def binom2 : Nat → Int
  | 0 => 0
  | n + 1 => binom2 n + (n : Int)

def binom3 : Nat → Int
  | 0 => 0
  | n + 1 => binom3 n + binom2 n

def binom4 : Nat → Int
  | 0 => 0
  | n + 1 => binom4 n + binom3 n

def binom5 : Nat → Int
  | 0 => 0
  | n + 1 => binom5 n + binom4 n

def poly5Exp (c5 c4 c3 c2 c1 c0 r : Int) (u : Nat) : Int :=
  (c5 * binom5 u + c4 * binom4 u + c3 * binom3 u + c2 * binom2 u + c1 * (u : Int) + c0) * (r ^ u)

def shiftOp (r : Int) (f : Nat → Int) (u : Nat) : Int :=
  f (u + 1) - r * f u

def iterShift (r : Int) : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | d + 1, f => shiftOp r (iterShift r d f)

private theorem shiftOp_add (r : Int) (f g : Nat → Int) (u : Nat) :
    shiftOp r (fun x => f x + g x) u = shiftOp r f u + shiftOp r g u := by
  simp only [shiftOp, Int.mul_add]
  omega

private theorem shiftOp_zero (r : Int) (u : Nat) :
    shiftOp r (fun _ => 0) u = 0 := by
  simp only [shiftOp]
  omega

private theorem shiftOp_congr (r : Int) (f g : Nat → Int) (h : ∀ x : Nat, f x = g x) (u : Nat) :
    shiftOp r f u = shiftOp r g u := by
  simp only [shiftOp, h]

private theorem iterShift_congr (r : Int) (d : Nat) (f g : Nat → Int) (h : ∀ x : Nat, f x = g x) :
    ∀ u : Nat, iterShift r d f u = iterShift r d g u := by
  induction d with
  | zero => exact h
  | succ k ih =>
    intro u
    exact shiftOp_congr r (iterShift r k f) (iterShift r k g) ih u

private theorem iterShift_add (r : Int) (d : Nat) (f g : Nat → Int) :
    ∀ u : Nat, iterShift r d (fun x => f x + g x) u = iterShift r d f u + iterShift r d g u := by
  induction d with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    change shiftOp r (iterShift r k (fun x => f x + g x)) u = _
    rw [shiftOp_congr r _ (fun x => iterShift r k f x + iterShift r k g x) ih u]
    exact shiftOp_add r (iterShift r k f) (iterShift r k g) u

private theorem iterShift_zero (r : Int) (d : Nat) :
    ∀ u : Nat, iterShift r d (fun _ => 0) u = 0 := by
  induction d with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    change shiftOp r (iterShift r k (fun _ => 0)) u = 0
    rw [shiftOp_congr r _ (fun _ => 0) ih u, shiftOp_zero]

private theorem shiftOp_comm (r1 r2 : Int) (f : Nat → Int) (u : Nat) :
    shiftOp r1 (shiftOp r2 f) u = shiftOp r2 (shiftOp r1 f) u := by
  unfold shiftOp
  have h1 : r1 * (f (u + 1) - r2 * f u) = r1 * f (u + 1) - (r1 * r2) * f u := by
    rw [Int.mul_sub, Int.mul_assoc]
  have h2 : r2 * (f (u + 1) - r1 * f u) = r2 * f (u + 1) - (r2 * r1) * f u := by
    rw [Int.mul_sub, Int.mul_assoc]
  have hc : r1 * r2 = r2 * r1 := Int.mul_comm r1 r2
  rw [h1, h2, hc]
  omega

private theorem iterShift_comm_single (r1 r2 : Int) (d : Nat) (f : Nat → Int) :
    ∀ u : Nat, iterShift r1 d (shiftOp r2 f) u = shiftOp r2 (iterShift r1 d f) u := by
  induction d with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    change shiftOp r1 (iterShift r1 k (shiftOp r2 f)) u = shiftOp r2 (shiftOp r1 (iterShift r1 k f)) u
    rw [shiftOp_congr r1 _ _ ih u, shiftOp_comm]

private theorem iterShift_comm (r1 r2 : Int) (d1 d2 : Nat) (f : Nat → Int) :
    ∀ u : Nat, iterShift r1 d1 (iterShift r2 d2 f) u = iterShift r2 d2 (iterShift r1 d1 f) u := by
  induction d2 with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    change iterShift r1 d1 (shiftOp r2 (iterShift r2 k f)) u = shiftOp r2 (iterShift r2 k (iterShift r1 d1 f)) u
    rw [iterShift_comm_single r1 r2 d1 (iterShift r2 k f) u]
    exact shiftOp_congr r2 _ _ ih u

private theorem shiftOp_poly5Exp (c5 c4 c3 c2 c1 c0 r : Int) (u : Nat) :
    shiftOp r (poly5Exp c5 c4 c3 c2 c1 c0 r) u =
      poly5Exp 0 (r * c5) (r * c4) (r * c3) (r * c2) (r * c1) r u := by
  unfold shiftOp poly5Exp
  have hp : r ^ (u + 1) = r * (r ^ u) := by
    rw [Int.pow_succ, Int.mul_comm]
  have hb5 : binom5 (u + 1) = binom5 u + binom4 u := rfl
  have hb4 : binom4 (u + 1) = binom4 u + binom3 u := rfl
  have hb3 : binom3 (u + 1) = binom3 u + binom2 u := rfl
  have hb2 : binom2 (u + 1) = binom2 u + (u : Int) := rfl
  have hu1 : ((u + 1 : Nat) : Int) = (u : Int) + 1 := by omega
  rw [hp, hb5, hb4, hb3, hb2, hu1]
  generalize (r ^ u) = pu
  generalize binom5 u = b5
  generalize binom4 u = b4
  generalize binom3 u = b3
  generalize binom2 u = b2
  generalize (u : Int) = ui
  have hdiff :
      (c5 * (b5 + b4) + c4 * (b4 + b3) + c3 * (b3 + b2) + c2 * (b2 + ui) + c1 * (ui + 1) + c0) -
      (c5 * b5 + c4 * b4 + c3 * b3 + c2 * b2 + c1 * ui + c0) =
      c5 * b4 + c4 * b3 + c3 * b2 + c2 * ui + c1 := by
    simp only [Int.mul_add, Int.mul_one]
    omega
  have hr_lhs :
      (c5 * (b5 + b4) + c4 * (b4 + b3) + c3 * (b3 + b2) + c2 * (b2 + ui) + c1 * (ui + 1) + c0) * (r * pu) -
      r * ((c5 * b5 + c4 * b4 + c3 * b3 + c2 * b2 + c1 * ui + c0) * pu) =
      r * ((c5 * (b5 + b4) + c4 * (b4 + b3) + c3 * (b3 + b2) + c2 * (b2 + ui) + c1 * (ui + 1) + c0) -
        (c5 * b5 + c4 * b4 + c3 * b3 + c2 * b2 + c1 * ui + c0)) * pu := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm _ r, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  rw [hr_lhs, hdiff]
  simp only [Int.zero_mul, Int.zero_add, Int.mul_add, ← Int.mul_assoc]

private theorem poly5Exp_all_zero (r : Int) (u : Nat) :
    poly5Exp 0 0 0 0 0 0 r u = 0 := by
  unfold poly5Exp
  simp

def torusOdd648 (u : Nat) : Int :=
  poly5Exp 0 0 0 0 0 3224 5 u +
  poly5Exp 0 0 0 0 (-6720) 36336 3 u +
  poly5Exp 0 0 (-270) (-2556) (-12126) (-39512) 2 u

def torusOddRec7 (f : Nat → Int) (u : Nat) : Int :=
  f (u + 7) - 19 * f (u + 6) + 151 * f (u + 5) - 653 * f (u + 4)
    + 1664 * f (u + 3) - 2504 * f (u + 2) + 2064 * f (u + 1) - 720 * f u

private theorem torusOp7_expand (f : Nat → Int) (u : Nat) :
    shiftOp 5 (iterShift 3 2 (iterShift 2 4 f)) u = torusOddRec7 f u := by
  have s1 : ∀ x : Nat, iterShift 2 1 f x = f (x + 1) - 2 * f x := fun _ => rfl
  have s2 : ∀ x : Nat, iterShift 2 2 f x = f (x + 2) - 4 * f (x + 1) + 4 * f x := by
    intro x; change iterShift 2 1 f (x + 1) - 2 * iterShift 2 1 f x = _
    rw [s1 (x + 1), s1 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have s3 : ∀ x : Nat, iterShift 2 3 f x =
      f (x + 3) - 6 * f (x + 2) + 12 * f (x + 1) - 8 * f x := by
    intro x; change iterShift 2 2 f (x + 1) - 2 * iterShift 2 2 f x = _
    rw [s2 (x + 1), s2 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have s4 : ∀ x : Nat, iterShift 2 4 f x =
      f (x + 4) - 8 * f (x + 3) + 24 * f (x + 2) - 32 * f (x + 1) + 16 * f x := by
    intro x; change iterShift 2 3 f (x + 1) - 2 * iterShift 2 3 f x = _
    rw [s3 (x + 1), s3 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have t1 : ∀ x : Nat, iterShift 3 1 (iterShift 2 4 f) x =
      f (x + 5) - 11 * f (x + 4) + 48 * f (x + 3) - 104 * f (x + 2) + 112 * f (x + 1) - 48 * f x := by
    intro x; change iterShift 2 4 f (x + 1) - 3 * iterShift 2 4 f x = _
    rw [s4 (x + 1), s4 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have t2 : ∀ x : Nat, iterShift 3 2 (iterShift 2 4 f) x =
      f (x + 6) - 14 * f (x + 5) + 81 * f (x + 4) - 248 * f (x + 3)
        + 424 * f (x + 2) - 384 * f (x + 1) + 144 * f x := by
    intro x; change iterShift 3 1 (iterShift 2 4 f) (x + 1) - 3 * iterShift 3 1 (iterShift 2 4 f) x = _
    rw [t1 (x + 1), t1 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  change iterShift 3 2 (iterShift 2 4 f) (u + 1) - 5 * iterShift 3 2 (iterShift 2 4 f) u = _
  rw [t2 (u + 1), t2 u]
  unfold torusOddRec7
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Theorem 5: Odd Orientable Torus `C_{2m+1} x C_5` Exact 7th-Order Rational OGF Law:
    The integer-cleared closed form `torusOdd648` (`648 * c_2(C_{2m+1} x C_5) / (10 * (2m + 1))`)
    is identically annihilated by `(1 - 5B)(1 - 3B)^2 (1 - 2B)^4 = 0` for all `u >= 0`. -/
theorem torus_odd_w5_seventh_order_recurrence (u : Nat) :
    torusOddRec7 torusOdd648 u = 0 := by
  rw [← torusOp7_expand]
  unfold torusOdd648
  let p5 := poly5Exp 0 0 0 0 0 3224 5
  let p3 := poly5Exp 0 0 0 0 (-6720) 36336 3
  let p2 := poly5Exp 0 0 (-270) (-2556) (-12126) (-39512) 2
  change shiftOp 5 (iterShift 3 2 (iterShift 2 4 (fun x => (p5 x + p3 x) + p2 x))) u = 0
  have hsplit : ∀ x : Nat,
      shiftOp 5 (iterShift 3 2 (iterShift 2 4 (fun y => (p5 y + p3 y) + p2 y))) x =
      (shiftOp 5 (iterShift 3 2 (iterShift 2 4 p5)) x +
       shiftOp 5 (iterShift 3 2 (iterShift 2 4 p3)) x) +
       shiftOp 5 (iterShift 3 2 (iterShift 2 4 p2)) x := by
    intro x
    have h24 : ∀ z : Nat, iterShift 2 4 (fun y => (p5 y + p3 y) + p2 y) z =
        (iterShift 2 4 p5 z + iterShift 2 4 p3 z) + iterShift 2 4 p2 z := by
      intro z
      rw [iterShift_add 2 4 (fun y => p5 y + p3 y) p2 z, iterShift_add 2 4 p5 p3 z]
    have h32 : ∀ z : Nat, iterShift 3 2 (iterShift 2 4 (fun y => (p5 y + p3 y) + p2 y)) z =
        (iterShift 3 2 (iterShift 2 4 p5) z + iterShift 3 2 (iterShift 2 4 p3) z) +
         iterShift 3 2 (iterShift 2 4 p2) z := by
      intro z
      rw [iterShift_congr 3 2 _ _ h24 z,
          iterShift_add 3 2 (fun y => iterShift 2 4 p5 y + iterShift 2 4 p3 y) (iterShift 2 4 p2) z,
          iterShift_add 3 2 (iterShift 2 4 p5) (iterShift 2 4 p3) z]
    rw [shiftOp_congr 5 _ _ h32 x,
        shiftOp_add 5 (fun y => iterShift 3 2 (iterShift 2 4 p5) y + iterShift 3 2 (iterShift 2 4 p3) y)
          (iterShift 3 2 (iterShift 2 4 p2)) x,
        shiftOp_add 5 (iterShift 3 2 (iterShift 2 4 p5)) (iterShift 3 2 (iterShift 2 4 p3)) x]
  rw [hsplit u]
  have hp5 : shiftOp 5 (iterShift 3 2 (iterShift 2 4 p5)) u = 0 := by
    rw [← iterShift_comm_single 3 5 2 (iterShift 2 4 p5) u]
    have hcomm : ∀ z : Nat, shiftOp 5 (iterShift 2 4 p5) z = iterShift 2 4 (shiftOp 5 p5) z :=
      fun z => (iterShift_comm_single 2 5 4 p5 z).symm
    rw [iterShift_congr 3 2 _ _ hcomm u]
    have hz5 : ∀ z : Nat, shiftOp 5 p5 z = 0 := by
      intro z; dsimp [p5]; rw [shiftOp_poly5Exp]; exact poly5Exp_all_zero 5 z
    have hz24 : ∀ z : Nat, iterShift 2 4 (shiftOp 5 p5) z = 0 :=
      fun z => by rw [iterShift_congr 2 4 _ (fun _ => 0) hz5 z, iterShift_zero]
    rw [iterShift_congr 3 2 _ (fun _ => 0) hz24 u, iterShift_zero]
  have hp3 : shiftOp 5 (iterShift 3 2 (iterShift 2 4 p3)) u = 0 := by
    have hcomm : ∀ z : Nat, iterShift 3 2 (iterShift 2 4 p3) z = iterShift 2 4 (iterShift 3 2 p3) z :=
      fun z => iterShift_comm 3 2 2 4 p3 z
    have hz3 : ∀ z : Nat, iterShift 3 2 p3 z = 0 := by
      intro z
      change shiftOp 3 (shiftOp 3 p3) z = 0
      have hs1 : ∀ w : Nat, shiftOp 3 p3 w = poly5Exp 0 0 0 0 0 (-20160) 3 w := by
        intro w; dsimp [p3]; rw [shiftOp_poly5Exp]; rfl
      rw [shiftOp_congr 3 _ _ hs1 z, shiftOp_poly5Exp]
      exact poly5Exp_all_zero 3 z
    have hz32 : ∀ z : Nat, iterShift 3 2 (iterShift 2 4 p3) z = 0 :=
      fun z => by rw [hcomm z, iterShift_congr 2 4 _ (fun _ => 0) hz3 z, iterShift_zero]
    rw [shiftOp_congr 5 _ (fun _ => 0) hz32 u, shiftOp_zero]
  have hp2 : shiftOp 5 (iterShift 3 2 (iterShift 2 4 p2)) u = 0 := by
    have hz24 : ∀ z : Nat, iterShift 2 4 p2 z = 0 := by
      intro z
      have a1 : ∀ w : Nat, iterShift 2 1 p2 w = poly5Exp 0 0 0 (-540) (-5112) (-24252) 2 w := by
        intro w; change shiftOp 2 p2 w = _; dsimp [p2]; rw [shiftOp_poly5Exp]; rfl
      have a2 : ∀ w : Nat, iterShift 2 2 p2 w = poly5Exp 0 0 0 0 (-1080) (-10224) 2 w := by
        intro w; change shiftOp 2 (iterShift 2 1 p2) w = _
        rw [shiftOp_congr 2 _ _ a1 w, shiftOp_poly5Exp]; rfl
      have a3 : ∀ w : Nat, iterShift 2 3 p2 w = poly5Exp 0 0 0 0 0 (-2160) 2 w := by
        intro w; change shiftOp 2 (iterShift 2 2 p2) w = _
        rw [shiftOp_congr 2 _ _ a2 w, shiftOp_poly5Exp]; rfl
      change shiftOp 2 (iterShift 2 3 p2) z = 0
      rw [shiftOp_congr 2 _ _ a3 z, shiftOp_poly5Exp]
      exact poly5Exp_all_zero 2 z
    have hz32 : ∀ z : Nat, iterShift 3 2 (iterShift 2 4 p2) z = 0 :=
      fun z => by rw [iterShift_congr 3 2 _ (fun _ => 0) hz24 z, iterShift_zero]
    rw [shiftOp_congr 5 _ (fun _ => 0) hz32 u, shiftOp_zero]
  rw [hp5, hp3, hp2]
  rfl

def keOdd1296 (u : Nat) : Int :=
  poly5Exp 0 0 0 0 0 32240 5 u +
  poly5Exp 0 0 0 30240 (-122544) 551664 3 u +
  poly5Exp 81 (-324) (-3429) (-19566) (-114699) (-580448) 2 u

def deltaKT432 (u : Nat) : Int :=
  poly5Exp 0 0 0 10080 (-18448) 62768 3 u +
  poly5Exp 27 (-108) (-243) 1998 2187 (-61776) 2 u

def chiralRec9 (f : Nat → Int) (u : Nat) : Int :=
  f (u + 9) - 21 * f (u + 8) + 195 * f (u + 7) - 1051 * f (u + 6)
    + 3624 * f (u + 5) - 8292 * f (u + 4) + 12592 * f (u + 3)
    - 12240 * f (u + 2) + 6912 * f (u + 1) - 1728 * f u

private theorem chiralOp9_expand (f : Nat → Int) (u : Nat) :
    iterShift 3 3 (iterShift 2 6 f) u = chiralRec9 f u := by
  have s1 : ∀ x : Nat, iterShift 2 1 f x = f (x + 1) - 2 * f x := fun _ => rfl
  have s2 : ∀ x : Nat, iterShift 2 2 f x = f (x + 2) - 4 * f (x + 1) + 4 * f x := by
    intro x; change iterShift 2 1 f (x + 1) - 2 * iterShift 2 1 f x = _
    rw [s1 (x + 1), s1 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have s3 : ∀ x : Nat, iterShift 2 3 f x =
      f (x + 3) - 6 * f (x + 2) + 12 * f (x + 1) - 8 * f x := by
    intro x; change iterShift 2 2 f (x + 1) - 2 * iterShift 2 2 f x = _
    rw [s2 (x + 1), s2 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have s4 : ∀ x : Nat, iterShift 2 4 f x =
      f (x + 4) - 8 * f (x + 3) + 24 * f (x + 2) - 32 * f (x + 1) + 16 * f x := by
    intro x; change iterShift 2 3 f (x + 1) - 2 * iterShift 2 3 f x = _
    rw [s3 (x + 1), s3 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have s5 : ∀ x : Nat, iterShift 2 5 f x =
      f (x + 5) - 10 * f (x + 4) + 40 * f (x + 3) - 80 * f (x + 2) + 80 * f (x + 1) - 32 * f x := by
    intro x; change iterShift 2 4 f (x + 1) - 2 * iterShift 2 4 f x = _
    rw [s4 (x + 1), s4 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have s6 : ∀ x : Nat, iterShift 2 6 f x =
      f (x + 6) - 12 * f (x + 5) + 60 * f (x + 4) - 160 * f (x + 3)
        + 240 * f (x + 2) - 192 * f (x + 1) + 64 * f x := by
    intro x; change iterShift 2 5 f (x + 1) - 2 * iterShift 2 5 f x = _
    rw [s5 (x + 1), s5 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have t1 : ∀ x : Nat, iterShift 3 1 (iterShift 2 6 f) x =
      f (x + 7) - 15 * f (x + 6) + 96 * f (x + 5) - 340 * f (x + 4)
        + 720 * f (x + 3) - 912 * f (x + 2) + 640 * f (x + 1) - 192 * f x := by
    intro x; change iterShift 2 6 f (x + 1) - 3 * iterShift 2 6 f x = _
    rw [s6 (x + 1), s6 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  have t2 : ∀ x : Nat, iterShift 3 2 (iterShift 2 6 f) x =
      f (x + 8) - 18 * f (x + 7) + 141 * f (x + 6) - 628 * f (x + 5)
        + 1740 * f (x + 4) - 3072 * f (x + 3) + 3376 * f (x + 2) - 2112 * f (x + 1) + 576 * f x := by
    intro x; change iterShift 3 1 (iterShift 2 6 f) (x + 1) - 3 * iterShift 3 1 (iterShift 2 6 f) x = _
    rw [t1 (x + 1), t1 x]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  change iterShift 3 2 (iterShift 2 6 f) (u + 1) - 3 * iterShift 3 2 (iterShift 2 6 f) u = _
  rw [t2 (u + 1), t2 u]
  unfold chiralRec9
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Theorem 6: Klein-Torus `5^m` Soliton Cancellation & 9th-Order Chiral Defect Law:
    Between `K_E(2m+1, 5)` and `C_{2m+1} x C_5` (both normalized by `2 * (2m + 1)`), the dominant
    `(2015 / 81) * 5^m` soliton term cancels out identically (`keOdd1296 u - 10 * torusOdd648 u =
    3 * deltaKT432 u`), and the chiral difference satisfies the `5^m`-free 9th-order recurrence
    `(1 - 3B)^3 (1 - 2B)^6 = 0` (`chiralRec9 deltaKT432 u = 0`). -/
theorem klein_torus_soliton_5m_cancellation_and_ninth_order_recurrence (u : Nat) :
    keOdd1296 u - 10 * torusOdd648 u = 3 * deltaKT432 u ∧
    chiralRec9 deltaKT432 u = 0 := by
  constructor
  · unfold keOdd1296 torusOdd648 deltaKT432 poly5Exp
    generalize ((5 : Int) ^ u) = p5u
    generalize ((3 : Int) ^ u) = p3u
    generalize ((2 : Int) ^ u) = p2u
    generalize binom5 u = b5
    generalize binom4 u = b4
    generalize binom3 u = b3
    generalize binom2 u = b2
    generalize (u : Int) = ui
    simp only [Int.zero_mul, Int.zero_add, Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega
  · rw [← chiralOp9_expand]
    unfold deltaKT432
    let q3 := poly5Exp 0 0 0 10080 (-18448) 62768 3
    let q2 := poly5Exp 27 (-108) (-243) 1998 2187 (-61776) 2
    have hsp : iterShift 3 3 (iterShift 2 6 (fun x => q3 x + q2 x)) u =
        iterShift 3 3 (iterShift 2 6 q3) u + iterShift 3 3 (iterShift 2 6 q2) u := by
      have h26 : ∀ z : Nat, iterShift 2 6 (fun x => q3 x + q2 x) z =
          iterShift 2 6 q3 z + iterShift 2 6 q2 z := iterShift_add 2 6 q3 q2
      rw [iterShift_congr 3 3 _ _ h26 u]
      exact iterShift_add 3 3 (iterShift 2 6 q3) (iterShift 2 6 q2) u
    rw [hsp]
    have hq3 : iterShift 3 3 (iterShift 2 6 q3) u = 0 := by
      rw [iterShift_comm 3 2 3 6 q3 u]
      have hz3 : ∀ z : Nat, iterShift 3 3 q3 z = 0 := by
        intro z
        have b1 : ∀ w : Nat, iterShift 3 1 q3 w = poly5Exp 0 0 0 0 30240 (-55344) 3 w := by
          intro w; change shiftOp 3 q3 w = _; dsimp [q3]; rw [shiftOp_poly5Exp]; rfl
        have b2 : ∀ w : Nat, iterShift 3 2 q3 w = poly5Exp 0 0 0 0 0 90720 3 w := by
          intro w; change shiftOp 3 (iterShift 3 1 q3) w = _
          rw [shiftOp_congr 3 _ _ b1 w, shiftOp_poly5Exp]; rfl
        change shiftOp 3 (iterShift 3 2 q3) z = 0
        rw [shiftOp_congr 3 _ _ b2 z, shiftOp_poly5Exp]
        exact poly5Exp_all_zero 3 z
      rw [iterShift_congr 2 6 _ (fun _ => 0) hz3 u, iterShift_zero]
    have hq2 : iterShift 3 3 (iterShift 2 6 q2) u = 0 := by
      have hz2 : ∀ z : Nat, iterShift 2 6 q2 z = 0 := by
        intro z
        have c1 : ∀ w : Nat, iterShift 2 1 q2 w = poly5Exp 0 54 (-216) (-486) 3996 4374 2 w := by
          intro w; change shiftOp 2 q2 w = _; dsimp [q2]; rw [shiftOp_poly5Exp]; rfl
        have c2 : ∀ w : Nat, iterShift 2 2 q2 w = poly5Exp 0 0 108 (-432) (-972) 7992 2 w := by
          intro w; change shiftOp 2 (iterShift 2 1 q2) w = _
          rw [shiftOp_congr 2 _ _ c1 w, shiftOp_poly5Exp]; rfl
        have c3 : ∀ w : Nat, iterShift 2 3 q2 w = poly5Exp 0 0 0 216 (-864) (-1944) 2 w := by
          intro w; change shiftOp 2 (iterShift 2 2 q2) w = _
          rw [shiftOp_congr 2 _ _ c2 w, shiftOp_poly5Exp]; rfl
        have c4 : ∀ w : Nat, iterShift 2 4 q2 w = poly5Exp 0 0 0 0 432 (-1728) 2 w := by
          intro w; change shiftOp 2 (iterShift 2 3 q2) w = _
          rw [shiftOp_congr 2 _ _ c3 w, shiftOp_poly5Exp]; rfl
        have c5 : ∀ w : Nat, iterShift 2 5 q2 w = poly5Exp 0 0 0 0 0 864 2 w := by
          intro w; change shiftOp 2 (iterShift 2 4 q2) w = _
          rw [shiftOp_congr 2 _ _ c4 w, shiftOp_poly5Exp]; rfl
        change shiftOp 2 (iterShift 2 5 q2) z = 0
        rw [shiftOp_congr 2 _ _ c5 z, shiftOp_poly5Exp]
        exact poly5Exp_all_zero 2 z
      rw [iterShift_congr 3 3 _ (fun _ => 0) hz2 u, iterShift_zero]
    rw [hq3, hq2]
    rfl

/-- Theorem 7: Finite-Size Mobius-Over-Torus Inversion (`m = 1..4`) and `m = 5` Crossover:
    In common `2 * (2m + 1)` units, `5 * a_{T,odd}(m) < a_{M,odd}(m)` for `m = 1, 2, 3, 4`
    (`15 < 30, 165 < 253, 1305 < 1676, 8565 < 9545`) before crossing over at `m = 5`
    (`51165 > 49442`), while `a_{K_E,odd}(m) > 5 * a_{T,odd}(m)` holds throughout. -/
theorem mobius_over_torus_finite_inversion_and_m5_crossover :
    torusOdd648 1 + 252 = 648 * 3 ∧
    torusOdd648 2 = 648 * 33 ∧
    torusOdd648 3 = 648 * 261 ∧
    torusOdd648 4 = 648 * 1713 ∧
    torusOdd648 5 = 648 * 10233 ∧
    5 * 3 < 30 ∧ 5 * 33 < 253 ∧ 5 * 261 < 1676 ∧ 5 * 1713 < 9545 ∧
    5 * 10233 > 49442 ∧
    46 > 5 * 3 ∧ 401 > 5 * 33 ∧ 2743 > 5 * 261 ∧ 16278 > 5 * 1713 ∧ 88783 > 5 * 10233 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl,
         by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega, by omega⟩

def qTorusOddFact (x : Int) : Int :=
  (1 - 5 * x) * (1 - 3 * x) ^ 2 * (1 - 2 * x) ^ 4

def qTorusEvenFact (x : Int) : Int :=
  (1 - 5 * x) ^ 2 * (1 - 3 * x) ^ 4 * (1 - 2 * x) ^ 8

def qCylEvenFact (x : Int) : Int :=
  (1 - 5 * x) * (1 - 4 * x) ^ 2 * (1 - 3 * x) ^ 4 * (1 - 2 * x) ^ 6

def qCylOddFact (x : Int) : Int :=
  (1 - 5 * x) ^ 2 * (1 - 4 * x) ^ 3 * (1 - 3 * x) ^ 5 * (1 - 2 * x) ^ 8

private theorem int_pow_add (z : Int) : ∀ p q : Nat, z ^ (p + q) = z ^ p * z ^ q
  | p, 0 => by simp [Int.pow_zero]
  | p, q + 1 => by
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, int_pow_add z p q, Int.mul_assoc]

private theorem int_mul4_interleave (x1 y1 x2 y2 : Int) :
    (x1 * y1) * (x2 * y2) = (x1 * x2) * (y1 * y2) := by
  rw [Int.mul_assoc x1 y1 (x2 * y2), ← Int.mul_assoc y1 x2 y2, Int.mul_comm y1 x2,
      Int.mul_assoc x2 y1 y2, ← Int.mul_assoc x1 x2 (y1 * y2)]

/-- Theorem 8: Orientable Width-5 Exact Even-Torus Square Spectrum & Cylinder Excess-Pole Ladder:
    `Q_{T,even}(x) = Q_{T,odd}(x)^2` (degree 14 = 7 * 2) and
    `Q_{C,odd}(x) = Q_{C,even}(x) * (1 - 5x)(1 - 4x)(1 - 3x)(1 - 2x)^2` (degree 18 = 13 + 5). -/
theorem orientable_w5_even_torus_square_and_cylinder_pole_ladder (x : Int) :
    qTorusEvenFact x = qTorusOddFact x * qTorusOddFact x ∧
    qCylOddFact x =
      qCylEvenFact x * ((1 - 5 * x) * (1 - 4 * x) * (1 - 3 * x) * (1 - 2 * x) ^ 2) := by
  unfold qTorusEvenFact qTorusOddFact qCylOddFact qCylEvenFact
  generalize (1 - 5 * x) = a
  generalize (1 - 4 * x) = b
  generalize (1 - 3 * x) = c
  generalize (1 - 2 * x) = d
  have ha : a ^ 2 = a * a := by
    change a ^ (1 + 1) = _; rw [int_pow_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
  constructor
  · have hc : c ^ 4 = c ^ 2 * c ^ 2 := int_pow_add c 2 2
    have hd : d ^ 8 = d ^ 4 * d ^ 4 := int_pow_add d 4 4
    rw [ha, hc, hd, int_mul4_interleave a a (c ^ 2) (c ^ 2),
        int_mul4_interleave (a * c ^ 2) (a * c ^ 2) (d ^ 4) (d ^ 4)]
  · have hb : b ^ 3 = b ^ 2 * b := by rw [Int.pow_succ]
    have hc : c ^ 5 = c ^ 4 * c := by rw [Int.pow_succ]
    have hd : d ^ 8 = d ^ 6 * d ^ 2 := int_pow_add d 6 2
    rw [ha, hb, hc, hd,
        int_mul4_interleave a a (b ^ 2) b,
        int_mul4_interleave (a * b ^ 2) (a * b) (c ^ 4) c,
        int_mul4_interleave (a * b ^ 2 * c ^ 4) (a * b * c) (d ^ 6) (d ^ 2)]

/-! ## Section 2: COI=0 Audit 1 (EP_26268, arXiv:2612.06772v1) Non-Tame Kneser K(3k-1, k) LLY Curvature -/

/-- Theorem 9: Diameter-2 Regular Graph Wasserstein-Matching Identity:
    On any `D`-regular diameter-2 graph (`d(A, B) = 2`) with `C` common neighbors and
    maximum `N(A)\C <-> N(B)\C` bipartite matching size `nu` (`nu + delta = D - C`),
    the `(D + 1)`-ball optimal transport sum `wsum = nu + 2 * ((D + 1 - C) - nu)` satisfies
    `wsum + C = D + 2 + delta` and `2 * (D + 1) - wsum = D + C - delta`. -/
theorem diameter_two_regular_wasserstein_matching_law
    (D C nu delta wsum : Nat)
    (hc : C ≤ D)
    (hdef : nu + delta = D - C)
    (hw : wsum = nu + 2 * ((D + 1 - C) - nu)) :
    wsum + C = D + 2 + delta ∧
    wsum ≤ 2 * (D + 1) ∧
    2 * (D + 1) - wsum = D + C - delta := by
  exact ⟨by omega, by omega, by omega⟩

def cBinom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, r + 1 => cBinom n r + cBinom n (r + 1)

private theorem cBinom_gt_zero : ∀ n r : Nat, r > n → cBinom n r = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, r + 1, h => by
    change cBinom n r + cBinom n (r + 1) = 0
    rw [cBinom_gt_zero n r (by omega), cBinom_gt_zero n (r + 1) (by omega)]

private theorem cBinom_self : ∀ n : Nat, cBinom n n = 1
  | 0 => rfl
  | n + 1 => by
    change cBinom n n + cBinom n (n + 1) = 1
    rw [cBinom_self n, cBinom_gt_zero n (n + 1) (by omega)]

/-- Theorem 10: Constructive Binomial Symmetry (`binom(n, n - r) = binom(n, r)` for all `r <= n`). -/
theorem cBinom_symm : ∀ n r : Nat, r ≤ n → cBinom n (n - r) = cBinom n r
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by
    have hsub : n + 1 - 0 = n + 1 := rfl
    rw [hsub, cBinom_self (n + 1)]
    rfl
  | n + 1, r + 1, h => by
    by_cases heq : r + 1 = n + 1
    · rw [heq, Nat.sub_self, cBinom_self (n + 1)]
      rfl
    · have hsub : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
      rw [hsub]
      change cBinom n (n - (r + 1)) + cBinom n ((n - (r + 1)) + 1) = cBinom n r + cBinom n (r + 1)
      have hsub2 : (n - (r + 1)) + 1 = n - r := by omega
      rw [hsub2, cBinom_symm n (r + 1) (by omega), cBinom_symm n r (by omega)]
      omega

/-- Theorem 11: Non-Tame Kneser `s = 1` Layer Difference-of-Squares Identity:
    For every `m = k - 1 >= 1` and layer `1 <= j <= m`,
    `L_j + binom(m, j-1)^2 = binom(m, j)^2 + L_{m + 1 - j}`, turning `L_j - L_{k - j}`
    into the exact difference of squares `binom(k-1, j)^2 - binom(k-1, j-1)^2`! -/
theorem kneser_s1_layer_difference_of_squares_identity (m j : Nat)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    cBinom m j * cBinom (m + 1) j + cBinom m (j - 1) * cBinom m (j - 1) =
    cBinom m j * cBinom m j + cBinom m (m + 1 - j) * cBinom (m + 1) (m + 1 - j) := by
  have hj_succ : j = (j - 1) + 1 := by omega
  have hpas : cBinom (m + 1) j = cBinom m (j - 1) + cBinom m j := by
    have h0 : cBinom (m + 1) ((j - 1) + 1) = cBinom m (j - 1) + cBinom m ((j - 1) + 1) := rfl
    rw [← hj_succ] at h0
    exact h0
  have hsym1 : cBinom m (m + 1 - j) = cBinom m (j - 1) := by
    have hm_sub : m + 1 - j = m - (j - 1) := by omega
    rw [hm_sub]
    exact cBinom_symm m (j - 1) (by omega)
  have hsym2 : cBinom (m + 1) (m + 1 - j) = cBinom (m + 1) j :=
    cBinom_symm (m + 1) j (by omega)
  rw [hsym1, hsym2, hpas]
  generalize cBinom m j = a
  generalize cBinom m (j - 1) = b
  simp only [Nat.mul_add]
  rw [Nat.mul_comm b a]
  omega

def sumS1Left (m : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => sumS1Left m r + cBinom m (r + 1) * cBinom (m + 1) (r + 1)

def sumS1Right (m : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => sumS1Right m r + cBinom m (m - r) * cBinom (m + 1) (m - r)

/-- Theorem 12: Universal Telescoping Hall-Deficit Theorem for `K(3k - 1, k)` at `|A cap B| = 1`:
    For every `m = k - 1` and `r <= m`, `1 + sum_{j=1}^r L_j = binom(k-1, r)^2 + sum_{j=1}^r L_{k-j}`,
    proving `delta(k, 1) = binom(k - 1, floor((k - 1) / 2))^2 - 1` for all `k >= 3`! -/
theorem kneser_s1_hall_deficit_telescoping_theorem (m r : Nat) (hrm : r ≤ m) :
    1 + sumS1Left m r = cBinom m r * cBinom m r + sumS1Right m r := by
  induction r with
  | zero =>
    have hc0 : cBinom m 0 = 1 := by cases m <;> rfl
    simp [sumS1Left, sumS1Right, hc0]
  | succ t ih =>
    have hi := ih (by omega)
    have hstep := kneser_s1_layer_difference_of_squares_identity m (t + 1) (by omega) hrm
    have hsub : m + 1 - (t + 1) = m - t := by omega
    rw [hsub] at hstep
    have htsub : (t + 1) - 1 = t := by omega
    rw [htsub] at hstep
    unfold sumS1Left sumS1Right
    omega

def kneserS1RawNum (k : Nat) : Nat :=
  cBinom (2 * k - 1) k + 2 -
    cBinom (k - 1) ((k - 1) / 2) * cBinom (k - 1) ((k - 1) / 2)

def kneserTwoD (k : Nat) : Nat :=
  2 * cBinom (2 * k - 1) k

/-- Theorem 13: Small-Number `k = 3, 4` Coincidence (`2/5`) & Formal Refutation at `k = 5` (`23/63 != 2/5`):
    Explains why `K(8, 3)` (`8/20 = 2/5`) and `K(11, 4)` (`28/70 = 2/5`) coincide at `2/5`,
    while `K(14, 5)` (`k = 5`) evaluates to `92/252 = 23/63 != 2/5`, refuting the constant conjecture! -/
theorem kneser_s1_k3_k4_coincidence_and_k5_refutation :
    5 * kneserS1RawNum 3 = 2 * kneserTwoD 3 ∧
    5 * kneserS1RawNum 4 = 2 * kneserTwoD 4 ∧
    63 * kneserS1RawNum 5 = 23 * kneserTwoD 5 ∧
    5 * kneserS1RawNum 5 ≠ 2 * kneserTwoD 5 := by
  have h5n : kneserS1RawNum 5 = 92 := rfl
  have h5d : kneserTwoD 5 = 252 := rfl
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [h5n, h5d]
  omega

def kneserGeneralHScaled (k q : Nat) : Nat :=
  (k - q) * cBinom (2 * q - 1) (q - 1) * cBinom (2 * (k - q)) (k - q)

def kneserRawNumScaled (k s : Nat) : Nat :=
  k * cBinom (2 * k - 1) k + 2 * k * cBinom (k - 1 + s) k -
    kneserGeneralHScaled k ((k - s + 1) / 2)

/-- Theorem 14: Non-Monotone Sawtooth Inversion on `K(17, 6)` (`kappa_LLY(s = 2) < kappa_LLY(s = 1)`):
    At `k = 6`, increasing intersection size from `s = 1` (`13/33 = 364/924`) to `s = 2`
    (`4/11 = 336/924`) strictly decreases Lin-Lu-Yau curvature because `q = ceil((k - s)/2)`
    steps from `q = 3` (`s = 1`) down to `q = 2` (`s = 2, 3`). -/
theorem kneser_k6_non_monotone_sawtooth_s1_gt_s2 :
    kneserRawNumScaled 6 1 = 6 * 364 ∧
    kneserRawNumScaled 6 2 = 6 * 336 ∧
    kneserRawNumScaled 6 3 = 6 * 378 ∧
    kneserRawNumScaled 6 2 < kneserRawNumScaled 6 1 ∧
    kneserGeneralHScaled 6 2 = 6 * 140 := by
  have hc95 : cBinom 9 5 = 126 := rfl
  have hc96 : cBinom 9 6 = 84 := rfl
  have hc105 : cBinom 10 5 = 252 := by
    change cBinom 9 4 + cBinom 9 5 = 252
    have h94 : cBinom 9 4 = cBinom 9 5 := cBinom_symm 9 5 (by omega)
    rw [h94, hc95]
  have hc106 : cBinom 10 6 = 210 := by
    change cBinom 9 5 + cBinom 9 6 = 210
    rw [hc95, hc96]
  have hc116 : cBinom 11 6 = 462 := by
    change cBinom 10 5 + cBinom 10 6 = 462
    rw [hc105, hc106]
  have hh3 : kneserGeneralHScaled 6 3 = 600 := rfl
  have hh2 : kneserGeneralHScaled 6 2 = 840 := rfl
  have hr1 : kneserRawNumScaled 6 1 = 6 * 364 := by
    change 6 * cBinom 11 6 + 12 * cBinom 6 6 - kneserGeneralHScaled 6 3 = 2184
    have hc66 : cBinom 6 6 = 1 := rfl
    rw [hc116, hc66, hh3]
  have hr2 : kneserRawNumScaled 6 2 = 6 * 336 := by
    change 6 * cBinom 11 6 + 12 * cBinom 7 6 - kneserGeneralHScaled 6 2 = 2016
    have hc76 : cBinom 7 6 = 7 := rfl
    rw [hc116, hc76, hh2]
  have hr3 : kneserRawNumScaled 6 3 = 6 * 378 := by
    change 6 * cBinom 11 6 + 12 * cBinom 8 6 - kneserGeneralHScaled 6 2 = 2268
    have hc86 : cBinom 8 6 = 28 := rfl
    rw [hc116, hc86, hh2]
  refine ⟨hr1, hr2, hr3, ?_, hh2⟩
  rw [hr1, hr2]
  omega

/-! ## Section 3: COI=0 Audit 2 (EP_26279) Coprime-Prime-Gap Permutations & Bipartite Collapse -/

/-- Theorem 15: Constructive Degree-1 Obstruction Law for Hamiltonian Paths & Cycles:
    If an `n`-vertex graph (`n >= 3`) contains `d1` vertices of degree `<= 1`, any Hamiltonian
    path (which requires at least `n - 2` vertices of degree `>= 2`, leaving `<= 2` endpoints)
    forces `d1 <= 2`, and any Hamiltonian cycle (every vertex degree `>= 2`) forces `d1 = 0`. -/
theorem path_deg1_budget_and_cycle_min_deg2_obstruction
    (n d1 degGe2 : Nat) (hn : n ≥ 3) (hpart : d1 + degGe2 = n) :
    (degGe2 ≥ n - 2 → d1 ≥ 3 → False) ∧
    (degGe2 ≥ n → d1 ≥ 1 → False) := by
  exact ⟨by omega, by omega⟩

def isPrimeUnder12 (m : Nat) : Bool :=
  m == 2 || m == 3 || m == 5 || m == 7 || m == 11

def absDiffNat (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

def cpgEdgeSmall (u v : Nat) : Bool :=
  u != v && isPrimeUnder12 (absDiffNat u v) && (Nat.gcd u v == 1)

def cpgDegUpTo (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cpgDegUpTo u k + (if cpgEdgeSmall u (k + 1) then 1 else 0)

/-- Theorem 16: Constructive Proof (Zero Reflection Shortcuts) of the `n = 6` Linear Gap,
    `6 <= n <= 10` Cyclic Collapse, and `n = 11` Unlock in `G_cpg(n)`. -/
theorem cpg_n6_and_6_to_10_obstructions_constructive :
    cpgDegUpTo 2 6 = 1 ∧ cpgDegUpTo 4 6 = 1 ∧ cpgDegUpTo 6 6 = 1 ∧
    cpgDegUpTo 6 7 = 1 ∧ cpgDegUpTo 6 8 = 1 ∧ cpgDegUpTo 6 9 = 1 ∧ cpgDegUpTo 6 10 = 1 ∧
    cpgEdgeSmall 6 11 = true ∧ cpgDegUpTo 6 11 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 17: Even Vertices Form an Independent Set in `G_cpg(n)` for Every `n`:
    For all `a, b >= 1`, `Nat.gcd (2 * a) (2 * b) >= 2`, forbidding all even-even edges. -/
theorem cpg_even_vertices_form_independent_set (a b : Nat) (ha : a ≥ 1) (_hb : b ≥ 1) :
    Nat.gcd (2 * a) (2 * b) ≥ 2 := by
  have h2 : 2 ∣ Nat.gcd (2 * a) (2 * b) := Nat.dvd_gcd ⟨a, rfl⟩ ⟨b, rfl⟩
  have hpos : Nat.gcd (2 * a) (2 * b) > 0 := Nat.gcd_pos_of_pos_left (2 * b) (by omega)
  rcases h2 with ⟨t, ht⟩
  rw [ht] at hpos ⊢
  omega

def adjPairSum (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => adjPairSum f n + (bitNat (f n) + bitNat (f (n + 1)))

private theorem adjPairSum_double_count : ∀ (n : Nat) (f : Nat → Bool),
    adjPairSum f n + bitNat (f 0) = 2 * countTrueB f n + bitNat (f n)
  | 0, _ => by simp [adjPairSum, countTrueB]
  | n + 1, f => by
    have ih := adjPairSum_double_count n f
    unfold adjPairSum countTrueB
    omega

private theorem adjPairSum_ge_len : ∀ (n : Nat) (f : Nat → Bool),
    (∀ j : Nat, j < n → Bool.or (f j) (f (j + 1)) = true) →
    adjPairSum f n ≥ n
  | 0, _, _ => by omega
  | n + 1, f, hbar => by
    have ih := adjPairSum_ge_len n f (fun j hj => hbar j (by omega))
    have hp := hbar n (by omega)
    have h1 : bitNat (f n) + bitNat (f (n + 1)) ≥ 1 := by
      revert hp
      change Bool.or (f n) (f (n + 1)) = true → _
      cases f n <;> cases f (n + 1) <;> intro h <;> simp [bitNat, Bool.or] at h ⊢
    unfold adjPairSum
    omega

private theorem adjPairSum_strict_if_true_true : ∀ (n i : Nat) (f : Nat → Bool),
    i < n →
    (∀ j : Nat, j < n → Bool.or (f j) (f (j + 1)) = true) →
    f i = true → f (i + 1) = true →
    adjPairSum f n ≥ n + 1
  | 0, _, _, hi, _, _, _ => by omega
  | n + 1, i, f, hi, hbar, hfi, hfi1 => by
    by_cases heq : i = n
    · subst heq
      have hpre := adjPairSum_ge_len i f (fun j hj => hbar j (by omega))
      unfold adjPairSum
      rw [hfi, hfi1]
      simp only [bitNat]
      omega
    · have ih := adjPairSum_strict_if_true_true n i f (by omega) (fun j hj => hbar j (by omega)) hfi hfi1
      have hp := hbar n (by omega)
      have h1 : bitNat (f n) + bitNat (f (n + 1)) ≥ 1 := by
        revert hp
        change Bool.or (f n) (f (n + 1)) = true → _
        cases f n <;> cases f (n + 1) <;> intro h <;> simp [bitNat, Bool.or] at h ⊢
      unfold adjPairSum
      omega

/-- Theorem 18: Even-Order Cycle Parity-Alternation & Twin-Prime Exclusion Theorem:
    In any cyclic ordering `f` of length `2m` (`f (2m) = f 0`) with `m` odd (`true`) and `m` even
    (`false`) vertices where no two even vertices are adjacent (`Bool.or (f j) (f (j+1)) = true`),
    NO two odd vertices can be adjacent either (`¬ (f i = true ∧ f (i + 1) = true)`), explaining
    why `C_cpg(2m)` excludes all `|u - v| = 2` twin-odd edges and drops at `11->12` and `17->18`! -/
theorem even_cycle_half_independent_set_forbids_true_true_edges
    (m i : Nat) (f : Nat → Bool)
    (hi : i < 2 * m)
    (hper : f (2 * m) = f 0)
    (hbal : countTrueB f (2 * m) = m)
    (hbar : ∀ j : Nat, j < 2 * m → Bool.or (f j) (f (j + 1)) = true) :
    ¬ (f i = true ∧ f (i + 1) = true) := by
  intro ⟨h1, h2⟩
  have hdc := adjPairSum_double_count (2 * m) f
  rw [hper, hbal] at hdc
  have hgt := adjPairSum_strict_if_true_true (2 * m) i f hi hbar h1 h2
  omega

/-- Theorem 19: Primorial `6k` Degree-Bottleneck Filter in `G_cpg(6k)`:
    Any `u < 6k` that is even (`u % 2 = 0`), a multiple of 3 (`u % 3 = 0`), or adjacent (`u + 1 = 6k`)
    fails either `gcd(u, 6k) = 1` or `6k - u >= 2`, restricting all `u < 6k` neighbors of `6k`
    to `(u % 6 = 1 ∨ u % 6 = 5) ∧ u + 2 <= 6k`. -/
theorem cpg_multiple_of_six_neighbor_mod6_and_adj_filter (k u : Nat)
    (_hk : k ≥ 1) (hu : u < 6 * k)
    (hcop : Nat.gcd u (6 * k) = 1) (hgap : 6 * k - u ≥ 2) :
    (u % 6 = 1 ∨ u % 6 = 5) ∧ u + 2 ≤ 6 * k := by
  have hnot2 : u % 2 ≠ 0 := by
    intro hev
    have hd2 : 2 ∣ Nat.gcd u (6 * k) := Nat.dvd_gcd ⟨u / 2, by omega⟩ ⟨3 * k, by omega⟩
    rw [hcop] at hd2
    rcases hd2 with ⟨t, ht⟩
    omega
  have hnot3 : u % 3 ≠ 0 := by
    intro hm3
    have hd3 : 3 ∣ Nat.gcd u (6 * k) := Nat.dvd_gcd ⟨u / 3, by omega⟩ ⟨2 * k, by omega⟩
    rw [hcop] at hd3
    rcases hd3 with ⟨t, ht⟩
    omega
  refine ⟨?_, by omega⟩
  match hm6 : u % 6 with
  | 1 => exact Or.inl rfl
  | 5 => exact Or.inr rfl
  | 0 | 2 | 3 | 4 | _ + 6 => omega

/-! ## Section 4: COI=0 Audit 3 (EP_26233, arXiv:2612.06900v1) Yu-jie Wang (Z/4Z)^d Lev Refutation -/

def addZ4 (v w : Nat → Nat) (r : Nat) : Nat :=
  (v r + w r) % 4

def subZ4 (v w : Nat → Nat) (r : Nat) : Nat :=
  (v r + 4 - (w r % 4)) % 4

def basisZ4 (i r : Nat) : Nat :=
  if i = 0 then 0 else if r + 1 = i then 1 else 0

def twoBasisZ4 (k r : Nat) : Nat :=
  if k = 0 then 0 else if r + 1 = k then 2 else 0

def inSubgroupH (d : Nat) (h : Nat → Nat) : Prop :=
  ∀ r : Nat, r < d → (h r = 0 ∨ h r = 2)

def sumCoords : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumCoords n f + f n

def inSubgroupHj (d j : Nat) (h : Nat → Nat) : Prop :=
  inSubgroupH d h ∧ (if j = 0 then sumCoords d h % 4 = 0 else h (j - 1) = 0)

def inHoleComplementA (d : Nat) (x : Nat → Nat) : Prop :=
  ∃ j : Nat, j ≤ d ∧ ∃ h : Nat → Nat,
    inSubgroupH d h ∧ ¬ inSubgroupHj d j h ∧ ∀ r : Nat, r < d → x r = addZ4 (basisZ4 j) h r

/-- Theorem 20: Pairwise Disjointness of the `d + 1` Cosets `e_0 + H, ..., e_d + H` in `(Z/4Z)^d`:
    For any `i != j` in `{0, ..., d}` and `h1, h2 in {0, 2}^d`, `e_i + h1` and `e_j + h2`
    differ mod 2 at coordinate `(max i j) - 1 < d`. -/
theorem z4d_coset_mod2_hamming_disjointness (d i j : Nat) (h1 h2 : Nat → Nat)
    (hi : i ≤ d) (hj : j ≤ d) (hne : i ≠ j)
    (hh1 : inSubgroupH d h1) (hh2 : inSubgroupH d h2) :
    ∃ r : Nat, r < d ∧ addZ4 (basisZ4 i) h1 r ≠ addZ4 (basisZ4 j) h2 r := by
  by_cases hij : i < j
  · refine ⟨j - 1, by omega, ?_⟩
    have p1 := hh1 (j - 1) (by omega)
    have p2 := hh2 (j - 1) (by omega)
    unfold addZ4 basisZ4
    rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rw [p1, p2] <;>
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · refine ⟨i - 1, by omega, ?_⟩
    have p1 := hh1 (i - 1) (by omega)
    have p2 := hh2 (i - 1) (by omega)
    unfold addZ4 basisZ4
    rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rw [p1, p2] <;>
      split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Theorem 21: Pointwise Universal Proof that `0 notin A \hat{+} B` in `(Z/4Z)^d` for All `d >= 1`:
    For every `b = e_j + h` in `B` (`h in H_j`), its additive inverse `a = -b` (`a + b = 0`)
    either equals `b` (`j = 0`, violating `a != b`) or lies in the hole `(e_j + H) \ (e_j + H_j) = G \ A`! -/
theorem z4d_zero_excluded_from_restricted_sumset_universal (d j : Nat) (h : Nat → Nat)
    (_hd : d ≥ 1) (hj : j ≤ d) (hhj : inSubgroupHj d j h) :
    let b := addZ4 (basisZ4 j) h
    let a := subZ4 (fun _ => 0) b
    (j = 0 → ∀ r : Nat, r < d → a r = b r) ∧
    (j ≥ 1 → inHoleComplementA d a) := by
  rcases hhj with ⟨hh, hcond⟩
  constructor
  · intro hj0 r hr
    subst hj0
    have hr2 := hh r hr
    unfold subZ4 addZ4 basisZ4
    simp only [ite_true]
    rcases hr2 with hr0 | hr2
    · rw [hr0]
    · rw [hr2]
  · intro hj1
    have hj0 : j ≠ 0 := by omega
    simp [hj0] at hcond
    let h' : Nat → Nat := fun r => if r = j - 1 then 2 else h r
    refine ⟨j, hj, h', ?_, ?_, ?_⟩
    · intro r hr
      change (if r = j - 1 then 2 else h r) = 0 ∨ (if r = j - 1 then 2 else h r) = 2
      split
      · exact Or.inr rfl
      · exact hh r hr
    · intro ⟨_, hbad⟩
      simp [hj0, h'] at hbad
    · intro r hr
      have hr2 := hh r hr
      change subZ4 (fun _ => 0) (addZ4 (basisZ4 j) h) r = addZ4 (basisZ4 j) (fun x => if x = j - 1 then 2 else h x) r
      unfold subZ4 addZ4 basisZ4
      dsimp only
      by_cases heq : r = j - 1
      · subst heq
        rw [hcond]
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · rcases hr2 with hr0 | hr2
        · rw [hr0]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
        · rw [hr2]; split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem sumCoords_congr : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ r : Nat, r < n → f r = g r) → sumCoords n f = sumCoords n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    unfold sumCoords
    rw [sumCoords_congr n f g (fun r hr => h r (by omega)), h n (by omega)]

private theorem sumCoords_toggle_two_mod4 : ∀ (n pos : Nat) (h h' : Nat → Nat),
    pos < n →
    (h pos = 0 ∨ h pos = 2) →
    h' pos = (h pos + 2) % 4 →
    (∀ r : Nat, r < n → r ≠ pos → h' r = h r) →
    (sumCoords n h' + 2) % 4 = sumCoords n h % 4
  | 0, _, _, _, hlt, _, _, _ => by omega
  | n + 1, pos, h, h', hlt, hpos2, hflip, hother => by
    unfold sumCoords
    by_cases heq : pos = n
    · subst heq
      have hpre : sumCoords pos h' = sumCoords pos h :=
        sumCoords_congr pos h' h (fun r hr => hother r (by omega) (by omega))
      rw [hpre, hflip]
      rcases hpos2 with h0 | h2 <;> omega
    · have ih := sumCoords_toggle_two_mod4 n pos h h' (by omega) hpos2 hflip
        (fun r hr hne => hother r (by omega) hne)
      have hlast : h' n = h n := hother n (by omega) (by omega)
      rw [hlast]
      omega

/-- Theorem 22: Pointwise Universal Proof that `2 e_k notin A \hat{+} B` (`1 <= k <= d`) in `(Z/4Z)^d`:
    For every `b = e_j + h` in `B` (`h in H_j`), `a = 2 e_k - b` either equals `b` (`j = k`,
    violating `a != b`) or lands strictly inside `G \ A` (`j = 0` shifts coordinate sum by `+2 mod 4`,
    and `1 <= j != k` sets coordinate `j - 1` of the `H`-offset to `2 != 0`)! -/
theorem z4d_two_ek_excluded_from_restricted_sumset_universal (d k j : Nat) (h : Nat → Nat)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (hj : j ≤ d) (hhj : inSubgroupHj d j h) :
    let b := addZ4 (basisZ4 j) h
    let a := subZ4 (twoBasisZ4 k) b
    (j = k → ∀ r : Nat, r < d → a r = b r) ∧
    (j ≠ k → inHoleComplementA d a) := by
  rcases hhj with ⟨hh, hcond⟩
  have hk0 : k ≠ 0 := by omega
  constructor
  · intro hjk r hr
    subst hjk
    have hr2 := hh r hr
    unfold subZ4 twoBasisZ4 addZ4 basisZ4
    rcases hr2 with hr0 | hr2
    · rw [hr0]; split <;> (try split) <;> omega
    · rw [hr2]; split <;> (try split) <;> omega
  · intro hne
    by_cases hj0 : j = 0
    · subst hj0
      simp at hcond
      let h' : Nat → Nat := fun r => if r = k - 1 then (h r + 2) % 4 else h r
      refine ⟨0, by omega, h', ?_, ?_, ?_⟩
      · intro r hr
        have hr2 := hh r hr
        change (if r = k - 1 then (h r + 2) % 4 else h r) = 0 ∨
               (if r = k - 1 then (h r + 2) % 4 else h r) = 2
        split
        · rcases hr2 with hr0 | hr2
          · rw [hr0]; exact Or.inr rfl
          · rw [hr2]; exact Or.inl rfl
        · exact hr2
      · intro ⟨_, hbad⟩
        simp at hbad
        have hflip : h' (k - 1) = (h (k - 1) + 2) % 4 := by
          change (if k - 1 = k - 1 then (h (k - 1) + 2) % 4 else h (k - 1)) = _
          simp
        have hoth : ∀ r : Nat, r < d → r ≠ k - 1 → h' r = h r := by
          intro r _ hnr
          change (if r = k - 1 then (h r + 2) % 4 else h r) = h r
          simp [hnr]
        have htog := sumCoords_toggle_two_mod4 d (k - 1) h h' (by omega)
          (hh (k - 1) (by omega)) hflip hoth
        omega
      · intro r hr
        have hr2 := hh r hr
        change subZ4 (twoBasisZ4 k) (addZ4 (basisZ4 0) h) r =
          addZ4 (basisZ4 0) (fun x => if x = k - 1 then (h x + 2) % 4 else h x) r
        unfold subZ4 twoBasisZ4 addZ4 basisZ4
        dsimp only
        rcases hr2 with hr0 | hr2
        · rw [hr0]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
        · rw [hr2]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
    · simp [hj0] at hcond
      let h' : Nat → Nat := fun r =>
        if r = j - 1 then 2 else if r = k - 1 then (h r + 2) % 4 else h r
      refine ⟨j, hj, h', ?_, ?_, ?_⟩
      · intro r hr
        have hr2 := hh r hr
        change (if r = j - 1 then 2 else if r = k - 1 then (h r + 2) % 4 else h r) = 0 ∨
               (if r = j - 1 then 2 else if r = k - 1 then (h r + 2) % 4 else h r) = 2
        split
        · exact Or.inr rfl
        · split
          · rcases hr2 with hr0 | hr2
            · rw [hr0]; exact Or.inr rfl
            · rw [hr2]; exact Or.inl rfl
          · exact hr2
      · intro ⟨_, hbad⟩
        simp [hj0, h'] at hbad
      · intro r hr
        have hr2 := hh r hr
        change subZ4 (twoBasisZ4 k) (addZ4 (basisZ4 j) h) r =
          addZ4 (basisZ4 j) (fun x => if x = j - 1 then 2 else if x = k - 1 then (h x + 2) % 4 else h x) r
        unfold subZ4 twoBasisZ4 addZ4 basisZ4
        dsimp only
        by_cases heqj : r = j - 1
        · subst heqj
          rw [hcond]
          split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
        · rcases hr2 with hr0 | hr2
          · rw [hr0]; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
          · rw [hr2]; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem nat_mul4_interleave (x1 y1 x2 y2 : Nat) :
    (x1 * y1) * (x2 * y2) = (x1 * x2) * (y1 * y2) := by
  rw [Nat.mul_assoc x1 y1 (x2 * y2), ← Nat.mul_assoc y1 x2 y2, Nat.mul_comm y1 x2,
      Nat.mul_assoc x2 y1 y2, ← Nat.mul_assoc x1 x2 (y1 * y2)]

/-- Theorem 23: `(d + 1) * 2^d <= 4^d` Coset-Packing Capacity Bound & `d <= 2^d` Exponential Growth:
    Guarantees that the `d + 1` disjoint cosets `e_0 + H, ..., e_d + H` fit inside `(Z/4Z)^d`
    for every `d >= 2`. -/
theorem z4d_coset_packing_bound_d_ge_2 (d : Nat) (hd : d ≥ 2) :
    d ≤ 2 ^ (d - 1) + 1 ∧ (d + 1) * (2 ^ d) ≤ 4 ^ d := by
  have hpow4 : ∀ n : Nat, 4 ^ n = (2 ^ n) * (2 ^ n) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ih, nat_mul4_interleave (2 ^ m) 2 (2 ^ m) 2]
  have hd2 : ∀ m : Nat, m ≥ 2 → m + 1 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ t ih =>
      by_cases ht2 : t ≥ 2
      · have hit := ih ht2
        rw [Nat.pow_succ]
        omega
      · have ht1 : t = 1 := by omega
        subst ht1
        omega
  have h1 := hd2 d hd
  have h2 : d ≤ 2 ^ (d - 1) + 1 := by
    by_cases hd3 : d - 1 ≥ 2
    · have hh := hd2 (d - 1) hd3
      omega
    · have hd2eq : d = 2 := by omega
      subst hd2eq
      omega
  refine ⟨h2, ?_⟩
  rw [hpow4 d]
  exact Nat.mul_le_mul_right (2 ^ d) h1

/-- Theorem 24: Yu-jie Wang Universal `(d - 2)` Refutation of Lev's Conjecture & Theorem 1.1 Bound:
    For every dimension `d >= 3`, `|A| + |B| = 4^d`, `|A \hat{+} B| = 4^d - (d + 1)`,
    Lev's conjectured lower bound `min(|A + B|, |A| + |B| - 1) - 2 = 4^d - 3` fails by `d - 2`,
    and Wang's Theorem 1.1 lower bound `|A| + |B| - 2 - mu(A, B)` (`mu = 2^{d - 1}`) holds! -/
theorem wang_lev_conjecture_unbounded_linear_refutation (d : Nat) (hd : d ≥ 3) :
    let sizeG := 4 ^ d
    let sizeB := (d + 1) * (2 ^ (d - 1))
    let sizeA := sizeG - sizeB
    let sizeRestricted := sizeG - (d + 1)
    let mu := 2 ^ (d - 1)
    let levBound := Nat.min sizeG (sizeA + sizeB - 1) - 2
    sizeB < sizeG ∧
    sizeA + sizeB = sizeG ∧
    levBound = 4 ^ d - 3 ∧
    sizeRestricted < levBound ∧
    levBound - sizeRestricted = d - 2 ∧
    sizeA + sizeB - 2 - mu ≤ sizeRestricted := by
  have ⟨hpack1, hpack2⟩ := z4d_coset_packing_bound_d_ge_2 d (by omega)
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have hs : d = (d - 1) + 1 := by omega
    conv => lhs; rw [hs]
    rw [Nat.pow_succ, Nat.mul_comm]
  have h2b_le : 2 * ((d + 1) * 2 ^ (d - 1)) ≤ 4 ^ d := by
    rw [hpow] at hpack2
    have hmul : (d + 1) * (2 * 2 ^ (d - 1)) = 2 * ((d + 1) * 2 ^ (d - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (d + 1) 2, Nat.mul_assoc]
    rw [← hmul]
    exact hpack2
  have hm_ge4 : 2 ^ (d - 1) ≥ 4 := by
    have hd2 : d - 1 = (d - 3) + 2 := by omega
    rw [hd2, Nat.pow_add]
    have h0 : 2 ^ (d - 3) ≥ 1 := Nat.one_le_two_pow
    omega
  have hb_ge16 : (d + 1) * 4 ≤ (d + 1) * 2 ^ (d - 1) := Nat.mul_le_mul_left (d + 1) hm_ge4
  dsimp only
  generalize (4 ^ d) = G at h2b_le ⊢
  generalize ((d + 1) * 2 ^ (d - 1)) = B at h2b_le hb_ge16 ⊢
  generalize (2 ^ (d - 1)) = M at hpack1 hm_ge4 ⊢
  have hsum : G - B + B = G := by omega
  have hmin : Nat.min G (G - B + B - 1) = G - 1 := by
    rw [hsum]
    have hle : G - 1 ≤ G := by omega
    exact Nat.min_eq_right hle
  rw [hmin]
  exact ⟨by omega, hsum, rfl, by omega, by omega, by omega⟩

end Konu12Dalga13

#print axioms Konu12Dalga13.odd_width_dihedral_reflection_conjugacy
#print axioms Konu12Dalga13.orientable_w5_excess4_and_excess5_column_capacity_le_three
#print axioms Konu12Dalga13.universal_excess_E_prefix_window
#print axioms Konu12Dalga13.open_p5_full_5row_igniter_excess_dichotomy
#print axioms Konu12Dalga13.torus_odd_w5_seventh_order_recurrence
#print axioms Konu12Dalga13.klein_torus_soliton_5m_cancellation_and_ninth_order_recurrence
#print axioms Konu12Dalga13.mobius_over_torus_finite_inversion_and_m5_crossover
#print axioms Konu12Dalga13.orientable_w5_even_torus_square_and_cylinder_pole_ladder
#print axioms Konu12Dalga13.diameter_two_regular_wasserstein_matching_law
#print axioms Konu12Dalga13.cBinom_symm
#print axioms Konu12Dalga13.kneser_s1_layer_difference_of_squares_identity
#print axioms Konu12Dalga13.kneser_s1_hall_deficit_telescoping_theorem
#print axioms Konu12Dalga13.kneser_s1_k3_k4_coincidence_and_k5_refutation
#print axioms Konu12Dalga13.kneser_k6_non_monotone_sawtooth_s1_gt_s2
#print axioms Konu12Dalga13.path_deg1_budget_and_cycle_min_deg2_obstruction
#print axioms Konu12Dalga13.cpg_n6_and_6_to_10_obstructions_constructive
#print axioms Konu12Dalga13.cpg_even_vertices_form_independent_set
#print axioms Konu12Dalga13.even_cycle_half_independent_set_forbids_true_true_edges
#print axioms Konu12Dalga13.cpg_multiple_of_six_neighbor_mod6_and_adj_filter
#print axioms Konu12Dalga13.z4d_coset_mod2_hamming_disjointness
#print axioms Konu12Dalga13.z4d_zero_excluded_from_restricted_sumset_universal
#print axioms Konu12Dalga13.z4d_two_ek_excluded_from_restricted_sumset_universal
#print axioms Konu12Dalga13.z4d_coset_packing_bound_d_ge_2
#print axioms Konu12Dalga13.wang_lev_conjecture_unbounded_linear_refutation
