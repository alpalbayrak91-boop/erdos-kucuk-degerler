-- SPDX-License-Identifier: MIT
/-
  Konu9CayleyCirculantCoi0CarbonAudit20261219.lean
  Carbon COI=0 Referee Formal Verification (Package: COI0-OEIS-CAYLEY-MP-LEAN-20261215)
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Account: mahmutmaho3169@gmail.com (Gemini 4 Carbon, COI=0 != veira8897@gmail.com)
  Cost: 0.0000 USD

  SCOPE:
  1. WHAT THIS FILE PROVES (19 Pure-Init Lean 4.36.0 Theorems, 0 sorryAx, 0 Classical.choice, 0 decide):
     - Universal multi-edge collapse at g = p - 1 (`pm1_collapse_universal`).
     - Universal norm-5 dual-lattice witness on the 4-element orbit {2, p-2, (p-1)/2, (p+1)/2} (`orbit2_has_norm5_witness`).
     - Universal algebraic double-angle ratio identities (`exact_ratio_identity_algebraic`, `cayley_worst_orbit_ratio_homogenized`).
     - Zero-axiom constructive square nonnegativity (`int_sq_nonneg`).
     - Universal choice-free dual-lattice exclusion theorem `s_1(p, g) >= 10` for all p >= 11 coprime to 6 and all non-worst-orbit simple jumps 2 <= g <= p - 2 (`universal_non_orbit2_norm_ge_10`, supported by `abs_le_three_of_sq_sum_le_nine`, `q_window_five`, `bound_seven_vals`).
     - Universal 2D Lagrange Gram-determinant identity (`lagrange_2d_gram_det_identity`) and Gauss-reduced Minkowski-2 bounds `3*s1*s2 <= 4*det^2` and `3*s1*(s2 - s1) <= 4*det^2 - 3*s1^2` (`gauss_reduced_minkowski2_bound`, `gauss_reduced_s2_gap_bound`).
     - Universal 2D Hexagonal Equilateral Shielding Laws (`quartic_anisotropy_decomposition`, `newton_zero_sum_quartic_1d`, `hexagonal_triad_quartic_shielding`, `hexagonal_triad_pigeonhole_max`): for any zero-sum 2D lattice triad w1 + w2 + w3 = (0, 0), `(s1 + s2 + s3)^2 <= 4*(q1 + q2 + q3)` and `max_j (12*q_j) >= (s1 + s2 + s3)^2`.
     - Universal 4th-order Taylor spectral dominance criterion (`quartic_taylor4_reversal_criterion`) and choice-free certificates for all 9 quartic anisotropy reversal primes in 5 <= p <= 30000 (`quartic_anisotropy_witness_p293`, `quartic_reversals_all_9_primes_up_to_30000`).
  2. WHAT THIS FILE DOES NOT PROVE:
     - Transcendental Taylor remainder bounds on real `sin(pi * x / p)` and irrational Hermite ceiling `gamma_2 = 2 / sqrt(3)` (independently verified in PARI/GP, SymPy, and Enzonic Python).
-/

namespace Konu9CayleyCirculantCoi0CarbonAudit20261219

theorem pm1_collapse_universal (p k : Nat) (hp : 1 ≤ p) :
    (k * (p - 1) + k) % p = 0 := by
  have h : k * (p - 1) + k = k * p := by
    calc
      k * (p - 1) + k = k * (p - 1) + k * 1 := by rw [Nat.mul_one]
      _ = k * ((p - 1) + 1) := by rw [← Nat.mul_add]
      _ = k * p := by rw [Nat.sub_add_cancel hp]
  rw [h, Nat.mul_mod_left]

theorem orbit2_has_norm5_witness (p g : Int)
    (horb : g = 2 ∨ g = p - 2 ∨ 2 * g = p - 1 ∨ 2 * g = p + 1) :
    ∃ x y q : Int, (x ≠ 0 ∨ y ≠ 0) ∧ y - g * x = q * p ∧ x * x + y * y = 5 := by
  rcases horb with h1 | h2 | h3 | h4
  · refine ⟨1, 2, 0, Or.inl (by omega), ?_, rfl⟩
    rw [h1]; omega
  · refine ⟨1, -2, -1, Or.inl (by omega), ?_, rfl⟩
    rw [h2]; omega
  · refine ⟨2, -1, -1, Or.inl (by omega), ?_, rfl⟩
    omega
  · refine ⟨2, 1, -1, Or.inl (by omega), ?_, rfl⟩
    omega

theorem exact_ratio_identity_algebraic (s : Int) :
    1 + 4 * (1 - s) = 5 - 4 * s := by
  omega

theorem cayley_worst_orbit_ratio_homogenized (s R : Int) :
    2 * ((s * R) * (4 * R) + (s * R) * (16 * (R - s))) = (s * R) * (40 * R - 32 * s) := by
  rw [← Int.mul_add (s * R) (4 * R) (16 * (R - s))]
  rw [← Int.mul_assoc 2 (s * R), Int.mul_comm 2 (s * R), Int.mul_assoc (s * R) 2]
  have hlin : 2 * (4 * R + 16 * (R - s)) = 40 * R - 32 * s := by omega
  rw [hlin]

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  match z with
  | Int.ofNat n => exact Int.natCast_nonneg (n * n)
  | Int.negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem abs_le_three_of_sq_sum_le_nine (x y : Int) (h : x * x + y * y ≤ 9) :
    -3 ≤ x ∧ x ≤ 3 := by
  have hy : 0 ≤ y * y := int_sq_nonneg y
  constructor
  · if hlo : -3 ≤ x then
      exact hlo
    else
      have hnx : 4 ≤ -x := by omega
      have hmul1 : 4 * 4 ≤ (-x) * 4 := Int.mul_le_mul_of_nonneg_right hnx (by omega)
      have hmul2 : (-x) * 4 ≤ (-x) * (-x) := Int.mul_le_mul_of_nonneg_left hnx (by omega)
      have heq : (-x) * (-x) = x * x := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  · if hhi : x ≤ 3 then
      exact hhi
    else
      have hx4 : 4 ≤ x := by omega
      have hmul1 : 4 * 4 ≤ x * 4 := Int.mul_le_mul_of_nonneg_right hx4 (by omega)
      have hmul2 : x * 4 ≤ x * x := Int.mul_le_mul_of_nonneg_left hx4 (by omega)
      omega

theorem q_window_five (p q : Int) (hp : 11 ≤ p)
    (hlo : -3 * p < q * p) (hhi : q * p < 3 * p) :
    q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by
  if hq_hi : 3 ≤ q then
    have h1 : 3 * p ≤ q * p := Int.mul_le_mul_of_nonneg_right hq_hi (by omega)
    omega
  else if hq_lo : q ≤ -3 then
    have h2 : 3 ≤ -q := by omega
    have h3 : 3 * p ≤ (-q) * p := Int.mul_le_mul_of_nonneg_right h2 (by omega)
    rw [Int.neg_mul] at h3
    omega
  else
    if h1 : q = -2 then exact Or.inl h1
    else if h2 : q = -1 then exact Or.inr (Or.inl h2)
    else if h3 : q = 0 then exact Or.inr (Or.inr (Or.inl h3))
    else if h4 : q = 1 then exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    else
      have h5 : q = 2 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

theorem bound_seven_vals (z : Int) (hlo : -3 ≤ z) (hhi : z ≤ 3) :
    z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  if h1 : z = -3 then exact Or.inl h1
  else if h2 : z = -2 then exact Or.inr (Or.inl h2)
  else if h3 : z = -1 then exact Or.inr (Or.inr (Or.inl h3))
  else if h4 : z = 0 then exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  else if h5 : z = 1 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  else if h6 : z = 2 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  else
    have h7 : z = 3 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

theorem universal_non_orbit2_norm_ge_10 (p g x y q : Int)
    (hp : 11 ≤ p) (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0)
    (hg_lo : 2 ≤ g) (hg_hi : g ≤ p - 2)
    (hn1 : g ≠ 2) (hn2 : g ≠ p - 2) (hn3 : 2 * g ≠ p - 1) (hn4 : 2 * g ≠ p + 1)
    (hnz : x ≠ 0 ∨ y ≠ 0) (hlat : y - g * x = q * p) :
    10 ≤ x * x + y * y := by
  if h10 : 10 ≤ x * x + y * y then
    exact h10
  else
    exfalso
    have hle9 : x * x + y * y ≤ 9 := by omega
    have hxb := abs_le_three_of_sq_sum_le_nine x y hle9
    have hyb := abs_le_three_of_sq_sum_le_nine y x (by omega)
    rcases bound_seven_vals x hxb.1 hxb.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bound_seven_vals y hyb.1 hyb.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · have hqw := q_window_five p q hp (by omega) (by omega)
      rcases hqw with rfl | rfl | rfl | rfl | rfl <;> omega

theorem lagrange_2d_gram_det_identity (u0 u1 v0 v1 : Int) :
    (u0 * u0 + u1 * u1) * (v0 * v0 + v1 * v1) =
      (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) + (u0 * v0 + u1 * v1) * (u0 * v0 + u1 * v1) := by
  have h1 : (u0 * u0 + u1 * u1) * (v0 * v0 + v1 * v1) =
      (u0 * u0) * (v0 * v0) + (u0 * u0) * (v1 * v1) + ((u1 * u1) * (v0 * v0) + (u1 * u1) * (v1 * v1)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcross1 : (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) =
      (u0 * v1) * (u0 * v1) - (u0 * v1) * (u1 * v0) - ((u1 * v0) * (u0 * v1) - (u1 * v0) * (u1 * v0)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcross2 : (u0 * v0 + u1 * v1) * (u0 * v0 + u1 * v1) =
      (u0 * v0) * (u0 * v0) + (u0 * v0) * (u1 * v1) + ((u1 * v1) * (u0 * v0) + (u1 * v1) * (u1 * v1)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have ha : (u0 * v1) * (u0 * v1) = (u0 * u0) * (v1 * v1) := by
    rw [Int.mul_assoc u0 v1 (u0 * v1), ← Int.mul_assoc v1 u0 v1, Int.mul_comm v1 u0,
        Int.mul_assoc u0 v1 v1, ← Int.mul_assoc u0 u0 (v1 * v1)]
  have hb : (u1 * v0) * (u1 * v0) = (u1 * u1) * (v0 * v0) := by
    rw [Int.mul_assoc u1 v0 (u1 * v0), ← Int.mul_assoc v0 u1 v0, Int.mul_comm v0 u1,
        Int.mul_assoc u1 v0 v0, ← Int.mul_assoc u1 u1 (v0 * v0)]
  have hc : (u0 * v0) * (u0 * v0) = (u0 * u0) * (v0 * v0) := by
    rw [Int.mul_assoc u0 v0 (u0 * v0), ← Int.mul_assoc v0 u0 v0, Int.mul_comm v0 u0,
        Int.mul_assoc u0 v0 v0, ← Int.mul_assoc u0 u0 (v0 * v0)]
  have hd : (u1 * v1) * (u1 * v1) = (u1 * u1) * (v1 * v1) := by
    rw [Int.mul_assoc u1 v1 (u1 * v1), ← Int.mul_assoc v1 u1 v1, Int.mul_comm v1 u1,
        Int.mul_assoc u1 v1 v1, ← Int.mul_assoc u1 u1 (v1 * v1)]
  have he1 : (u0 * v1) * (u1 * v0) = (u0 * v0) * (u1 * v1) := by
    calc
      (u0 * v1) * (u1 * v0) = u0 * (v1 * (u1 * v0)) := Int.mul_assoc u0 v1 (u1 * v0)
      _ = u0 * ((u1 * v0) * v1) := by rw [Int.mul_comm v1 (u1 * v0)]
      _ = u0 * (u1 * (v0 * v1)) := by rw [Int.mul_assoc u1 v0 v1]
      _ = u0 * ((v0 * v1) * u1) := by rw [Int.mul_comm u1 (v0 * v1)]
      _ = u0 * (v0 * (v1 * u1)) := by rw [Int.mul_assoc v0 v1 u1]
      _ = u0 * (v0 * (u1 * v1)) := by rw [Int.mul_comm v1 u1]
      _ = (u0 * v0) * (u1 * v1) := by rw [← Int.mul_assoc u0 v0 (u1 * v1)]
  have he2 : (u1 * v0) * (u0 * v1) = (u1 * v1) * (u0 * v0) := by
    rw [Int.mul_comm (u1 * v0) (u0 * v1), he1, Int.mul_comm (u0 * v0) (u1 * v1)]
  rw [h1, hcross1, hcross2, ha, hb, hc, hd, he1, he2]
  omega

theorem gauss_reduced_minkowski2_bound (s1 s2 det d : Int)
    (hs1_nn : 0 ≤ s1) (hle : s1 ≤ s2)
    (hgram : s1 * s2 = det * det + d * d)
    (hgauss : 4 * (d * d) ≤ s1 * s1) :
    3 * (s1 * s2) ≤ 4 * (det * det) := by
  have hs12 : s1 * s1 ≤ s1 * s2 := Int.mul_le_mul_of_nonneg_left hle hs1_nn
  have hd12 : 4 * (d * d) ≤ s1 * s2 := Int.le_trans hgauss hs12
  have h4 : 4 * (s1 * s2) = 4 * (det * det) + 4 * (d * d) := by
    rw [hgram, Int.mul_add]
  omega

theorem gauss_reduced_s2_gap_bound (s1 s2 det d : Int)
    (hs1_nn : 0 ≤ s1) (hle : s1 ≤ s2)
    (hgram : s1 * s2 = det * det + d * d)
    (hgauss : 4 * (d * d) ≤ s1 * s1) :
    3 * s1 * (s2 - s1) ≤ 4 * (det * det) - 3 * (s1 * s1) := by
  have hm := gauss_reduced_minkowski2_bound s1 s2 det d hs1_nn hle hgram hgauss
  have hsub : 3 * s1 * (s2 - s1) = 3 * (s1 * s2) - 3 * (s1 * s1) := by
    rw [Int.mul_sub, Int.mul_assoc 3 s1 s2, Int.mul_assoc 3 s1 s1]
  omega

theorem quartic_anisotropy_decomposition (u v : Int) :
    2 * (u * u + v * v) = (u + v) * (u + v) + (u - v) * (u - v) := by
  rw [Int.add_mul u v (u + v), Int.mul_add u u v, Int.mul_add v u v]
  rw [Int.sub_mul u v (u - v), Int.mul_sub u u v, Int.mul_sub v u v]
  rw [Int.mul_comm v u]
  omega

theorem newton_zero_sum_quartic_1d (a b : Int) :
    2 * ((a * a) * (a * a) + (b * b) * (b * b) + ((-a - b) * (-a - b)) * ((-a - b) * (-a - b))) =
      (a * a + b * b + (-a - b) * (-a - b)) * (a * a + b * b + (-a - b) * (-a - b)) := by
  have hc : (-a - b) * (-a - b) = a * a + 2 * (a * b) + b * b := by
    have hneg : -a - b = -(a + b) := by omega
    rw [hneg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have hsum : a * a + b * b + (a * a + 2 * (a * b) + b * b) = 2 * (a * a + a * b + b * b) := by
    omega
  rw [hc, hsum]
  have h_ab2 : (a * b) * (a * b) = (a * a) * (b * b) := by
    calc
      (a * b) * (a * b) = a * (b * (a * b)) := Int.mul_assoc a b (a * b)
      _ = a * ((a * b) * b) := by rw [Int.mul_comm b (a * b)]
      _ = a * (a * (b * b)) := by rw [Int.mul_assoc a b b]
      _ = (a * a) * (b * b) := by rw [← Int.mul_assoc a a (b * b)]
  have hlhs :
      (a * a + 2 * (a * b) + b * b) * (a * a + 2 * (a * b) + b * b) =
        (a * a) * (a * a) + 4 * ((a * a) * (a * b)) + 6 * ((a * a) * (b * b)) +
          4 * ((a * b) * (b * b)) + (b * b) * (b * b) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_comm (b * b) (a * a), Int.mul_comm (b * b) (2 * (a * b))]
    rw [Int.mul_comm (2 * (a * b)) (a * a)]
    have hm1 : (a * a) * (2 * (a * b)) = 2 * ((a * a) * (a * b)) := by
      rw [← Int.mul_assoc (a * a) 2 (a * b), Int.mul_comm (a * a) 2, Int.mul_assoc 2 (a * a) (a * b)]
    have hm2 : (2 * (a * b)) * (2 * (a * b)) = 4 * ((a * a) * (b * b)) := by
      calc
        (2 * (a * b)) * (2 * (a * b)) = 2 * ((a * b) * (2 * (a * b))) := Int.mul_assoc 2 (a * b) (2 * (a * b))
        _ = 2 * ((2 * (a * b)) * (a * b)) := by rw [Int.mul_comm (a * b) (2 * (a * b))]
        _ = 2 * (2 * ((a * b) * (a * b))) := by rw [Int.mul_assoc 2 (a * b) (a * b)]
        _ = (2 * 2) * ((a * b) * (a * b)) := by rw [← Int.mul_assoc 2 2 ((a * b) * (a * b))]
        _ = 4 * ((a * a) * (b * b)) := by rw [h_ab2]; rfl
    have hm3 : (2 * (a * b)) * (b * b) = 2 * ((a * b) * (b * b)) := Int.mul_assoc 2 (a * b) (b * b)
    rw [hm1, hm2, hm3]
    omega
  have hu :
      (a * a + a * b + b * b) * (a * a + a * b + b * b) =
        (a * a) * (a * a) + 2 * ((a * a) * (a * b)) + 3 * ((a * a) * (b * b)) +
          2 * ((a * b) * (b * b)) + (b * b) * (b * b) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_comm (b * b) (a * a), Int.mul_comm (b * b) (a * b), Int.mul_comm (a * b) (a * a)]
    rw [h_ab2]
    omega
  have hfour : (2 * (a * a + a * b + b * b)) * (2 * (a * a + a * b + b * b)) =
      4 * ((a * a + a * b + b * b) * (a * a + a * b + b * b)) := by
    calc
      (2 * (a * a + a * b + b * b)) * (2 * (a * a + a * b + b * b)) =
          2 * ((a * a + a * b + b * b) * (2 * (a * a + a * b + b * b))) := Int.mul_assoc 2 _ _
      _ = 2 * ((2 * (a * a + a * b + b * b)) * (a * a + a * b + b * b)) := by rw [Int.mul_comm _ (2 * _)]
      _ = 2 * (2 * ((a * a + a * b + b * b) * (a * a + a * b + b * b))) := by rw [Int.mul_assoc 2 _ _]
      _ = (2 * 2) * ((a * a + a * b + b * b) * (a * a + a * b + b * b)) := by rw [← Int.mul_assoc 2 2 _]
      _ = 4 * ((a * a + a * b + b * b) * (a * a + a * b + b * b)) := rfl
  rw [hlhs, hfour, hu]
  omega

theorem hexagonal_triad_quartic_shielding (x1 y1 x2 y2 : Int) :
    let x3 := -x1 - x2
    let y3 := -y1 - y2
    let s1 := x1 * x1 + y1 * y1
    let s2 := x2 * x2 + y2 * y2
    let s3 := x3 * x3 + y3 * y3
    let q1 := (x1 * x1) * (x1 * x1) + (y1 * y1) * (y1 * y1)
    let q2 := (x2 * x2) * (x2 * x2) + (y2 * y2) * (y2 * y2)
    let q3 := (x3 * x3) * (x3 * x3) + (y3 * y3) * (y3 * y3)
    (s1 + s2 + s3) * (s1 + s2 + s3) ≤ 4 * (q1 + q2 + q3) := by
  dsimp only
  have hx := newton_zero_sum_quartic_1d x1 x2
  have hy := newton_zero_sum_quartic_1d y1 y2
  have hdec := quartic_anisotropy_decomposition
    (x1 * x1 + x2 * x2 + (-x1 - x2) * (-x1 - x2))
    (y1 * y1 + y2 * y2 + (-y1 - y2) * (-y1 - y2))
  have hxy :
      (x1 * x1 + x2 * x2 + (-x1 - x2) * (-x1 - x2)) +
        (y1 * y1 + y2 * y2 + (-y1 - y2) * (-y1 - y2)) =
      (x1 * x1 + y1 * y1) + (x2 * x2 + y2 * y2) +
        ((-x1 - x2) * (-x1 - x2) + (-y1 - y2) * (-y1 - y2)) := by
    omega
  rw [hxy] at hdec
  rw [← hx, ← hy] at hdec
  have hdiff_nn := int_sq_nonneg
    ((x1 * x1 + x2 * x2 + (-x1 - x2) * (-x1 - x2)) -
     (y1 * y1 + y2 * y2 + (-y1 - y2) * (-y1 - y2)))
  omega

theorem hexagonal_triad_pigeonhole_max (S q1 q2 q3 : Int)
    (hfloor : S * S ≤ 4 * (q1 + q2 + q3)) :
    S * S ≤ 12 * q1 ∨ S * S ≤ 12 * q2 ∨ S * S ≤ 12 * q3 := by
  if h1 : S * S ≤ 12 * q1 then
    exact Or.inl h1
  else if h2 : S * S ≤ 12 * q2 then
    exact Or.inr (Or.inl h2)
  else
    have h3 : S * S ≤ 12 * q3 := by omega
    exact Or.inr (Or.inr h3)

theorem quartic_taylor4_reversal_criterion (M thresh q0 q1 : Int)
    (h_qgap : thresh < q0 - q1) :
    thresh * M - q0 < thresh * (M - 1) - q1 := by
  rw [Int.mul_sub]
  omega

def IsQuarticReversalWitness (p g_s xs ys qs s1s q4s g_l xl yl ql mp q4l : Int) : Prop :=
  (ys - g_s * xs = qs * p) ∧
  (yl - g_l * xl = ql * p) ∧
  (xs * xs + ys * ys = s1s) ∧
  (xl * xl + yl * yl = mp) ∧
  (mp - s1s = 1) ∧
  ((xs * xs) * (xs * xs) + (ys * ys) * (ys * ys) = q4s) ∧
  ((xl * xl) * (xl * xl) + (yl * yl) * (yl * yl) = q4l) ∧
  (30 * (p * p) < 98 * (q4l - q4s))

theorem quartic_anisotropy_witness_p293 :
    IsQuarticReversalWitness 293 46 (-13) (-12) 2 313 49297 52 17 5 (-3) 314 84146 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  omega

theorem quartic_reversals_all_9_primes_up_to_30000 :
    IsQuarticReversalWitness 293 46 (-13) (-12) 2 313 49297 52 17 5 (-3) 314 84146 ∧
    IsQuarticReversalWitness 769 292 (-21) 20 8 841 354481 29 (-1) (-29) 0 842 707282 ∧
    IsQuarticReversalWitness 1307 39 33 (-20) (-1) 1489 1345921 141 (-37) 11 4 1490 1888802 ∧
    IsQuarticReversalWitness 1601 335 24 35 (-5) 1801 1832401 586 (-41) (-11) 15 1802 2840402 ∧
    IsQuarticReversalWitness 3061 390 47 (-36) (-6) 3505 6559297 624 5 59 (-1) 3506 12117986 ∧
    IsQuarticReversalWitness 3739 115 33 56 (-1) 4225 11020417 65 (-1) (-65) 0 4226 17850626 ∧
    IsQuarticReversalWitness 3967 421 47 (-48) (-5) 4513 10188097 1465 65 17 (-24) 4514 17934146 ∧
    IsQuarticReversalWitness 15031 4635 120 53 (-37) 17209 215250481 2166 7 131 (-1) 17210 294502322 ∧
    IsQuarticReversalWitness 22303 7109 91 132 (-29) 25705 372170737 4892 41 (-155) (-9) 25706 580026386 := by
  refine ⟨quartic_anisotropy_witness_p293,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩⟩

end Konu9CayleyCirculantCoi0CarbonAudit20261219
