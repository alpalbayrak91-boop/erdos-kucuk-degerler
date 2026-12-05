/-!
# Kuramoto Global Synchronization Threshold & Normalization Soundness (Pure-Init Lean 4.36.0)

## What this file proves (universal symbolic theorems, zero Mathlib imports, no finite `decide`):
1. `normalization_gap_int` & `normalization_gap_nonneg_int`: For all integers `n, delta`,
   `(delta + 1) * (n - 1) - delta * n = n - 1 - delta`, so `delta <= n - 1` implies
   `delta * n <= (delta + 1) * (n - 1)` (i.e. `mu <= mu_hat` for all `n >= 2`).
2. `connectivity_mono_int`: Monotonicity of cross-multiplied connectivity ratios.
3. `four_sin_sum_algebraic_eq8` & `four_group_energy_scaled_eq8`: Universal algebraic core
   of O'Keeffe (arXiv:2612.02130v1) Eq. (8): for ALL `(m, s1, c1, s2, c2, s3, c3 : Int)`,
   expanding the 4 quarter-turn sine terms yields identically `4 * m * s1 * s2 * s3`.
4. `four_group_cubic_saddle_sign_flip`: For all `m > 0, s1 > 0, s2 > 0, s3 > 0`, the cubic
   perturbation `4 * m * s1 * s2 * s3` is strictly positive while flipping `s1 -> -s1` makes it
   strictly negative (saddle instability).
5. `weighted_K5_hessian_algebraic_identity`, `weighted_K5_hessian_pos_criterion`, &
   `weighted_K5_witnesses`: Universal algebraic equivalence for the `q = 1` twisted state on
   complete graph `K_5` (`mu = 1`) with diagonal weight `eps = p / q` (`0 < p < q`):
   `45 * (q - p)^2 - 25 * (q + p)^2 = 20 * (q^2 - 7*p*q + p^2)`, certifying `lambda_1(p/q) > 0`
   for ALL positive integers `(p, q)` with `p < q` and `q^2 - 7*p*q + p^2 > 0` (witnessed by
   `p/q = 1/7` and `p/q = 1/10`).
6. `threshold_chain_exact_int`: Exact cross-multiplied ordering of `C_{25,8}` (`2/3`), Canale
   (`11/16`), O'Keeffe lower (`6929077/10000000`), O'Keeffe upper (`717/1000`), and KST (`3/4`).

## What this file does NOT prove:
- Does NOT formalize transcendental `Real.sin`/`Real.cos` addition formulas from Mathlib
  (the algebraic expansion is proved universally over `Int`; angle addition is assumed).
- Does NOT formalize the 310-leaf Fourier SDP certificate of arXiv:2611.40684v1 (`mu_c <= 0.717`),
  the center-manifold zero-measure proof of arXiv:2612.02130v1 (`mu_g <= 0.717`), or the
  interval-arithmetic stability proof of arXiv:2610.21271v2 (`mu_c >= 0.6929077...`).
-/

namespace AlpLab.KuramotoThresholdPureInit

/-- Universal numerator identity for `mu_hat - mu = (delta + 1)/n - delta/(n - 1)`. -/
theorem normalization_gap_int (n delta : Int) :
    (delta + 1) * (n - 1) - delta * n = n - 1 - delta := by
  have h : (delta + 1) * (n - 1) = delta * n - delta + n - 1 := by
    rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  omega

/-- Universal nonnegativity: `delta <= n - 1` implies `delta * n <= (delta + 1) * (n - 1)`. -/
theorem normalization_gap_nonneg_int (n delta : Int) (hd : delta ≤ n - 1) :
    delta * n ≤ (delta + 1) * (n - 1) := by
  have h := normalization_gap_int n delta
  omega

/-- Universal monotonicity of cross-multiplied connectivity density. -/
theorem connectivity_mono_int (d1 d2 m : Int) (hm : 0 ≤ m) (h : d1 ≤ d2) :
    d1 * m ≤ d2 * m := by
  exact Int.mul_le_mul_of_nonneg_right h hm

/-- Universal algebraic core of O'Keeffe (arXiv:2612.02130v1) Eq. (8):
    sum of expanded 4-group quarter-turn sine perturbations equals `4 * s1 * s2 * s3`. -/
theorem four_sin_sum_algebraic_eq8 (s1 c1 s2 c2 s3 c3 : Int) :
    ((s1 * c2 - c1 * s2) * c3 + (c1 * c2 + s1 * s2) * s3) +
    ((s1 * c2 + c1 * s2) * c3 - (c1 * c2 - s1 * s2) * s3) +
    ((-s1 * c2 + c1 * s2) * c3 + (c1 * c2 + s1 * s2) * s3) -
    ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3) =
    4 * s1 * s2 * s3 := by
  have e1 : (s1 * c2 - c1 * s2) * c3 = s1 * c2 * c3 - c1 * s2 * c3 := Int.sub_mul _ _ _
  have e2 : (c1 * c2 + s1 * s2) * s3 = c1 * c2 * s3 + s1 * s2 * s3 := Int.add_mul _ _ _
  have e3 : (s1 * c2 + c1 * s2) * c3 = s1 * c2 * c3 + c1 * s2 * c3 := Int.add_mul _ _ _
  have e4 : (c1 * c2 - s1 * s2) * s3 = c1 * c2 * s3 - s1 * s2 * s3 := Int.sub_mul _ _ _
  have e5 : (-s1 * c2 + c1 * s2) * c3 = -(s1 * c2 * c3) + c1 * s2 * c3 := by
    rw [Int.add_mul, Int.neg_mul, Int.neg_mul]
  have h4 : 4 * s1 * s2 * s3 = 4 * (s1 * s2 * s3) := by
    simp [Int.mul_assoc]
  rw [e1, e2, e3, e4, e5, h4]
  omega

/-- Scaled Eq. (8) energy difference identity for any coupling multiplicity `m`. -/
theorem four_group_energy_scaled_eq8 (m s1 c1 s2 c2 s3 c3 : Int) :
    m * (((s1 * c2 - c1 * s2) * c3 + (c1 * c2 + s1 * s2) * s3) +
         ((s1 * c2 + c1 * s2) * c3 - (c1 * c2 - s1 * s2) * s3) +
         ((-s1 * c2 + c1 * s2) * c3 + (c1 * c2 + s1 * s2) * s3) -
         ((s1 * c2 + c1 * s2) * c3 + (c1 * c2 - s1 * s2) * s3)) =
    4 * m * s1 * s2 * s3 := by
  rw [four_sin_sum_algebraic_eq8]
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
  have hswap : m * 4 = 4 * m := Int.mul_comm m 4
  rw [hswap]

/-- Universal cubic saddle sign flip: positive perturbation vs. negative perturbation under `s1 -> -s1`. -/
theorem four_group_cubic_saddle_sign_flip (m s1 s2 s3 : Int)
    (hm : 0 < m) (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) :
    0 < 4 * m * s1 * s2 * s3 ∧ 4 * m * (-s1) * s2 * s3 < 0 := by
  have h4m : 0 < 4 * m := by omega
  have h4ms1 : 0 < 4 * m * s1 := Int.mul_pos h4m h1
  have h4ms12 : 0 < 4 * m * s1 * s2 := Int.mul_pos h4ms1 h2
  have hpos : 0 < 4 * m * s1 * s2 * s3 := Int.mul_pos h4ms12 h3
  have hneg : 4 * m * (-s1) * s2 * s3 = -(4 * m * s1 * s2 * s3) := by
    rw [Int.mul_neg, Int.neg_mul, Int.neg_mul]
  exact ⟨hpos, by omega⟩

/-- Universal algebraic identity for the weighted `K_5` twisted-state Hessian positivity criterion:
    `45*(q - p)^2 - 25*(q + p)^2 = 20*(q^2 - 7*p*q + p^2)`. -/
theorem weighted_K5_hessian_algebraic_identity (p q : Int) :
    45 * ((q - p) * (q - p)) - 25 * ((q + p) * (q + p)) =
    20 * (q * q - 7 * (p * q) + p * p) := by
  have h1 : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]
    omega
  have h2 : (q + p) * (q + p) = q * q + 2 * (p * q) + p * p := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
    omega
  rw [h1, h2]
  omega

/-- Universal criterion: for ALL `p, q : Int`, `q^2 - 7*p*q + p^2 > 0` implies `45*(q-p)^2 > 25*(q+p)^2`. -/
theorem weighted_K5_hessian_pos_criterion (p q : Int)
    (h : 0 < q * q - 7 * (p * q) + p * p) :
    25 * ((q + p) * (q + p)) < 45 * ((q - p) * (q - p)) := by
  have hid := weighted_K5_hessian_algebraic_identity p q
  omega

/-- Concrete rational witnesses `eps = 1/7` and `eps = 1/10` satisfy the universal K_5 criterion. -/
theorem weighted_K5_witnesses :
    (25 : Int) * ((7 + 1) * (7 + 1)) < 45 * ((7 - 1) * (7 - 1)) ∧
    (25 : Int) * ((10 + 1) * (10 + 1)) < 45 * ((10 - 1) * (10 - 1)) := by
  exact ⟨weighted_K5_hessian_pos_criterion 1 7 (by omega),
         weighted_K5_hessian_pos_criterion 1 10 (by omega)⟩

/-- Exact cross-multiplied threshold chain: `2/3 < 11/16 < 6929077/10000000 < 717/1000 < 3/4`. -/
theorem threshold_chain_exact_int :
    2 * 16 < 11 * 3 ∧
    11 * 10000000 < 6929077 * 16 ∧
    6929077 * 1000 < 717 * 10000000 ∧
    717 * 4 < 3 * 1000 ∧
    717 * 10000 - 6929077 = 240923 := by
  omega

#print axioms normalization_gap_int
#print axioms normalization_gap_nonneg_int
#print axioms connectivity_mono_int
#print axioms four_sin_sum_algebraic_eq8
#print axioms four_group_energy_scaled_eq8
#print axioms four_group_cubic_saddle_sign_flip
#print axioms weighted_K5_hessian_algebraic_identity
#print axioms weighted_K5_hessian_pos_criterion
#print axioms weighted_K5_witnesses
#print axioms threshold_chain_exact_int

end AlpLab.KuramotoThresholdPureInit
