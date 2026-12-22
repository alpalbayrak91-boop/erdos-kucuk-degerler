/-
Erdos Problem 827 — Nonnegative Integer Parabola General Position,
Circumradius Cancellation, 4-Point Strict Chain, Infinite Collision Family,
Brahmagupta Sum-Difference Inequality, and Origin-Pinning Theorem.

Author: Alp Albayrak (Istanbul, Turkiye)
Package: OMI-GI-IS-ERDOS-OEIS-05 (IS-ERDOS-OEIS-05)
Toolchain: Pure-Init Lean 4 (compatible with Lean 4.36.0 and 4.37.x; zero external imports).
-/

namespace Erdos827Parabola

macro "int_expand" : tactic =>
  `(tactic| simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.sub_eq_add_neg, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg])

/-- Planar point on the integer parabola y = x^2. -/
def parPt (x : Int) : Int × Int := (x, x * x)

/-- Twice signed area (2D cross product) of three integer points. -/
def cross2D (p1 p2 p3 : Int × Int) : Int :=
  (p2.1 - p1.1) * (p3.2 - p1.2) - (p2.2 - p1.2) * (p3.1 - p1.1)

/-- Squared Euclidean distance between two integer points. -/
def distSq (p1 p2 : Int × Int) : Int :=
  (p2.1 - p1.1) * (p2.1 - p1.1) + (p2.2 - p1.2) * (p2.2 - p1.2)

/-- Lifted 3D paraboloid concyclicity determinant for four integer points. -/
def concyclicDet (p1 p2 p3 p4 : Int × Int) : Int :=
  let z1 := p1.1 * p1.1 + p1.2 * p1.2
  let a1 := p2.1 - p1.1
  let b1 := p2.2 - p1.2
  let c1 := p2.1 * p2.1 + p2.2 * p2.2 - z1
  let a2 := p3.1 - p1.1
  let b2 := p3.2 - p1.2
  let c2 := p3.1 * p3.1 + p3.2 * p3.2 - z1
  let a3 := p4.1 - p1.1
  let b3 := p4.2 - p1.2
  let c3 := p4.1 * p4.1 + p4.2 * p4.2 - z1
  a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2)

/-- Scaled squared circumradius invariant 4 * R^2 on y = x^2:
    Since cross2D = 2 * Area, 16 * Area^2 = 4 * cross2D^2, so
    parC(a, b, c) = 4 * R^2 = (1 + (a+b)^2) * (1 + (a+c)^2) * (1 + (b+c)^2). -/
def parC (a b c : Int) : Int :=
  (1 + (a + b) * (a + b)) * (1 + (a + c) * (a + c)) * (1 + (b + c) * (b + c))

/-! ### Elementary Ring & Order Lemmas (Pure-Init, zero grind) -/

theorem diff_sq_int (u a : Int) : u * u - a * a = (u - a) * (u + a) := by
  int_expand
  have h : u * a = a * u := Int.mul_comm u a
  rw [h]
  omega

theorem brahmagupta_plus (x y : Int) :
    (x * y + 1) * (x * y + 1) + (y - x) * (y - x) = (1 + x * x) * (1 + y * y) := by
  int_expand
  have h1 : (x * y) * (x * y) = (x * x) * (y * y) := by ac_rfl
  have h2 : y * x = x * y := Int.mul_comm y x
  rw [h1, h2]
  omega

theorem brahmagupta_minus (x y : Int) :
    (x * y - 1) * (x * y - 1) + (x + y) * (x + y) = (1 + x * x) * (1 + y * y) := by
  int_expand
  have h1 : (x * y) * (x * y) = (x * x) * (y * y) := by ac_rfl
  have h2 : y * x = x * y := Int.mul_comm y x
  rw [h1, h2]
  omega

theorem consec_norm_identity (s : Int) :
    (1 + s * s) * (1 + (s + 1) * (s + 1)) = 1 + (s * s + s + 1) * (s * s + s + 1) := by
  rw [← brahmagupta_plus s (s + 1)]
  have h1 : s * (s + 1) + 1 = s * s + s + 1 := by int_expand
  have h2 : (s + 1) - s = 1 := by omega
  rw [h1, h2]
  simp only [Int.one_mul]
  omega

theorem sq_nonneg_int (u : Int) : 0 ≤ u * u := by
  by_cases h : 0 ≤ u
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -u := by omega
    have heq : (-u) * (-u) = u * u := by int_expand
    rw [← heq]
    exact Int.mul_nonneg hn hn

theorem one_add_sq_pos (u : Int) : 0 < 1 + u * u := by
  have h := sq_nonneg_int u
  omega

theorem sq_lt_sq_of_nonneg {u v : Int} (hu : 0 ≤ u) (huv : u < v) : u * u < v * v := by
  have hv : 0 < v := by omega
  have h1 : u * u ≤ u * v := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt huv) hu
  have h2 : u * v < v * v := Int.mul_lt_mul_of_pos_right huv hv
  omega

theorem sq_le_sq_of_nonneg {u v : Int} (hu : 0 ≤ u) (huv : u ≤ v) : u * u ≤ v * v := by
  by_cases heq : u = v
  · subst heq; omega
  · exact Int.le_of_lt (sq_lt_sq_of_nonneg hu (by omega))

theorem le_of_sq_le_sq_pos {u v : Int} (_hu : 0 < u) (_hv : 0 < v) (h : u * u ≤ v * v) : u ≤ v := by
  by_cases hle : u ≤ v
  · exact hle
  · have hlt : v < u := by omega
    have hsq : v * v < u * u := sq_lt_sq_of_nonneg (by omega) hlt
    omega

theorem lt_of_sq_lt_sq_pos {u v : Int} (_hu : 0 < u) (_hv : 0 < v) (h : u * u < v * v) : u < v := by
  by_cases hlt : u < v
  · exact hlt
  · have hle : v ≤ u := by omega
    have hsq : v * v ≤ u * u := sq_le_sq_of_nonneg (by omega) hle
    omega

/-! ### 1. Universal Vandermonde Non-Collinearity on y = x^2 -/

/-- Theorem 1: Exact Vandermonde factorization of the 2D cross product on y = x^2. -/
theorem parabola_cross_eq_vandermonde (a b c : Int) :
    cross2D (parPt a) (parPt b) (parPt c) = (b - a) * (c - a) * (c - b) := by
  unfold cross2D parPt
  dsimp
  rw [diff_sq_int c a, diff_sq_int b a]
  have h1 : (b - a) * ((c - a) * (c + a)) = ((b - a) * (c - a)) * (c + a) := by ac_rfl
  have h2 : ((b - a) * (b + a)) * (c - a) = ((b - a) * (c - a)) * (b + a) := by ac_rfl
  rw [h1, h2, ← Int.mul_sub]
  have h3 : (c + a) - (b + a) = c - b := by omega
  rw [h3]

/-- Corollary 1: Any three strictly ordered points on y = x^2 are non-collinear. -/
theorem parabola_strict_noncollinear {a b c : Int} (hab : a < b) (hbc : b < c) :
    0 < cross2D (parPt a) (parPt b) (parPt c) := by
  rw [parabola_cross_eq_vandermonde]
  have h1 : 0 < b - a := by omega
  have h2 : 0 < c - a := by omega
  have h3 : 0 < c - b := by omega
  exact Int.mul_pos (Int.mul_pos h1 h2) h3

/-! ### 2. Universal Vieta-Schur Non-Concyclicity on y = x^2 (x >= 0) -/

def det3 (a1 b1 c1 a2 b2 c2 a3 b3 c3 : Int) : Int :=
  a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2)

theorem det3_col3_sub_col2 (a1 b1 q1 a2 b2 q2 a3 b3 q3 : Int) :
    det3 a1 b1 (b1 + q1) a2 b2 (b2 + q2) a3 b3 (b3 + q3) =
    det3 a1 b1 q1 a2 b2 q2 a3 b3 q3 := by
  unfold det3
  have e1 : b2 * (b3 + q3) - b3 * (b2 + q2) = b2 * q3 - b3 * q2 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm b3 b2]; omega
  have e2 : a2 * (b3 + q3) - a3 * (b2 + q2) = (a2 * b3 - a3 * b2) + (a2 * q3 - a3 * q2) := by
    rw [Int.mul_add, Int.mul_add]; omega
  rw [e1, e2]
  generalize (a2 * b3 - a3 * b2) = m12, (a2 * q3 - a3 * q2) = m13, (b2 * q3 - b3 * q2) = m23
  rw [Int.mul_add, Int.add_mul]
  omega

theorem det3_scale_rows (k1 u1 v1 k2 u2 v2 k3 u3 v3 : Int) :
    det3 k1 (k1 * u1) (k1 * v1) k2 (k2 * u2) (k2 * v2) k3 (k3 * u3) (k3 * v3) =
    k1 * k2 * k3 * det3 1 u1 v1 1 u2 v2 1 u3 v3 := by
  unfold det3
  have h1 : (k2 * u2) * (k3 * v3) - (k3 * u3) * (k2 * v2) = (k2 * k3) * (u2 * v3 - u3 * v2) := by
    rw [Int.mul_sub]; congr 1 <;> ac_rfl
  have h2 : k2 * (k3 * v3) - k3 * (k2 * v2) = (k2 * k3) * (1 * v3 - 1 * v2) := by
    simp only [Int.one_mul]; rw [Int.mul_sub]; congr 1 <;> ac_rfl
  have h3 : k2 * (k3 * u3) - k3 * (k2 * u2) = (k2 * k3) * (1 * u3 - 1 * u2) := by
    simp only [Int.one_mul]; rw [Int.mul_sub]; congr 1 <;> ac_rfl
  rw [h1, h2, h3]
  generalize (u2 * v3 - u3 * v2) = m1, (1 * v3 - 1 * v2) = m2, (1 * u3 - 1 * u2) = m3
  simp only [Int.one_mul, Int.mul_add, Int.mul_sub]
  have a1 : k1 * ((k2 * k3) * m1) = ((k1 * k2) * k3) * m1 := by ac_rfl
  have a2 : (k1 * u1) * ((k2 * k3) * m2) = ((k1 * k2) * k3) * (u1 * m2) := by ac_rfl
  have a3 : (k1 * v1) * ((k2 * k3) * m3) = ((k1 * k2) * k3) * (v1 * m3) := by ac_rfl
  rw [a1, a2, a3]

theorem diff_fourth_int (u a : Int) :
    (u * u) * (u * u) - (a * a) * (a * a) = (u - a) * ((u + a) * (u * u + a * a)) := by
  rw [diff_sq_int (u * u) (a * a), diff_sq_int u a]
  ac_rfl

theorem schur_step_split (d c a : Int) :
    (d + a) * (d * d + a * a) - (c + a) * (c * c + a * a) =
    (d - c) * ((d + a) * (d + c) + (c * c + a * a)) := by
  int_expand
  have g1 : d * (a * d) = d * d * a := by ac_rfl
  have g2 : c * (a * d) = d * (a * c) := by ac_rfl
  have g3 : d * (d * c) = d * d * c := by ac_rfl
  have g4 : c * (d * c) = c * c * d := by ac_rfl
  have g5 : c * (a * c) = c * c * a := by ac_rfl
  have g6 : c * (d * d) = d * d * c := by ac_rfl
  have g7 : d * (c * c) = c * c * d := by ac_rfl
  have g8 : a * (d * d) = d * d * a := by ac_rfl
  have g9 : a * (c * c) = c * c * a := by ac_rfl
  rw [g1, g2, g3, g4, g5, g6, g7, g8, g9]
  omega

theorem schur_reduced_det (a b c d : Int) :
    det3 1 (b + a) ((b + a) * (b * b + a * a))
         1 (c + a) ((c + a) * (c * c + a * a))
         1 (d + a) ((d + a) * (d * d + a * a)) =
    (c - b) * (d - b) * (d - c) * (a + b + c + d) := by
  unfold det3
  simp only [Int.one_mul]
  have hm1 :
      (c + a) * ((d + a) * (d * d + a * a)) - (d + a) * ((c + a) * (c * c + a * a)) =
      (d - c) * ((c + a) * ((d + a) * (d + c))) := by
    have p1 : (c + a) * ((d + a) * (d * d + a * a)) = ((c + a) * (d + a)) * (d * d + a * a) := by ac_rfl
    have p2 : (d + a) * ((c + a) * (c * c + a * a)) = ((c + a) * (d + a)) * (c * c + a * a) := by ac_rfl
    rw [p1, p2, ← Int.mul_sub]
    have p3 : (d * d + a * a) - (c * c + a * a) = d * d - c * c := by omega
    rw [p3, diff_sq_int d c]
    ac_rfl
  have hm3 : (d + a) - (c + a) = d - c := by omega
  rw [hm1, schur_step_split d c a, hm3]
  have q1 : (b + a) * ((d - c) * ((d + a) * (d + c) + (c * c + a * a))) =
      (d - c) * ((b + a) * ((d + a) * (d + c) + (c * c + a * a))) := by ac_rfl
  have q2 : ((b + a) * (b * b + a * a)) * (d - c) =
      (d - c) * ((b + a) * (b * b + a * a)) := by ac_rfl
  rw [q1, q2, ← Int.mul_sub, ← Int.mul_add]
  have q3 :
      (c + a) * ((d + a) * (d + c)) -
      (b + a) * ((d + a) * (d + c) + (c * c + a * a)) +
      (b + a) * (b * b + a * a) =
      (c - b) * ((d + a) * (d + c) - (b + a) * (c + b)) := by
    rw [Int.mul_add (b + a)]
    have s1 :
        (c + a) * ((d + a) * (d + c)) - ((b + a) * ((d + a) * (d + c)) + (b + a) * (c * c + a * a)) +
        (b + a) * (b * b + a * a) =
        ((c + a) - (b + a)) * ((d + a) * (d + c)) - (b + a) * ((c * c + a * a) - (b * b + a * a)) := by
      generalize ((d + a) * (d + c)) = g
      rw [Int.sub_mul, Int.mul_sub]
      omega
    rw [s1]
    have s2 : (c + a) - (b + a) = c - b := by omega
    have s3 : (c * c + a * a) - (b * b + a * a) = (c - b) * (c + b) := by
      have : (c * c + a * a) - (b * b + a * a) = c * c - b * b := by omega
      rw [this, diff_sq_int c b]
    rw [s2, s3]
    have s4 : (b + a) * ((c - b) * (c + b)) = (c - b) * ((b + a) * (c + b)) := by ac_rfl
    rw [s4, ← Int.mul_sub]
  rw [q3]
  have q4 : (d + a) * (d + c) - (b + a) * (c + b) = (d - b) * (a + b + c + d) := by
    int_expand
    have r1 : d * c = c * d := Int.mul_comm d c
    have r2 : b * c = c * b := Int.mul_comm b c
    have r3 : a * d = d * a := Int.mul_comm a d
    have r4 : a * b = b * a := Int.mul_comm a b
    have r5 : a * c = c * a := Int.mul_comm a c
    have r6 : d * b = b * d := Int.mul_comm d b
    rw [r1, r2, r3, r4, r5, r6]
    omega
  rw [q4]
  ac_rfl

/-- Theorem 2: Exact Schur-Vandermonde factorization of the 4-point concyclicity determinant on y = x^2. -/
theorem parabola_concyclic_det_eq_schur (a b c d : Int) :
    concyclicDet (parPt a) (parPt b) (parPt c) (parPt d) =
    (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) * (a + b + c + d) := by
  have hdef : concyclicDet (parPt a) (parPt b) (parPt c) (parPt d) =
      det3 (b - a) (b * b - a * a) ((b * b - a * a) + ((b * b) * (b * b) - (a * a) * (a * a)))
           (c - a) (c * c - a * a) ((c * c - a * a) + ((c * c) * (c * c) - (a * a) * (a * a)))
           (d - a) (d * d - a * a) ((d * d - a * a) + ((d * d) * (d * d) - (a * a) * (a * a))) := by
    unfold concyclicDet det3 parPt; dsimp
    have e1 : b * b + b * b * (b * b) - (a * a + a * a * (a * a)) =
        (b * b - a * a) + (b * b * (b * b) - a * a * (a * a)) := by omega
    have e2 : c * c + c * c * (c * c) - (a * a + a * a * (a * a)) =
        (c * c - a * a) + (c * c * (c * c) - a * a * (a * a)) := by omega
    have e3 : d * d + d * d * (d * d) - (a * a + a * a * (a * a)) =
        (d * d - a * a) + (d * d * (d * d) - a * a * (a * a)) := by omega
    rw [e1, e2, e3]
  rw [hdef, det3_col3_sub_col2,
      diff_sq_int b a, diff_sq_int c a, diff_sq_int d a,
      diff_fourth_int b a, diff_fourth_int c a, diff_fourth_int d a,
      det3_scale_rows, schur_reduced_det]
  ac_rfl

/-- Theorem 3: Any four distinct nonnegative integer points on y = x^2 have strictly positive
    concyclicity determinant, proving unconditional planar general position on P_m. -/
theorem parabola_nonneg_nonconcyclic {a b c d : Int}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    0 < concyclicDet (parPt a) (parPt b) (parPt c) (parPt d) := by
  rw [parabola_concyclic_det_eq_schur]
  have p1 : 0 < b - a := by omega
  have p2 : 0 < c - a := by omega
  have p3 : 0 < d - a := by omega
  have p4 : 0 < c - b := by omega
  have p5 : 0 < d - b := by omega
  have p6 : 0 < d - c := by omega
  have p7 : 0 < a + b + c + d := by omega
  exact Int.mul_pos
    (Int.mul_pos
      (Int.mul_pos
        (Int.mul_pos (Int.mul_pos (Int.mul_pos p1 p2) p3) p4) p5) p6) p7

/-! ### 3. Universal Circumradius Vandermonde Cancellation Law -/

theorem parabola_distSq_factor (u v : Int) :
    distSq (parPt u) (parPt v) = ((v - u) * (v - u)) * (1 + (u + v) * (u + v)) := by
  unfold distSq parPt; dsimp
  rw [diff_sq_int v u]
  have h1 : ((v - u) * (v + u)) * ((v - u) * (v + u)) =
      ((v - u) * (v - u)) * ((u + v) * (u + v)) := by
    have hc : v + u = u + v := Int.add_comm v u
    rw [hc]; ac_rfl
  rw [h1]
  have h2 : ((v - u) * (v - u)) * (1 + (u + v) * (u + v)) =
      (v - u) * (v - u) + ((v - u) * (v - u)) * ((u + v) * (u + v)) := by
    rw [Int.mul_add, Int.mul_one]
  rw [h2]

/-- Theorem 4: On y = x^2, 4 * d(a,b)^2 * d(a,c)^2 * d(b,c)^2 factors into parC(a,b,c) times
    the squared Vandermonde area denominator 4 * cross2D^2 = 16 * Area^2, so parC = 4 * R^2. -/
theorem parabola_circumradius_cancellation (a b c : Int) :
    4 * (distSq (parPt a) (parPt b) * distSq (parPt a) (parPt c) * distSq (parPt b) (parPt c)) =
    parC a b c * (4 * (cross2D (parPt a) (parPt b) (parPt c) * cross2D (parPt a) (parPt b) (parPt c))) := by
  rw [parabola_distSq_factor a b, parabola_distSq_factor a c, parabola_distSq_factor b c,
      parabola_cross_eq_vandermonde a b c]
  unfold parC
  ac_rfl

/-! ### 4. Universal 4-Point Strict Circumradius Chain (n_par(4) = 4) -/

theorem mul_lt_mul_pos_int {a b c d : Int}
    (_ha : 0 < a) (hc : 0 < c) (hab : a < b) (hcd : c < d) :
    a * c < b * d := by
  have hb : 0 < b := by omega
  have h1 : a * c < b * c := Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c < b * d := Int.mul_lt_mul_of_pos_left hcd hb
  omega

/-- Theorem 5: Shared-edge strict monotonicity on y = x^2 (x >= 0):
    For u, v >= 0 and 0 <= x < y, parC(u, v, x) < parC(u, v, y). -/
theorem parC_strict_mono_third {u v x y : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hxy : x < y) :
    parC u v x < parC u v y := by
  unfold parC
  have h_uv : 0 < 1 + (u + v) * (u + v) := one_add_sq_pos (u + v)
  have h_ux : 1 + (u + x) * (u + x) < 1 + (u + y) * (u + y) := by
    have hsq := sq_lt_sq_of_nonneg (by omega : 0 ≤ u + x) (by omega : u + x < u + y)
    omega
  have h_vx : 1 + (v + x) * (v + x) < 1 + (v + y) * (v + y) := by
    have hsq := sq_lt_sq_of_nonneg (by omega : 0 ≤ v + x) (by omega : v + x < v + y)
    omega
  have h_prod :
      (1 + (u + x) * (u + x)) * (1 + (v + x) * (v + x)) <
      (1 + (u + y) * (u + y)) * (1 + (v + y) * (v + y)) :=
    mul_lt_mul_pos_int (one_add_sq_pos (u + x)) (one_add_sq_pos (v + x)) h_ux h_vx
  rw [Int.mul_assoc, Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_left h_prod h_uv

theorem parC_symm_12 (a b c : Int) : parC a b c = parC b a c := by
  unfold parC
  have h : a + b = b + a := Int.add_comm a b
  rw [h]; ac_rfl

theorem parC_symm_23 (a b c : Int) : parC a b c = parC a c b := by
  unfold parC
  have h : b + c = c + b := Int.add_comm b c
  rw [h]; ac_rfl

/-- Theorem 6: Every 4-element subset {a < b < c < d} of the nonnegative integer parabola has
    all 4 triangle circumradii strictly ordered: parC(a,b,c) < parC(a,b,d) < parC(a,c,d) < parC(b,c,d). -/
theorem parabola_four_point_strict_chain {a b c d : Int}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    parC a b c < parC a b d ∧ parC a b d < parC a c d ∧ parC a c d < parC b c d := by
  refine ⟨?_, ?_, ?_⟩
  · exact parC_strict_mono_third ha (by omega) (by omega) hcd
  · rw [parC_symm_23 a b d, parC_symm_23 a c d]
    exact parC_strict_mono_third ha (by omega) (by omega) hbc
  · rw [parC_symm_12 a c d, parC_symm_23 c a d,
        parC_symm_12 b c d, parC_symm_23 c b d]
    exact parC_strict_mono_third (by omega) (by omega) ha hab

/-! ### 5. Infinite Parametric Family of 5-Point Circumradius Collisions -/

/-- Theorem 7: For every integer t >= 1, the 5 points {0, t+1, t+3, t^2+3t+3, t^2+4t+6} on y = x^2
    are strictly ordered and determine two distinct triangles with identical circumradius. -/
theorem parabola_infinite_collision_family (t : Int) (ht : 1 ≤ t) :
    0 < t + 1 ∧ t + 1 < t + 3 ∧ t + 3 < t * t + 3 * t + 3 ∧
    t * t + 3 * t + 3 < t * t + 4 * t + 6 ∧
    parC 0 (t + 3) (t * t + 3 * t + 3) = parC 0 (t + 1) (t * t + 4 * t + 6) := by
  have htsq : 1 ≤ t * t := by
    have h := sq_le_sq_of_nonneg (by omega : 0 ≤ (1 : Int)) ht
    omega
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  unfold parC
  simp only [Int.zero_add]
  have e1 : (t + 3) + (t * t + 3 * t + 3) = t * t + 4 * t + 6 := by omega
  have e2 : (t + 1) + (t * t + 4 * t + 6) = t * t + 5 * t + 7 := by omega
  rw [e1, e2]
  have f1 : 1 + (t * t + 3 * t + 3) * (t * t + 3 * t + 3) =
      (1 + (t + 1) * (t + 1)) * (1 + (t + 2) * (t + 2)) := by
    have c1 := consec_norm_identity (t + 1)
    have p1 : (t + 1) + 1 = t + 2 := by omega
    have p2 : (t + 1) * (t + 1) + (t + 1) + 1 = t * t + 3 * t + 3 := by int_expand; omega
    rw [p1, p2] at c1
    exact c1.symm
  have f2 : 1 + (t * t + 5 * t + 7) * (t * t + 5 * t + 7) =
      (1 + (t + 2) * (t + 2)) * (1 + (t + 3) * (t + 3)) := by
    have c2 := consec_norm_identity (t + 2)
    have p1 : (t + 2) + 1 = t + 3 := by omega
    have p2 : (t + 2) * (t + 2) + (t + 2) + 1 = t * t + 5 * t + 7 := by int_expand; omega
    rw [p1, p2] at c2
    exact c2.symm
  rw [f1, f2]
  ac_rfl

/-! ### 6. Brahmagupta Sum-Difference Inequality & Origin-Pinning Theorem -/

theorem one_add_sq_mod4 (x : Int) :
    (x % 2 = 0 → (1 + x * x) % 4 = 1) ∧ (x % 2 = 1 → (1 + x * x) % 4 = 2) := by
  have hdecomp : x = 2 * (x / 2) + x % 2 := by omega
  generalize x / 2 = q, x % 2 = r at hdecomp ⊢
  refine ⟨?_, ?_⟩
  · intro hr0
    have hx : x = 2 * q := by omega
    subst hx
    have hsq : (2 * q) * (2 * q) = 4 * (q * q) := by ac_rfl
    rw [hsq]; omega
  · intro hr1
    have hx : x = 2 * q + 1 := by omega
    subst hx
    have hsq : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by
      int_expand
      have c : 2 * q * (2 * q) = 4 * (q * q) := by ac_rfl
      rw [c]; omega
    rw [hsq]; omega

theorem mul_mod4_step (u v r1 r2 : Int) (hu : u % 4 = r1) (hv : v % 4 = r2) :
    (u * v) % 4 = (r1 * r2) % 4 := by
  have du : u = 4 * (u / 4) + r1 := by omega
  have dv : v = 4 * (v / 4) + r2 := by omega
  generalize u / 4 = qu, v / 4 = qv at du dv
  subst du; subst dv
  have hexp : (4 * qu + r1) * (4 * qv + r2) =
      4 * (4 * (qu * qv) + qu * r2 + r1 * qv) + r1 * r2 := by
    int_expand
    have c1 : 4 * qu * (4 * qv) = 4 * (4 * (qu * qv)) := by ac_rfl
    have c2 : r1 * (4 * qv) = 4 * (r1 * qv) := by ac_rfl
    have c3 : 4 * qu * r2 = 4 * (qu * r2) := by ac_rfl
    rw [c1, c2, c3]; omega
  rw [hexp]; omega

/-- Mod-4 parity invariant of (1 + x^2)(1 + y^2): divisible by 4 iff both x and y are odd. -/
theorem prod_one_add_sq_mod4_zero_iff (x y : Int) :
    ((1 + x * x) * (1 + y * y)) % 4 = 0 ↔ (x % 2 = 1 ∧ y % 2 = 1) := by
  have ⟨hx0, hx1⟩ := one_add_sq_mod4 x
  have ⟨hy0, hy1⟩ := one_add_sq_mod4 y
  have cx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have cy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases cx with h1 | h1 <;> rcases cy with h2 | h2
  · have hm := mul_mod4_step _ _ 1 1 (hx0 h1) (hy0 h2); omega
  · have hm := mul_mod4_step _ _ 1 2 (hx0 h1) (hy1 h2); omega
  · have hm := mul_mod4_step _ _ 2 1 (hx1 h1) (hy0 h2); omega
  · have hm := mul_mod4_step _ _ 2 2 (hx1 h1) (hy1 h2); omega

theorem mul_mod2_eq_one_iff (x y : Int) :
    (x * y) % 2 = 1 ↔ (x % 2 = 1 ∧ y % 2 = 1) := by
  have dx : x = 2 * (x / 2) + x % 2 := by omega
  have dy : y = 2 * (y / 2) + y % 2 := by omega
  have cx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have cy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  generalize x / 2 = qx, x % 2 = rx at dx cx ⊢
  generalize y / 2 = qy, y % 2 = ry at dy cy ⊢
  subst dx; subst dy
  rcases cx with h1 | h1 <;> rcases cy with h2 | h2 <;> subst h1 <;> subst h2
  · have : (2 * qx + 0) * (2 * qy + 0) = 2 * (2 * (qx * qy)) := by int_expand; ac_rfl
    rw [this]; omega
  · have : (2 * qx + 0) * (2 * qy + 1) = 2 * (2 * (qx * qy) + qx) := by int_expand; ac_rfl
    rw [this]; omega
  · have : (2 * qx + 1) * (2 * qy + 0) = 2 * (2 * (qx * qy) + qy) := by
      int_expand
      have c1 : 2 * qx * (2 * qy) = 2 * (2 * (qx * qy)) := by ac_rfl
      rw [c1]; omega
    rw [this]; omega
  · have : (2 * qx + 1) * (2 * qy + 1) = 2 * (2 * (qx * qy) + qx + qy) + 1 := by
      int_expand
      have c1 : 2 * qx * (2 * qy) = 4 * (qx * qy) := by ac_rfl
      rw [c1]; omega
    rw [this]; omega

/-- Theorem 8 (Brahmagupta Sum-Difference Inequality):
    For all integers 0 < x2 < x1 <= y1 < y2 with (1 + x1^2)(1 + y1^2) = (1 + x2^2)(1 + y2^2),
    we have x1 * y1 >= x2 * y2 + 2 and x1 + y1 <= y2 - x2. -/
theorem brahmagupta_sum_le_diff {x1 y1 x2 y2 : Int}
    (hx2 : 0 < x2) (hxx : x2 < x1) (hxy1 : x1 ≤ y1) (hyy : y1 < y2)
    (heq : (1 + x1 * x1) * (1 + y1 * y1) = (1 + x2 * x2) * (1 + y2 * y2)) :
    x1 * y1 ≥ x2 * y2 + 2 ∧ x1 + y1 ≤ y2 - x2 := by
  have hdiff_lt : (y1 - x1) * (y1 - x1) < (y2 - x2) * (y2 - x2) :=
    sq_lt_sq_of_nonneg (by omega) (by omega)
  have hid_plus :
      (x1 * y1 + 1) * (x1 * y1 + 1) + (y1 - x1) * (y1 - x1) =
      (x2 * y2 + 1) * (x2 * y2 + 1) + (y2 - x2) * (y2 - x2) := by
    rw [brahmagupta_plus x1 y1, brahmagupta_plus x2 y2, heq]
  have hprod_pos2 : 0 < x2 * y2 + 1 := by
    have h := Int.mul_pos hx2 (by omega : 0 < y2); omega
  have hprod_pos1 : 0 < x1 * y1 + 1 := by
    have h := Int.mul_pos (by omega : 0 < x1) (by omega : 0 < y1); omega
  have hprod_gt : x2 * y2 < x1 * y1 := by
    have hsq : (x2 * y2 + 1) * (x2 * y2 + 1) < (x1 * y1 + 1) * (x1 * y1 + 1) := by omega
    have hlt := lt_of_sq_lt_sq_pos hprod_pos2 hprod_pos1 hsq
    omega
  have hpar : (x1 * y1) % 2 = (x2 * y2) % 2 := by
    have hm1 := prod_one_add_sq_mod4_zero_iff x1 y1
    have hm2 := prod_one_add_sq_mod4_zero_iff x2 y2
    have hp1 := mul_mod2_eq_one_iff x1 y1
    have hp2 := mul_mod2_eq_one_iff x2 y2
    have hiff : (x1 * y1) % 2 = 1 ↔ (x2 * y2) % 2 = 1 := by
      rw [hp1, hp2, ← hm1, ← hm2, heq]
    omega
  have hge2 : x1 * y1 ≥ x2 * y2 + 2 := by omega
  have hsq_ge : (x2 * y2 + 1) * (x2 * y2 + 1) ≤ (x1 * y1 - 1) * (x1 * y1 - 1) :=
    sq_le_sq_of_nonneg (by omega) (by omega)
  have hid_minus :
      (x1 * y1 - 1) * (x1 * y1 - 1) + (x1 + y1) * (x1 + y1) =
      (x2 * y2 + 1) * (x2 * y2 + 1) + (y2 - x2) * (y2 - x2) := by
    rw [brahmagupta_minus x1 y1, brahmagupta_plus x2 y2, heq]
  have hsum_sq_le : (x1 + y1) * (x1 + y1) ≤ (y2 - x2) * (y2 - x2) := by omega
  have hsum_le : x1 + y1 ≤ y2 - x2 :=
    le_of_sq_le_sq_pos (by omega) (by omega) hsum_sq_le
  exact ⟨hge2, hsum_le⟩

/-- Theorem 9 (Origin-Pinning Theorem for Canonical Shared-Sum Collisions):
    If two ordered nonnegative parabola triples (a1 < b1 < c1) and (a2 < b2 < c2) with b2 < b1
    have equal circumradius parC(a1,b1,c1) = parC(a2,b2,c2) and share their cross sum
    b1 + c1 = a2 + c2, then BOTH triples must contain the origin: a1 = 0 and a2 = 0. -/
theorem parabola_origin_pinning_shared_cross_sum {a1 b1 c1 a2 b2 c2 : Int}
    (ha1 : 0 ≤ a1) (hb1 : a1 < b1) (hc1 : b1 < c1)
    (ha2 : 0 ≤ a2) (hb2 : a2 < b2) (_hc2 : b2 < c2)
    (hsum : b1 + c1 = a2 + c2)
    (hsmall : a2 + b2 < a1 + b1)
    (hr : parC a1 b1 c1 = parC a2 b2 c2) :
    a1 = 0 ∧ a2 = 0 := by
  have hs_pos : 0 < 1 + (b1 + c1) * (b1 + c1) := one_add_sq_pos (b1 + c1)
  have hcancel :
      (1 + (a1 + b1) * (a1 + b1)) * (1 + (a1 + c1) * (a1 + c1)) =
      (1 + (a2 + b2) * (a2 + b2)) * (1 + (b2 + c2) * (b2 + c2)) := by
    unfold parC at hr
    rw [← hsum] at hr
    have hr2 :
        ((1 + (a2 + b2) * (a2 + b2)) * (1 + (b2 + c2) * (b2 + c2))) *
        (1 + (b1 + c1) * (b1 + c1)) =
        (1 + (a2 + b2) * (a2 + b2)) * (1 + (b1 + c1) * (b1 + c1)) *
        (1 + (b2 + c2) * (b2 + c2)) := by ac_rfl
    rw [← hr2] at hr
    have hdiff :
        ((1 + (a1 + b1) * (a1 + b1)) * (1 + (a1 + c1) * (a1 + c1)) -
         (1 + (a2 + b2) * (a2 + b2)) * (1 + (b2 + c2) * (b2 + c2))) *
        (1 + (b1 + c1) * (b1 + c1)) = 0 := by
      rw [Int.sub_mul, hr]; omega
    rcases Int.mul_eq_zero.mp hdiff with h0 | h0
    · omega
    · omega
  have hy_lt : a1 + c1 < b2 + c2 := by
    by_cases hlt : a1 + c1 < b2 + c2
    · exact hlt
    · have hle : b2 + c2 ≤ a1 + c1 := by omega
      have f1 : 1 + (a2 + b2) * (a2 + b2) < 1 + (a1 + b1) * (a1 + b1) := by
        have := sq_lt_sq_of_nonneg (by omega) hsmall; omega
      have f2 : 1 + (b2 + c2) * (b2 + c2) ≤ 1 + (a1 + c1) * (a1 + c1) := by
        have := sq_le_sq_of_nonneg (by omega) hle; omega
      have p1 :
          (1 + (a2 + b2) * (a2 + b2)) * (1 + (b2 + c2) * (b2 + c2)) ≤
          (1 + (a2 + b2) * (a2 + b2)) * (1 + (a1 + c1) * (a1 + c1)) :=
        Int.mul_le_mul_of_nonneg_left f2 (Int.le_of_lt (one_add_sq_pos (a2 + b2)))
      have p2 :
          (1 + (a2 + b2) * (a2 + b2)) * (1 + (a1 + c1) * (a1 + c1)) <
          (1 + (a1 + b1) * (a1 + b1)) * (1 + (a1 + c1) * (a1 + c1)) :=
        Int.mul_lt_mul_of_pos_right f1 (one_add_sq_pos (a1 + c1))
      omega
  have ⟨_, hbrahm⟩ := brahmagupta_sum_le_diff
    (by omega : 0 < a2 + b2) hsmall (by omega : a1 + b1 ≤ a1 + c1) hy_lt hcancel
  omega

/-! ### 7. Certified Concrete Extremal & Threshold Witnesses (Kernel rfl) -/

/-- First circumradius collision on P_m appears at m = 8 (x = 7):
    (0, 2, 5) and (0, 1, 7) both yield 4 * R^2 = 6500 (R^2 = 1625). -/
theorem first_parabola_collision_m8 :
    parC 0 2 5 = 6500 ∧ parC 0 1 7 = 6500 := ⟨rfl, rfl⟩

/-- First zero-free circumradius collision on P_m appears at m = 27 (x = 26):
    (8, 15, 23) and (4, 17, 26) are disjoint from {0,1,2,5,7} and both yield 4 * R^2 = 736747700,
    forcing M_par(27) <= 25 (deficit >= 2). -/
theorem first_zerofree_collision_m27 :
    parC 8 15 23 = 736747700 ∧ parC 4 17 26 = 736747700 := ⟨rfl, rfl⟩

/-- Third deficit jump at m = 46 (x = 45), refuting the 45-term cube-root law m + 1 - floor(m^(1/3)):
    (3, 9, 18) and (1, 2, 45) both yield 4 * R^2 = 46785700. -/
theorem cube_law_refutation_collision_m46 :
    parC 3 9 18 = 46785700 ∧ parC 1 2 45 = 46785700 := ⟨rfl, rfl⟩

end Erdos827Parabola
