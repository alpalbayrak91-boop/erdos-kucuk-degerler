/-!
# KONU-10: Kemeny-Braess Paradox on Stars K_{1,n-1} vs 2-Subdivided Stars S_{2,k}

## Scope (What IS and IS NOT proved here)
- **PROVED UNIVERSALLY (all n, k in Int, pure Lean 4.36.0 core, no sorry, no decide):**
  1. Star graphs K_{1, n-1} (n >= 3): the Kirchhoff-Rayleigh unicyclic Kemeny
     numerator difference simplifies to Delta_star(n) = (n - 1) * (4 * n - 15),
     so Delta_star(n) > 0 iff n >= 4 (every non-edge is a Kemeny-Braess edge).
  2. 2-subdivided star graphs S_{2, k} (n = 2*k + 1, k >= 2) across all 4 symmetry
     classes of non-edges (center-leaf, mid-mid, mid-leaf, leaf-leaf):
       Delta_1(k) = -32*k*k + 26*k < 0,
       Delta_2(k) = -16*k*k - 62*k < 0,
       Delta_3(k) = -16*k*k - 96*k < 0,
       Delta_4(k) = -150*k < 0.
     Hence S_{2, k} is strictly Kemeny-Braess-free for every k >= 2.
- **NOT PROVED IN LEAN (verified separately in Python):**
  - The graph-theoretic derivation of R'_{ij} = dist_T(i,j) - p_{ij}^2 / L from
    the normalized Laplacian, and the exhaustive unlabeled tree enumeration for
    n = 3..15 (verified in tools/konu10_kemeny_braess_trees_20261204.py against
    exact rational Gaussian elimination of (I - P + 1*pi^T)^{-1} on all 249
    unicyclic graphs for n = 4..7 with 0 discrepancies).
-/

namespace Konu10KemenyBraess

private theorem poly2_mul_lin (a b c d e x : Int) :
    (a * (x * x) + b * x + c) * (d * x + e)
      = (a * d) * (x * (x * x)) + (a * e + b * d) * (x * x) + (b * e + c * d) * x + c * e := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  have h1 : a * (x * (x * (d * x))) = a * (d * (x * (x * x))) := by
    have t1 : x * (d * x) = d * (x * x) := by
      rw [Int.mul_comm x (d * x), Int.mul_assoc]
    have t2 : x * (d * (x * x)) = d * (x * (x * x)) := by
      rw [Int.mul_comm x (d * (x * x)), Int.mul_assoc, Int.mul_assoc]
    rw [t1, t2]
  have h2 : a * (x * (x * e)) = a * (e * (x * x)) := by
    have t1 : x * (x * e) = e * (x * x) := by
      rw [← Int.mul_assoc, Int.mul_comm (x * x) e]
    rw [t1]
  have h3 : b * (x * (d * x)) = b * (d * (x * x)) := by
    rw [Int.mul_comm x (d * x), Int.mul_assoc]
  have h4 : b * (x * e) = b * (e * x) := by
    rw [Int.mul_comm x e]
  rw [h1, h2, h3, h4]
  omega

private theorem lin_mul_lin (a b c d x : Int) :
    (a * x + b) * (c * x + d)
      = (a * c) * (x * x) + (a * d + b * c) * x + b * d := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  have h1 : a * (x * (c * x)) = a * (c * (x * x)) := by
    rw [Int.mul_comm x (c * x), Int.mul_assoc]
  have h2 : a * (x * d) = a * (d * x) := by
    rw [Int.mul_comm x d]
  rw [h1, h2]
  omega

def starST (n : Int) : Int := (n - 1) * (2 * n - 3)
def starDLeaf (n : Int) : Int := 3 * n - 5
def starOv2 (n : Int) : Int := 8 * n
def starNum (n : Int) : Int :=
  (starST n + starDLeaf n + starDLeaf n + 2) * 3 - starOv2 n
def starDelta (n : Int) : Int :=
  starNum n * (n - 1) - starST n * n * 3

theorem starST_eq (n : Int) : starST n = 2 * (n * n) + (-5) * n + 3 := by
  unfold starST
  have h := lin_mul_lin 1 (-1) 2 (-3) n
  have h1 : 1 * n + (-1) = n - 1 := by omega
  have h2 : 2 * n + (-3) = 2 * n - 3 := by omega
  rw [h1, h2] at h
  rw [h]; omega

theorem starNum_eq (n : Int) : starNum n = 6 * (n * n) + (-5) * n + (-15) := by
  unfold starNum starDLeaf starOv2
  rw [starST_eq]; omega

theorem starDelta_closed_form (n : Int) :
    starDelta n = (n - 1) * (4 * n - 15) := by
  unfold starDelta
  rw [starNum_eq, starST_eq]
  have hL := poly2_mul_lin 6 (-5) (-15) 1 (-1) n
  have h1 : 1 * n + (-1) = n - 1 := by omega
  rw [h1] at hL
  have hR := poly2_mul_lin 2 (-5) 3 3 0 n
  have h2 : (2 * (n * n) + (-5) * n + 3) * n * 3 = (2 * (n * n) + (-5) * n + 3) * (3 * n + 0) := by
    rw [Int.add_zero, Int.mul_assoc, Int.mul_comm n 3]
  have hRHS := lin_mul_lin 1 (-1) 4 (-15) n
  have h3 : 4 * n + (-15) = 4 * n - 15 := by omega
  rw [h1, h3] at hRHS
  rw [hL, h2, hR, hRHS]
  omega

theorem star_kemeny_braess_iff (n : Int) (hn : n ≥ 3) :
    starDelta n > 0 ↔ n ≥ 4 := by
  rw [starDelta_closed_form]
  constructor
  · intro h
    by_cases h4 : n ≥ 4
    · exact h4
    · have hn3 : n = 3 := by omega
      subst hn3; omega
  · intro h
    exact Int.mul_pos (by omega) (by omega)

def s2kN (k : Int) : Int := 2 * k + 1
def s2kST (k : Int) : Int := 16 * (k * k) - 10 * k
def s2kD0 (k : Int) : Int := 4 * k
def s2kDm (k : Int) : Int := 8 * k - 6
def s2kDl (k : Int) : Int := 12 * k - 8

def s2kDelta1 (k : Int) : Int :=
  let n := s2kN k
  let ov2 := 2 * n * 10 - 36
  let num := (s2kST k + s2kD0 k + s2kDl k + 2) * 3 - ov2
  num * (n - 1) - s2kST k * n * 3

def s2kDelta2 (k : Int) : Int :=
  let n := s2kN k
  let S1 := 4 * k + 2
  let S2 := 4 * k + 10
  let ov2 := 2 * n * S2 - S1 * S1
  let num := (s2kST k + s2kDm k + s2kDm k + 2) * 3 - ov2
  num * (n - 1) - s2kST k * n * 3

def s2kDelta3 (k : Int) : Int :=
  let n := s2kN k
  let S1 := 4 * k + 4
  let S2 := 4 * k + 20
  let ov2 := 2 * n * S2 - S1 * S1
  let num := (s2kST k + s2kDm k + s2kDl k + 3) * 4 - ov2
  num * (n - 1) - s2kST k * n * 4

def s2kDelta4 (k : Int) : Int :=
  let n := s2kN k
  let S1 := 8 * k + 4
  let S2 := 16 * k + 28
  let ov2 := 2 * n * S2 - S1 * S1
  let num := (s2kST k + s2kDl k + s2kDl k + 4) * 5 - ov2
  num * (n - 1) - s2kST k * n * 5

theorem s2kDelta1_closed_form (k : Int) : s2kDelta1 k = (-32) * (k * k) + 26 * k := by
  unfold s2kDelta1 s2kN s2kST s2kD0 s2kDl
  dsimp only
  have hnum : (16 * (k * k) - 10 * k + 4 * k + (12 * k - 8) + 2) * 3 - (2 * (2 * k + 1) * 10 - 36)
      = 48 * (k * k) + (-22) * k + (-2) := by omega
  have hn1 : 2 * k + 1 - 1 = 2 * k + 0 := by omega
  have hL := poly2_mul_lin 48 (-22) (-2) 2 0 k
  have hR := poly2_mul_lin 16 (-10) 0 6 3 k
  have hR2 : (16 * (k * k) - 10 * k) * (2 * k + 1) * 3 = (16 * (k * k) + (-10) * k + 0) * (6 * k + 3) := by
    have a : 16 * (k * k) - 10 * k = 16 * (k * k) + (-10) * k + 0 := by omega
    have b : (2 * k + 1) * 3 = 6 * k + 3 := by omega
    rw [a, Int.mul_assoc, b]
  rw [hnum, hn1, hL, hR2, hR]; omega

theorem s2kDelta2_closed_form (k : Int) : s2kDelta2 k = (-16) * (k * k) - 62 * k := by
  unfold s2kDelta2 s2kN s2kST s2kDm
  dsimp only
  have hov1 := lin_mul_lin 4 2 4 10 k
  have hov2 := lin_mul_lin 4 2 4 2 k
  have h2n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  rw [h2n, hov1, hov2]
  have hnum : (16 * (k * k) - 10 * k + (8 * k - 6) + (8 * k - 6) + 2) * 3 -
      (4 * 4 * (k * k) + (4 * 10 + 2 * 4) * k + 2 * 10 -
      (4 * 4 * (k * k) + (4 * 2 + 2 * 4) * k + 2 * 2))
      = 48 * (k * k) + (-14) * k + (-46) := by omega
  have hn1 : 2 * k + 1 - 1 = 2 * k + 0 := by omega
  have hL := poly2_mul_lin 48 (-14) (-46) 2 0 k
  have hR := poly2_mul_lin 16 (-10) 0 6 3 k
  have hR2 : (16 * (k * k) - 10 * k) * (2 * k + 1) * 3 = (16 * (k * k) + (-10) * k + 0) * (6 * k + 3) := by
    have a : 16 * (k * k) - 10 * k = 16 * (k * k) + (-10) * k + 0 := by omega
    have b : (2 * k + 1) * 3 = 6 * k + 3 := by omega
    rw [a, Int.mul_assoc, b]
  rw [hnum, hn1, hL, hR2, hR]; omega

theorem s2kDelta3_closed_form (k : Int) : s2kDelta3 k = (-16) * (k * k) - 96 * k := by
  unfold s2kDelta3 s2kN s2kST s2kDm s2kDl
  dsimp only
  have hov1 := lin_mul_lin 4 2 4 20 k
  have hov2 := lin_mul_lin 4 4 4 4 k
  have h2n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  rw [h2n, hov1, hov2]
  have hnum : (16 * (k * k) - 10 * k + (8 * k - 6) + (12 * k - 8) + 3) * 4 -
      (4 * 4 * (k * k) + (4 * 20 + 2 * 4) * k + 2 * 20 -
      (4 * 4 * (k * k) + (4 * 4 + 4 * 4) * k + 4 * 4))
      = 64 * (k * k) + (-16) * k + (-68) := by omega
  have hn1 : 2 * k + 1 - 1 = 2 * k + 0 := by omega
  have hL := poly2_mul_lin 64 (-16) (-68) 2 0 k
  have hR := poly2_mul_lin 16 (-10) 0 8 4 k
  have hR2 : (16 * (k * k) - 10 * k) * (2 * k + 1) * 4 = (16 * (k * k) + (-10) * k + 0) * (8 * k + 4) := by
    have a : 16 * (k * k) - 10 * k = 16 * (k * k) + (-10) * k + 0 := by omega
    have b : (2 * k + 1) * 4 = 8 * k + 4 := by omega
    rw [a, Int.mul_assoc, b]
  rw [hnum, hn1, hL, hR2, hR]; omega

theorem s2kDelta4_closed_form (k : Int) : s2kDelta4 k = (-150) * k := by
  unfold s2kDelta4 s2kN s2kST s2kDl
  dsimp only
  have hov1 := lin_mul_lin 4 2 16 28 k
  have hov2 := lin_mul_lin 8 4 8 4 k
  have h2n : 2 * (2 * k + 1) = 4 * k + 2 := by omega
  rw [h2n, hov1, hov2]
  have hnum : (16 * (k * k) - 10 * k + (12 * k - 8) + (12 * k - 8) + 4) * 5 -
      (4 * 16 * (k * k) + (4 * 28 + 2 * 16) * k + 2 * 28 -
      (8 * 8 * (k * k) + (8 * 4 + 4 * 8) * k + 4 * 4))
      = 80 * (k * k) + (-10) * k + (-100) := by omega
  have hn1 : 2 * k + 1 - 1 = 2 * k + 0 := by omega
  have hL := poly2_mul_lin 80 (-10) (-100) 2 0 k
  have hR := poly2_mul_lin 16 (-10) 0 10 5 k
  have hR2 : (16 * (k * k) - 10 * k) * (2 * k + 1) * 5 = (16 * (k * k) + (-10) * k + 0) * (10 * k + 5) := by
    have a : 16 * (k * k) - 10 * k = 16 * (k * k) + (-10) * k + 0 := by omega
    have b : (2 * k + 1) * 5 = 10 * k + 5 := by omega
    rw [a, Int.mul_assoc, b]
  rw [hnum, hn1, hL, hR2, hR]; omega

theorem subdivided_star_strictly_braess_free (k : Int) (hk : k ≥ 2) :
    s2kDelta1 k < 0 ∧ s2kDelta2 k < 0 ∧ s2kDelta3 k < 0 ∧ s2kDelta4 k < 0 := by
  rw [s2kDelta1_closed_form, s2kDelta2_closed_form, s2kDelta3_closed_form, s2kDelta4_closed_form]
  have hk2 : k * k ≥ 2 * k := by
    have h : k * (k - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at h
    have h2 : k * 2 = 2 * k := Int.mul_comm k 2
    rw [h2] at h; omega
  refine ⟨by omega, by omega, by omega, by omega⟩

#print axioms star_kemeny_braess_iff
#print axioms subdivided_star_strictly_braess_free

end Konu10KemenyBraess
