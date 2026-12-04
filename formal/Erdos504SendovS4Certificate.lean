/-!
# Erdos Problem 504 (Sendov 1995, s = 4) Exact Integer Counterexample Certificate

Target issue: google-deepmind/formal-conjectures #8742
File: formal/Erdos504SendovS4Certificate.lean
Toolchain: Pure Lean 4 Init (no Mathlib imports, zero sorry, zero native_decide).

## What This File Proves
1. Defines the 4-point integer-scaled configuration (scale factor 100):
   - P0 = (-100, 0)  corresponding to (-1, 0)
   - P1 = ( 100, 0)  corresponding to ( 1, 0)
   - P2 = (   0, 50) corresponding to ( 0, 1/2)
   - P3 = (   0, 51) corresponding to ( 0, 51/100)
2. Proves pairwise distinctness of all 4 points and strict positivity of all
   squared distances between distinct points.
3. Proves for all 24 ordered distinct triples (x, z, y) (covering all 12
   canonical unordered-arm triples with x < y) that:
   - Strict bound (p/q = -2/3): `dot >= 0 \/ 9 * dot^2 < 4 * n1 * n2`.
   - Sharp bound  (p/q = -3/5): `dot >= 0 \/ 25 * dot^2 <= 9 * n1 * n2`,
     with exact attainment at `(P0, P2, P1)` (`dot = -7500`, `n1 = n2 = 12500`).
4. Proves the exact weight-sum inequality refuting Sendov (1995) Lemma 4.1 case c.2
   at s = 4, m = 3: `2^2 + 2^2 + 2^0 + 2^0 = 10 > 9 = 2^3 + 2^0`.
5. Proves the general pure-Init integer cosine-threshold bridge (`int_cosine_bridge_strict`,
   `int_cosine_bridge_le`, and `strictCosBound_implies_scaled`) showing how
   `strictCosBound p q a c b` implies `p * s < q * dotAt a c b` whenever `p < 0 < q`,
   `0 < s`, and `s^2 = normSq a c * normSq b c`.

## What This File Does NOT Prove
- Because this file is pure-Init (without `import Mathlib`), it does NOT prove the
  real-analytic inequality `Real.cos (11 * Real.pi / 15) < -2 / 3` (nor the
  `EuclideanGeometry.angle` / `Real.arccos` monotonicity bridge on `Real`).
- That real-analytic link (`cos(11*pi/15) < -2/3 < -3/5 <= cos(angle)`) is to be
  closed separately in a Mathlib-dependent module against `FormalConjectures/ErdosProblems/504.lean`.
-/

namespace Erdos504SendovS4

/-- Integer-scaled 2D point (100x scaling of the rational configuration). -/
structure Pt where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- The 4 counterexample points indexed by `Fin 4`. -/
def P : Fin 4 -> Pt
  | ⟨0, _⟩ => ⟨-100, 0⟩
  | ⟨1, _⟩ => ⟨100, 0⟩
  | ⟨2, _⟩ => ⟨0, 50⟩
  | ⟨3, _⟩ => ⟨0, 51⟩

/-- Integer inner product `(a - c) . (b - c)` for vertex `c`. -/
def dotAt (a c b : Pt) : Int :=
  (a.x - c.x) * (b.x - c.x) + (a.y - c.y) * (b.y - c.y)

/-- Integer squared Euclidean norm `|a - c|^2`. -/
def normSq (a c : Pt) : Int :=
  (a.x - c.x) * (a.x - c.x) + (a.y - c.y) * (a.y - c.y)

/-- Predicate: `dot >= 0 \/ q^2 * dot^2 < p^2 * n1 * n2` (strict cosine bound `cos > p/q` for `p < 0 < q`). -/
def strictCosBound (p q : Int) (a c b : Pt) : Prop :=
  let d := dotAt a c b
  let n1 := normSq a c
  let n2 := normSq b c
  0 <= d \/ (q * q) * (d * d) < (p * p) * (n1 * n2)

/-- Predicate: `dot >= 0 \/ q^2 * dot^2 <= p^2 * n1 * n2` (non-strict cosine bound `cos >= p/q` for `p < 0 < q`). -/
def leCosBound (p q : Int) (a c b : Pt) : Prop :=
  let d := dotAt a c b
  let n1 := normSq a c
  let n2 := normSq b c
  0 <= d \/ (q * q) * (d * d) <= (p * p) * (n1 * n2)

instance (p q : Int) (a c b : Pt) : Decidable (strictCosBound p q a c b) :=
  inferInstanceAs (Decidable (0 <= dotAt a c b \/ (q * q) * (dotAt a c b * dotAt a c b) < (p * p) * (normSq a c * normSq b c)))

instance (p q : Int) (a c b : Pt) : Decidable (leCosBound p q a c b) :=
  inferInstanceAs (Decidable (0 <= dotAt a c b \/ (q * q) * (dotAt a c b * dotAt a c b) <= (p * p) * (normSq a c * normSq b c)))

/-- All 4 points are pairwise distinct. -/
theorem points_pairwise_distinct :
    forall i j : Fin 4, i != j -> P i != P j := by
  decide

/-- All squared distances between distinct points are strictly positive. -/
theorem normSq_pos_of_ne :
    forall i j : Fin 4, i != j -> 0 < normSq (P i) (P j) := by
  decide

/-- All 24 ordered distinct triples (covering all 12 canonical unordered-arm triples)
    satisfy the strict rational cosine bound `cos(angle(x, z, y)) > -2/3`. -/
theorem all_triples_strict_neg_two_thirds :
    forall x z y : Fin 4, x != z -> y != z -> x != y ->
      strictCosBound (-2) 3 (P x) (P z) (P y) := by
  decide

/-- All 24 ordered distinct triples satisfy the sharp non-strict cosine bound `cos >= -3/5`. -/
theorem all_triples_le_neg_three_fifths :
    forall x z y : Fin 4, x != z -> y != z -> x != y ->
      leCosBound (-3) 5 (P x) (P z) (P y) := by
  decide

/-- Exact maximum-angle witness at `(P0, P2, P1)`: `dot = -7500`, `n1 = n2 = 12500`, `cos = -3/5`. -/
theorem witness_P0_P2_P1 :
    dotAt (P ⟨0, by decide⟩) (P ⟨2, by decide⟩) (P ⟨1, by decide⟩) = -7500 /\
    normSq (P ⟨0, by decide⟩) (P ⟨2, by decide⟩) = 12500 /\
    normSq (P ⟨1, by decide⟩) (P ⟨2, by decide⟩) = 12500 /\
    25 * ((-7500 : Int) * (-7500)) = 9 * ((12500 : Int) * 12500) /\
    9 * ((-7500 : Int) * (-7500)) < 4 * ((12500 : Int) * 12500) := by
  decide

/-- Sendov (1995) Lemma 4.1 s = 4, m = 3 weight-sum refutation: 10 > 9. -/
theorem weight_sum_lhs : (2 ^ 2 + 2 ^ 2 + 2 ^ 0 + 2 ^ 0 : Nat) = 10 := by
  decide

theorem weight_sum_rhs : (2 ^ 3 + 2 ^ 0 : Nat) = 9 := by
  decide

theorem weight_sum_gt : (2 ^ 2 + 2 ^ 2 + 2 ^ 0 + 2 ^ 0 : Nat) > 2 ^ 3 + 2 ^ 0 := by
  decide

/-- General integer cosine-threshold bridge (strict): if `p < 0`, `0 <= s`,
    `s^2 = n1 * n2`, and `q^2 * dot^2 < p^2 * n1 * n2`, then `p * s < q * dot`
    (representing `dot / s > p / q` without division or reals). -/
theorem int_cosine_bridge_strict
    (p q dot n1 n2 s : Int)
    (hp : p < 0) (hs : 0 <= s) (hs2 : s * s = n1 * n2)
    (hlt : (q * q) * (dot * dot) < (p * p) * (n1 * n2)) :
    p * s < q * dot := by
  by_cases h : p * s < q * dot
  · exact h
  · have hge : q * dot <= p * s := by omega
    have hps_le : p * s <= 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hp) hs
    have ha_nonneg : 0 <= -(p * s) := Int.neg_nonneg_of_nonpos hps_le
    have hab : -(p * s) <= -(q * dot) := Int.neg_le_neg hge
    have hb_nonneg : 0 <= -(q * dot) := Int.le_trans ha_nonneg hab
    have h1 : (-(p * s)) * (-(p * s)) <= (-(p * s)) * (-(q * dot)) :=
      Int.mul_le_mul_of_nonneg_left hab ha_nonneg
    have h2 : (-(p * s)) * (-(q * dot)) <= (-(q * dot)) * (-(q * dot)) :=
      Int.mul_le_mul_of_nonneg_right hab hb_nonneg
    have hsq : (-(p * s)) * (-(p * s)) <= (-(q * dot)) * (-(q * dot)) :=
      Int.le_trans h1 h2
    have hlhs : (-(p * s)) * (-(p * s)) = (p * p) * (n1 * n2) := by
      rw [Int.neg_mul_neg]
      have hre : (p * s) * (p * s) = (p * p) * (s * s) := by
        rw [Int.mul_assoc, ← Int.mul_assoc s p s, Int.mul_comm s p, Int.mul_assoc p s s, ← Int.mul_assoc]
      rw [hre, hs2]
    have hrhs : (-(q * dot)) * (-(q * dot)) = (q * q) * (dot * dot) := by
      rw [Int.neg_mul_neg]
      rw [Int.mul_assoc, ← Int.mul_assoc dot q dot, Int.mul_comm dot q, Int.mul_assoc q dot dot, ← Int.mul_assoc]
    rw [hlhs, hrhs] at hsq
    omega

/-- General integer cosine-threshold bridge (non-strict): if `p < 0`, `0 <= s`,
    `s^2 = n1 * n2`, and `q^2 * dot^2 <= p^2 * n1 * n2`, then `p * s <= q * dot`. -/
theorem int_cosine_bridge_le
    (p q dot n1 n2 s : Int)
    (hp : p < 0) (hs : 0 <= s) (hs2 : s * s = n1 * n2)
    (hle : (q * q) * (dot * dot) <= (p * p) * (n1 * n2)) :
    p * s <= q * dot := by
  by_cases h : p * s <= q * dot
  · exact h
  · have hgt : q * dot < p * s := by omega
    have hps_le : p * s <= 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hp) hs
    have ha_nonneg : 0 <= -(p * s) := Int.neg_nonneg_of_nonpos hps_le
    have hab : -(p * s) < -(q * dot) := Int.neg_lt_neg hgt
    have hb_pos : 0 < -(q * dot) := Int.lt_of_le_of_lt ha_nonneg hab
    have h1 : (-(p * s)) * (-(p * s)) <= (-(p * s)) * (-(q * dot)) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) ha_nonneg
    have h2 : (-(p * s)) * (-(q * dot)) < (-(q * dot)) * (-(q * dot)) :=
      Int.mul_lt_mul_of_pos_right hab hb_pos
    have hsq : (-(p * s)) * (-(p * s)) < (-(q * dot)) * (-(q * dot)) :=
      Int.lt_of_le_of_lt h1 h2
    have hlhs : (-(p * s)) * (-(p * s)) = (p * p) * (n1 * n2) := by
      rw [Int.neg_mul_neg]
      have hre : (p * s) * (p * s) = (p * p) * (s * s) := by
        rw [Int.mul_assoc, ← Int.mul_assoc s p s, Int.mul_comm s p, Int.mul_assoc p s s, ← Int.mul_assoc]
      rw [hre, hs2]
    have hrhs : (-(q * dot)) * (-(q * dot)) = (q * q) * (dot * dot) := by
      rw [Int.neg_mul_neg]
      rw [Int.mul_assoc, ← Int.mul_assoc dot q dot, Int.mul_comm dot q, Int.mul_assoc q dot dot, ← Int.mul_assoc]
    rw [hlhs, hrhs] at hsq
    omega

/-- Combined bridge: `strictCosBound p q a c b` implies `p * s < q * dotAt a c b`
    for any `p < 0 < q` and `0 < s` with `s^2 = normSq a c * normSq b c`. -/
theorem strictCosBound_implies_scaled
    (p q s : Int) (a c b : Pt)
    (hp : p < 0) (hq : 0 < q) (hs : 0 < s)
    (hs2 : s * s = normSq a c * normSq b c)
    (hbound : strictCosBound p q a c b) :
    p * s < q * dotAt a c b := by
  cases hbound with
  | inl hd =>
    have hps_neg : p * s < 0 := Int.mul_neg_of_neg_of_pos hp hs
    have hqd_nonneg : 0 <= q * dotAt a c b := Int.mul_nonneg (Int.le_of_lt hq) hd
    omega
  | inr hlt =>
    exact int_cosine_bridge_strict p q (dotAt a c b) (normSq a c) (normSq b c) s
      hp (Int.le_of_lt hs) hs2 hlt

end Erdos504SendovS4

#print axioms Erdos504SendovS4.points_pairwise_distinct
#print axioms Erdos504SendovS4.normSq_pos_of_ne
#print axioms Erdos504SendovS4.all_triples_strict_neg_two_thirds
#print axioms Erdos504SendovS4.all_triples_le_neg_three_fifths
#print axioms Erdos504SendovS4.witness_P0_P2_P1
#print axioms Erdos504SendovS4.weight_sum_lhs
#print axioms Erdos504SendovS4.weight_sum_rhs
#print axioms Erdos504SendovS4.weight_sum_gt
#print axioms Erdos504SendovS4.int_cosine_bridge_strict
#print axioms Erdos504SendovS4.int_cosine_bridge_le
#print axioms Erdos504SendovS4.strictCosBound_implies_scaled
