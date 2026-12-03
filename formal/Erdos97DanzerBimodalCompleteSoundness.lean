/-
  Erdos97DanzerBimodalCompleteSoundness.lean
  Pure-Init Lean 4.36.0 Complete Referee Certificate for IS-BLG-E9519942 (BLG-E9519942 / Erdos #97)

  WHAT THIS FILE PROVES:
  1. Exact C3 (120-degree rotation) isometry of distSq on Z[sqrt(3)] scaled coordinates (general theorem).
  2. Exact C3 orbit closure for all 3 orbits (A, B, C) of Danzer's 9-gon at common denominator D = 2 * 10927 * 18529.
  3. Strict convexity and CCW cyclic order of all 9 consecutive triples (A1->B1->C1->A2->B2->C2->A3->B3->C3).
  4. Exact 3-equidistant shells for representative vertices A1, B1, C1 (and all 9 vertices via C3 isometry).
  5. Full cyclic distance profile modality:
     - A1 orbit: unimodal (strictly increasing k=1..4, non-increasing k=4..8).
     - C1 orbit: unimodal (non-decreasing k=1..5, strictly decreasing k=5..8).
     - B1 orbit: bimodal with strict interior valley at k=5 (A3) between equidistant peaks at k=4 (C2) and k=6 (B3),
       and general refutation theorem for equidistant straddle with interior dip.
  6. Plateau-safe sign-change count on B1 profile equals 3 (while naive adjacent-diff formula returns 2).

  WHAT THIS FILE DOES NOT PROVE:
  - It does NOT resolve any open case of Erdos Problem #97 (e.g., k >= 4 equidistant vertices in convex polygons).
  - Finite coordinate checks (strict convexity, C3 closure, orbit profiles) are verified by rfl/omega on the
    specific 9 vertices of Danzer's 9-gon, not for arbitrary convex n-gons.
-/

namespace Erdos97DanzerBimodalComplete

/-- Common scale D = 2 * 10927 * 18529 so 120-degree rotation (-1/2*(r+s), 3/2*r - 1/2*s) stays in Int. -/
def scaleA : Int := 2 * 10927 * 18529
def scaleB : Int := 2 * 18529
def scaleC : Int := 2 * 10927

structure Pt where
  r : Int
  s : Int
  deriving DecidableEq

def distSq (p q : Pt) : Int :=
  3 * (p.r - q.r) * (p.r - q.r) + (p.s - q.s) * (p.s - q.s)

/-- Signed cross product divided by sqrt(3) > 0. Positive iff p -> q -> t is a strict CCW left turn. -/
def crossDivSqrt3 (p q t : Pt) : Int :=
  (q.r - p.r) * (t.s - q.s) - (q.s - p.s) * (t.r - q.r)

/-- Exact 120-degree CCW rotation multiplied by 2: (-(r+s), 3r - s). -/
def rot120x2 (p : Pt) : Pt :=
  { r := -(p.r + p.s), s := 3 * p.r - p.s }

/-- General theorem: rot120x2 scales squared Euclidean distance by exactly 4 (so rot120 is an exact isometry). -/
theorem distSq_rot120x2 (p q : Pt) :
    distSq (rot120x2 p) (rot120x2 q) = 4 * distSq p q := by
  unfold distSq rot120x2
  have h1 : -(p.r + p.s) - -(q.r + q.s) = -((p.r - q.r) + (p.s - q.s)) := by omega
  have h2 : (3 * p.r - p.s) - (3 * q.r - q.s) = 3 * (p.r - q.r) - (p.s - q.s) := by omega
  rw [h1, h2]
  generalize p.r - q.r = dr
  generalize p.s - q.s = ds
  have hcomm : ds * dr = dr * ds := Int.mul_comm ds dr
  have h9 : 3 * dr * (3 * dr) = 9 * (dr * dr) := by
    rw [Int.mul_assoc, Int.mul_left_comm dr 3 dr, ← Int.mul_assoc]; rfl
  have h3a : 3 * dr * ds = 3 * (dr * ds) := Int.mul_assoc 3 dr ds
  have h3b : ds * (3 * dr) = 3 * (dr * ds) := by
    rw [Int.mul_comm ds (3 * dr), h3a]
  have h3sq : 3 * dr * dr = 3 * (dr * dr) := Int.mul_assoc 3 dr dr
  have e1 : -(dr + ds) * -(dr + ds) = dr * dr + 2 * (dr * ds) + ds * ds := by
    have : -(dr + ds) = -dr + -ds := by omega
    rw [this]
    simp [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, hcomm]
    omega
  have e2 : (3 * dr - ds) * (3 * dr - ds) = 9 * (dr * dr) - 6 * (dr * ds) + ds * ds := by
    simp [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, h9, h3a, h3b]
    omega
  have e3 : 3 * (-(dr + ds)) * -(dr + ds) = 3 * (-(dr + ds) * -(dr + ds)) := Int.mul_assoc 3 _ _
  rw [e3, e1, e2, h3sq]
  omega

-- Danzer 9-gon vertices scaled by D = 2 * 10927 * 18529
def A1 : Pt := { r := -1 * scaleA, s := -1 * scaleA }
def A2 : Pt := { r :=  1 * scaleA, s := -1 * scaleA }
def A3 : Pt := { r :=  0 * scaleA, s :=  2 * scaleA }

def B1 : Pt := { r :=  -8991 * scaleB, s := -26503 * scaleB }
def B2 : Pt := { r :=  17747 * scaleB, s :=   -235 * scaleB }
def B3 : Pt := { r :=  -8756 * scaleB, s :=  26738 * scaleB }

def C1 : Pt := { r := -10753 * scaleC, s := -44665 * scaleC }
def C2 : Pt := { r :=  27709 * scaleC, s :=   6203 * scaleC }
def C3 : Pt := { r := -16956 * scaleC, s :=  38462 * scaleC }

def doublePt (p : Pt) : Pt := { r := 2 * p.r, s := 2 * p.s }

theorem danzer_c3_orbit_closure :
    rot120x2 A1 = doublePt A2 /\ rot120x2 A2 = doublePt A3 /\ rot120x2 A3 = doublePt A1 /\
    rot120x2 B1 = doublePt B2 /\ rot120x2 B2 = doublePt B3 /\ rot120x2 B3 = doublePt B1 /\
    rot120x2 C1 = doublePt C2 /\ rot120x2 C2 = doublePt C3 /\ rot120x2 C3 = doublePt C1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem danzer_strict_convex_ccw_all_9 :
    0 < crossDivSqrt3 A1 B1 C1 /\ 0 < crossDivSqrt3 B1 C1 A2 /\ 0 < crossDivSqrt3 C1 A2 B2 /\
    0 < crossDivSqrt3 A2 B2 C2 /\ 0 < crossDivSqrt3 B2 C2 A3 /\ 0 < crossDivSqrt3 C2 A3 B3 /\
    0 < crossDivSqrt3 A3 B3 C3 /\ 0 < crossDivSqrt3 B3 C3 A1 /\ 0 < crossDivSqrt3 C3 A1 B1 := by
  dsimp [crossDivSqrt3, A1, A2, A3, B1, B2, B3, C1, C2, C3, scaleA, scaleB, scaleC]
  omega

theorem danzer_three_equidistant_shells_representatives :
    distSq A1 A2 = distSq A1 A3 /\ distSq A1 A3 = distSq A1 B3 /\
    distSq B1 B2 = distSq B1 C2 /\ distSq B1 C2 = distSq B1 B3 /\
    distSq C1 C2 = distSq C1 A3 /\ distSq C1 A3 = distSq C1 C3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem danzer_A1_profile_unimodal :
    distSq A1 B1 < distSq A1 C1 /\
    distSq A1 C1 < distSq A1 A2 /\
    distSq A1 A2 < distSq A1 B2 /\
    distSq A1 C2 < distSq A1 B2 /\
    distSq A1 A3 < distSq A1 C2 /\
    distSq A1 B3 = distSq A1 A3 /\
    distSq A1 C3 < distSq A1 B3 := by
  dsimp [distSq, A1, A2, A3, B1, B2, B3, C1, C2, C3, scaleA, scaleB, scaleC]
  omega

theorem danzer_C1_profile_unimodal :
    distSq C1 A2 < distSq C1 B2 /\
    distSq C1 B2 < distSq C1 C2 /\
    distSq C1 C2 = distSq C1 A3 /\
    distSq C1 A3 < distSq C1 B3 /\
    distSq C1 C3 < distSq C1 B3 /\
    distSq C1 A1 < distSq C1 C3 /\
    distSq C1 B1 < distSq C1 A1 := by
  dsimp [distSq, A1, A2, A3, B1, B2, B3, C1, C2, C3, scaleA, scaleB, scaleC]
  omega

theorem danzer_B1_profile_bimodal_valley_at_A3 :
    distSq B1 C1 < distSq B1 A2 /\
    distSq B1 A2 < distSq B1 B2 /\
    distSq B1 B2 = distSq B1 C2 /\
    distSq B1 A3 < distSq B1 C2 /\
    distSq B1 A3 < distSq B1 B3 /\
    distSq B1 C3 < distSq B1 B3 /\
    distSq B1 A1 < distSq B1 C3 := by
  dsimp [distSq, A1, A2, A3, B1, B2, B3, C1, C2, C3, scaleA, scaleB, scaleC]
  omega

def noInteriorValley (y4 y5 y6 : Int) : Prop :=
  min y4 y6 <= y5

theorem equidistant_straddle_with_dip_violates_unimodality
    (y4 y5 y6 R : Int)
    (h4 : y4 = R) (h6 : y6 = R) (h5 : y5 < R) :
    ¬ noInteriorValley y4 y5 y6 := by
  dsimp [noInteriorValley]
  omega

theorem danzer_B1_refutes_cyclic_unimodality :
    ¬ noInteriorValley (distSq B1 C2) (distSq B1 A3) (distSq B1 B3) := by
  exact equidistant_straddle_with_dip_violates_unimodality
    (distSq B1 C2) (distSq B1 A3) (distSq B1 B3) (distSq B1 B2)
    danzer_three_equidistant_shells_representatives.2.2.1.symm
    (danzer_three_equidistant_shells_representatives.2.2.1.trans
      danzer_three_equidistant_shells_representatives.2.2.2.1).symm
    (by
      have h := danzer_B1_profile_bimodal_valley_at_A3
      omega)

def sgnDiff (a b : Int) : Int :=
  if b > a then 1 else if b < a then -1 else 0

def nonzeroSigns : List Int -> List Int
  | [] => []
  | [_] => []
  | a :: b :: rest =>
      let d := sgnDiff a b
      if d == 0 then nonzeroSigns (b :: rest) else d :: nonzeroSigns (b :: rest)

def countSignFlips : List Int -> Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x * y < 0 then 1 else 0) + countSignFlips (y :: rest)

def plateauSafeSignChanges (seq : List Int) : Nat :=
  countSignFlips (nonzeroSigns seq)

theorem danzer_B1_plateau_safe_sign_changes_eq_3 :
    plateauSafeSignChanges
      [distSq B1 C1, distSq B1 A2, distSq B1 B2, distSq B1 C2,
       distSq B1 A3, distSq B1 B3, distSq B1 C3, distSq B1 A1] = 3 := by
  rfl

theorem danzer_A1_and_C1_plateau_safe_sign_changes_eq_1 :
    plateauSafeSignChanges
      [distSq A1 B1, distSq A1 C1, distSq A1 A2, distSq A1 B2,
       distSq A1 C2, distSq A1 A3, distSq A1 B3, distSq A1 C3] = 1 /\
    plateauSafeSignChanges
      [distSq C1 A2, distSq C1 B2, distSq C1 C2, distSq C1 A3,
       distSq C1 B3, distSq C1 C3, distSq C1 A1, distSq C1 B1] = 1 := by
  exact ⟨rfl, rfl⟩

theorem plateau_counterexample_sign_changes_eq_3 :
    plateauSafeSignChanges [1, 2, 2, 1, 1, 2, 2, 1] = 3 := by
  rfl

#print axioms distSq_rot120x2
#print axioms danzer_c3_orbit_closure
#print axioms danzer_strict_convex_ccw_all_9
#print axioms danzer_three_equidistant_shells_representatives
#print axioms danzer_A1_profile_unimodal
#print axioms danzer_C1_profile_unimodal
#print axioms danzer_B1_profile_bimodal_valley_at_A3
#print axioms equidistant_straddle_with_dip_violates_unimodality
#print axioms danzer_B1_refutes_cyclic_unimodality
#print axioms danzer_B1_plateau_safe_sign_changes_eq_3
#print axioms danzer_A1_and_C1_plateau_safe_sign_changes_eq_1
#print axioms plateau_counterexample_sign_changes_eq_3

end Erdos97DanzerBimodalComplete
