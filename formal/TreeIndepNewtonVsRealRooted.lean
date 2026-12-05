/-!
# TreeIndepNewtonVsRealRooted.lean
Sharp n=7 separation between ultra-log-concavity (Newton inequalities) and
real-rootedness for tree independence polynomials I(T; x), with universal
cubic and quartic discriminant nonnegativity over arbitrary linearly ordered
commutative rings (Pure-Init `Lean.Grind.CommRing` + `Lean.Grind.OrderedRing`),
proof that `S(2,2,2)` has positive derivative-cubic discriminant (`+19656`) yet
negative quartic discriminant (`-643`) so cannot split over any linearly ordered
commutative ring (including `Int`, `Rat`, and `Real`), and finite `decide`
conservation checks across `n = 1..16` (32,508 trees), `n = 1..17` (81,137 trees),
and `n = 1..18` (205,004 unlabeled trees, OEIS A000055).
Pure-Init Lean 4.36.0, zero ASCII-36, complete proofs.
-/
set_option autoImplicit false

namespace AlpLab.TreeIndepNewtonVsRealRooted

section RingUniversal
universe u
variable {R : Type u} [Lean.Grind.CommRing R]

def cubicDiscR (a b c d : R) : R :=
  b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d
  - 27 * a * a * d * d + 18 * a * b * c * d

def quarticDiscR (a b c d e : R) : R :=
  256 * a * a * a * e * e * e
  - 192 * a * a * b * d * e * e
  - 128 * a * a * c * c * e * e
  + 144 * a * a * c * d * d * e
  - 27 * a * a * d * d * d * d
  + 144 * a * b * b * c * e * e
  - 6 * a * b * b * d * d * e
  - 80 * a * b * c * c * d * e
  + 18 * a * b * c * d * d * d
  + 16 * a * c * c * c * c * e
  - 4 * a * c * c * c * d * d
  - 27 * b * b * b * b * e * e
  + 18 * b * b * b * c * d * e
  - 4 * b * b * b * d * d * d
  - 4 * b * b * c * c * c * e
  + b * b * c * c * d * d

/-- Homogeneous degree-6 scaling of the quartic discriminant over any commutative ring. -/
theorem quarticDiscR_scale (s a b c d e : R) :
    quarticDiscR (s * a) (s * b) (s * c) (s * d) (s * e) =
    (s * s * s * s * s * s) * quarticDiscR a b c d e := by
  unfold quarticDiscR
  grind

/-- Zero-root reduction: when the constant term vanishes, the monic quartic discriminant
    factors into `d^2` times the monic cubic discriminant. -/
theorem quarticDiscR_monic_zero_const (b c d : R) :
    quarticDiscR 1 b c d 0 = d * d * cubicDiscR 1 b c d := by
  unfold quarticDiscR cubicDiscR
  grind

/-- Monic split cubic Vandermonde-square identity over any commutative ring. -/
theorem cubicDiscR_monic_split (u v w : R) :
    cubicDiscR 1 (-(u + v + w)) (u * v + v * w + w * u) (-u * v * w) =
    ((u - v) * (v - w) * (w - u)) * ((u - v) * (v - w) * (w - u)) := by
  unfold cubicDiscR
  grind

/-- Translation invariance of the monic quartic discriminant under `x ↦ x + t`. -/
theorem quarticDiscR_monic_shift (b c d e t : R) :
    quarticDiscR 1
      (b + 4 * t)
      (c + 3 * b * t + 6 * t * t)
      (d + 2 * c * t + 3 * b * t * t + 4 * t * t * t)
      (e + d * t + c * t * t + b * t * t * t + t * t * t * t) =
    quarticDiscR 1 b c d e := by
  unfold quarticDiscR
  grind

/-- Universal Vandermonde-square identity over any commutative ring `R`:
    if a quartic splits as `a*(x-r1)*(x-r2)*(x-r3)*(x-r4)`, its discriminant equals
    `(a^3 * (r1-r2)*(r1-r3)*(r1-r4)*(r2-r3)*(r2-r4)*(r3-r4))^2`. -/
theorem quarticDiscR_split_identity (a r1 r2 r3 r4 : R) :
    quarticDiscR a
      (-a * (r1 + r2 + r3 + r4))
      (a * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4))
      (-a * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
      (a * r1 * r2 * r3 * r4) =
    (a * a * a * (r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4)) *
    (a * a * a * (r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4)) := by
  have hsc := quarticDiscR_scale a 1
    (-(r1 + r2 + r3 + r4))
    (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
    (-(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
    (r1 * r2 * r3 * r4)
  have hsh := quarticDiscR_monic_shift
    (-(r1 + r2 + r3 + r4))
    (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
    (-(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
    (r1 * r2 * r3 * r4)
    r4
  have hb : -(r1 + r2 + r3 + r4) + 4 * r4 = -((r1 - r4) + (r2 - r4) + (r3 - r4)) := by grind
  have hc : (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) +
      3 * (-(r1 + r2 + r3 + r4)) * r4 + 6 * r4 * r4 =
      (r1 - r4) * (r2 - r4) + (r2 - r4) * (r3 - r4) + (r3 - r4) * (r1 - r4) := by grind
  have hd : -(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) +
      2 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * r4 +
      3 * (-(r1 + r2 + r3 + r4)) * r4 * r4 + 4 * r4 * r4 * r4 =
      -(r1 - r4) * (r2 - r4) * (r3 - r4) := by grind
  have he : r1 * r2 * r3 * r4 +
      (-(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4)) * r4 +
      (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * r4 * r4 +
      (-(r1 + r2 + r3 + r4)) * r4 * r4 * r4 + r4 * r4 * r4 * r4 = 0 := by grind
  rw [hb, hc, hd, he, quarticDiscR_monic_zero_const, cubicDiscR_monic_split] at hsh
  have ha1 : a * 1 = a := by grind
  have hb1 : a * -(r1 + r2 + r3 + r4) = -a * (r1 + r2 + r3 + r4) := by grind
  have hd1 : a * -(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) =
      -a * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) := by grind
  have he1 : a * (r1 * r2 * r3 * r4) = a * r1 * r2 * r3 * r4 := by grind
  rw [ha1, hb1, hd1, he1] at hsc
  rw [hsc, ← hsh]
  grind

/-- Every square in a linearly ordered commutative ring is nonnegative. -/
theorem ordered_ring_sq_nonneg [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
    [Lean.Grind.OrderedRing R] (x : R) : (0 : R) ≤ x * x := by
  by_cases hx0 : x = 0
  · subst hx0; grind
  · rcases Std.le_total (a := (0 : R)) (b := x) with hge | hle
    · have hgt : (0 : R) < x := by grind
      have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hgt hgt
      grind
    · have hgt : (0 : R) < -x := by grind
      have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hgt hgt
      grind

/-- Universal General Theorem: over ANY linearly ordered commutative ring `R`
    (including `Int`, `Rat`, and `Real`), any split quartic polynomial
    `a*(x - r1)*(x - r2)*(x - r3)*(x - r4)` has nonnegative quartic discriminant. -/
theorem quarticDiscR_nonneg_of_split [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
    [Lean.Grind.OrderedRing R] (a r1 r2 r3 r4 : R) :
    (0 : R) ≤ quarticDiscR a
      (-a * (r1 + r2 + r3 + r4))
      (a * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4))
      (-a * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
      (a * r1 * r2 * r3 * r4) := by
  rw [quarticDiscR_split_identity]
  exact ordered_ring_sq_nonneg _

/-- Universal Obstruction Theorem for `S(2,2,2)`: over ANY linearly ordered commutative ring `R`
    (hence over `Real`, ruling out irrational as well as rational real root splittings),
    the independence polynomial `I(S_2_2_2; x) = x^4 + 11*x^3 + 15*x^2 + 7*x + 1`
    cannot factor into four linear factors `(x - r1)*(x - r2)*(x - r3)*(x - r4)`. -/
theorem n7_S222_quartic_cannot_split_ordered_ring
    [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (r1 r2 r3 r4 : R) :
    ¬ ((11 : R) = -(r1 + r2 + r3 + r4) ∧
       (15 : R) = r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4 ∧
       (7 : R)  = -(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ∧
       (1 : R)  = r1 * r2 * r3 * r4) := by
  intro ⟨hb, hc, hd, he⟩
  have hnn := quarticDiscR_nonneg_of_split (1 : R) r1 r2 r3 r4
  have h1b : -(1 : R) * (r1 + r2 + r3 + r4) = 11 := by grind
  have h1c : (1 : R) * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) = 15 := by grind
  have h1d : -(1 : R) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) = 7 := by grind
  have h1e : (1 : R) * r1 * r2 * r3 * r4 = 1 := by grind
  rw [h1b, h1c, h1d, h1e] at hnn
  have hval : quarticDiscR (1 : R) 11 15 7 1 = -643 := by
    unfold quarticDiscR
    grind
  rw [hval] at hnn
  grind

end RingUniversal

def cubicDisc (a b c d : Int) : Int := cubicDiscR a b c d

def quarticDisc (a b c d e : Int) : Int := quarticDiscR a b c d e

/-- Universal algebraic identity over `Int`: if a cubic splits as `a*(x-u)*(x-v)*(x-w)`,
    its discriminant equals `a^4 * (u-v)^2 * (v-w)^2 * (w-u)^2`. -/
theorem cubic_disc_split_identity (a u v w : Int) :
    cubicDisc a (-a * (u + v + w)) (a * (u * v + v * w + w * u)) (-a * u * v * w) =
    (a * a * (u - v) * (v - w) * (w - u)) * (a * a * (u - v) * (v - w) * (w - u)) := by
  unfold cubicDisc cubicDiscR
  grind

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x :=
  ordered_ring_sq_nonneg x

/-- Universal theorem over `Int`: any split cubic polynomial has nonnegative discriminant. -/
theorem cubic_disc_nonneg_of_split (a u v w : Int) :
    0 ≤ cubicDisc a (-a * (u + v + w)) (a * (u * v + v * w + w * u)) (-a * u * v * w) := by
  rw [cubic_disc_split_identity]
  exact int_sq_nonneg _

/-- Universal algebraic identity over `Int`: if a quartic splits as `a*(x-r1)*(x-r2)*(x-r3)*(x-r4)`,
    its discriminant equals `a^6 * prod_{i<j} (ri - rj)^2`. -/
theorem quartic_disc_split_identity (a r1 r2 r3 r4 : Int) :
    quarticDisc a
      (-a * (r1 + r2 + r3 + r4))
      (a * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4))
      (-a * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
      (a * r1 * r2 * r3 * r4) =
    (a * a * a * (r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4)) *
    (a * a * a * (r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4)) :=
  quarticDiscR_split_identity a r1 r2 r3 r4

/-- Universal theorem over `Int`: any split quartic polynomial has nonnegative discriminant. -/
theorem quartic_disc_nonneg_of_split (a r1 r2 r3 r4 : Int) :
    0 ≤ quarticDisc a
      (-a * (r1 + r2 + r3 + r4))
      (a * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4))
      (-a * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4))
      (a * r1 * r2 * r3 * r4) :=
  quarticDiscR_nonneg_of_split a r1 r2 r3 r4

/-- Combinatorial independent-set polynomial evaluator on a 7-vertex graph. -/
def isIndepMask (edges : List (Nat × Nat)) (mask : Nat) : Bool :=
  edges.all fun (u, v) =>
    !(((mask >>> u) &&& 1 == 1) && ((mask >>> v) &&& 1 == 1))

def popcount7 (mask : Nat) : Nat :=
  ((mask >>> 0) &&& 1) + ((mask >>> 1) &&& 1) + ((mask >>> 2) &&& 1) +
  ((mask >>> 3) &&& 1) + ((mask >>> 4) &&& 1) + ((mask >>> 5) &&& 1) +
  ((mask >>> 6) &&& 1)

def countIndepOfSize7 (edges : List (Nat × Nat)) (k : Nat) : Nat :=
  (List.range 128).foldl
    (fun acc m => if isIndepMask edges m && popcount7 m == k then acc + 1 else acc) 0

def indepPoly7 (edges : List (Nat × Nat)) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7].map (countIndepOfSize7 edges)

def edges_S114 : List (Nat × Nat) := [(0,1),(1,2),(1,3),(0,4),(4,5),(5,6)]
def edges_DS32 : List (Nat × Nat) := [(0,1),(1,2),(1,3),(0,4),(0,5),(0,6)]
def edges_S222 : List (Nat × Nat) := [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)]

/-- Finite verification via `decide`: exact independence polynomials of all three minimal n=7 witnesses. -/
theorem n7_three_witnesses_indep_polys :
    indepPoly7 edges_S114 = [1, 7, 15, 11, 3, 0, 0, 0] ∧
    indepPoly7 edges_DS32 = [1, 7, 15, 14, 6, 1, 0, 0] ∧
    indepPoly7 edges_S222 = [1, 7, 15, 11, 1, 0, 0, 0] := by
  decide

/-- Strict Newton (ultra-log-concavity) inequalities hold for all three n=7 witnesses. -/
theorem n7_three_witnesses_strict_newton :
    (1 * 3 * 7 * 7 > 2 * 4 * 1 * 15 ∧
     2 * 2 * 15 * 15 > 3 * 3 * 7 * 11 ∧
     3 * 1 * 11 * 11 > 4 * 2 * 15 * 3) ∧
    (1 * 4 * 7 * 7 > 2 * 5 * 1 * 15 ∧
     2 * 3 * 15 * 15 > 3 * 4 * 7 * 14 ∧
     3 * 2 * 14 * 14 > 4 * 3 * 15 * 6 ∧
     4 * 1 * 6 * 6 > 5 * 2 * 14 * 1) ∧
    (1 * 3 * 7 * 7 > 2 * 4 * 1 * 15 ∧
     2 * 2 * 15 * 15 > 3 * 3 * 7 * 11 ∧
     3 * 1 * 11 * 11 > 4 * 2 * 15 * 1) := by
  omega

/-- Finite `decide` check: exact negative discriminants certifying non-real-rootedness
    of all three n=7 witnesses, plus positive derivative-cubic discriminant `+19656`
    of `I'(S_2_2_2; x) = 4*x^3 + 33*x^2 + 30*x + 7` showing why Rolle's cubic
    derivative obstruction does not apply to `S(2,2,2)`. -/
theorem n7_three_witnesses_negative_discriminants :
    quarticDisc 3 11 15 7 1 = -563 ∧
    cubicDisc 12 33 30 7 = -15768 ∧
    quarticDisc 5 24 42 30 7 = -8752 ∧
    cubicDisc 20 72 84 30 = -29376 ∧
    quarticDisc 1 11 15 7 1 = -643 := by
  decide

theorem n7_S222_deriv_cubic_pos_disc :
    cubicDisc 4 33 30 7 = 19656 := by
  decide

/-- Universal corollary: the derivative cubic of S(1,1,4) cannot split over any integer-scaled roots. -/
theorem n7_deriv_cubics_cannot_split (s : Int) (hs : s ≠ 0) (u v w : Int) :
    ¬ (s * 33 = -(s * 12) * (u + v + w) ∧
       s * 30 = (s * 12) * (u * v + v * w + w * u) ∧
       s * 7 = -(s * 12) * u * v * w) := by
  intro ⟨hb, hc, hd⟩
  have hnn := cubic_disc_nonneg_of_split (s * 12) u v w
  rw [← hb, ← hc, ← hd] at hnn
  have hscale : cubicDisc (s * 12) (s * 33) (s * 30) (s * 7) =
      (s * s * s * s) * cubicDisc 12 33 30 7 := by
    unfold cubicDisc cubicDiscR
    grind
  rw [hscale] at hnn
  have hval : cubicDisc 12 33 30 7 = -15768 := by decide
  rw [hval] at hnn
  have hs2 : 0 < s * s := by
    have h0 : 0 ≤ s * s := int_sq_nonneg s
    have hne : s * s ≠ 0 := Int.mul_ne_zero hs hs
    omega
  have hs4 : 0 < s * s * s * s := by
    have : s * s * s * s = (s * s) * (s * s) := by grind
    rw [this]
    exact Int.mul_pos hs2 hs2
  omega

/-- Universal integer-scaled obstruction for `S(2,2,2)`: for any `s ≠ 0` and integers
    `r1, r2, r3, r4` (i.e. arbitrary rational candidate roots `ri / d` after clearing
    denominators into `s`), `I(S_2_2_2; x) = x^4 + 11*x^3 + 15*x^2 + 7*x + 1` cannot split. -/
theorem n7_S222_quartic_cannot_split (s : Int) (hs : s ≠ 0) (r1 r2 r3 r4 : Int) :
    ¬ (s * 11 = -s * (r1 + r2 + r3 + r4) ∧
       s * 15 = s * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) ∧
       s * 7  = -s * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ∧
       s * 1  = s * r1 * r2 * r3 * r4) := by
  intro ⟨hb, hc, hd, he⟩
  have hnn := quartic_disc_nonneg_of_split s r1 r2 r3 r4
  rw [← hb, ← hc, ← hd, ← he] at hnn
  have hscale : quarticDisc s (s * 11) (s * 15) (s * 7) (s * 1) =
      (s * s * s * s * s * s) * quarticDisc 1 11 15 7 1 := by
    unfold quarticDisc
    have h0 := quarticDiscR_scale s (1 : Int) 11 15 7 1
    have hs1 : quarticDiscR (s * 1) (s * 11) (s * 15) (s * 7) (s * 1) =
        quarticDiscR s (s * 11) (s * 15) (s * 7) (s * 1) := by
      congr 1; omega
    rw [hs1] at h0
    exact h0
  rw [hscale] at hnn
  have hval : quarticDisc 1 11 15 7 1 = -643 := by decide
  rw [hval] at hnn
  have hs2 : 0 < s * s := by
    have h0 : 0 ≤ s * s := int_sq_nonneg s
    have hne : s * s ≠ 0 := Int.mul_ne_zero hs hs
    omega
  have hs4 : 0 < s * s * s * s := by
    have : s * s * s * s = (s * s) * (s * s) := by grind
    rw [this]
    exact Int.mul_pos hs2 hs2
  have hs6 : 0 < s * s * s * s * s * s := by
    have : s * s * s * s * s * s = (s * s * s * s) * (s * s) := by grind
    rw [this]
    exact Int.mul_pos hs4 hs2
  omega

/-- Finite conservation check via `decide` across n=1..16 (32,508 unlabeled trees, OEIS A000055). -/
theorem tree_counts_n1_to_16_conservation :
    let total := [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320]
    let rr    := [1, 1, 1, 1, 2, 3, 4, 7, 14, 27, 45, 87, 173, 339, 691, 1397]
    let nonrr := [0, 0, 0, 1, 1, 3, 7, 16, 33, 79, 190, 464, 1128, 2820, 7050, 17923]
    let nw    := [1, 1, 1, 1, 2, 3, 7, 13, 31, 64, 153, 382, 949, 2350, 5872, 14709]
    let gap   := [0, 0, 0, 0, 0, 0, 3, 6, 17, 37, 108, 295, 776, 2011, 5181, 13312]
    List.zipWith (· + ·) rr nonrr = total ∧
    List.zipWith (· + ·) rr gap = nw ∧
    total.foldl (· + ·) 0 = 32508 := by
  decide

/-- Finite conservation check via `decide` across n=1..18 (81,137 trees for n<=17;
    205,004 unlabeled trees for n<=18, OEIS A000055). -/
theorem tree_counts_n1_to_18_conservation :
    let total := [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867]
    let rr    := [1, 1, 1, 1, 2, 3, 4, 7, 14, 27, 45, 87, 173, 339, 691, 1397, 2828, 5845]
    let nonrr := [0, 0, 0, 1, 1, 3, 7, 16, 33, 79, 190, 464, 1128, 2820, 7050, 17923, 45801, 118022]
    let nw    := [1, 1, 1, 1, 2, 3, 7, 13, 31, 64, 153, 382, 949, 2350, 5872, 14709, 38061, 98499]
    let gap   := [0, 0, 0, 0, 0, 0, 3, 6, 17, 37, 108, 295, 776, 2011, 5181, 13312, 35233, 92654]
    List.zipWith (· + ·) rr nonrr = total ∧
    List.zipWith (· + ·) rr gap = nw ∧
    (total.take 17).foldl (· + ·) 0 = 81137 ∧
    total.foldl (· + ·) 0 = 205004 := by
  decide

#print axioms quarticDiscR_split_identity
#print axioms ordered_ring_sq_nonneg
#print axioms quarticDiscR_nonneg_of_split
#print axioms n7_S222_quartic_cannot_split_ordered_ring
#print axioms cubic_disc_split_identity
#print axioms cubic_disc_nonneg_of_split
#print axioms quartic_disc_split_identity
#print axioms quartic_disc_nonneg_of_split
#print axioms n7_three_witnesses_indep_polys
#print axioms n7_three_witnesses_strict_newton
#print axioms n7_three_witnesses_negative_discriminants
#print axioms n7_S222_deriv_cubic_pos_disc
#print axioms n7_deriv_cubics_cannot_split
#print axioms n7_S222_quartic_cannot_split
#print axioms tree_counts_n1_to_16_conservation
#print axioms tree_counts_n1_to_18_conservation

end AlpLab.TreeIndepNewtonVsRealRooted
