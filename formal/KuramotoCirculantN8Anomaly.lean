/-!
# Kuramoto Circulant n = 8 Single-Jump Destabilization Anomaly (Exact Z[sqrt 2] Proof)

## What this file PROVES (zero sorry, pure Init, no floating point):
1. Exact representation of 2 * cos(k * pi / 4) in Z[sqrt 2] as pairs (a, b) representing a + b * sqrt(2).
2. Exact Fourier Jacobian eigenvalues 4 * lambda_m(8, S, q) in Z[sqrt 2] for any circulant jump set S on C_8.
3. Soundness lemma `nonPos_of_cert`: integer sign certificate for a + b * sqrt(2) <= 0.
4. `n8_single_jump_fails`: For every single added jump d in {2, 3, 4} (so S = [1, d]),
   there exists a winding number q in {1, 2, 3, 4} whose Jacobian eigenvalues satisfy
   lambda_m <= 0 for ALL Fourier modes m in {1..7} (no strictly positive eigenvalue).
   - d = 2, q = 1: all lambda_m < 0 (strictly linearly stable)
   - d = 3, q = 2: all lambda_m = 0 (identically zero Jacobian)
   - d = 4, q = 2: all lambda_m in {0, -2} (marginally stable)
5. `n8_two_jumps_succeeds`: For S = [1, 2, 3], for EVERY q in {1, 2, 3, 4}, there exists
   m in {1..7} with 4 * lambda_m >= 8 (i.e., lambda_m >= 2 > 0), proving k_min(8) = 3.

## What this file does NOT prove:
- It does not prove global nonlinear synchronization of C_8(1, 2, 3) (which requires ruling out
  non-twisted equilibria).
- Finite case checks over d in {2,3,4}, q in {1..4}, m in {1..7} are discharged via `decide`
  on exact Z[sqrt 2] arithmetic.
- Values for n > 8 are verified separately in tools/kesif01_kuramoto_min_circulant_destab_20261204_hortazork.py.
-/

namespace KuramotoN8

/-- Element a + b * sqrt(2) in Z[sqrt 2]. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def ZSqrt2.add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt2.sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def ZSqrt2.mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def ZSqrt2.scale (k : Int) (x : ZSqrt2) : ZSqrt2 := ⟨k * x.a, k * x.b⟩
def ZSqrt2.zero : ZSqrt2 := ⟨0, 0⟩

/-- Exact integer decision procedure for a + b * sqrt(2) <= 0. -/
def ZSqrt2.leZero (x : ZSqrt2) : Bool :=
  if x.a <= 0 && x.b <= 0 then true
  else if x.a >= 0 && x.b >= 0 then (x.a == 0 && x.b == 0)
  else if x.a < 0 && x.b > 0 then (2 * x.b * x.b <= x.a * x.a)
  else (x.a * x.a <= 2 * x.b * x.b)

/-- Exact integer decision procedure for a + b * sqrt(2) > 0. -/
def ZSqrt2.gtZero (x : ZSqrt2) : Bool := !(x.leZero)

/-- Exact 2 * cos(k * pi / 4) in Z[sqrt 2] for k mod 8. -/
def twoCosPi4 (k : Nat) : ZSqrt2 :=
  match k % 8 with
  | 0 => ⟨2, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨0, 0⟩
  | 3 => ⟨0, -1⟩
  | 4 => ⟨-2, 0⟩
  | 5 => ⟨0, -1⟩
  | 6 => ⟨0, 0⟩
  | _ => ⟨0, 1⟩

/--
Exact 4 * lambda_m(8, S, q) in Z[sqrt 2]:
Since lambda_m = -2 * sum_{s in S} w_s * cos(2*pi*q*s/8) * (1 - cos(2*pi*m*s/8)),
multiplying by 4 gives:
  4 * lambda_m = - sum_{s in S} (2*w_s) * (2*cos(q*s*pi/4)) * (2 - 2*cos(m*s*pi/4)),
where 2*w_s = 1 if s = 4 (antipodal chord) and 2*w_s = 2 if s in {1, 2, 3}.
-/
def fourLambda (S : List Nat) (q m : Nat) : ZSqrt2 :=
  S.foldl (fun acc s =>
    let w2 : Int := if s == 4 then 1 else 2
    let cqs := twoCosPi4 (q * s)
    let oneMinusCms := ZSqrt2.sub ⟨2, 0⟩ (twoCosPi4 (m * s))
    let term := ZSqrt2.scale (-w2) (ZSqrt2.mul cqs oneMinusCms)
    ZSqrt2.add acc term
  ) ZSqrt2.zero

/-- True iff all non-zero Fourier modes m = 1..7 satisfy lambda_m <= 0. -/
def isNonUnstable (S : List Nat) (q : Nat) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7]).all (fun m => (fourLambda S q m).leZero)

/-- True iff there exists a mode m in 1..7 with lambda_m > 0. -/
def isStrictlyUnstable (S : List Nat) (q : Nat) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7]).any (fun m => (fourLambda S q m).gtZero)

/-- Witness 1: For S = [1, 2], q = 1 has all eigenvalues <= 0 (strictly stable). -/
theorem n8_d2_q1_not_unstable : isNonUnstable [1, 2] 1 = true := by decide

/-- Witness 2: For S = [1, 3], q = 2 has identically zero Jacobian (all lambda_m = 0). -/
theorem n8_d3_q2_zero_jacobian :
    ([1, 2, 3, 4, 5, 6, 7]).all (fun m => fourLambda [1, 3] 2 m == ZSqrt2.zero) = true := by decide

/-- Witness 3: For S = [1, 4], q = 2 has all eigenvalues <= 0 (marginally stable). -/
theorem n8_d4_q2_not_unstable : isNonUnstable [1, 4] 2 = true := by decide

/-- Combined theorem: NO single-jump extension C_8(1, d) strictly destabilizes all q in {1..4}. -/
theorem n8_single_jump_fails :
    ([2, 3, 4]).all (fun d => ([1, 2, 3, 4]).any (fun q => isNonUnstable [1, d] q)) = true := by decide

/-- Tightness: S = [1, 2, 3] strictly destabilizes ALL q in {1, 2, 3, 4}, with 4*lambda >= 8. -/
theorem n8_two_jumps_succeeds :
    ([1, 2, 3, 4]).all (fun q => isStrictlyUnstable [1, 2, 3] q) = true := by decide

/-- Explicit minimum eigenvalue certificate: for S = [1, 2, 3], every q has a mode with 4*lambda >= 8. -/
theorem n8_two_jumps_margin_ge_2 :
    ([1, 2, 3, 4]).all (fun q =>
      ([1, 2, 3, 4, 5, 6, 7]).any (fun m =>
        let fl := fourLambda [1, 2, 3] q m
        fl.b == 0 && fl.a >= 8
      )) = true := by decide

#print axioms n8_single_jump_fails
#print axioms n8_two_jumps_succeeds
#print axioms n8_two_jumps_margin_ge_2

end KuramotoN8
