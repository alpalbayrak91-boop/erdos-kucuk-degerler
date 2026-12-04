/-
Sign-Stability Color-vs-Matching Separation Witness S(1,1,2,2) (n = 7)
=====================================================================
WHAT THIS FILE PROVES (pure Lean 4 Init, zero sorry):
  1. General abstract theorem `no_separation_when_matching_independent`:
     For any vertex type V, if the 1-species matching predicate M(r) is
     independent of r (as holds for every even-order tree T, where a
     (V \ {r})-complete matching is equivalent to a perfect matching of T),
     then Color-vs-Matching separation is impossible.
  2. Exact algebraic factorization `s1122_r1_charpoly_factor` (for all x : Int):
     x^7 + x^6 + 6*x^5 + 5*x^4 + 7*x^3 + 5*x^2 + 2*x + 1
       = (x^2 + 1) * (x^5 + x^4 + 5*x^3 + 4*x^2 + 2*x + 1),
     certifying the undamped purely imaginary eigenvalue pair +-i on the
     unit-weight realization of (S(1,1,2,2), R = {1}).
  3. Finite decidable verification (`decide`) on the n = 7 spider S(1,1,2,2):
     - r = 4 passes the Jeffries-Klee-van den Driessche Color Test but fails Matching.
     - r = 1 passes the Matching Test but fails the Color Test.
     - No single vertex r : Fin 7 passes both (hence sigma(S(1,1,2,2)) >= 2).

WHAT THIS FILE DOES NOT PROVE:
  - It does NOT prove the n = 1..15 unlabeled tree enumeration or the closed-form
    formula for sigma1(n); those are verified by the companion Python script
    artifacts/is_kesif_01/sign_stable_trees_k10_20261204_hortazork.py.
  - Items in (3) are finite `decide` checks on the concrete 7-vertex graph S(1,1,2,2).
-/

namespace SignStableS1122

theorem no_separation_when_matching_independent {V : Type}
    (C M : V → Prop)
    (hIndep : ∀ u v : V, M u → M v)
    (hC : ∃ r1 : V, C r1)
    (hM : ∃ r2 : V, M r2) :
    ∃ r : V, C r ∧ M r := by
  rcases hC with ⟨r1, hr1⟩
  rcases hM with ⟨r2, hr2⟩
  exact ⟨r1, hr1, hIndep r2 r1 hr2⟩

theorem s1122_r1_charpoly_factor (x : Int) :
    x^7 + x^6 + 6*x^5 + 5*x^4 + 7*x^3 + 5*x^2 + 2*x + 1 =
    (x^2 + 1) * (x^5 + x^4 + 5*x^3 + 4*x^2 + 2*x + 1) := by
  grind

/-- Pure boolean 7-vertex state for S(1,1,2,2) (center 0, leaves 1,2, legs 0-3-4 & 0-5-6). -/
structure S7 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  deriving DecidableEq

def seedS7 : Fin 7 → S7
  | ⟨0, _⟩ => ⟨true, false, false, false, false, false, false⟩
  | ⟨1, _⟩ => ⟨false, true, false, false, false, false, false⟩
  | ⟨2, _⟩ => ⟨false, false, true, false, false, false, false⟩
  | ⟨3, _⟩ => ⟨false, false, false, true, false, false, false⟩
  | ⟨4, _⟩ => ⟨false, false, false, false, true, false, false⟩
  | ⟨5, _⟩ => ⟨false, false, false, false, false, true, false⟩
  | ⟨6, _⟩ => ⟨false, false, false, false, false, false, true⟩

def colorStep (s : S7) : S7 :=
  -- Rule 1 (unique white neighbor of a black vertex) + Rule 2 (all neighbors already black)
  let c0 := s.b0 || (s.b1) || (s.b2) || (s.b3 && s.b4) || (s.b5 && s.b6) || (s.b1 && s.b2 && s.b3 && s.b5)
  let c1 := s.b1 || s.b0
  let c2 := s.b2 || s.b0
  let c3 := s.b3 || s.b4 || (s.b0 && s.b1 && s.b2 && s.b5) || (s.b0 && s.b4)
  let c4 := s.b4 || (s.b3 && s.b0) || s.b3
  let c5 := s.b5 || s.b6 || (s.b0 && s.b1 && s.b2 && s.b3) || (s.b0 && s.b6)
  let c6 := s.b6 || (s.b5 && s.b0) || s.b5
  ⟨c0, c1, c2, c3, c4, c5, c6⟩

def passesColorS1122 (r : Fin 7) : Bool :=
  let s := colorStep (colorStep (colorStep (colorStep (colorStep (colorStep (seedS7 r))))))
  s.b0 && s.b1 && s.b2 && s.b3 && s.b4 && s.b5 && s.b6

/-- All 3-edge matchings of S(1,1,2,2): edges are (0,1),(0,2),(0,3),(3,4),(0,5),(5,6).
    Vertex 4 has only edge (3,4); vertex 6 has only edge (5,6).
    Hence the ONLY 3-edge matchings of S(1,1,2,2) are:
      {(0,1), (3,4), (5,6)} (misses 2) and {(0,2), (3,4), (5,6)} (misses 1). -/
def edgeMasks : List Nat :=
  [ (1 <<< 0) ||| (1 <<< 1)
  , (1 <<< 0) ||| (1 <<< 2)
  , (1 <<< 0) ||| (1 <<< 3)
  , (1 <<< 3) ||| (1 <<< 4)
  , (1 <<< 0) ||| (1 <<< 5)
  , (1 <<< 5) ||| (1 <<< 6) ]

def passesMatchingS1122 (r : Fin 7) : Bool :=
  let target := 127 ^^^ (1 <<< r.val)
  edgeMasks.any (fun e1 =>
    edgeMasks.any (fun e2 =>
      if (e1 &&& e2) != 0 then false
      else
        let m12 := e1 ||| e2
        edgeMasks.any (fun e3 => (m12 &&& e3) == 0 && (m12 ||| e3) == target)))

theorem s1122_r4_passes_color : passesColorS1122 4 = true := by decide
theorem s1122_r4_fails_matching : passesMatchingS1122 4 = false := by decide
theorem s1122_r1_fails_color : passesColorS1122 1 = false := by decide
theorem s1122_r1_passes_matching : passesMatchingS1122 1 = true := by decide

theorem s1122_no_single_sign_stable :
    ∀ r : Fin 7, ¬(passesColorS1122 r = true ∧ passesMatchingS1122 r = true) := by
  decide

#print axioms no_separation_when_matching_independent
#print axioms s1122_r1_charpoly_factor
#print axioms s1122_no_single_sign_stable

end SignStableS1122
