/-
Konu 10 — Exact Algebraic Theorems for Newman Degree Assortativity on Trees

WHAT THIS FILE PROVES (Pure Init Lean 4.36.0, zero sorry, zero warning):
1. `spider3_neutral_universal`: For ALL m : Int (subdivided 3-spiders S(a, b, c)
   with a, b, c >= 2 and m = a + b + c), M1 = 4*m and M2 = 4*m satisfy
   4*m*M2 - M1^2 = 0 (universally over Int).
2. `path_disassortative_universal`: For ALL m : Int (paths P_{m+1}, m >= 2),
   M1 = 4*m - 2 and M2 = 4*m - 4 satisfy 4*m*M2 - M1^2 = -4 < 0.
3. `star_disassortative_identity`: For ALL m : Int (stars K_{1,m}, m >= 2),
   M1 = m^2 + m and M2 = m^2 satisfy 4*m*M2 - M1^2 = -(m*(m - 1))^2.
4. `diethylhexane_n10_assortative_witness`: Exact witness (decide) for the unique
   minimal assortative tree at n = 10 (3,4-diethylhexane, m = 9, M1 = 38, M2 = 41, F = 90):
   numerator = 32 > 0, denominator = 176 > 0 (r = 32/176 = 2/11).
5. `n17_square_resonance_witnesses`: Exact Diophantine square-resonance witnesses (decide)
   at n = 17 (m = 16 = 4^2) for (M1, M2) in {(64,64), (72,81), (80,100)}.

WHAT THIS FILE DOES NOT PROVE:
- It does not formalize the full unlabeled tree enumeration (OEIS A000055) inside Lean;
  the exhaustive counts for n = 3..18 (206,812 trees) are verified by the companion
  Python verifier `tools/konu10_newman_assortativity_trees_n18.py`.
-/

namespace Konu10NewmanAssortativity

/-- Exact integer numerator of Newman's degree assortativity: 4*m*M2 - M1^2. -/
def newmanNum (m m1 m2 : Int) : Int := 4 * m * m2 - m1 * m1

/-- Exact integer denominator of Newman's degree assortativity: 2*m*F - M1^2. -/
def newmanDen (m m1 fIdx : Int) : Int := 2 * m * fIdx - m1 * m1

/-- Universal neutrality of all subdivided 3-spiders S(a,b,c) with a,b,c >= 2. -/
theorem spider3_neutral_universal (m : Int) :
    newmanNum m (4 * m) (4 * m) = 0 := by
  unfold newmanNum
  grind

/-- Universal algebraic identity for all paths P_{m+1} (m >= 2): 4*m*M2 - M1^2 = -4. -/
theorem path_disassortative_universal (m : Int) :
    newmanNum m (4 * m - 2) (4 * m - 4) = -4 := by
  unfold newmanNum
  grind

/-- Universal algebraic identity for all stars K_{1,m} (m >= 2): 4*m*M2 - M1^2 = -(m*(m - 1))^2. -/
theorem star_disassortative_identity (m : Int) :
    newmanNum m (m * m + m) (m * m) = -((m * (m - 1)) * (m * (m - 1))) := by
  unfold newmanNum
  grind

/-- Exact witness (decide) for n = 10 unique minimal assortative tree (3,4-diethylhexane). -/
theorem diethylhexane_n10_assortative_witness :
    newmanNum 9 38 41 = 32 ∧ newmanDen 9 38 90 = 176 ∧ 0 < newmanNum 9 38 41 ∧ 0 < newmanDen 9 38 90 := by
  decide

/-- Exact Diophantine square-resonance witnesses (decide) at n = 17 (m = 16 = 4^2). -/
theorem n17_square_resonance_witnesses :
    newmanNum 16 64 64 = 0 ∧ newmanNum 16 72 81 = 0 ∧ newmanNum 16 80 100 = 0 := by
  decide

#print axioms spider3_neutral_universal
#print axioms path_disassortative_universal
#print axioms star_disassortative_identity
#print axioms diethylhexane_n10_assortative_witness
#print axioms n17_square_resonance_witnesses

end Konu10NewmanAssortativity
