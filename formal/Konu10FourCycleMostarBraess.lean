/-
  Konu10FourCycleMostarBraess.lean
  Pure-Init Lean 4.36.0 formalization (omega only, 0 decide, 0 sorry)
  Mostar-Braess paradox for 4-cycles (L = 4) formed by adding a chord
  between distance-3 vertices of a tree T with branch sizes a, b, c, d >= 1.
-/

namespace Konu10FourCycleMostarBraess

/-- Absolute difference of two integers as a natural number. -/
def iabs (x y : Int) : Nat := Int.natAbs (x - y)

/-- Contribution of the 3 path edges in the original tree T. -/
def pathMo (a b c d : Nat) : Nat :=
  iabs (b + c + d) a + iabs (a + b) (c + d) + iabs (a + b + c) d

/-- Contribution of the 4 cycle edges in T + e (after adding chord v0-v3). -/
def cycleMo (a b c d : Nat) : Nat :=
  2 * iabs (a + d) (b + c) + 2 * iabs (a + b) (c + d)

/-- Exact Mostar gain Delta = Mo(T + e) - Mo(T) given outer edges contribution `outer`. -/
def totalMoTree (outer a b c d : Nat) : Nat := outer + pathMo a b c d
def totalMoCycle (outer a b c d : Nat) : Nat := outer + cycleMo a b c d

def deltaMo (a b c d : Nat) : Int :=
  (cycleMo a b c d : Int) - (pathMo a b c d : Int)

/-- 1. Outer (bridge) edges cancel identically in the Mostar difference. -/
theorem four_cycle_outer_edges_identity (outer a b c d : Nat) :
    (totalMoCycle outer a b c d : Int) - (totalMoTree outer a b c d : Int) =
      deltaMo a b c d := by
  unfold totalMoCycle totalMoTree deltaMo
  omega

/-- 2. Exact necessary and sufficient condition for a 4-cycle Mostar-Braess increase. -/
theorem four_cycle_mostar_braess_iff (a b c d : Nat) :
    cycleMo a b c d > pathMo a b c d ↔
      2 * iabs (a + d) (b + c) + iabs (a + b) (c + d) >
        iabs (b + c + d) a + iabs (a + b + c) d := by
  unfold cycleMo pathMo iabs
  omega

/-- 3. Closed-form exact gain formula for Delta = Mo(T + e) - Mo(T). -/
theorem four_cycle_mostar_braess_exact_gain (a b c d : Nat) :
    deltaMo a b c d =
      2 * (iabs (a + d) (b + c) : Int) + (iabs (a + b) (c + d) : Int) -
        (iabs (b + c + d) a : Int) - (iabs (a + b + c) d : Int) := by
  unfold deltaMo cycleMo pathMo iabs
  omega

/-- 4. The 4-cycle edge contribution in T + e is always even. -/
theorem four_cycle_mostar_always_even (a b c d : Nat) :
    cycleMo a b c d % 2 = 0 := by
  unfold cycleMo
  omega

/-- 5. The parity of the Mostar gain Delta equals the parity of the tree order n = a+b+c+d. -/
theorem four_cycle_delta_parity_eq_order (a b c d : Nat) :
    deltaMo a b c d % 2 = ((a + b + c + d : Nat) : Int) % 2 := by
  unfold deltaMo cycleMo pathMo iabs
  omega

/-- 6. Whenever the tree order n = a+b+c+d is even, the 4-cycle Mostar gain Delta is even. -/
theorem four_cycle_even_order_gain_always_even (a b c d : Nat)
    (heven : (a + b + c + d) % 2 = 0) :
    deltaMo a b c d % 2 = 0 := by
  unfold deltaMo cycleMo pathMo iabs
  omega

/-- 7. Explicit odd positive gain witness at n = 7: (a,b,c,d) = (4,1,1,1) gives Delta = +3. -/
theorem four_cycle_odd_gain_witness_n7 :
    4 + 1 + 1 + 1 = 7 ∧ deltaMo 4 1 1 1 = 3 ∧ deltaMo 4 1 1 1 % 2 = 1 := by
  unfold deltaMo cycleMo pathMo iabs
  omega

/-- 8. At minimal order n = 6, (3,1,1,1) and its reversal (1,1,1,3) are the unique Mostar-Braess witnesses (Delta = +2). -/
theorem four_cycle_minimal_n6_unique (a b c d : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1)
    (hn : a + b + c + d = 6) :
    deltaMo a b c d > 0 ↔ (a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 3) := by
  unfold deltaMo cycleMo pathMo iabs
  omega

/-- 9. In the interior-heavy regime (b + c >= a + d), Mostar-Braess is impossible for n <= 8. -/
theorem four_cycle_interior_impossible_le_eight (a b c d : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1)
    (hint : b + c ≥ a + d) (hn : a + b + c + d ≤ 8) :
    deltaMo a b c d ≤ 0 := by
  unfold deltaMo cycleMo pathMo iabs
  omega

/-- 10. Minimal interior-heavy Mostar-Braess witness at n = 9: (1,6,1,1) gives Delta = +1. -/
theorem four_cycle_interior_witness_n9 :
    1 + 6 + 1 + 1 = 9 ∧ 6 + 1 ≥ 1 + 1 ∧ deltaMo 1 6 1 1 = 1 := by
  unfold deltaMo cycleMo pathMo iabs
  omega

end Konu10FourCycleMostarBraess
