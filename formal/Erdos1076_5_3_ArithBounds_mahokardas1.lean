/-
Erdos Problem 1076 / Brown-Erdos-Sos (5, 3) family:
Universal arithmetic upper bounds for (K4 - e, K3) edge-decomposition parameters.
Pure Lean 4 Init (omega; no Mathlib, no sorry, no decide).
Compiled in hub_sandbox_lean (job_id=e1076-5-3-arith-mahokardas1-20261214-r3, exit_code=0).
-/

namespace Erdos1076ArithBounds

theorem diamond_count_identity (E m D S u : Nat)
    (hEdge : 5 * D + 3 * S + u = E) (hTri : m = 2 * D + S) :
    3 * m + u = E + D := by omega

theorem combined_edge_bound (E m D S u : Nat)
    (hEdge : 5 * D + 3 * S + u = E) (hTri : m = 2 * D + S) :
    5 * m + 2 * u <= 2 * E := by omega

theorem n14_arith_bound (m D S u : Nat)
    (hEdge : 5 * D + 3 * S + u = 91) (hTri : m = 2 * D + S) (hMult : D <= 6 * u) :
    m <= 35 := by omega

theorem n15_arith_bound (m D S u : Nat)
    (hEdge : 5 * D + 3 * S + u = 105) (hTri : m = 2 * D + S) (hMult : D <= 6 * u) :
    m <= 40 := by omega

theorem n16_arith_bound (m D S u : Nat)
    (hEdge : 5 * D + 3 * S + u = 120) (hTri : m = 2 * D + S) (hMult : D <= 7 * u) :
    m <= 46 := by omega

theorem n17_arith_bound (m D S u : Nat)
    (hEdge : 5 * D + 3 * S + u = 136) (hTri : m = 2 * D + S) (hMult : D <= 7 * u) :
    m <= 52 := by omega

theorem n18_arith_bound (m D S u : Nat)
    (hEdge : 5 * D + 3 * S + u = 153) (hTri : m = 2 * D + S) (hMult : D <= 8 * u) :
    m <= 59 := by omega

end Erdos1076ArithBounds
