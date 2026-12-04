/-
  Module: Formal.Konu12DyadicTorsionRecurrenceVerify
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
  Context: PAKET-OEIS-DYADIC-TORSION-VERIFY-20261206 / Carbon Independent Referee Verification
  Scope Declaration:
  1) Universal algebraic theorems (arbitrary Int parameters, proved by omega, zero sorry):
     - `a2_order3_linear_recurrence_universal`:
       2*A_2(n+3) = 3*(2*A_2(n+2)) + 1*(2*A_2(n+1)) - 3*(2*A_2(n)).
     - `a3_order4_linear_recurrence_universal`:
       2*A_3(n+4) = 10*(2*A_3(n+3)) - 20*(2*A_3(n+2)) - 10*(2*A_3(n+1)) + 21*(2*A_3(n)).
     - `a4_order5_linear_recurrence_universal`:
       2*A_4(n+5) = 25*(2*A_4(n+4)) - 170*(2*A_4(n+3)) + 290*(2*A_4(n+2))
                    + 171*(2*A_4(n+1)) - 315*(2*A_4(n)).
  2) Finite evaluations (explicitly separated, proved by rfl):
     - `a3_n1_to_n10_eval`: Evaluates A_3(1..10) = [0, 21, 156, 1161, 8280, 58461, 410676, 2879121, 20166960, 141208101].
     - `a4_n1_to_n10_eval`: Evaluates A_4(1..10) = [0, 85, 1500, 24073, 371160, 5636125, 85016820, 1278559633, 19201493040, 288183928165].
-/

set_option autoImplicit false

namespace Konu12DyadicTorsionRecurrenceVerify

def A3Closed (n : Nat) : Nat :=
  if n % 2 = 0 then (7 ^ n + 2 - 3 ^ n) / 2 else (7 ^ n - 3 ^ n - 4) / 2

def A4Closed (n : Nat) : Nat :=
  if n % 2 = 0 then (15 ^ n + 3 - 7 ^ n - 3 ^ n) / 2 else (15 ^ n - 7 ^ n - 3 ^ n - 5) / 2

theorem a2_order3_linear_recurrence_universal (p3 eps : Int) :
    (27 * p3 - 1 - 2 * eps) =
      3 * (9 * p3 - 1 + 2 * eps)
      + 1 * (3 * p3 - 1 - 2 * eps)
      - 3 * (p3 - 1 + 2 * eps) := by
  omega

theorem a3_order4_linear_recurrence_universal (p7 p3 eps : Int) :
    (2401 * p7 - 81 * p3 - 1 + 3 * eps) =
      10 * (343 * p7 - 27 * p3 - 1 - 3 * eps)
      - 20 * (49 * p7 - 9 * p3 - 1 + 3 * eps)
      - 10 * (7 * p7 - 3 * p3 - 1 - 3 * eps)
      + 21 * (p7 - p3 - 1 + 3 * eps) := by
  omega

theorem a4_order5_linear_recurrence_universal (p15 p7 p3 eps : Int) :
    (759375 * p15 - 16807 * p7 - 243 * p3 - 1 - 4 * eps) =
      25 * (50625 * p15 - 2401 * p7 - 81 * p3 - 1 + 4 * eps)
      - 170 * (3375 * p15 - 343 * p7 - 27 * p3 - 1 - 4 * eps)
      + 290 * (225 * p15 - 49 * p7 - 9 * p3 - 1 + 4 * eps)
      + 171 * (15 * p15 - 7 * p7 - 3 * p3 - 1 - 4 * eps)
      - 315 * (p15 - p7 - p3 - 1 + 4 * eps) := by
  omega

theorem a3_n1_to_n10_eval :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map A3Closed =
      [0, 21, 156, 1161, 8280, 58461, 410676, 2879121, 20166960, 141208101] := rfl

theorem a4_n1_to_n10_eval :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map A4Closed =
      [0, 85, 1500, 24073, 371160, 5636125, 85016820, 1278559633, 19201493040, 288183928165] := rfl

#print axioms a2_order3_linear_recurrence_universal
#print axioms a3_order4_linear_recurrence_universal
#print axioms a4_order5_linear_recurrence_universal
#print axioms a3_n1_to_n10_eval
#print axioms a4_n1_to_n10_eval

end Konu12DyadicTorsionRecurrenceVerify
