/-!
# Erdos Problem #954: Rosen Sequence Zero-Excess Pinning, Record Excess Witnesses & K=13 Exact Soundness (Pure-Init Lean 4.36.0)

Package: SAAT-keremp309-202612010050 (KONU-4-ONCU-ARGE-VITRIN)
Zero imports, zero sorryAx, zero set_option, zero warnings under
`lean --trust=0 -DwarningAsError=true`.
-/

namespace Erdos954ZeroExcessSoundness

def countLeInPrefix : List Nat -> Nat -> Nat -> Nat
  | [], _, _ => 0
  | x :: xs, aj, n =>
    (if x + aj <= n then 1 else 0) + countLeInPrefix xs aj n

def pairCountWalk : List Nat -> List Nat -> Nat -> Nat
  | _, [], _ => 0
  | pref, aj :: rest, n =>
    let pref' := aj :: pref
    countLeInPrefix pref' aj n + pairCountWalk pref' rest n

def pairCountFast (a : List Nat) (n : Nat) : Nat :=
  match a with
  | [] => 0
  | a0 :: rest => pairCountWalk [a0] rest n

def nextRosenFast (a : List Nat) (startN fuel : Nat) : Nat :=
  match fuel with
  | 0 => startN
  | fuel' + 1 =>
    if pairCountFast a startN < startN then startN
    else nextRosenFast a (startN + 1) fuel'

def rosenFast : Nat -> List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | k + 1 =>
    let prev := rosenFast k
    let lastVal := prev.getLastD 1
    let nextVal := nextRosenFast prev (lastVal + 1) 20
    prev ++ [nextVal]

def rosen13 : List Nat :=
  [0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53, 61, 75]

def rosenDiffs13 : List Nat :=
  [1, 2, 2, 4, 4, 4, 7, 7, 7, 7, 8, 8, 14]

def firstDiffs : List Nat -> List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => (y - x) :: firstDiffs (y :: rest)

def solutionCountAt (a : List Nat) (x : Nat) : Nat := pairCountFast a x

def excessAt (a : List Nat) (x : Nat) : Nat := solutionCountAt a x - x

def checkLowerRange (a : List Nat) : Nat -> Bool
  | 0 => decide (0 <= solutionCountAt a 0)
  | x + 1 => decide (x + 1 <= solutionCountAt a (x + 1)) && checkLowerRange a x

def maxExcessBetween (a : List Nat) (lo count acc : Nat) : Nat :=
  match count with
  | 0 => acc
  | c + 1 =>
    let e := excessAt a lo
    let acc' := if acc < e then e else acc
    maxExcessBetween a (lo + 1) c acc'

def intervalMaxList (a : List Nat) : List Nat -> List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => maxExcessBetween a x (y - x) 0 :: intervalMaxList a (y :: rest)

theorem T01_rosenFast_13_eq :
    rosenFast 13 = rosen13 := by
  decide

theorem T02_rosenDiffs_13_eq :
    firstDiffs rosen13 = rosenDiffs13 := by
  decide

theorem T03_universal_lower_bound_to_75 :
    checkLowerRange rosen13 75 = true := by
  decide

theorem T04_zero_excess_pinning_at_all_rosen_terms_0_13 :
    rosen13.all (fun ak => decide (solutionCountAt rosen13 ak = ak)) = true := by
  decide

theorem T05_interval_max_excess_0_12 :
    intervalMaxList rosen13 rosen13 =
      [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 2, 2, 4] := by
  decide

theorem T06_record_excess_witnesses_6_18_62 :
    excessAt rosen13 0 = 0 ∧
    excessAt rosen13 6 = 1 ∧
    excessAt rosen13 18 = 2 ∧
    excessAt rosen13 62 = 4 := by
  decide

theorem T07_step_pinning_identity (p_prev p_curr ak : Nat)
    (h_prev_lt : p_prev < ak)
    (h_step : p_curr = p_prev + 1)
    (h_lower : ak <= p_curr) : p_curr = ak := by
  omega

theorem T08_excess_zero_at_pinned_term (sol_ak ak : Nat)
    (h_pin : sol_ak = ak) : sol_ak - ak = 0 := by
  omega

#print axioms T01_rosenFast_13_eq
#print axioms T02_rosenDiffs_13_eq
#print axioms T03_universal_lower_bound_to_75
#print axioms T04_zero_excess_pinning_at_all_rosen_terms_0_13
#print axioms T05_interval_max_excess_0_12
#print axioms T06_record_excess_witnesses_6_18_62
#print axioms T07_step_pinning_identity
#print axioms T08_excess_zero_at_pinned_term

end Erdos954ZeroExcessSoundness
