/-!
# Generalized Petersen GP(n, 2) 2-Neighbor Bootstrap Burning Witnesses (n = 12..20)
# and Universal 3-Regular Perimeter-Loss Arithmetical Bounds
Pure-Init Lean 4 (zero Mathlib imports, zero sorry, zero set_option, zero custom axioms).
Note: Individual finite witness theorems use kernel `decide` on the explicit clean-room
2-neighbor bootstrap burning simulator; universal perimeter-loss lemmas use `omega`.
-/

namespace GPn2BootstrapBurning

def gp2Adj (n v : Nat) : List Nat :=
  if v < n then
    [(v + 1) % n, (v + n - 1) % n, n + v]
  else
    let i := v - n
    [i, n + (i + 2) % n, n + (i + n - 2) % n]

theorem gp2Adj_length (n v : Nat) : (gp2Adj n v).length = 3 := by
  unfold gp2Adj
  split <;> rfl

def isBurned (burned : List Nat) (v : Nat) : Bool :=
  burned.contains v

def burnsNow (n : Nat) (burned : List Nat) (seed v : Nat) : Bool :=
  if v == seed || isBurned burned v then true
  else
    let c := (gp2Adj n v).foldl (fun acc u => if isBurned burned u then acc + 1 else acc) 0
    c >= 2

def burnStep (n : Nat) (burned : List Nat) (seed : Nat) : List Nat :=
  (List.range (2 * n)).filter (burnsNow n burned seed)

def burnsAll (n : Nat) (seeds : List Nat) : Bool :=
  let final := seeds.foldl (burnStep n) []
  final.length == 2 * n

theorem perimeter_loss_identity (T n L : Nat) (h : 2 * n + 2 * L = 4 * T) :
    L = 2 * T - n := by
  omega

theorem cubic_universal_lower_bound (T n L : Nat)
    (h : 2 * n + 2 * L = 4 * T) (hL : L >= 3) :
    2 * T >= n + 3 := by
  omega

theorem gp_n2_odd_loss_budget (m : Nat) :
    2 * (m + 2) - (2 * m + 1) = 3 := by
  omega

theorem gp_n2_even_loss_budget (m : Nat) :
    2 * (m + 2) - (2 * m) = 4 := by
  omega

theorem gp12_2_upper_bound_9 :
    burnsAll 12 [0, 15, 5, 10, 18, 8, 2, 14, 23] = true := by decide

theorem gp13_2_upper_bound_9 :
    burnsAll 13 [13, 16, 2, 12, 19, 20, 10, 8, 22] = true := by decide

theorem gp14_2_upper_bound_10 :
    burnsAll 14 [14, 3, 5, 20, 15, 10, 23, 12, 8, 27] = true := by decide

theorem gp15_2_upper_bound_10 :
    burnsAll 15 [0, 17, 29, 3, 12, 5, 24, 23, 7, 9] = true := by decide

theorem gp16_2_upper_bound_11 :
    burnsAll 16 [16, 31, 13, 26, 11, 8, 6, 18, 19, 3, 1] = true := by decide

theorem gp17_2_upper_bound_11 :
    burnsAll 17 [17, 22, 23, 4, 8, 18, 10, 12, 14, 16, 32] = true := by decide

theorem gp18_2_upper_bound_12 :
    burnsAll 18 [0, 19, 30, 11, 16, 31, 4, 6, 26, 25, 20, 3] = true := by decide

theorem gp19_2_upper_bound_12 :
    burnsAll 19 [0, 28, 24, 6, 23, 20, 29, 17, 33, 13, 34, 30] = true := by decide

theorem gp20_2_upper_bound_13 :
    burnsAll 20 [0, 12, 15, 6, 27, 33, 39, 38, 23, 9, 24, 30, 30] = true := by decide

end GPn2BootstrapBurning
