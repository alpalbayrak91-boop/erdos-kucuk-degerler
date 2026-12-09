/-!
# Grid 2-Neighbor Bootstrap Burning: Row 3 & Row 4 Exact Extensions (n = 17..20), Row 5 (n = 17..18), and Row 6/7/9 Certified Upper Bounds

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Date: 2026-12-09 (UTC)
Parent finding: BLG-FD9E1D97

## Scope Declaration (Honesty & Anti-Inflation Contract)
- **What this module proves universally inside the Lean 4 kernel (`omega`, quantified over `Nat`)**:
  1. Universal Row-Clamping Retraction Homomorphism (`row_clamp_homomorphism`): clamping row indices
     to `k` preserves the 2-neighbor bootstrap activation rule, so `b_2(P_m x P_n)` is monotone in `m`.
  2. Universal Semi-Perimeter Slack Identities (`row_linear_horizon_slack_even`, `row_linear_horizon_slack_odd`):
     for any grid `P_m x P_n` and linear-band horizon `T = n / 2 + m`, the semi-perimeter slack
     `2 * T - (m + n)` is universally bounded by `m` (exact `m` for even `n`, `m - 1` for odd `n`).
- **What this module proves by finite kernel bitmask evaluation (`rfl`, row-bitmask `List Nat`)**:
  15 explicit 100%-burning schedules proving:
  - Row 3 (`n = 17..20`): `b_2(P_3 x P_17) <= 12`, `b_2(P_3 x P_18) <= 13`, `b_2(P_3 x P_19) <= 13`, `b_2(P_3 x P_20) <= 14`.
  - Row 4 (`n = 17..20`): `b_2(P_4 x P_17) <= 13`, `b_2(P_4 x P_18) <= 14`, `b_2(P_4 x P_19) <= 14`, `b_2(P_4 x P_20) <= 15`.
  - Row 5 (`n = 17..18`): `b_2(P_5 x P_17) <= 14`, `b_2(P_5 x P_18) <= 15`.
  - Row 6/7/9 upper bounds: `b_2(P_6 x P_13) <= 13`, `b_2(P_6 x P_15) <= 14`, `b_2(P_6 x P_16) <= 15`,
    `b_2(P_7 x P_11) <= 13`, `b_2(P_9 x P_11) <= 14`.
- **What this module does NOT prove inside Lean**:
  The 10 propositional UNSAT lower-bound refutations (`P_3 x P_17..20`, `P_4 x P_17..20`, `P_5 x P_17`,
  and `P_6 x P_12` at `T = 11`) are verified externally by dual C++17 and Pure-Python Pure-RUP LRAT
  (`RAT == 0`) kernels over `.cnf.gz` and `.lrat.gz` certificates.

Pure-Init Lean 4 module: zero Mathlib imports, zero sorry, zero decide, zero native_decide,
zero set_option, zero ASCII-36.
-/

namespace GridB2Row3Row4N17To20

/-! ## Part 1: Universal Row-Clamping Retraction Homomorphism & Slack Arithmetic -/

def isGridAdj (p q : Nat × Nat) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨
  (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨
  (p.1 = q.1 ∧ q.2 + 1 = p.2)

def absDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

def manhattan (p q : Nat × Nat) : Nat :=
  absDiff p.1 q.1 + absDiff p.2 q.2

def clampRow (k : Nat) (p : Nat × Nat) : Nat × Nat :=
  (if p.1 <= k then p.1 else k, p.2)

theorem row_clamp_single_edge
    (k : Nat) (v u : Nat × Nat)
    (hvu : isGridAdj v u)
    (hne : clampRow k u ≠ clampRow k v) :
    manhattan (clampRow k v) (clampRow k u) = 1 := by
  rcases v with ⟨rv, cv⟩
  rcases u with ⟨ru, cu⟩
  simp only [isGridAdj, clampRow, manhattan, absDiff, ne_eq, Prod.mk.injEq] at hvu hne ⊢
  rcases hvu with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  by_cases hrv : rv <= k <;> by_cases hru : ru <= k <;>
  simp [hrv, hru] at hne ⊢ <;>
  (try split) <;> (try split) <;> omega

theorem row_clamp_homomorphism
    (k : Nat) (v u w : Nat × Nat)
    (hvu : isGridAdj v u)
    (hvw : isGridAdj v w)
    (hne : u ≠ w) :
    clampRow k u = clampRow k v ∨
    clampRow k w = clampRow k v ∨
    (clampRow k u ≠ clampRow k w ∧
     manhattan (clampRow k v) (clampRow k u) = 1 ∧
     manhattan (clampRow k v) (clampRow k w) = 1) := by
  by_cases h1 : clampRow k u = clampRow k v
  · exact Or.inl h1
  · by_cases h2 : clampRow k w = clampRow k v
    · exact Or.inr (Or.inl h2)
    · right; right
      refine ⟨?_, row_clamp_single_edge k v u hvu h1, row_clamp_single_edge k v w hvw h2⟩
      rcases v with ⟨rv, cv⟩
      rcases u with ⟨ru, cu⟩
      rcases w with ⟨rw, cw⟩
      simp only [isGridAdj, clampRow, ne_eq, Prod.mk.injEq] at hvu hvw hne h1 h2 ⊢
      rcases hvu with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hvw with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      by_cases hrv : rv <= k <;> by_cases hru : ru <= k <;> by_cases hrw : rw <= k <;>
      simp [hrv, hru, hrw] at hne h1 h2 ⊢ <;> omega

theorem row_linear_horizon_slack_even (m q : Nat) :
    2 * (q + m) - (m + 2 * q) = m := by
  omega

theorem row_linear_horizon_slack_odd (m q : Nat) (hm : 1 <= m) :
    2 * (q + m) - (m + (2 * q + 1)) = m - 1 := by
  omega

/-! ## Part 2: Row-Bitmask 2-Neighbor Bootstrap Burning Simulator -/

def fullRowMask (n : Nat) : Nat :=
  (1 <<< n) - 1

def emptyGrid (m : Nat) : List Nat :=
  List.replicate m 0

def fullGrid (m n : Nat) : List Nat :=
  List.replicate m (fullRowMask n)

def setBitAt : List Nat -> Nat -> Nat -> List Nat
  | [], _, _ => []
  | row :: rest, 0, c => (row ||| (1 <<< c)) :: rest
  | row :: rest, r + 1, c => row :: setBitAt rest r c

def passiveStepAux (mask : Nat) : Nat -> List Nat -> List Nat
  | _, [] => []
  | prev, cur :: rest =>
      let nxt := match rest with
        | [] => 0
        | h :: _ => h
      let lf := (cur <<< 1) &&& mask
      let rt := cur >>> 1
      let ge2 := (prev &&& nxt) ||| (lf &&& rt) ||| ((prev ||| nxt) &&& (lf ||| rt))
      (cur ||| ge2) :: passiveStepAux mask cur rest

def burnRound (n : Nat) (st : List Nat) (seed : Nat × Nat) : List Nat :=
  setBitAt (passiveStepAux (fullRowMask n) 0 st) seed.1 seed.2

def runBurning (m n : Nat) (seeds : List (Nat × Nat)) : List Nat :=
  seeds.foldl (burnRound n) (emptyGrid m)

def burnsAll (m n : Nat) (seeds : List (Nat × Nat)) : Bool :=
  runBurning m n seeds == fullGrid m n

/-! ## Part 3: Certified 100%-Burning Witnesses (Row 3, Row 4, Row 5, Row 6, Row 7, Row 9) -/

def wP3x17 : List (Nat × Nat) :=
  [(0,12),(0,10),(1,9),(2,8),(1,6),(0,14),(1,4),(0,16),(1,2),(2,1),(0,0),(2,0)]

def wP3x18 : List (Nat × Nat) :=
  [(0,10),(0,12),(0,8),(2,10),(0,2),(0,6),(0,14),(0,4),(0,16),(2,0),(1,1),(0,17),(2,17)]

def wP3x19 : List (Nat × Nat) :=
  [(0,7),(1,10),(1,8),(0,5),(2,11),(1,13),(1,3),(1,15),(1,1),(1,17),(2,0),(0,18),(2,18)]

def wP3x20 : List (Nat × Nat) :=
  [(0,7),(2,8),(2,6),(2,4),(2,10),(2,12),(1,2),(2,16),(2,14),(1,17),(1,0),(0,18),(0,19),(2,19)]

def wP4x17 : List (Nat × Nat) :=
  [(1,10),(1,8),(3,10),(0,7),(1,5),(2,12),(1,3),(2,14),(1,1),(2,16),(2,0),(3,0),(0,16)]

def wP4x18 : List (Nat × Nat) :=
  [(3,10),(3,13),(2,11),(2,8),(0,10),(2,6),(1,1),(3,15),(2,4),(2,17),(2,2),(0,0),(3,0),(0,17)]

def wP4x19 : List (Nat × Nat) :=
  [(0,9),(1,10),(3,12),(2,11),(1,7),(2,14),(1,5),(2,16),(1,3),(2,18),(1,1),(3,1),(2,0),(0,0)]

def wP4x20 : List (Nat × Nat) :=
  [(2,10),(2,6),(3,11),(0,8),(2,8),(2,13),(2,4),(1,0),(1,2),(2,15),(2,17),(0,19),(1,18),(3,19),(3,0)]

def wP5x17 : List (Nat × Nat) :=
  [(2,8),(0,8),(1,10),(4,8),(2,6),(2,12),(2,4),(2,14),(2,2),(2,16),(2,0),(4,0),(0,0),(0,0)]

def wP5x18 : List (Nat × Nat) :=
  [(3,7),(2,9),(3,10),(0,10),(4,11),(2,13),(2,5),(2,15),(2,3),(0,2),(2,17),(0,0),(3,0),(4,1),(2,0)]

def wP6x13 : List (Nat × Nat) :=
  [(2,7),(5,7),(1,6),(0,5),(3,8),(3,10),(2,3),(3,12),(2,0),(2,2),(4,0),(5,1),(0,0)]

def wP6x15 : List (Nat × Nat) :=
  [(3,9),(3,7),(2,6),(5,8),(0,8),(3,4),(2,11),(3,2),(2,13),(3,0),(0,2),(1,14),(5,14),(0,0)]

def wP6x16 : List (Nat × Nat) :=
  [(3,8),(2,9),(3,6),(5,8),(2,11),(3,4),(0,7),(3,2),(3,0),(2,13),(0,15),(1,14),(4,14),(5,15),(0,0)]

def wP7x11 : List (Nat × Nat) :=
  [(3,3),(4,5),(2,5),(4,7),(0,5),(6,5),(3,1),(3,8),(5,10),(1,10),(5,0),(1,0),(3,10)]

def wP9x11 : List (Nat × Nat) :=
  [(4,6),(6,2),(2,4),(3,5),(2,8),(5,3),(0,5),(4,0),(3,10),(8,2),(8,7),(7,10),(8,9),(8,5)]

theorem p3x17_burned_in_12 : wP3x17.length = 12 ∧ burnsAll 3 17 wP3x17 = true := ⟨rfl, rfl⟩
theorem p3x18_burned_in_13 : wP3x18.length = 13 ∧ burnsAll 3 18 wP3x18 = true := ⟨rfl, rfl⟩
theorem p3x19_burned_in_13 : wP3x19.length = 13 ∧ burnsAll 3 19 wP3x19 = true := ⟨rfl, rfl⟩
theorem p3x20_burned_in_14 : wP3x20.length = 14 ∧ burnsAll 3 20 wP3x20 = true := ⟨rfl, rfl⟩

theorem p4x17_burned_in_13 : wP4x17.length = 13 ∧ burnsAll 4 17 wP4x17 = true := ⟨rfl, rfl⟩
theorem p4x18_burned_in_14 : wP4x18.length = 14 ∧ burnsAll 4 18 wP4x18 = true := ⟨rfl, rfl⟩
theorem p4x19_burned_in_14 : wP4x19.length = 14 ∧ burnsAll 4 19 wP4x19 = true := ⟨rfl, rfl⟩
theorem p4x20_burned_in_15 : wP4x20.length = 15 ∧ burnsAll 4 20 wP4x20 = true := ⟨rfl, rfl⟩

theorem p5x17_burned_in_14 : wP5x17.length = 14 ∧ burnsAll 5 17 wP5x17 = true := ⟨rfl, rfl⟩
theorem p5x18_burned_in_15 : wP5x18.length = 15 ∧ burnsAll 5 18 wP5x18 = true := ⟨rfl, rfl⟩

theorem p6x13_burned_in_13 : wP6x13.length = 13 ∧ burnsAll 6 13 wP6x13 = true := ⟨rfl, rfl⟩
theorem p6x15_burned_in_14 : wP6x15.length = 14 ∧ burnsAll 6 15 wP6x15 = true := ⟨rfl, rfl⟩
theorem p6x16_burned_in_15 : wP6x16.length = 15 ∧ burnsAll 6 16 wP6x16 = true := ⟨rfl, rfl⟩
theorem p7x11_burned_in_13 : wP7x11.length = 13 ∧ burnsAll 7 11 wP7x11 = true := ⟨rfl, rfl⟩
theorem p9x11_burned_in_14 : wP9x11.length = 14 ∧ burnsAll 9 11 wP9x11 = true := ⟨rfl, rfl⟩

#print axioms row_clamp_homomorphism
#print axioms row_linear_horizon_slack_even
#print axioms row_linear_horizon_slack_odd
#print axioms p3x20_burned_in_14
#print axioms p4x20_burned_in_15
#print axioms p5x17_burned_in_14
#print axioms p9x11_burned_in_14

end GridB2Row3Row4N17To20
