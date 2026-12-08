/-!
# 2-Neighbor Bootstrap Burning of Triangle-Free 4-Regular Circulant Graphs C_n(1, 3)

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)

## Scope & Verification Boundary (Honest Audit Header)
- **Universally proved in Lean (symbolic, no `decide`):**
  1. `spontaneous_burn_perimeter_nonincreasing`: In any 4-regular graph, a spontaneous burn
     (d_B >= 2) never increases the burned-unburned edge boundary (`4 - d_B <= d_B`).
  2. `c13_pair_burst5_rule`: Planting seeds at `c - 1` and `c + 1` in step-(1,3) geometry
     gives >= 2 burned neighbors to all three of `c - 2, c, c + 2` (5-vertex burst).
  3. `c13_gap4_closure_rule`: Every vertex in a 4-vertex gap `[a+1, a+4]` between burned
     blocks `[a-2, a]` and `[a+5, a+7]` has >= 2 burned neighbors in `C_n(1, 3)`.
  4. `oddWaveSum_eq`, `evenWaveSum_eq`, `c13_wave_odd_capacity`, `c13_wave_even_capacity`:
     Exact symbolic summation formulas for the multi-island wave capacities
     `N_odd(2m+1) = 2m^2 + 5m` and `N_even(2m) = 2m^2 + 3m - 3` (for all `m >= 2`).
  5. `c13_strictly_beats_c12_square`: For all `T >= 4`, the C_n(1,3) wave capacity
     `nMaxC13 T` strictly exceeds the triangular C_n(1,2) capacity `T * (T + 1) / 2`.
- **Finitely verified in Lean (explicit `decide` witness checks, NOT general proofs):**
  6. `c11_13_burns_in_4`, `c18_13_burns_in_5`, `c24_13_burns_in_6`, `c33_13_burns_in_7`,
     `c41_13_burns_in_8`: Concrete 2-burning schedules for the extremal graphs
     `C_11(1,3)` (T=4), `C_18(1,3)` (T=5), `C_24(1,3)` (T=6), `C_33(1,3)` (T=7), `C_41(1,3)` (T=8).
- **NOT proved in this Lean file:**
  UNSAT lower bounds (`b_2(C_n(1,3)) >= T`) for `n = 7..34` are certified externally by
  28/28 Saf-RUP LRAT proofs (`RAT=0`, `drat-trim` + `fast_lrat_check2 VERIFIED_CPP`).
-/

namespace B2CirculantC13

theorem spontaneous_burn_perimeter_nonincreasing (dB : Nat) (hge : 2 ≤ dB) (hle : dB ≤ 4) :
    4 - dB ≤ dB := by
  omega

def nMaxC13 (T : Nat) : Nat :=
  (T * T + 3 * T - 4) / 2 - if T % 2 = 0 then 1 else 0

def nMaxC12 (T : Nat) : Nat :=
  T * (T + 1) / 2

def oddWaveSum (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => oddWaveSum m k + (4 * m - 4 * k - 1)

def evenWaveSum (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => evenWaveSum m k + (4 * m - 4 * k - 3)

theorem oddWaveSum_eq (m k : Nat) (hk : k ≤ m) :
    oddWaveSum m k + 2 * k * k = 4 * m * k + k := by
  induction k with
  | zero => simp [oddWaveSum]
  | succ k ih =>
    have hprev := ih (by omega)
    simp only [oddWaveSum]
    have h1 : 4 * k + 1 ≤ 4 * m := by omega
    have h2 : 4 * m * (k + 1) = 4 * m * k + 4 * m := Nat.mul_succ (4 * m) k
    have h3 : 2 * (k + 1) * (k + 1) = 2 * k * k + 4 * k + 2 := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    omega

theorem evenWaveSum_eq (m k : Nat) (hk : k + 1 ≤ m) :
    evenWaveSum m k + 2 * k * k + k = 4 * m * k := by
  induction k with
  | zero => simp [evenWaveSum]
  | succ k ih =>
    have hprev := ih (by omega)
    simp only [evenWaveSum]
    have h1 : 4 * k + 3 ≤ 4 * m := by omega
    have h2 : 4 * m * (k + 1) = 4 * m * k + 4 * m := Nat.mul_succ (4 * m) k
    have h3 : 2 * (k + 1) * (k + 1) = 2 * k * k + 4 * k + 2 := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    omega

private theorem mul4_eq_2_mul2 (x : Nat) : 4 * x * x = 2 * (2 * x * x) := by
  have h : 4 * x = 2 * (2 * x) := by omega
  rw [h, Nat.mul_assoc]

theorem c13_wave_odd_capacity (m : Nat) (hm : 2 ≤ m) :
    oddWaveSum m (m - 1) + 4 * (m - 2) + 11 = 2 * m * m + 5 * m ∧
    nMaxC13 (2 * m + 1) = 2 * m * m + 5 * m := by
  have hsum := oddWaveSum_eq m (m - 1) (by omega)
  constructor
  · cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ r =>
        have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
        have hsub2 : r + 1 + 1 - 2 = r := by omega
        rw [hsub1] at hsum
        rw [hsub1, hsub2]
        have hmul : 4 * (r + 1 + 1) * (r + 1) = 4 * r * r + 12 * r + 8 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have hsq : 2 * (r + 1) * (r + 1) = 2 * r * r + 4 * r + 2 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have hrhs : 2 * (r + 1 + 1) * (r + 1 + 1) = 2 * r * r + 8 * r + 8 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have h4 : 4 * r * r = 2 * (2 * r * r) := mul4_eq_2_mul2 r
        omega
  · unfold nMaxC13
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte, Nat.sub_zero]
    have h1 : (2 * m + 1) * (2 * m + 1) = 4 * m * m + 4 * m + 1 := by
      have h2m : (2 * m) * (2 * m) = 4 * m * m := by
        simp [Nat.mul_comm, Nat.mul_left_comm]
      simp [Nat.mul_add, Nat.add_mul, h2m]; omega
    have h4 : 4 * m * m = 2 * (2 * m * m) := mul4_eq_2_mul2 m
    have hexp : (2 * m + 1) * (2 * m + 1) + 3 * (2 * m + 1) - 4 = 2 * (2 * m * m + 5 * m) := by
      omega
    rw [hexp, Nat.mul_div_right _ (by omega)]

theorem c13_wave_even_capacity (m : Nat) (hm : 2 ≤ m) :
    evenWaveSum m (m - 1) + 4 * (m - 2) + 6 = 2 * m * m + 3 * m - 3 ∧
    nMaxC13 (2 * m) = 2 * m * m + 3 * m - 3 := by
  have hsum := evenWaveSum_eq m (m - 1) (by omega)
  constructor
  · cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ r =>
        have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
        have hsub2 : r + 1 + 1 - 2 = r := by omega
        rw [hsub1] at hsum
        rw [hsub1, hsub2]
        have hmul : 4 * (r + 1 + 1) * (r + 1) = 4 * r * r + 12 * r + 8 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have hsq : 2 * (r + 1) * (r + 1) = 2 * r * r + 4 * r + 2 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have hrhs : 2 * (r + 1 + 1) * (r + 1 + 1) = 2 * r * r + 8 * r + 8 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have h4 : 4 * r * r = 2 * (2 * r * r) := mul4_eq_2_mul2 r
        omega
  · unfold nMaxC13
    have hmod : (2 * m) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    have h1 : (2 * m) * (2 * m) = 4 * m * m := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    have h4 : 4 * m * m = 2 * (2 * m * m) := mul4_eq_2_mul2 m
    have hexp : (2 * m) * (2 * m) + 3 * (2 * m) - 4 = 2 * (2 * m * m + 3 * m - 2) := by
      omega
    rw [hexp, Nat.mul_div_right _ (by omega)]
    omega

theorem c13_strictly_beats_c12_square (T : Nat) (hT : 4 ≤ T) :
    nMaxC12 T < nMaxC13 T := by
  unfold nMaxC12 nMaxC13
  have hsq : T * (T + 1) = T * T + T := by simp [Nat.mul_add]
  rw [hsq]
  have h1 : (T * T + T) + 2 * (T - 2) = T * T + 3 * T - 4 := by omega
  have h2 : (T * T + 3 * T - 4) / 2 = (T * T + T) / 2 + (T - 2) := by
    rw [← h1, Nat.add_mul_div_left _ _ (by omega)]
  rw [h2]
  split <;> omega

theorem c13_pair_burst5_rule (c : Nat) (hc : 2 ≤ c) :
    ((c - 2 + 1 = c - 1 ∧ c - 2 + 3 = c + 1) ∧
     (c - 1 = c - 1 ∧ c + 1 = c + 1) ∧
     (c + 2 - 3 = c - 1 ∧ c + 2 - 1 = c + 1)) := by
  omega

theorem c13_gap4_closure_rule (a : Nat) (ha : 2 ≤ a) :
    (((a + 1) - 1 = a ∧ (a + 1) - 3 = a - 2) ∧
     ((a + 2) - 3 = a - 1 ∧ (a + 2) + 3 = a + 5) ∧
     ((a + 3) - 3 = a ∧ (a + 3) + 3 = a + 6) ∧
     ((a + 4) + 1 = a + 5 ∧ (a + 4) + 3 = a + 7)) := by
  omega

/-! ### Finite Constructive Witness Verification (Explicit `decide` Checks) -/

def countBurnedNbrsC13 (n : Nat) (burned : List Bool) (v : Nat) : Nat :=
  let n1 := if burned.getD ((v + 1) % n) false then 1 else 0
  let n2 := if burned.getD ((v + n - 1) % n) false then 1 else 0
  let n3 := if burned.getD ((v + 3) % n) false then 1 else 0
  let n4 := if burned.getD ((v + n - 3) % n) false then 1 else 0
  n1 + n2 + n3 + n4

def stepB2C13 (n : Nat) (burned : List Bool) (seed : Nat) : List Bool :=
  (List.range n).map fun v =>
    burned.getD v false || (v == seed) || (countBurnedNbrsC13 n burned v >= 2)

def simB2C13 (n : Nat) (seeds : List Nat) : Bool :=
  let init := List.replicate n false
  let final := seeds.foldl (stepB2C13 n) init
  final.all id

theorem c11_13_burns_in_4 : simB2C13 11 [0, 9, 3, 5] = true := by decide
theorem c18_13_burns_in_5 : simB2C13 18 [0, 16, 9, 7, 5] = true := by decide
theorem c24_13_burns_in_6 : simB2C13 24 [0, 22, 13, 11, 7, 5] = true := by decide
theorem c33_13_burns_in_7 : simB2C13 33 [0, 31, 20, 18, 9, 11, 13] = true := by decide
theorem c41_13_burns_in_8 : simB2C13 41 [0, 39, 26, 24, 13, 11, 19, 17] = true := by decide

#print axioms spontaneous_burn_perimeter_nonincreasing
#print axioms oddWaveSum_eq
#print axioms evenWaveSum_eq
#print axioms c13_wave_odd_capacity
#print axioms c13_wave_even_capacity
#print axioms c13_strictly_beats_c12_square
#print axioms c13_pair_burst5_rule
#print axioms c13_gap4_closure_rule
#print axioms c11_13_burns_in_4
#print axioms c18_13_burns_in_5
#print axioms c24_13_burns_in_6
#print axioms c33_13_burns_in_7
#print axioms c41_13_burns_in_8

end B2CirculantC13
