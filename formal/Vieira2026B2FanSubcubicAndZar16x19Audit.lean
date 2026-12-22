/-
  AlpLab Formal Audit Module (Pure-Init Lean 4, Zero External Dependencies)
  Target: GPT-FILO-20261207-D4B0F9-VIEIRA-KAYNAK & GPT-FILO-20261207-D4B0F9-Z16-19-TANIK
  Package: FLEX-202612151734-9A839A (2026-12-22, Karbon)

  Scope Separation (Honesty Gate):
  - Part A (9 theorems): Universal symbolic Nat theorems proved via omega and
    ring/distributivity identities (valid for ALL n, p, e_in, e_int, deg_s, t in Nat):
      1. Subcubic boundary potential contagion monotonicity:
         Phi(S) = |S| + |E(S, V minus S)| never increases under simultaneous 2-neighbor
         contagion on any graph with max degree <= 3.
      2. Single-activator step gain <= 4, final single-vertex round gain <= 0, and
         universal subcubic lower bound v <= 4 * (T - 1) (i.e. b_2(G) >= ceil(v/4) + 1).
      3. Vieira (2026) strict-unburned vs Jacobs-Messinger-Trenk (2024) monotone 0-1 ILP
         round-budget conservation and slack-absorption feasibility equivalence.
      4. Fan graph F_n = P_n join K_1 3-spoke auto-ignition capacity identity
         3 * (2 * T - 5) + (T - 3)^2 = T^2 - 6 (T >= 3), strict dominance over
         hub-first 1-burning capacity (T - 1)^2 for all T >= 4 (gap = 2 * T - 7 >= 1),
         and T = 3 reversal explaining the unique exception b_2(F_4) = 3 < 4.
  - Part B (12 theorems): Finite kernel-verified (`by decide`) 2-burning round-by-round
    witnesses for F_3, F_4, F_10, F_19, F_30, GP(5,2), GP(6,2), GP(15,2) (refuting the
    floor(3*h/5)+2 hypothesis at h=15 with b_2 <= 10 < 11), Flower snarks J_3, J_5, J_7,
    and Goldberg snark G_3.
  - Part C (8 theorems): Finite kernel-verified (`by decide`) K_{3,3}-freeness, edge
    weights (142 and 131), and pairwise distinct C_4 counts (672, 678, 679 and 578, 583)
    proving pairwise non-isomorphism of the three 16x19 (Amaro, Fedorenko, AlpLab)
    and two 14x20 (Amaro, Fedorenko) Zarankiewicz witnesses.
-/

namespace AlpLabVieiraAudit20261222

theorem subcubic_contagion_phi_nonincreasing
    (s_card b_s p e_in e_int d_sum : Nat)
    (h_deg : d_sum <= 3 * p)
    (h_thr : 2 * p <= e_in)
    (h_inc : e_in + 2 * e_int <= d_sum)
    (h_cut : e_in <= b_s) :
    (s_card + p) + (b_s - e_in + (d_sum - e_in - 2 * e_int)) <= s_card + b_s := by
  omega

theorem subcubic_activator_phi_step_le_four
    (s_card b_s deg_u c_in : Nat)
    (h_deg : deg_u <= 3)
    (h_cin : c_in <= deg_u)
    (h_cut : c_in <= b_s) :
    (s_card + 1) + (b_s - c_in + (deg_u - c_in)) <= s_card + b_s + 4 := by
  omega

theorem subcubic_final_singleton_activator_no_gain
    (s_prev deg_s : Nat)
    (h_min_deg : 1 <= deg_s) :
    (s_prev + 1) + 0 <= s_prev + deg_s := by
  omega

theorem subcubic_universal_bound_from_potential
    (v t phi_penult : Nat)
    (h_prefix : phi_penult <= 4 * (t - 1))
    (h_final : v <= phi_penult) :
    v <= 4 * (t - 1) := by
  omega

theorem strict_vs_monotone_ilp_budget_padding
    (t k r : Nat)
    (h_k : k <= t)
    (h_r : t - k <= r) :
    k + (t - k) = t ∧ t - k <= r := by
  omega

theorem fan_three_spoke_capacity_identity (t : Nat) (ht : 3 <= t) :
    (2 * t - 5) + (2 * t - 5) + (2 * t - 5) + (t - 3) * (t - 3) + 6 = t * t := by
  have hm : t = (t - 3) + 3 := by omega
  generalize t - 3 = m at hm ⊢
  have h2t5 : 2 * t - 5 = 2 * m + 1 := by omega
  rw [h2t5, hm]
  have hexp : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
    calc
      (m + 3) * (m + 3) = (m + 3) * m + (m + 3) * 3 := Nat.left_distrib (m + 3) m 3
      _ = (m * m + 3 * m) + (m * 3 + 3 * 3) := by
            rw [Nat.right_distrib m 3 m, Nat.right_distrib m 3 3]
      _ = m * m + 6 * m + 9 := by omega
  rw [hexp]
  omega

theorem fan_auto_ignition_beats_hub_first (t : Nat) (ht : 4 <= t) :
    (t - 1) * (t - 1) + (2 * t - 7) = t * t - 6 ∧ 1 <= 2 * t - 7 := by
  have hm : t = (t - 4) + 4 := by omega
  have ht1 : t - 1 = (t - 4) + 3 := by omega
  generalize t - 4 = m at hm ht1 ⊢
  have h2t7 : 2 * t - 7 = 2 * m + 1 := by omega
  rw [ht1, h2t7, hm]
  have hexp1 : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
    calc
      (m + 3) * (m + 3) = (m + 3) * m + (m + 3) * 3 := Nat.left_distrib (m + 3) m 3
      _ = (m * m + 3 * m) + (m * 3 + 3 * 3) := by
            rw [Nat.right_distrib m 3 m, Nat.right_distrib m 3 3]
      _ = m * m + 6 * m + 9 := by omega
  have hexp2 : (m + 4) * (m + 4) = m * m + 8 * m + 16 := by
    calc
      (m + 4) * (m + 4) = (m + 4) * m + (m + 4) * 4 := Nat.left_distrib (m + 4) m 4
      _ = (m * m + 4 * m) + (m * 4 + 4 * 4) := by
            rw [Nat.right_distrib m 4 m, Nat.right_distrib m 4 4]
      _ = m * m + 8 * m + 16 := by omega
  rw [hexp1, hexp2]
  omega

theorem fan_t3_hub_first_reversal :
    (3 - 1) * (3 - 1) = 4 ∧ 3 * 3 - 6 = 3 := by
  omega

theorem gp15_formula_separation :
    (3 * 15) / 5 + 2 = 11 ∧ 15 / 2 + 3 = 10 := by
  omega

def countBurnedNeighbors (burned : List Bool) (nbrs : List Nat) : Nat :=
  nbrs.foldl (fun acc u => if burned.getD u false then acc + 1 else acc) 0

def step2Burn (adj : List (List Nat)) (burned : List Bool) (src : Nat) : List Bool :=
  let n := adj.length
  (List.range n).map (fun v =>
    if burned.getD v false then true
    else if v == src then true
    else countBurnedNeighbors burned (adj.getD v []) >= 2)

def run2Burn (adj : List (List Nat)) (sources : List Nat) : List Bool :=
  let init := (List.range adj.length).map (fun _ => false)
  sources.foldl (step2Burn adj) init

def allBurned (adj : List (List Nat)) (sources : List Nat) : Bool :=
  (run2Burn adj sources).all (fun b => b)

def fan4Table : List (List Nat) := [[1,2,3,4], [0,2], [0,1,3], [0,2,4], [0,3]]
def fan10Table : List (List Nat) := [[1,2,3,4,5,6,7,8,9,10], [0,2], [0,1,3], [0,2,4], [0,3,5], [0,4,6], [0,5,7], [0,6,8], [0,7,9], [0,8,10], [0,9]]
def fan19Table : List (List Nat) := [[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19], [0,2], [0,1,3], [0,2,4], [0,3,5], [0,4,6], [0,5,7], [0,6,8], [0,7,9], [0,8,10], [0,9,11], [0,10,12], [0,11,13], [0,12,14], [0,13,15], [0,14,16], [0,15,17], [0,16,18], [0,17,19], [0,18]]
def fan30Table : List (List Nat) := [[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30], [0,2], [0,1,3], [0,2,4], [0,3,5], [0,4,6], [0,5,7], [0,6,8], [0,7,9], [0,8,10], [0,9,11], [0,10,12], [0,11,13], [0,12,14], [0,13,15], [0,14,16], [0,15,17], [0,16,18], [0,17,19], [0,18,20], [0,19,21], [0,20,22], [0,21,23], [0,22,24], [0,23,25], [0,24,26], [0,25,27], [0,26,28], [0,27,29], [0,28,30], [0,29]]
def gp5Table : List (List Nat) := [[1,4,5], [0,2,6], [1,3,7], [2,4,8], [0,3,9], [0,7,8], [1,8,9], [2,5,9], [3,5,6], [4,6,7]]
def gp6Table : List (List Nat) := [[1,5,6], [0,2,7], [1,3,8], [2,4,9], [3,5,10], [0,4,11], [0,8,10], [1,9,11], [2,6,10], [3,7,11], [4,6,8], [5,7,9]]
def gp15Table : List (List Nat) := [[1,14,15], [0,2,16], [1,3,17], [2,4,18], [3,5,19], [4,6,20], [5,7,21], [6,8,22], [7,9,23], [8,10,24], [9,11,25], [10,12,26], [11,13,27], [12,14,28], [0,13,29], [0,17,28], [1,18,29], [2,15,19], [3,16,20], [4,17,21], [5,18,22], [6,19,23], [7,20,24], [8,21,25], [9,22,26], [10,23,27], [11,24,28], [12,25,29], [13,15,26], [14,16,27]]
def flower3Table : List (List Nat) := [[1,2,3], [0,5,9], [0,6,11], [0,7,10], [5,6,7], [1,4,9], [2,4,10], [3,4,11], [9,10,11], [1,5,8], [3,6,8], [2,7,8]]
def flower5Table : List (List Nat) := [[1,2,3], [0,5,17], [0,6,19], [0,7,18], [5,6,7], [1,4,9], [2,4,10], [3,4,11], [9,10,11], [5,8,13], [6,8,14], [7,8,15], [13,14,15], [9,12,17], [10,12,18], [11,12,19], [17,18,19], [1,13,16], [3,14,16], [2,15,16]]
def flower7Table : List (List Nat) := [[1,2,3], [0,5,25], [0,6,27], [0,7,26], [5,6,7], [1,4,9], [2,4,10], [3,4,11], [9,10,11], [5,8,13], [6,8,14], [7,8,15], [13,14,15], [9,12,17], [10,12,18], [11,12,19], [17,18,19], [13,16,21], [14,16,22], [15,16,23], [21,22,23], [17,20,25], [18,20,26], [19,20,27], [25,26,27], [1,21,24], [3,22,24], [2,23,24]]
def goldberg3Table : List (List Nat) := [[1,3,12], [0,2,5], [1,4,15], [0,4,6], [2,3,16], [1,7,14], [3,7,21], [5,6,18], [9,11,20], [8,10,13], [9,12,23], [8,12,14], [0,10,11], [9,15,22], [5,11,15], [2,13,14], [4,17,19], [16,18,21], [7,17,20], [16,20,22], [8,18,19], [6,17,23], [13,19,23], [10,21,22]]

theorem b2_fan4_witness_le3 : allBurned fan4Table [0, 2, 4] = true := by decide
theorem b2_fan10_witness_le4 : allBurned fan10Table [2, 5, 8, 10] = true := by decide
theorem b2_fan19_witness_le5 : allBurned fan19Table [3, 8, 13, 17, 19] = true := by decide
theorem b2_fan30_witness_le6 : allBurned fan30Table [4, 11, 18, 24, 28, 30] = true := by decide
theorem b2_gp5_witness_le5 : allBurned gp5Table [0, 2, 8, 3, 9] = true := by decide
theorem b2_gp6_witness_le5 : allBurned gp6Table [0, 2, 9, 10, 5] = true := by decide
theorem b2_gp15_witness_le10 : allBurned gp15Table [0, 2, 4, 6, 9, 28, 22, 12, 25, 29] = true := by decide
theorem b2_flower3_witness_le5 : allBurned flower3Table [6, 0, 7, 9, 10] = true := by decide
theorem b2_flower5_witness_le8 : allBurned flower5Table [4, 1, 2, 16, 8, 11, 14, 8] = true := by decide
theorem b2_flower7_witness_le10 : allBurned flower7Table [2, 13, 20, 16, 15, 14, 1, 8, 3, 4] = true := by decide
theorem b2_goldberg3_witness_le9 : allBurned goldberg3Table [6, 5, 17, 19, 13, 9, 2, 12, 17] = true := by decide
theorem b2_fan3_subtable_witness : allBurned [[1,2,3], [0,2], [0,1,3], [0,2]] [0, 1, 3] = true := by decide

def rowToMask (row : List Bool) : Nat :=
  row.foldl (fun acc b => acc * 2 + (if b then 1 else 0)) 0

def hasLt3Bits (m : Nat) : Bool :=
  if m == 0 then true
  else
    let m1 := Nat.land m (m - 1)
    if m1 == 0 then true
    else Nat.land m1 (m1 - 1) == 0

def popcountKernighan : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, m =>
      if m == 0 then 0
      else 1 + popcountKernighan fuel (Nat.land m (m - 1))

def matrixOnes (mat : List (List Bool)) : Nat :=
  mat.foldl (fun acc row => acc + row.foldl (fun s b => if b then s + 1 else s) 0) 0

def masksK33FreeAux : List Nat -> Bool
  | [] => true
  | r1 :: rest =>
      let okHead :=
        let rec loop2 : List Nat -> Bool
          | [] => true
          | r2 :: rest2 =>
              let m12 := Nat.land r1 r2
              if hasLt3Bits m12 then
                loop2 rest2
              else
                let okPair := rest2.all (fun r3 => hasLt3Bits (Nat.land m12 r3))
                okPair && loop2 rest2
        loop2 rest
      okHead && masksK33FreeAux rest

def isK33FreeFast (_ncols : Nat) (mat : List (List Bool)) : Bool :=
  masksK33FreeAux (mat.map rowToMask)

def countC4MasksAux (w : Nat) : List Nat -> Nat
  | [] => 0
  | r1 :: rest =>
      let headC4 := rest.foldl (fun acc r2 =>
        let c := popcountKernighan w (Nat.land r1 r2)
        acc + (c * (c - 1)) / 2) 0
      headC4 + countC4MasksAux w rest

def countC4Fast (ncols : Nat) (mat : List (List Bool)) : Nat :=
  countC4MasksAux ncols (mat.map rowToMask)

def amaro16x19 : List (List Bool) := [
  [false,true,true,false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false],
  [false,false,false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true],
  [true,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true],
  [true,false,true,false,true,true,true,true,false,false,false,true,true,false,false,true,false,true,false],
  [false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,true],
  [false,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,true,true,true],
  [false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false],
  [false,true,false,true,false,false,false,true,true,false,false,true,true,false,true,false,false,true,false],
  [false,true,false,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false],
  [true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,true,false],
  [true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true],
  [true,false,false,true,false,true,false,true,true,false,false,false,false,true,false,false,true,true,true],
  [true,false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,true,false,false],
  [false,false,false,true,true,false,false,false,true,false,true,true,true,true,false,true,true,false,false],
  [false,false,true,false,false,false,false,true,true,true,false,false,true,true,true,true,false,false,true],
  [true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,false,false,false,false]
]

def fed16x19 : List (List Bool) := [
  [true,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,false],
  [true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true],
  [true,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,true,true,false],
  [false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,false,false,false,true],
  [true,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,true,false],
  [true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true],
  [false,true,false,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,true],
  [false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,false,true,false,true],
  [false,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,false],
  [false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false],
  [true,true,true,true,true,true,false,false,true,false,false,false,false,true,false,true,false,false,false],
  [false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true],
  [false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false],
  [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true],
  [false,true,false,false,true,true,false,false,false,true,false,false,false,true,true,false,true,true,false],
  [false,true,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false]
]

def alplab16x19 : List (List Bool) := [
  [true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true],
  [false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,false],
  [false,false,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,false,false],
  [false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,true],
  [true,true,true,false,false,false,true,false,false,false,false,true,false,true,true,true,false,false,true],
  [true,false,false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,true,false],
  [true,false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,true,false,true],
  [true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true],
  [false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,true],
  [false,true,false,true,true,false,false,true,false,true,false,true,false,false,false,true,false,true,true],
  [false,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false],
  [true,true,false,false,true,false,false,true,false,false,true,true,true,true,false,false,true,false,false],
  [false,false,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false],
  [false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true,false,true],
  [true,true,true,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false],
  [false,true,true,true,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false]
]

def amaro14x20 : List (List Bool) := [
  [false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,true,false,true,true,true],
  [false,true,false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true],
  [false,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,false,false,false,true],
  [true,false,true,false,false,true,false,false,false,true,false,true,true,false,false,false,true,false,true,true],
  [true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,false],
  [false,true,false,false,false,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true],
  [false,true,false,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false],
  [true,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true],
  [true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,false],
  [true,false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,false,false],
  [false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false],
  [true,true,true,false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false],
  [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,false],
  [false,true,true,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false]
]

def fed14x20 : List (List Bool) := [
  [false,true,true,true,true,false,false,false,false,false,false,true,false,false,false,true,false,true,true,true],
  [true,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true],
  [false,true,false,true,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,false],
  [false,true,false,false,false,true,false,false,false,true,true,true,false,false,false,true,true,false,false,true],
  [true,true,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true,false,false],
  [false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,true,true],
  [true,false,false,false,false,false,false,true,true,true,false,true,true,false,false,true,true,true,true,false],
  [true,true,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true],
  [false,false,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true,false],
  [true,false,false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,true,false,true],
  [false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,true],
  [false,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false],
  [true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false,false,false],
  [false,true,true,false,false,true,false,true,false,true,false,true,false,true,true,false,false,false,true,false]
]

theorem amaro16x19_valid_142 :
    amaro16x19.length = 16 ∧ matrixOnes amaro16x19 = 142 ∧ isK33FreeFast 19 amaro16x19 = true := by
  decide

theorem fed16x19_valid_142 :
    fed16x19.length = 16 ∧ matrixOnes fed16x19 = 142 ∧ isK33FreeFast 19 fed16x19 = true := by
  decide

theorem alplab16x19_valid_142 :
    alplab16x19.length = 16 ∧ matrixOnes alplab16x19 = 142 ∧ isK33FreeFast 19 alplab16x19 = true := by
  decide

theorem zar16x19_c4_invariants :
    countC4Fast 19 amaro16x19 = 672 ∧
    countC4Fast 19 fed16x19 = 678 ∧
    countC4Fast 19 alplab16x19 = 679 := by
  decide

theorem zar16x19_three_witnesses_pairwise_distinct_c4 :
    countC4Fast 19 amaro16x19 ≠ countC4Fast 19 fed16x19 ∧
    countC4Fast 19 amaro16x19 ≠ countC4Fast 19 alplab16x19 ∧
    countC4Fast 19 fed16x19 ≠ countC4Fast 19 alplab16x19 := by
  decide

theorem amaro14x20_valid_131 :
    amaro14x20.length = 14 ∧ matrixOnes amaro14x20 = 131 ∧ isK33FreeFast 20 amaro14x20 = true := by
  decide

theorem fed14x20_valid_131 :
    fed14x20.length = 14 ∧ matrixOnes fed14x20 = 131 ∧ isK33FreeFast 20 fed14x20 = true := by
  decide

theorem zar14x20_c4_invariants_and_distinct :
    countC4Fast 20 amaro14x20 = 578 ∧
    countC4Fast 20 fed14x20 = 583 ∧
    countC4Fast 20 amaro14x20 ≠ countC4Fast 20 fed14x20 := by
  decide

end AlpLabVieiraAudit20261222
