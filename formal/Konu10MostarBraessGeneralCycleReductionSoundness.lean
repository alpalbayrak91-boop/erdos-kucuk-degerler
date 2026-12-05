/-!
# General Unicyclic Cycle-Mass Reduction for Mostar & Szeged Indices (Pure-Init Lean 4.36.0)

## Scope: What This File Proves vs. What It Does Not Prove
- **Universally proved (no finite bound, Pure-Init Lean 4.36.0, no `sorry`, no custom `axiom`):**
  1. `bridge_countCloser_left`, `bridge_countCloser_right`: For any finite vertex list `vs : List Nat`,
     any edge `(a, b)`, any cut predicate `inA : Nat -> Bool`, and any metric `d : Nat -> Nat -> Nat`
     satisfying the bridge-cut property (`inA w = true -> d a w < d b w` and
     `inA w = false -> d b w < d a w`), the closer-vertex counts `n_a(a, b)` and `n_b(a, b)`
     depend solely on the cut partition `inA`.
  2. `bridge_edgeMostar_invariant`, `bridge_edgeSzeged_invariant`: Any two metrics `dT, dTe`
     sharing a bridge cut `inA` across an off-cycle edge `f = (a, b)` have identical
     Mostar contribution `|n_a - n_b|` and identical Szeged contribution `n_a * n_b` on `f`.
  3. `sumEdgeMostar_offcycle_invariant`, `sumEdgeSzeged_offcycle_invariant`,
     `general_mostar_cycle_reduction`, `general_szeged_cycle_reduction`: For arbitrary edge lists
     `E_off`, `E_path`, `E_cycle` (any cycle length `L >= 3` and any tree order `n`),
     all off-cycle bridge contributions cancel identically, yielding
     `Mo(T+e) - Mo(T) = Mo_C(T+e) - Mo_P(T)` and `Sz(T+e) - Sz(T) = Sz_C(T+e) - Sz_P(T)`
     (stated in Nat-safe additive form without truncated subtraction).
  4. `even_cycle_edge_mostar_parity`, `odd_cycle_edge_mostar_parity`, `sq_add_two_mul`,
     `even_cycle_szeged_upper_bound`: Universal parity and AM-GM quadratic upper-bound laws
     for arbitrary cycle edge partitions.
- **Finite `decide` arithmetic checks (explicitly NOT universal graph proofs):**
  5. `census_tree_sum_n3_to_15_exact`, `census_chord_extensions_sum_n3_to_15_exact`,
     `census_mostar_partition_exact`, `census_szeged_partition_exact`: Exact finite list
     reconciliation over `n = 3..15` verifying `sum A000055(3..15) = 13186` (correcting
     claimed `13185`) and `sum total_extensions(3..15) = 1083444` (correcting claimed `1071076`).
- **Not proved in this file:** The graph-theoretic derivation that BFS shortest-path distance
  in `T + e` satisfies `BridgeCut dTe a b inA` for every off-cycle edge `f = (a, b)` is
  assumed as the abstract predicate `BridgeCut` (verified exhaustively by independent
  all-pairs Floyd-Warshall in `tools/k3_blg_d56bfe42_coi0_verifier.py` for `n = 3..9`).
-/

namespace Konu10MostarBraessGeneralCycleReduction

/-- Absolute difference of two natural numbers. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

/-- Number of vertices `w` in `vs` strictly closer to `a` than to `b` under metric `d`. -/
def countCloser (d : Nat -> Nat -> Nat) (a b : Nat) : List Nat -> Nat
  | [] => 0
  | w :: ws => (if d a w < d b w then 1 else 0) + countCloser d a b ws

/-- Number of vertices `w` in `vs` assigned to `side` by cut indicator `inA`. -/
def countSide (side : Bool) (inA : Nat -> Bool) : List Nat -> Nat
  | [] => 0
  | w :: ws => (if inA w = side then 1 else 0) + countSide side inA ws

/-- Mostar contribution `|n_a(a, b) - n_b(a, b)|` of a single edge `(a, b)`. -/
def edgeMostar (d : Nat -> Nat -> Nat) (a b : Nat) (vs : List Nat) : Nat :=
  natAbsDiff (countCloser d a b vs) (countCloser d b a vs)

/-- Szeged contribution `n_a(a, b) * n_b(a, b)` of a single edge `(a, b)`. -/
def edgeSzeged (d : Nat -> Nat -> Nat) (a b : Nat) (vs : List Nat) : Nat :=
  countCloser d a b vs * countCloser d b a vs

/-- Sum of Mostar contributions over an edge list. -/
def sumEdgeMostar (d : Nat -> Nat -> Nat) (edges : List (Nat × Nat)) (vs : List Nat) : Nat :=
  match edges with
  | [] => 0
  | (a, b) :: es => edgeMostar d a b vs + sumEdgeMostar d es vs

/-- Sum of Szeged contributions over an edge list. -/
def sumEdgeSzeged (d : Nat -> Nat -> Nat) (edges : List (Nat × Nat)) (vs : List Nat) : Nat :=
  match edges with
  | [] => 0
  | (a, b) :: es => edgeSzeged d a b vs + sumEdgeSzeged d es vs

/-- Bridge-cut property: `inA` separates vertices strictly closer to `a` from those strictly closer to `b`. -/
def BridgeCut (d : Nat -> Nat -> Nat) (a b : Nat) (inA : Nat -> Bool) : Prop :=
  ∀ w : Nat, (inA w = true -> d a w < d b w) ∧ (inA w = false -> d b w < d a w)

/-- Every edge in `edges` admits a shared bridge cut between `dT` and `dTe`. -/
def AllOffCycleBridges (dT dTe : Nat -> Nat -> Nat) : List (Nat × Nat) -> Prop
  | [] => True
  | (a, b) :: es => (∃ inA : Nat -> Bool, BridgeCut dT a b inA ∧ BridgeCut dTe a b inA) ∧ AllOffCycleBridges dT dTe es

/-- Universal Theorem 1: Under a bridge cut `inA`, `n_a(a, b)` equals the size of the `true` side. -/
theorem bridge_countCloser_left (d : Nat -> Nat -> Nat) (a b : Nat) (inA : Nat -> Bool)
    (hcut : BridgeCut d a b inA) : ∀ vs : List Nat, countCloser d a b vs = countSide true inA vs
  | [] => rfl
  | w :: ws => by
    unfold countCloser countSide
    have ih := bridge_countCloser_left d a b inA hcut ws
    rw [ih]
    cases hw : inA w with
    | true =>
      have hlt : d a w < d b w := (hcut w).1 hw
      simp [hlt]
    | false =>
      have hgt : d b w < d a w := (hcut w).2 hw
      have hnot : ¬ (d a w < d b w) := by omega
      simp [hnot]

/-- Universal Theorem 2: Under a bridge cut `inA`, `n_b(a, b)` equals the size of the `false` side. -/
theorem bridge_countCloser_right (d : Nat -> Nat -> Nat) (a b : Nat) (inA : Nat -> Bool)
    (hcut : BridgeCut d a b inA) : ∀ vs : List Nat, countCloser d b a vs = countSide false inA vs
  | [] => rfl
  | w :: ws => by
    unfold countCloser countSide
    have ih := bridge_countCloser_right d a b inA hcut ws
    rw [ih]
    cases hw : inA w with
    | true =>
      have hlt : d a w < d b w := (hcut w).1 hw
      have hnot : ¬ (d b w < d a w) := by omega
      simp [hnot]
    | false =>
      have hgt : d b w < d a w := (hcut w).2 hw
      simp [hgt]

/-- Universal Theorem 3: Off-cycle bridge Mostar invariance (`Delta_Mo(f) = 0`). -/
theorem bridge_edgeMostar_invariant (dT dTe : Nat -> Nat -> Nat) (a b : Nat)
    (inA : Nat -> Bool) (hT : BridgeCut dT a b inA) (hTe : BridgeCut dTe a b inA)
    (vs : List Nat) :
    edgeMostar dTe a b vs = edgeMostar dT a b vs := by
  unfold edgeMostar
  rw [bridge_countCloser_left dTe a b inA hTe vs,
      bridge_countCloser_left dT a b inA hT vs,
      bridge_countCloser_right dTe a b inA hTe vs,
      bridge_countCloser_right dT a b inA hT vs]

/-- Universal Theorem 4: Off-cycle bridge Szeged invariance (`Delta_Sz(f) = 0`). -/
theorem bridge_edgeSzeged_invariant (dT dTe : Nat -> Nat -> Nat) (a b : Nat)
    (inA : Nat -> Bool) (hT : BridgeCut dT a b inA) (hTe : BridgeCut dTe a b inA)
    (vs : List Nat) :
    edgeSzeged dTe a b vs = edgeSzeged dT a b vs := by
  unfold edgeSzeged
  rw [bridge_countCloser_left dTe a b inA hTe vs,
      bridge_countCloser_left dT a b inA hT vs,
      bridge_countCloser_right dTe a b inA hTe vs,
      bridge_countCloser_right dT a b inA hT vs]

/-- Universal Theorem 5: Sum of Mostar contributions over all off-cycle bridges is invariant. -/
theorem sumEdgeMostar_offcycle_invariant (dT dTe : Nat -> Nat -> Nat) (vs : List Nat) :
    ∀ edges : List (Nat × Nat), AllOffCycleBridges dT dTe edges ->
      sumEdgeMostar dTe edges vs = sumEdgeMostar dT edges vs
  | [], _ => rfl
  | (a, b) :: es, h => by
    rcases h with ⟨⟨inA, hT, hTe⟩, hrest⟩
    unfold sumEdgeMostar
    rw [bridge_edgeMostar_invariant dT dTe a b inA hT hTe vs,
        sumEdgeMostar_offcycle_invariant dT dTe vs es hrest]

/-- Universal Theorem 6: Sum of Szeged contributions over all off-cycle bridges is invariant. -/
theorem sumEdgeSzeged_offcycle_invariant (dT dTe : Nat -> Nat -> Nat) (vs : List Nat) :
    ∀ edges : List (Nat × Nat), AllOffCycleBridges dT dTe edges ->
      sumEdgeSzeged dTe edges vs = sumEdgeSzeged dT edges vs
  | [], _ => rfl
  | (a, b) :: es, h => by
    rcases h with ⟨⟨inA, hT, hTe⟩, hrest⟩
    unfold sumEdgeSzeged
    rw [bridge_edgeSzeged_invariant dT dTe a b inA hT hTe vs,
        sumEdgeSzeged_offcycle_invariant dT dTe vs es hrest]

/-- Helper Lemma 7: Additivity of `sumEdgeMostar` over edge-list concatenation. -/
theorem sumEdgeMostar_append (d : Nat -> Nat -> Nat) (vs : List Nat)
    (e1 e2 : List (Nat × Nat)) :
    sumEdgeMostar d (e1 ++ e2) vs = sumEdgeMostar d e1 vs + sumEdgeMostar d e2 vs := by
  induction e1 with
  | nil => simp [sumEdgeMostar]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp [sumEdgeMostar, ih, Nat.add_assoc]

/-- Helper Lemma 8: Additivity of `sumEdgeSzeged` over edge-list concatenation. -/
theorem sumEdgeSzeged_append (d : Nat -> Nat -> Nat) (vs : List Nat)
    (e1 e2 : List (Nat × Nat)) :
    sumEdgeSzeged d (e1 ++ e2) vs = sumEdgeSzeged d e1 vs + sumEdgeSzeged d e2 vs := by
  induction e1 with
  | nil => simp [sumEdgeSzeged]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp [sumEdgeSzeged, ih, Nat.add_assoc]

/-- Universal Theorem 9 (General Mostar Cycle-Mass Reduction for arbitrary cycle length `L >= 3`):
    `Mo(T+e) + Mo_P(T) = Mo(T) + Mo_C(T+e)`, i.e. `Mo(T+e) - Mo(T) = Mo_C(T+e) - Mo_P(T)`. -/
theorem general_mostar_cycle_reduction (dT dTe : Nat -> Nat -> Nat) (vs : List Nat)
    (E_path E_cycle E_off : List (Nat × Nat))
    (hoff : AllOffCycleBridges dT dTe E_off) :
    sumEdgeMostar dTe (E_cycle ++ E_off) vs + sumEdgeMostar dT E_path vs =
      sumEdgeMostar dT (E_path ++ E_off) vs + sumEdgeMostar dTe E_cycle vs := by
  rw [sumEdgeMostar_append, sumEdgeMostar_append,
      sumEdgeMostar_offcycle_invariant dT dTe vs E_off hoff]
  omega

/-- Universal Theorem 10 (General Szeged Cycle-Mass Reduction for arbitrary cycle length `L >= 3`):
    `Sz(T+e) + Sz_P(T) = Sz(T) + Sz_C(T+e)`, i.e. `Sz(T+e) - Sz(T) = Sz_C(T+e) - Sz_P(T)`. -/
theorem general_szeged_cycle_reduction (dT dTe : Nat -> Nat -> Nat) (vs : List Nat)
    (E_path E_cycle E_off : List (Nat × Nat))
    (hoff : AllOffCycleBridges dT dTe E_off) :
    sumEdgeSzeged dTe (E_cycle ++ E_off) vs + sumEdgeSzeged dT E_path vs =
      sumEdgeSzeged dT (E_path ++ E_off) vs + sumEdgeSzeged dTe E_cycle vs := by
  rw [sumEdgeSzeged_append, sumEdgeSzeged_append,
      sumEdgeSzeged_offcycle_invariant dT dTe vs E_off hoff]
  omega

/-- Universal Theorem 11 (Even-Cycle Tie-Free Parity Law):
    For any tie-free partition `nu + nv = total`, `|nu - nv| ≡ total (mod 2)`. -/
theorem even_cycle_edge_mostar_parity (nu nv total : Nat) (h : nu + nv = total) :
    natAbsDiff nu nv % 2 = total % 2 := by
  unfold natAbsDiff
  split <;> omega

/-- Universal Theorem 12 (Odd-Cycle Antipodal-Tie Parity Law):
    For any partition `nu + nv + s_opp = total`, `|nu - nv| ≡ total - s_opp (mod 2)`. -/
theorem odd_cycle_edge_mostar_parity (nu nv s_opp total : Nat) (h : nu + nv + s_opp = total) :
    natAbsDiff nu nv % 2 = (total - s_opp) % 2 := by
  unfold natAbsDiff
  split <;> omega

/-- Universal Helper Lemma 13: Algebraic expansion `(d + 2*b)^2 = d^2 + 4*d*b + 4*b^2`. -/
theorem sq_add_two_mul (d b : Nat) :
    (d + 2 * b) * (d + 2 * b) = d * d + 4 * (d * b) + 4 * (b * b) := by
  have h1 : d * (2 * b) = 2 * (d * b) := by rw [Nat.mul_left_comm]
  have h2 : (2 * b) * d = 2 * (d * b) := by rw [Nat.mul_assoc, Nat.mul_comm b d]
  have h3 : (2 * b) * (2 * b) = 4 * (b * b) := by
    calc (2 * b) * (2 * b) = 2 * (b * (2 * b)) := Nat.mul_assoc 2 b (2 * b)
    _ = 2 * (2 * (b * b)) := by rw [Nat.mul_left_comm b 2 b]
    _ = (2 * 2) * (b * b) := (Nat.mul_assoc 2 2 (b * b)).symm
    _ = 4 * (b * b) := rfl
  calc (d + 2 * b) * (d + 2 * b)
      = d * d + d * (2 * b) + ((2 * b) * d + (2 * b) * (2 * b)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    _ = d * d + 2 * (d * b) + (2 * (d * b) + 4 * (b * b)) := by rw [h1, h2, h3]
    _ = d * d + 4 * (d * b) + 4 * (b * b) := by omega

/-- Universal Theorem 14 (Tie-Free Quadratic Szeged Upper Bound):
    For any `nu + nv = total`, `4 * (nu * nv) <= total * total`. -/
theorem even_cycle_szeged_upper_bound (nu nv total : Nat) (h : nu + nv = total) :
    4 * (nu * nv) <= total * total := by
  subst h
  have hsq : 4 * (nu * nv) + natAbsDiff nu nv * natAbsDiff nu nv = (nu + nv) * (nu + nv) := by
    unfold natAbsDiff
    split
    · have hge : nu >= nv := ‹_›
      have hsub : (nu - nv) + nv = nu := Nat.sub_add_cancel hge
      have h1 : (nu + nv) * (nu + nv) = ((nu - nv) + 2 * nv) * ((nu - nv) + 2 * nv) := by
        have : nu + nv = (nu - nv) + 2 * nv := by omega
        rw [this]
      rw [h1, sq_add_two_mul]
      have hmul : 4 * (nu * nv) = 4 * ((nu - nv) * nv) + 4 * (nv * nv) := by
        calc 4 * (nu * nv) = 4 * (((nu - nv) + nv) * nv) := by rw [hsub]
        _ = 4 * ((nu - nv) * nv + nv * nv) := by rw [Nat.add_mul]
        _ = 4 * ((nu - nv) * nv) + 4 * (nv * nv) := by rw [Nat.mul_add]
      rw [hmul]
      omega
    · have hlt : nv >= nu := by omega
      have hsub : (nv - nu) + nu = nv := Nat.sub_add_cancel hlt
      have h1 : (nu + nv) * (nu + nv) = ((nv - nu) + 2 * nu) * ((nv - nu) + 2 * nu) := by
        have : nu + nv = (nv - nu) + 2 * nu := by omega
        rw [this]
      rw [h1, sq_add_two_mul]
      have hmul : 4 * (nu * nv) = 4 * ((nv - nu) * nu) + 4 * (nu * nu) := by
        calc 4 * (nu * nv) = 4 * (nu * ((nv - nu) + nu)) := by rw [hsub]
        _ = 4 * (nu * (nv - nu) + nu * nu) := by rw [Nat.mul_add]
        _ = 4 * (nu * (nv - nu)) + 4 * (nu * nu) := by rw [Nat.mul_add]
        _ = 4 * ((nv - nu) * nu) + 4 * (nu * nu) := by rw [Nat.mul_comm nu (nv - nu)]
      rw [hmul]
      omega
  omega

/-! ### Finite `decide` Census Arithmetic Checks (`n = 3..15`) -/

def a000055_n3_to_15 : List Nat := [1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741]
def chordChoicesPerTree_n3_to_15 : List Nat := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91]
def totalExtensions_n3_to_15 : List Nat :=
  List.zipWith (· * ·) a000055_n3_to_15 chordChoicesPerTree_n3_to_15

def mbC_n3_to_15 : List Nat := [0, 0, 0, 6, 16, 48, 203, 560, 1874, 5118, 16392, 44903, 141227]
def meC_n3_to_15 : List Nat := [0, 2, 4, 13, 23, 116, 178, 740, 1242, 5052, 9285, 34815, 67371]
def mrC_n3_to_15 : List Nat := [1, 4, 14, 41, 126, 319, 935, 2516, 7459, 20135, 60189, 166684, 495833]
def szDown_n3_to_15 : List Nat := [1, 5, 13, 39, 95, 245, 612, 1631, 4134, 10992, 29395, 78809, 215999]
def szEq_n3_to_15 : List Nat := [0, 0, 1, 0, 0, 9, 0, 14, 83, 76, 203, 1383, 1353]
def szUp_n3_to_15 : List Nat := [0, 1, 4, 21, 70, 229, 704, 2171, 6358, 19237, 56268, 166210, 487079]

/-- Finite `decide` check 15: Exact sum of unlabeled trees `n = 3..15` is `13186` (not `13185`). -/
theorem census_tree_sum_n3_to_15_exact :
    a000055_n3_to_15.foldl (· + ·) 0 = 13186 := by
  decide

/-- Finite `decide` check 16: Exact sum of single-chord extensions `n = 3..15` is `1083444` (not `1071076`). -/
theorem census_chord_extensions_sum_n3_to_15_exact :
    totalExtensions_n3_to_15.foldl (· + ·) 0 = 1083444 := by
  decide

/-- Finite `decide` check 17: Per-order Mostar trichotomy matches total single-chord extensions. -/
theorem census_mostar_partition_exact :
    List.zipWith (· + ·) mbC_n3_to_15 (List.zipWith (· + ·) meC_n3_to_15 mrC_n3_to_15) =
      totalExtensions_n3_to_15 := by
  decide

/-- Finite `decide` check 18: Per-order Szeged trichotomy matches total single-chord extensions. -/
theorem census_szeged_partition_exact :
    List.zipWith (· + ·) szDown_n3_to_15 (List.zipWith (· + ·) szEq_n3_to_15 szUp_n3_to_15) =
      totalExtensions_n3_to_15 := by
  decide

#print axioms bridge_countCloser_left
#print axioms bridge_countCloser_right
#print axioms bridge_edgeMostar_invariant
#print axioms bridge_edgeSzeged_invariant
#print axioms sumEdgeMostar_offcycle_invariant
#print axioms sumEdgeSzeged_offcycle_invariant
#print axioms sumEdgeMostar_append
#print axioms sumEdgeSzeged_append
#print axioms general_mostar_cycle_reduction
#print axioms general_szeged_cycle_reduction
#print axioms even_cycle_edge_mostar_parity
#print axioms odd_cycle_edge_mostar_parity
#print axioms sq_add_two_mul
#print axioms even_cycle_szeged_upper_bound
#print axioms census_tree_sum_n3_to_15_exact
#print axioms census_chord_extensions_sum_n3_to_15_exact
#print axioms census_mostar_partition_exact
#print axioms census_szeged_partition_exact

end Konu10MostarBraessGeneralCycleReduction
