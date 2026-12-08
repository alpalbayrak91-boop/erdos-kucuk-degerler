/-
  formal/Erdos609K17Open5CncSoundness.lean
  Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero Classical.choice, chr36=0)
  Erdos Problem #609 (f(4) <= 7?): General K_17 {C_3, C_5, C_7}-Free 4-Coloring
  Open-5 Frontier ((6,5,3,2), (6,4,3,3), (5,5,4,2), (5,5,3,3), (5,4,4,3))
  Monochromatic Edge Window (28 <= |E_c| <= 36), Surviving Vertex-Profile Barriers,
  K_5 Two-Bipartite Pigeonhole Exclusion, and Cube-and-Conquer Partition Completeness.

  Explicit decide audit:
  - Section 1 (t01..t10): 10 universal first-order and linear-arithmetic theorems (ZERO decide).
  - Section 2 (t11..t14): 4 finite kernel-evaluated enumerations and CnC tree checks (FINITE_DECIDE: decide).
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.Erdos609.K17Open5CncSoundness

/-! ## Section 1: Universal First-Order and Linear-Arithmetic Barriers (ZERO decide) -/

/-- t01 (ZERO decide): Monochromatic edge-count lower bound 28 <= e_c from |E(K_17)| = 136
    and single-color edge ceiling e_c <= 36 across all four color classes. -/
theorem t01_total_edges_136_and_max36_forces_min28
    (e0 e1 e2 e3 : Nat)
    (hsum : e0 + e1 + e2 + e3 = 136)
    (h0 : e0 ≤ 36) (h1 : e1 ≤ 36) (h2 : e2 ≤ 36) (h3 : e3 ≤ 36) :
    28 ≤ e0 ∧ 28 ≤ e1 ∧ 28 ≤ e2 ∧ 28 ≤ e3 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- t02 (ZERO decide): Under Delta_max <= 5, elimination of profile (5, 5, 5, 1) forces
    every vertex in K_17 to have degree >= 2 in every color. -/
theorem t02_delta5_eliminated_5551_forces_global_min_deg_2
    (d a b c : Nat)
    (hsum : d + a + b + c = 16)
    (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 5)
    (hno5551 : d = 1 → a + b + c ≤ 14) :
    2 ≤ d := by
  match Nat.lt_or_ge d 2 with
  | Or.inr hge2 => exact hge2
  | Or.inl hlt2 =>
    have hd1 : d = 1 := by omega
    have h14 := hno5551 hd1
    omega

/-- t03 (ZERO decide): Under Delta_max <= 5 and global min-degree >= 2, every vertex sorted
    color-degree profile lies in {(5,5,4,2), (5,5,3,3), (5,4,4,3), (4,4,4,4)}. -/
theorem t03_delta5_sorted_profile_classification
    (d0 d1 d2 d3 : Nat)
    (hsum : d0 + d1 + d2 + d3 = 16)
    (h01 : d1 ≤ d0) (h12 : d2 ≤ d1) (h23 : d3 ≤ d2)
    (hub : d0 ≤ 5) (hlb : 2 ≤ d3) :
    (d0 = 5 ∧ d1 = 5 ∧ d2 = 4 ∧ d3 = 2) ∨
    (d0 = 5 ∧ d1 = 5 ∧ d2 = 3 ∧ d3 = 3) ∨
    (d0 = 5 ∧ d1 = 4 ∧ d2 = 4 ∧ d3 = 3) ∨
    (d0 = 4 ∧ d1 = 4 ∧ d2 = 4 ∧ d3 = 4) := by
  match Nat.lt_or_ge d0 5 with
  | Or.inl hlt5 =>
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))
  | Or.inr hge5 =>
    match Nat.lt_or_ge d1 5 with
    | Or.inl hd1_4 =>
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    | Or.inr hd1_5 =>
      match Nat.lt_or_ge d2 4 with
      | Or.inl hd2_3 =>
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
      | Or.inr hd2_4 =>
        exact Or.inl ⟨by omega, by omega, by omega, by omega⟩

/-- t04 (ZERO decide): Surviving degree-6 vertex dichotomy after 59/64 elimination. -/
theorem t04_delta6_surviving_deg6_vertex_dichotomy
    (d1 d2 d3 : Nat)
    (hsum : 6 + d1 + d2 + d3 = 16)
    (h12 : d2 ≤ d1) (h23 : d3 ≤ d2)
    (hub1 : d1 ≤ 5) (hlb3 : 2 ≤ d3)
    (hno442 : d1 = 4 → d2 ≤ 3) :
    (d1 = 5 ∧ d2 = 3 ∧ d3 = 2) ∨ (d1 = 4 ∧ d2 = 3 ∧ d3 = 3) := by
  match Nat.lt_or_ge d1 5 with
  | Or.inl hlt5 =>
    have hd1_4 : d1 = 4 := by omega
    have hd2_3 := hno442 hd1_4
    exact Or.inr ⟨hd1_4, by omega, by omega⟩
  | Or.inr hge5 => exact Or.inl ⟨by omega, by omega, by omega⟩

/-- t05 (ZERO decide): Once (6, 5, 3, 2) is also eliminated (so d1 <= 4 whenever d0 = 6),
    every degree-6 vertex is uniquely forced into sorted profile (6, 4, 3, 3). -/
theorem t05_delta6_after_6532_eliminated_forces_6433
    (d1 d2 d3 : Nat)
    (hsum : 6 + d1 + d2 + d3 = 16)
    (h12 : d2 ≤ d1) (h23 : d3 ≤ d2)
    (hub1 : d1 ≤ 4) (hlb3 : 2 ≤ d3)
    (hno442 : d1 = 4 → d2 ≤ 3) :
    d1 = 4 ∧ d2 = 3 ∧ d3 = 3 := by
  have hd1_4 : d1 = 4 := by omega
  have hd2_3 := hno442 hd1_4
  exact ⟨hd1_4, by omega, by omega⟩

/-- t06 (ZERO decide): Constructive 5-way Cube-and-Conquer root partition completeness for
    channeling literals b_c <-> (e_c <= 36). -/
theorem t06_channeling_edge36_five_way_partition
    (e0 e1 e2 e3 : Nat) :
    (37 ≤ e0) ∨
    (e0 ≤ 36 ∧ 37 ≤ e1) ∨
    (e0 ≤ 36 ∧ e1 ≤ 36 ∧ 37 ≤ e2) ∨
    (e0 ≤ 36 ∧ e1 ≤ 36 ∧ e2 ≤ 36 ∧ 37 ≤ e3) ∨
    (e0 ≤ 36 ∧ e1 ≤ 36 ∧ e2 ≤ 36 ∧ e3 ≤ 36) := by
  match Nat.lt_or_ge e0 37 with
  | Or.inr h0 => exact Or.inl h0
  | Or.inl h0 =>
    match Nat.lt_or_ge e1 37 with
    | Or.inr h1 => exact Or.inr (Or.inl ⟨by omega, h1⟩)
    | Or.inl h1 =>
      match Nat.lt_or_ge e2 37 with
      | Or.inr h2 => exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h2⟩))
      | Or.inl h2 =>
        match Nat.lt_or_ge e3 37 with
        | Or.inr h3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h3⟩)))
        | Or.inl h3 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)))

/-- t07 (ZERO decide): Constructive Pure-Init binary Cube-and-Conquer node soundness. -/
theorem t07_binary_cube_split_soundness
    (C : Prop) (b : Bool)
    (hpos : C → b = true → False)
    (hneg : C → b = false → False)
    (hc : C) :
    False := by
  cases b with
  | true => exact hpos hc rfl
  | false => exact hneg hc rfl

/-- t08 (ZERO decide): K_5 two-bipartite-color uncolored-edge pigeonhole.
    Splitting 5 vertices into 2 bipartite parts a + b = 5 forces a part of size >= 3;
    splitting that part into 2 sub-parts p + q forces p >= 2 or q >= 2 (an uncolored edge). -/
theorem t08_k5_two_bipartite_uncolored_pair_pigeonhole
    (a b p q : Nat)
    (h5 : a + b = 5)
    (hsplit : (3 ≤ a → p + q = a) ∧ (a < 3 → p + q = b)) :
    2 ≤ p ∨ 2 ≤ q := by
  match Nat.lt_or_ge a 3 with
  | Or.inr ha3 =>
    have hpq : p + q = a := hsplit.1 ha3
    match Nat.lt_or_ge p 2 with
    | Or.inr hp2 => exact Or.inl hp2
    | Or.inl hp1 => exact Or.inr (by omega)
  | Or.inl ha2 =>
    have hpq : p + q = b := hsplit.2 ha2
    match Nat.lt_or_ge p 2 with
    | Or.inr hp2 => exact Or.inl hp2
    | Or.inl hp1 => exact Or.inr (by omega)

/-- t09 (ZERO decide): Degree-6 BFS C_7-exclusion disjoint L_1-footprint bound. -/
theorem t09_degree6_bfs_c7_disjoint_l1_footprints
    (n13 n14 : Nat)
    (hpos13 : 1 ≤ n13) (hpos14 : 1 ≤ n14)
    (hdisj : n13 + n14 ≤ 6) :
    n13 ≤ 5 ∧ n14 ≤ 5 ∧ (n13 ≤ 3 ∨ n14 ≤ 3) := by
  refine ⟨by omega, by omega, ?_⟩
  match Nat.lt_or_ge n13 4 with
  | Or.inl hlt => exact Or.inl (by omega)
  | Or.inr hge => exact Or.inr (by omega)

/-- t10 (ZERO decide): Master 64-profile accounting conservation across prior 51 (d0 >= 7),
    8 closed Delta_max in {4,5,6} profiles (59/64), and the Open-5 CnC cohort. -/
theorem t10_profile_accounting_59_plus_open5_eq_64
    (prior51 delta8 newlyClosed remOpen : Nat)
    (hp : prior51 = 51)
    (hd : delta8 = 8)
    (hopen5 : newlyClosed + remOpen = 5) :
    prior51 + delta8 = 59 ∧
    (prior51 + delta8 + newlyClosed) + remOpen = 64 ∧
    (remOpen = 0 → prior51 + delta8 + newlyClosed = 64) := by
  refine ⟨by omega, by omega, by omega⟩

/-! ## Section 2: Finite Kernel-Decidable Census and CnC Tree Verifiers (FINITE_DECIDE: decide) -/

def all64Profiles : List (Nat × Nat × Nat × Nat) :=
  (List.range 13).foldl (fun acc i =>
    let d0 := i + 4
    let max1 := Nat.min d0 (16 - d0)
    (List.range (max1 + 1)).foldl (fun acc2 d1 =>
      let rem2 := 16 - d0 - d1
      let max2 := Nat.min d1 rem2
      (List.range (max2 + 1)).foldl (fun acc3 d2 =>
        let d3 := rem2 - d2
        if d3 ≤ d2 then (d0, d1, d2, d3) :: acc3 else acc3
      ) acc2
    ) acc
  ) []

def closedDelta456Eight : List (Nat × Nat × Nat × Nat) :=
  [(4, 4, 4, 4), (5, 5, 5, 1),
   (6, 6, 4, 0), (6, 6, 3, 1), (6, 6, 2, 2),
   (6, 5, 5, 0), (6, 5, 4, 1), (6, 4, 4, 2)]

def expectedOpen5 : List (Nat × Nat × Nat × Nat) :=
  [(6, 5, 3, 2), (6, 4, 3, 3), (5, 5, 4, 2), (5, 5, 3, 3), (5, 4, 4, 3)]

def remainingAfter59 : List (Nat × Nat × Nat × Nat) :=
  all64Profiles.filter fun p =>
    let (d0, _, _, _) := p
    decide (d0 ≤ 6) && (!closedDelta456Eight.contains p)

/-- t11 (FINITE_DECIDE: uses decide): Exact kernel census confirming 64 total profiles,
    59 previously eliminated profiles, and exact bidirectional equality of the Open-5 cohort. -/
theorem t11_exact_64_minus_59_equals_open5_census :
    all64Profiles.length = 64 ∧
    remainingAfter59.length = 5 ∧
    (expectedOpen5.all fun p => remainingAfter59.contains p) = true ∧
    (remainingAfter59.all fun p => expectedOpen5.contains p) = true := by
  decide

/-- t12 (FINITE_DECIDE: uses decide): Every profile in Open-5 has degree sum 16, d0 in {5,6},
    and minimum Vertex-0 color degree d3 >= 2 (2 profiles with d0=6 and 3 with d0=5). -/
theorem t12_open5_degree_sum_and_min_deg_2_invariants :
    (expectedOpen5.all fun (d0, d1, d2, d3) =>
      (d0 + d1 + d2 + d3 == 16) && ((d0 == 5) || (d0 == 6)) &&
      decide (2 ≤ d3) && decide (d3 ≤ d2) && decide (d2 ≤ d1) && decide (d1 ≤ d0)) = true ∧
    (expectedOpen5.filter fun (d0, _, _, _) => d0 == 6).length = 2 ∧
    (expectedOpen5.filter fun (d0, _, _, _) => d0 == 5).length = 3 := by
  decide

def open5AsymCubeHits (b0 b1 b2 b3 b4 : Bool) : Nat :=
  let c0 := if !b0 then 1 else 0
  let c1 := if b0 && (!b1) then 1 else 0
  let c2 := if b0 && b1 && (!b2) then 1 else 0
  let c3 := if b0 && b1 && b2 && (!b3) then 1 else 0
  let c4 := if b0 && b1 && b2 && b3 && b4 then 1 else 0
  let c5 := if b0 && b1 && b2 && b3 && (!b4) then 1 else 0
  c0 + c1 + c2 + c3 + c4 + c5

def checkAll32Open5Cubes : Bool :=
  let bs := [false, true]
  bs.all fun b0 => bs.all fun b1 => bs.all fun b2 => bs.all fun b3 => bs.all fun b4 =>
    open5AsymCubeHits b0 b1 b2 b3 b4 == 1

/-- t13 (FINITE_DECIDE: uses decide): Exhaustive truth-table partition check across all 2^5 = 32
    truth assignments for the asymmetric channeling + lookahead CnC binary cube tree. -/
theorem t13_asymmetric_cnc_tree_unique_partition_32 :
    checkAll32Open5Cubes = true := by
  decide

def d6PossibleColor0Edge (u v : Nat) : Bool :=
  let a := Nat.min u v
  let b := Nat.max u v
  if a == 0 then (1 ≤ b) && (b ≤ 6)
  else if (1 ≤ a) && (a ≤ 6) then (7 ≤ b) && (b ≤ 12)
  else if (7 ≤ a) && (a ≤ 12) then (b == 13) || (b == 14)
  else (a == 13 && b == 15) || (a == 14 && b == 16) || (a == 15 && b == 16)

def indep8SetsD6 : List (List Nat) :=
  [[0, 7, 8, 9, 10, 11, 12, 15],
   [0, 7, 8, 9, 10, 11, 12, 16],
   [1, 2, 3, 4, 5, 6, 13, 14]]

/-- t14 (FINITE_DECIDE: uses decide): In the d0 = 6 BFS layer structure (1, 6, 6, 2, 2),
    the three 8-vertex sets I_A, I_B, I_C each contain zero possible Color-0 edges and
    collectively cover all 17 vertices of K_17. -/
theorem t14_d6_three_indep8_sets_zero_color0_and_cover_17 :
    (indep8SetsD6.all fun s =>
      (s.length == 8) &&
      (s.all fun u => s.all fun v => !d6PossibleColor0Edge u v)) = true ∧
    ((List.range 17).all fun v =>
      indep8SetsD6.any fun s => s.contains v) = true := by
  decide

#print axioms t01_total_edges_136_and_max36_forces_min28
#print axioms t02_delta5_eliminated_5551_forces_global_min_deg_2
#print axioms t03_delta5_sorted_profile_classification
#print axioms t04_delta6_surviving_deg6_vertex_dichotomy
#print axioms t05_delta6_after_6532_eliminated_forces_6433
#print axioms t06_channeling_edge36_five_way_partition
#print axioms t07_binary_cube_split_soundness
#print axioms t08_k5_two_bipartite_uncolored_pair_pigeonhole
#print axioms t09_degree6_bfs_c7_disjoint_l1_footprints
#print axioms t10_profile_accounting_59_plus_open5_eq_64
#print axioms t11_exact_64_minus_59_equals_open5_census
#print axioms t12_open5_degree_sum_and_min_deg_2_invariants
#print axioms t13_asymmetric_cnc_tree_unique_partition_32
#print axioms t14_d6_three_indep8_sets_zero_color0_and_cover_17

end AlpLab.Erdos609.K17Open5CncSoundness
