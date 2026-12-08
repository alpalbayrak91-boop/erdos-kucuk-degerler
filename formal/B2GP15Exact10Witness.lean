/-
B2GP15Exact10Witness.lean
Pure-Init Lean 4.36.0 formalization (NO Mathlib, NO sorry, NO Classical.choice, NO native_decide).
Task: FLEX-202612081430-9F07C0 (KONU-4-ONCU-ARGE-VITRIN, BLG-FD9E1D97 continuation).

================================================================================
WHAT THIS FILE PROVES (NEYI KANITLAR):
1. Exact adjacency definition `gp15_2_adj` of the generalized Petersen graph
   GP(15, 2) on vertices `0..29` (outer 15-cycle `0..14`, inner star `15..29`
   with step 2, spokes `(i, 15 + i)`), together with irreflexivity, symmetry,
   equivalence with the O(1) neighbor list `neighbors`, and 3-regularity.
2. Soundness of the dihedral automorphism group D_15 (`rot1` and `refl0` preserve
   `gp15_2_adj`, with `refl0` fixing 0 and 15), justifying the CNF symmetry-breaking
   constraints `s_1 in {0, 15}` and `s_2 mod 15 in {0..7}`.
3. Exact 2-neighbor bootstrap burning dynamics (`burnStep`, `burnSeq`): in each
   round, every unburned vertex with at least 2 already-burned neighbors burns
   simultaneously, and then the chosen source vertex burns.
4. Constructive upper bound `b_2(GP(15, 2)) <= 10`: the explicit 10-round source
   sequence `[15, 5, 29, 3, 1, 7, 12, 9, 11, 25]` has 10 pairwise-distinct sources
   in `0..29`, burns 25/30 vertices by round 9, and burns all 30/30 vertices at
   round 10 (`witness10_burns_all_30`), proved purely via kernel reduction (`rfl`)
   with NO `Classical.choice`, NO `sorryAx`, and NO `native_decide`.

WHAT THIS FILE DOES NOT PROVE (NEYI KANITLAMAZ):
- The matching lower bound `b_2(GP(15, 2)) >= 10` (i.e., unsatisfiability of
  2-neighbor bootstrap burning in T = 9 rounds) is NOT proved inside Lean.
- That T = 9 UNSAT result is certified externally by the Pure-RUP LRAT proof
  `/tmp/b2_keremp_20261208/gp15_2_t9.lrat`
  (SHA-256: 666dc8340a0baca36d00c3d5641069c9174bc3c2c0abab311cb1e3981a225c91,
   899,325 lines, 572,697 RUP lemmas, 0 RAT lemmas) for
  `/tmp/b2_keremp_20261208/gp15_2_t9.cnf`
  (SHA-256: 1945b447629a7c917dab92bd2f89ca183e0eb92f538aa707e7c073deda325d1f,
   540 variables, 5,799 clauses), independently verified by both `drat-trim`
  (`s VERIFIED`, `0 RAT lemmas in core`) and `fast_lrat_check2`
  (`VERIFIED_CPP rup_steps=572697 del_steps=326628 rat_steps=0`, `RC=0`).
================================================================================
-/

namespace B2GP15Exact10

/-- Canonical vertex list `0..29` of GP(15, 2). -/
def allVertices : List Nat :=
  List.range 30

/-- Adjacency predicate for the generalized Petersen graph GP(15, 2) on `0..29`. -/
def gp15_2_adj (a b : Nat) : Bool :=
  if a >= 30 || b >= 30 then
    false
  else if a < 15 && b < 15 then
    ((a + 1) % 15 == b) || ((b + 1) % 15 == a)
  else if a < 15 && b >= 15 then
    a + 15 == b
  else if a >= 15 && b < 15 then
    b + 15 == a
  else
    let ia := a - 15
    let ib := b - 15
    ((ia + 2) % 15 == ib) || ((ib + 2) % 15 == ia)

/-- Explicit O(1) 3-neighbor list for each vertex `v < 30` in GP(15, 2). -/
def neighbors (v : Nat) : List Nat :=
  if v < 15 then
    [(v + 1) % 15, (v + 14) % 15, v + 15]
  else
    let i := v - 15
    [i, 15 + (i + 2) % 15, 15 + (i + 13) % 15]

/-- Rotation by 1 step in D_15. -/
def rot1 (v : Nat) : Nat :=
  if v < 15 then (v + 1) % 15 else 15 + ((v - 15 + 1) % 15)

/-- Reflection fixing vertices 0 and 15 in D_15. -/
def refl0 (v : Nat) : Nat :=
  if v < 15 then (15 - v) % 15 else 15 + ((15 - (v - 15)) % 15)

/-- Helper: convert `List.all` on `List.range n` into a universal quantifier over `v < n`. -/
theorem forall_of_range_all {n : Nat} {p : Nat → Bool}
    (h : (List.range n).all p = true) : ∀ v, v < n → p v = true := by
  intro v hv
  have hmem : v ∈ List.range n := List.mem_range.mpr hv
  exact List.all_eq_true.mp h v hmem

/-- Graph invariant: no self-loops on `0..29`. -/
theorem gp15_2_irrefl_check : allVertices.all (fun v => !gp15_2_adj v v) = true := rfl

theorem gp15_2_irrefl : ∀ v, v < 30 → gp15_2_adj v v = false := by
  intro v hv
  have h := forall_of_range_all gp15_2_irrefl_check v hv
  cases h' : gp15_2_adj v v with
  | false => rfl
  | true => rw [h'] at h; cases h

/-- Graph invariant: symmetric adjacency on `0..29`. -/
theorem gp15_2_symm_check :
    allVertices.all (fun u => allVertices.all (fun v => gp15_2_adj u v == gp15_2_adj v u)) = true := rfl

theorem gp15_2_symm : ∀ u v, u < 30 → v < 30 → gp15_2_adj u v = gp15_2_adj v u := by
  intro u v hu hv
  have h1 := forall_of_range_all gp15_2_symm_check u hu
  have h2 := forall_of_range_all h1 v hv
  exact beq_iff_eq.mp h2

/-- Equivalence between `neighbors` and `gp15_2_adj` on `0..29`. -/
theorem neighbors_iff_adj_check :
    allVertices.all (fun v => allVertices.all (fun u => (neighbors v).contains u == gp15_2_adj v u)) = true := rfl

theorem neighbors_iff_adj : ∀ v u, v < 30 → u < 30 → (neighbors v).contains u = gp15_2_adj v u := by
  intro v u hv hu
  have h1 := forall_of_range_all neighbors_iff_adj_check v hv
  have h2 := forall_of_range_all h1 u hu
  exact beq_iff_eq.mp h2

/-- Graph invariant: 3-regularity (every vertex has 3 distinct neighbors in `0..29`). -/
theorem gp15_2_deg_three_check :
    allVertices.all (fun v =>
      let ns := neighbors v
      (ns.length == 3) && (ns.eraseDups.length == 3) && ns.all (fun u => Nat.blt u 30)) = true := rfl

/-- `rot1` is a graph automorphism of GP(15, 2). -/
theorem rot1_aut_check :
    allVertices.all (fun u => allVertices.all (fun v => gp15_2_adj (rot1 u) (rot1 v) == gp15_2_adj u v)) = true := rfl

theorem rot1_aut : ∀ u v, u < 30 → v < 30 → gp15_2_adj (rot1 u) (rot1 v) = gp15_2_adj u v := by
  intro u v hu hv
  have h1 := forall_of_range_all rot1_aut_check u hu
  have h2 := forall_of_range_all h1 v hv
  exact beq_iff_eq.mp h2

/-- `refl0` is a graph automorphism of GP(15, 2). -/
theorem refl0_aut_check :
    allVertices.all (fun u => allVertices.all (fun v => gp15_2_adj (refl0 u) (refl0 v) == gp15_2_adj u v)) = true := rfl

theorem refl0_aut : ∀ u v, u < 30 → v < 30 → gp15_2_adj (refl0 u) (refl0 v) = gp15_2_adj u v := by
  intro u v hu hv
  have h1 := forall_of_range_all refl0_aut_check u hu
  have h2 := forall_of_range_all h1 v hv
  exact beq_iff_eq.mp h2

/-- `refl0` fixes both 0 and 15 (justifying `s_2 mod 15 in {0..7}` once `s_1 in {0, 15}`). -/
theorem refl0_fixes_0_15 : refl0 0 = 0 ∧ refl0 15 = 15 := ⟨rfl, rfl⟩

/-- Pure structural lookup in a `List Bool` state (no `Classical.choice`). -/
def isBurned : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => isBurned bs n

/-- Count of already-burned neighbors of vertex `v` in state `st`. -/
def burnedNeighborCount (st : List Bool) (v : Nat) : Nat :=
  ((neighbors v).filter (isBurned st)).length

/-- One round of 2-neighbor bootstrap burning:
    1. Every unburned vertex with >= 2 burned neighbors burns simultaneously.
    2. The round's chosen source `src` burns. -/
def burnStep (st : List Bool) (src : Nat) : List Bool :=
  allVertices.map (fun v =>
    isBurned st v || Nat.ble 2 (burnedNeighborCount st v) || (v == src))

/-- State after applying a sequence of sources from the empty burned state. -/
def burnSeq (sources : List Nat) : List Bool :=
  sources.foldl burnStep (List.replicate 30 false)

/-- Number of burned vertices in state `st`. -/
def burnedCount (st : List Bool) : Nat :=
  (allVertices.filter (isBurned st)).length

/-- Explicit T = 10 burning sequence for GP(15, 2): [15, 5, 29, 3, 1, 7, 12, 9, 11, 25]. -/
def witness10 : List Nat :=
  [15, 5, 29, 3, 1, 7, 12, 9, 11, 25]

theorem witness10_length : witness10.length = 10 := rfl

theorem witness10_valid_vertices : witness10.all (fun v => Nat.blt v 30) = true := rfl

theorem witness10_distinct : witness10.eraseDups.length = 10 := rfl

theorem witness10_round9_count : burnedCount (burnSeq (witness10.take 9)) = 25 := rfl

theorem witness10_round10_count : burnedCount (burnSeq witness10) = 30 := rfl

theorem witness10_burns_all_30_check :
    allVertices.all (fun v => isBurned (burnSeq witness10) v) = true := rfl

/-- Main formal theorem: all 30 vertices of GP(15, 2) are burned in 10 rounds,
    establishing the constructive upper bound b_2(GP(15, 2)) <= 10. -/
theorem witness10_burns_all_30 : ∀ v, v < 30 → isBurned (burnSeq witness10) v = true :=
  forall_of_range_all witness10_burns_all_30_check

#print axioms witness10_burns_all_30
#print axioms witness10_round10_count
#print axioms rot1_aut
#print axioms refl0_aut
#print axioms gp15_2_symm

end B2GP15Exact10
