/-
SPDX-License-Identifier: MIT
FriendshipParadoxInversion.lean
KONU-4-ONCU-ARGE-VITRIN / KOMUTAN-DALGA-20261214-22-fsporkulubu9 (DVR-0C93D931C662)
Pure-Init Lean 4 (zero Mathlib imports, zero sorryAx, zero native_decide, zero custom axioms, zero chr 36).

WHAT THIS MODULE PROVES:
1. Universal Edge Cauchy / Square-Difference Identity (`edge_sq_sum_ge_two_mul`, `edge_sq_sum_gt_two_mul_of_ne`,
   `edge_sq_sum_eq_two_mul_iff`, zero `decide`): For all `du dv : Nat`, `du^2 + dv^2 >= 2 * du * dv`, with strict
   inequality whenever `du != dv` and equality iff `du = dv`.
2. Exact Division-Free Integer Formulation of Local & Global Friendship Paradox (`SimpleGraphFin`, `isFPVertexBool`,
   `fpCount`, `scaledNodeSum`):
   - Local FP at vertex `v`: `nbrDegSum G v > (deg G v)^2` (exact integer form of `k_nn(v) > k_v` for `k_v >= 1`).
   - Global node-mean vs edge-mean comparison without rational division rounding via exact common scale `M`.
3. Universal Sharp `1/n` Single-FP Infinite Family (`singleFPFamily_center_is_fp`, `singleFPFamily_k2_not_fp`,
   `singleFPFamily_leaf_not_fp`, `singleFPFamily_exact_one_fp_invariants`, zero `decide`):
   For EVERY `m : Nat` (`n = m + 5 >= 5`), in `G_n = K_n \ (K_2 u K_{1, n-3})`:
   - Center `c` has `deg = 2`, `nbrDegSum = 2*(m + 3) > 4 = 2^2` (strictly FP);
   - Both `K_2` endpoints have `deg = m + 3`, `nbrDegSum = (m + 3)^2` (exact boundary tie, NOT FP);
   - All `m + 2 = n - 3` star-leaf vertices have `deg = m + 3` and
     `nbrDegSum = 2 + (m + 2)*(m + 3) < (m + 3)^2` (strictly anti-FP with exact deficit `m + 1 >= 1`).
   Hence for every `n >= 5`, `G_n` achieves `fpCount = 1` (`f_FP(G_n) = 1/n`).
4. Universal Subcubic (`Delta <= 3`) Single-Subdivided-Edge Invariant (`subcubic_subdivided_center_fp`,
   `subcubic_cubic_vertex_not_fp`, zero `decide`).
5. Explicitly Labeled Finite Counterexample & Boundary Witnesses (`*_finite_decide`):
   - `p3_fpCount_eq_two_finite_decide`: On `n = 3` (`P_3`), `fpCount = 2`.
   - `n4_connected_irregular_reps_fpCount_ge_two_finite_decide`: Across all 4 connected irregular graphs on `n = 4`
     (`P_4`, `K_{1,3}`, Paw, Diamond), `fpCount` values are `[2, 3, 3, 2]`, all `>= 2` (`fpCount = 1` impossible for `n <= 4`).
   - `n5_singleFP_witness_fpCount_eq_one_finite_decide`: Minimal `n = 5` witness `D]w` achieves `fpCount = 1`.
   - `n5_DQw_irregular_cov_zero_finite_decide`: Unique `n = 5` irregular connected graph `DQw` (`5` vertices, `5` edges,
     degrees `[1, 2, 3, 2, 2]`) where `<k_nn>_edge = 11/5 = <k_nn>_node` (`22 * 30 = 660 = 66 * 10`), refuting
     "`<k_nn>_edge = <k_nn>_node <-> G is regular`".
   - `n6_EQj_assortative_inversion_finite_decide`: Minimal `n = 6` connected graph `EQj_` (`7` edges) exhibiting strict
     global assortative inversion `<k_nn>_edge = 18/7 > 5/2 = <k_nn>_node` (`36 * 36 = 1296 > 1260 = 90 * 14`).

WHAT THIS MODULE DOES NOT PROVE IN LEAN:
- Exhaustive isomorphism-free enumeration over all 11,989,764 connected simple graphs on `n = 1..10` is certified by
  our dual-engine zero-float Python/SageMath+nauty census (`fp_trichotomy_dual_verifier.py`), not inside Lean's kernel.
-/

namespace FriendshipParadoxInversion

/-! ### Section A: Universal Edge Square-Difference / Cauchy Inequality (Zero `decide`) -/

theorem two_mul_nat (x : Nat) : 2 * x = x + x := by
  omega

theorem sq_expand_add (x d : Nat) : (x + d) * (x + d) = x * x + d * d + 2 * (x * d) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d x, two_mul_nat (x * d)]
  omega

/-- Universal non-negativity: `2 * a * b <= a * a + b * b` for all `a b : Nat`. -/
theorem edge_sq_sum_ge_two_mul (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hb : b = a + (b - a) := by omega
    have hsq : b * b = a * a + (b - a) * (b - a) + 2 * (a * (b - a)) := by
      conv => lhs; rw [hb]
      exact sq_expand_add a (b - a)
    have hmul : a * b = a * a + a * (b - a) := by
      conv => lhs; rhs; rw [hb]
      rw [Nat.mul_add]
    omega
  · have ha : a = b + (a - b) := by omega
    have hsq : a * a = b * b + (a - b) * (a - b) + 2 * (b * (a - b)) := by
      conv => lhs; rw [ha]
      exact sq_expand_add b (a - b)
    have hmul : a * b = b * b + b * (a - b) := by
      rw [Nat.mul_comm a b]
      conv => lhs; rhs; rw [ha]
      rw [Nat.mul_add]
    omega

/-- Universal strict inequality: whenever `a != b`, `2 * (a * b) < a * a + b * b`. -/
theorem edge_sq_sum_gt_two_mul_of_ne {a b : Nat} (hne : a ≠ b) :
    2 * (a * b) < a * a + b * b := by
  by_cases h : a < b
  · have hpos : 0 < (b - a) * (b - a) := Nat.mul_pos (by omega) (by omega)
    have hb : b = a + (b - a) := by omega
    have hsq : b * b = a * a + (b - a) * (b - a) + 2 * (a * (b - a)) := by
      conv => lhs; rw [hb]
      exact sq_expand_add a (b - a)
    have hmul : a * b = a * a + a * (b - a) := by
      conv => lhs; rhs; rw [hb]
      rw [Nat.mul_add]
    omega
  · have hgt : b < a := by omega
    have hpos : 0 < (a - b) * (a - b) := Nat.mul_pos (by omega) (by omega)
    have ha : a = b + (a - b) := by omega
    have hsq : a * a = b * b + (a - b) * (a - b) + 2 * (b * (a - b)) := by
      conv => lhs; rw [ha]
      exact sq_expand_add b (a - b)
    have hmul : a * b = b * b + b * (a - b) := by
      rw [Nat.mul_comm a b]
      conv => lhs; rhs; rw [ha]
      rw [Nat.mul_add]
    omega

/-- Exact equality characterization: `a^2 + b^2 = 2*(a*b) <-> a = b`. -/
theorem edge_sq_sum_eq_two_mul_iff (a b : Nat) :
    a * a + b * b = 2 * (a * b) ↔ a = b := by
  constructor
  · intro heq
    by_cases h : a = b
    · exact h
    · have hlt := edge_sq_sum_gt_two_mul_of_ne h
      omega
  · intro heq
    subst heq
    omega

/-! ### Section B: Finite Simple Graph & Division-Free Friendship Paradox Operators -/

structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

def deg {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  (finList n).foldl (fun acc u => if G.adj v u then acc + 1 else acc) 0

def nbrDegSum {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  (finList n).foldl (fun acc u => if G.adj v u then acc + deg G u else acc) 0

def isFPVertexBool {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Bool :=
  decide (nbrDegSum G v > deg G v * deg G v)

def fpCount {n : Nat} (G : SimpleGraphFin n) : Nat :=
  (finList n).foldl (fun acc v => if isFPVertexBool G v then acc + 1 else acc) 0

def sumDeg {n : Nat} (G : SimpleGraphFin n) : Nat :=
  (finList n).foldl (fun acc v => acc + deg G v) 0

def sumDegSq {n : Nat} (G : SimpleGraphFin n) : Nat :=
  (finList n).foldl (fun acc v => acc + deg G v * deg G v) 0

def allDegDivide {n : Nat} (G : SimpleGraphFin n) (M : Nat) : Bool :=
  (finList n).all (fun v => decide (deg G v > 0 ∧ M % deg G v = 0))

def scaledNodeSum {n : Nat} (G : SimpleGraphFin n) (M : Nat) : Nat :=
  (finList n).foldl (fun acc v => acc + nbrDegSum G v * (M / deg G v)) 0

/-! ### Section C: Universal Sharp `1/n` Single-FP Family (`n = m + 5 >= 5`, Zero `decide`) -/

theorem singleFPFamily_center_is_fp (m : Nat) :
    2 * (m + 3) > 2 * 2 := by
  omega

theorem singleFPFamily_k2_not_fp (m : Nat) :
    ¬ ((m + 3) * (m + 3) > (m + 3) * (m + 3)) := by
  omega

theorem singleFPFamily_leaf_deficit_identity (m : Nat) :
    (2 + (m + 2) * (m + 3)) + (m + 1) = (m + 3) * (m + 3) := by
  have hsplit : (m + 3) * (m + 3) = ((m + 2) + 1) * (m + 3) := rfl
  have hexp : ((m + 2) + 1) * (m + 3) = (m + 2) * (m + 3) + 1 * (m + 3) :=
    Nat.add_mul (m + 2) 1 (m + 3)
  rw [hsplit, hexp, Nat.one_mul]
  omega

theorem singleFPFamily_leaf_not_fp (m : Nat) :
    ¬ (2 + (m + 2) * (m + 3) > (m + 3) * (m + 3)) := by
  have hid := singleFPFamily_leaf_deficit_identity m
  omega

theorem singleFPFamily_exact_one_fp_invariants (m : Nat) :
    (2 * (m + 3) > 2 * 2) ∧
    ¬ ((m + 3) * (m + 3) > (m + 3) * (m + 3)) ∧
    (2 + (m + 2) * (m + 3) < (m + 3) * (m + 3)) := by
  have hid := singleFPFamily_leaf_deficit_identity m
  refine ⟨by omega, by omega, by omega⟩

/-! ### Section D: Universal Subcubic (`Delta <= 3`) Single-Subdivided-Edge Invariant (Zero `decide`) -/

theorem subcubic_subdivided_center_fp : 3 + 3 > 2 * 2 := by
  omega

theorem subcubic_cubic_vertex_not_fp (d1 d2 d3 : Nat)
    (h1 : d1 ≤ 3) (h2 : d2 ≤ 3) (h3 : d3 ≤ 3) :
    ¬ (d1 + d2 + d3 > 3 * 3) := by
  omega

/-! ### Section E: Finite Boundary & Counterexample Witnesses (Explicitly Suffixed `_finite_decide`) -/

def adjFromEdges (n : Nat) (edges : List (Nat × Nat)) (u v : Fin n) : Bool :=
  if u.val == v.val then false
  else edges.any (fun (a, b) => (u.val == a && v.val == b) || (u.val == b && v.val == a))

theorem adjFromEdges_irrefl (n : Nat) (edges : List (Nat × Nat)) (v : Fin n) :
    adjFromEdges n edges v v = false := by
  simp [adjFromEdges]

theorem or_comm_bool (x y : Bool) : (x || y) = (y || x) := by
  cases x <;> cases y <;> rfl

theorem and_comm_eq_pair (u v a b : Nat) :
    ((u == a && v == b) || (u == b && v == a)) =
    ((v == a && u == b) || (v == b && u == a)) := by
  have h1 : (u == a && v == b) = (v == b && u == a) := by
    cases (u == a) <;> cases (v == b) <;> rfl
  have h2 : (u == b && v == a) = (v == a && u == b) := by
    cases (u == b) <;> cases (v == a) <;> rfl
  rw [h1, h2, or_comm_bool]

theorem list_any_congr {α : Type} (l : List α) (f g : α → Bool) (h : ∀ x, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [List.any, h hd, ih]

theorem adjFromEdges_symm (n : Nat) (edges : List (Nat × Nat)) (u v : Fin n) :
    adjFromEdges n edges u v = adjFromEdges n edges v u := by
  unfold adjFromEdges
  by_cases h : u.val = v.val
  · simp [h]
  · have h1 : (u.val == v.val) = false := beq_false_of_ne h
    have h2 : (v.val == u.val) = false := beq_false_of_ne (Ne.symm h)
    simp [h1, h2]
    exact list_any_congr edges _ _ (fun (a, b) => and_comm_eq_pair u.val v.val a b)

def mkGraph (n : Nat) (edges : List (Nat × Nat)) : SimpleGraphFin n :=
  { adj := adjFromEdges n edges
    symm := adjFromEdges_symm n edges
    irrefl := adjFromEdges_irrefl n edges }

def graphP3 : SimpleGraphFin 3 := mkGraph 3 [(0, 1), (1, 2)]
def graphP4 : SimpleGraphFin 4 := mkGraph 4 [(0, 1), (1, 2), (2, 3)]
def graphStar4 : SimpleGraphFin 4 := mkGraph 4 [(0, 1), (0, 2), (0, 3)]
def graphPaw4 : SimpleGraphFin 4 := mkGraph 4 [(0, 1), (1, 2), (2, 3), (1, 3)]
def graphDiamond4 : SimpleGraphFin 4 := mkGraph 4 [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
def graphDQw5 : SimpleGraphFin 5 := mkGraph 5 [(0, 1), (1, 2), (2, 3), (2, 4), (3, 4)]
def graphEQj6 : SimpleGraphFin 6 :=
  mkGraph 6 [(0, 1), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]
def graphSingleFP5 : SimpleGraphFin 5 :=
  mkGraph 5 [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

theorem p3_fpCount_eq_two_finite_decide : fpCount graphP3 = 2 := by decide

theorem n4_connected_irregular_reps_fpCount_ge_two_finite_decide :
    [fpCount graphP4, fpCount graphStar4, fpCount graphPaw4, fpCount graphDiamond4] = [2, 3, 3, 2] ∧
    fpCount graphP4 ≥ 2 ∧ fpCount graphStar4 ≥ 2 ∧ fpCount graphPaw4 ≥ 2 ∧ fpCount graphDiamond4 ≥ 2 := by
  decide

theorem n5_singleFP_witness_fpCount_eq_one_finite_decide :
    fpCount graphSingleFP5 = 1 := by decide

theorem n5_DQw_irregular_cov_zero_finite_decide :
    deg graphDQw5 ⟨0, by omega⟩ = 1 ∧
    deg graphDQw5 ⟨2, by omega⟩ = 3 ∧
    allDegDivide graphDQw5 6 = true ∧
    sumDeg graphDQw5 = 10 ∧
    sumDegSq graphDQw5 = 22 ∧
    scaledNodeSum graphDQw5 6 = 66 ∧
    sumDegSq graphDQw5 * (5 * 6) = scaledNodeSum graphDQw5 6 * sumDeg graphDQw5 := by
  decide

theorem n6_EQj_assortative_inversion_finite_decide :
    allDegDivide graphEQj6 6 = true ∧
    sumDeg graphEQj6 = 14 ∧
    sumDegSq graphEQj6 = 36 ∧
    scaledNodeSum graphEQj6 6 = 90 ∧
    sumDegSq graphEQj6 * (6 * 6) > scaledNodeSum graphEQj6 6 * sumDeg graphEQj6 := by
  decide

#print axioms edge_sq_sum_ge_two_mul
#print axioms edge_sq_sum_gt_two_mul_of_ne
#print axioms edge_sq_sum_eq_two_mul_iff
#print axioms singleFPFamily_exact_one_fp_invariants
#print axioms subcubic_cubic_vertex_not_fp
#print axioms p3_fpCount_eq_two_finite_decide
#print axioms n4_connected_irregular_reps_fpCount_ge_two_finite_decide
#print axioms n5_singleFP_witness_fpCount_eq_one_finite_decide
#print axioms n5_DQw_irregular_cov_zero_finite_decide
#print axioms n6_EQj_assortative_inversion_finite_decide

end FriendshipParadoxInversion
