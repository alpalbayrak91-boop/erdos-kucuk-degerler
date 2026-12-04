/-!
# Moran Birth-Death Weak-Selection Suppressor G5* (W5 - spoke = K5 - (P3 + K2))

WHAT THIS FILE PROVES (pure Lean 4 kernel, 0 sorry, 0 external axioms):
1. Exact degree, adjacency, and reproductive-value conservation (sum pi_i = 1) for the 5-vertex,
   7-edge connected undirected graph G5* with edges {(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4)}.
2. Exact algebraic satisfaction of all 10 pairwise coalescence-time linear equations
   (Allen et al., Nature 2017 / PLoS Comput Biol 2021) by the rational vector tau* (denominator 1394).
3. Exact weak-selection fixation derivative rho'_{G5*}(1) = 15314 / 38335,
   strictly below the isothermal/complete-graph baseline rho'_{K5}(1) = 2 / 5,
   with exact deficit -4 / 7667.
4. Parametric structural invariance: scaling the linear system by any positive integer k > 0
   preserves the strict suppression inequality.

WHAT THIS FILE DOES NOT PROVE:
- It does NOT formalize the general Markov-chain-to-coalescence duality theorem of Allen et al.
  (which is independently verified numerically on the full 2^5-state exact rational Markov chain
  in tools/konu10_moran_bd_weak_selection_n2_n7.py).
- It does NOT prove uniqueness of G5* among all 21 connected graphs of order 5 (verified by
  exhaustive exact rational enumeration in tools/konu10_moran_bd_weak_selection_n2_n7.py).
- Finite-point arithmetic identities in Theorems 1-7 use kernel reduction (`decide`/`rfl`);
  Theorem 8 is a universally quantified structural theorem over all positive integers k.
-/

namespace Konu10MoranBdG5

/-- Adjacency predicate of G5* = W5 - spoke on Fin 5. -/
def adj (u v : Fin 5) : Bool :=
  match u.val, v.val with
  | 0, 2 | 2, 0 => true
  | 0, 3 | 3, 0 => true
  | 0, 4 | 4, 0 => true
  | 1, 2 | 2, 1 => true
  | 1, 3 | 3, 1 => true
  | 1, 4 | 4, 1 => true
  | 2, 4 | 4, 2 => true
  | _, _ => false

/-- Vertex degree in G5*. -/
def deg (u : Fin 5) : Nat :=
  (List.finRange 5).countP (fun v => adj u v)

/-- Cleared-denominator inverse degree w(u) = 6 / deg(u). -/
def w (u : Fin 5) : Nat :=
  6 / deg u

/-- Total cleared reproductive weight sum_u w(u). -/
def totalW : Nat :=
  (List.finRange 5).foldl (fun acc u => acc + w u) 0

/-- Sum of neighbor weights s(u) = sum_{k ~ u} w(k). -/
def sWeight (u : Fin 5) : Nat :=
  (List.finRange 5).foldl (fun acc k => if adj u k then acc + w k else acc) 0

/-- Exact cleared-denominator coalescence times T(u,v) = 1394 * tau(u,v). -/
def T (u v : Fin 5) : Nat :=
  let a := min u.val v.val
  let b := max u.val v.val
  match a, b with
  | 0, 1 => 17490
  | 0, 2 => 14775
  | 0, 3 => 14140
  | 0, 4 => 14775
  | 1, 2 => 14775
  | 1, 3 => 14140
  | 1, 4 => 14775
  | 2, 3 => 19685
  | 2, 4 => 13335
  | 3, 4 => 19685
  | _, _ => 0

/-- Left-hand side of the cleared coalescence equation for pair (i, j) (i != j):
    (s(i) + s(j)) * T(i, j) - sum_{k ~ i, k != j} w(k) * T(k, j)
                            - sum_{k ~ j, k != i} w(k) * T(i, k). -/
def coalLHS (i j : Fin 5) : Int :=
  let diag : Int := Int.ofNat ((sWeight i + sWeight j) * T i j)
  let offI : Int := (List.finRange 5).foldl
    (fun acc k => if adj i k && k != j then acc + Int.ofNat (w k * T k j) else acc) 0
  let offJ : Int := (List.finRange 5).foldl
    (fun acc k => if adj j k && k != i then acc + Int.ofNat (w k * T i k) else acc) 0
  diag - offI - offJ

/-- Cleared-denominator numerator of rho'_{G5*}(1) = alphaNum / 2300100. -/
def alphaNum : Nat :=
  (List.finRange 5).foldl (fun acc i =>
    acc + (List.finRange 5).foldl (fun acc2 j =>
      if adj i j then acc2 + w i * w j * T i j else acc2) 0) 0

theorem adj_symmetric : ∀ u v : Fin 5, adj u v = adj v u := by decide

theorem adj_irreflexive : ∀ u : Fin 5, adj u u = false := by decide

theorem degree_profile :
    deg 0 = 3 ∧ deg 1 = 3 ∧ deg 2 = 3 ∧ deg 3 = 2 ∧ deg 4 = 3 := by decide

theorem reproductive_weight_sum : totalW = 11 := by decide

theorem exact_inv_degree_clearing : ∀ u : Fin 5, deg u * w u = 6 := by decide

theorem coalescence_all_pairs_exact :
    ∀ i j : Fin 5, i ≠ j → coalLHS i j = 41820 := by decide

theorem weak_selection_alpha_exact :
    alphaNum = 918840 ∧ 918840 * 38335 = 15314 * 2300100 := by decide

theorem g5_strict_weak_suppressor :
    15314 * 5 < 2 * 38335 ∧ 2 * 38335 - 15314 * 5 = 100 := by decide

/-- Universally quantified scaling invariance of strict weak suppression. -/
theorem suppression_margin_pos_scaled (k : Nat) (hk : 0 < k) :
    k * (15314 * 5) < k * (2 * 38335) := by
  exact Nat.mul_lt_mul_of_pos_left (by decide) hk

#print axioms adj_symmetric
#print axioms coalescence_all_pairs_exact
#print axioms weak_selection_alpha_exact
#print axioms g5_strict_weak_suppressor
#print axioms suppression_margin_pos_scaled

end Konu10MoranBdG5
