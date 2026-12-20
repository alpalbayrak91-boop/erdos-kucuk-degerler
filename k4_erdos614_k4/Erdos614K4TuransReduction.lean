-- SPDX-License-Identifier: MIT
/-
  Erdos Problem #614 (k = 4 slice): Complement Turan Reduction, ERSS Split-Graph
  Comparison, & Concrete Extremal Witnesses H_6 .. H_13
  ==============================================================================
  Pure-Init Lean 4.36.0 (zero Mathlib dependency, zero sorry, zero custom axioms).

  EXPLICIT VERIFICATION BOUNDARY:
  1. UNIVERSAL THEOREMS (proved WITHOUT `decide`):
     - `complement_degree_sum`: On any 6-vertex graph, deg_G(v) + deg_{G_bar}(v) = 5.
     - `duality_max_ge4_iff_min_le1`: For every 6-vertex graph G, there exists v with
       deg_G(v) >= 4 iff there exists v with deg_{G_bar}(v) <= 1.
     - `admissible_subgraph_monotone`: Deleting edges from an F_4-free graph preserves
       F_4-freeness (universal monotonicity, justifying induced-to-noninduced reduction).
     - `bridge_gluing_case_split`: Exhaustive partition of 6-subset sizes across a
       5-vertex block A and complementary block B.
     - `triangle_free_triple_nonbridge_deg_le1`: In any triangle-free triple {x, y, z},
       at least one non-bridge vertex in {y, z} has internal degree <= 1.
     - `erss_split_complement_identity`: For all n >= 6, (n - 5)*(n - 6) + 8*(n - 5) +
       2*(n + 5) = n*(n - 1), connecting K_5 + (n - 5) leaves of n + 5 edges to the
       Erdos-Reid-Schelp-Staton 1996 split-graph formula F_0(n, 4).
     - `erss_strict_improvement_of_excess`: Whenever an admissible complement H_n has
       e >= n + 5 + gap edges (with e <= C(n, 2)), the primal upper bound C(n, 2) - e
       strictly improves upon F_0(n, 4) = C(n, 2) - (n + 5) by at least `gap`.
  2. FINITE WITNESS & TABLE CHECKS (proved via `decide` / `rfl` on concrete graphs):
     - `witness_H6_valid`  (n = 6,  11 edges => g(6,4) >= 11,  f(6,4) <= 4)
     - `witness_H7_valid`  (n = 7,  12 edges => g(7,4) >= 12,  f(7,4) <= 9)
     - `witness_H8_valid`  (n = 8,  13 edges => g(8,4) >= 13,  f(8,4) <= 15)
     - `witness_H9_valid`  (n = 9,  15 edges => g(9,4) >= 15,  f(9,4) <= 21 < F_0=22)
     - `witness_H10_valid` (n = 10, 17 edges => g(10,4) >= 17, f(10,4) <= 28 < F_0=30)
     - `witness_H11_valid` (n = 11, 18 edges => g(11,4) >= 18, f(11,4) <= 37 < F_0=39)
     - `witness_H12_valid` (n = 12, 20 edges => g(12,4) >= 20, f(12,4) <= 46 < F_0=49)
     - `witness_H13_valid` (n = 13, 22 edges => g(13,4) >= 22, f(13,4) <= 56 < F_0=60)
     - `erss_gap_table_6_to_13` (`rfl` check of [0, 0, 0, 1, 2, 2, 3, 4])
  3. NOT PROVED IN THIS FILE:
     - Matching UNSAT upper bounds g(n,4) <= m for n = 6..14 (certified externally via
       the zero-dependency branch-and-bound solver in `verify_erdos614_k4.py`, C++17,
       CaDiCaL195, and Z3; universal double-counting bounds live in
       `Erdos614K4N12_14DoubleCounting20261219.lean`).
-/

namespace Erdos614K4

/-- Simple undirected graph on Fin n represented by a symmetric, irreflexive relation. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v, adj u v = adj v u
  loopless : forall u, adj u u = false

/-- Complement of a simple graph on Fin n. -/
def complement {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := if u == v then false else !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, G.symm u v]
  loopless u := by simp

/-- Count of elements in a list satisfying predicate p. -/
def countP {a : Type} (p : a -> Bool) : List a -> Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

theorem countP_le_of_imp {a : Type} (p q : a -> Bool) (l : List a)
    (h : forall x, p x = true -> q x = true) : countP p l <= countP q l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countP]
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => simp; omega
      | true => simp; omega
    | true =>
      have hq : q x = true := h x hp
      simp [hq]
      omega

theorem countP_add_compl {a : Type} (p : a -> Bool) (l : List a) :
    countP p l + countP (fun x => !(p x)) l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP, List.length]
    by_cases hx : p x = true
    · simp [hx]; omega
    · have hf : p x = false := Bool.eq_false_iff.mpr hx
      simp [hf]; omega

/-- Induced degree of vertex v inside a list of distinct vertices S. -/
def degIn {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) (v : Fin n) : Nat :=
  countP (fun u => G.adj v u) S

/-- List of all vertices of Fin 6. -/
def allFin6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- Universal Theorem 1 (NO `decide`): On any 6-vertex graph, deg_G(v) + deg_{G_bar}(v) = 5. -/
theorem complement_degree_sum (G : SimpleGraph 6) (v : Fin 6) :
    degIn G allFin6 v + degIn (complement G) allFin6 v = 5 := by
  have hsum : countP (fun u => G.adj v u) allFin6 +
              countP (fun u => !(G.adj v u)) allFin6 = 6 :=
    countP_add_compl (fun u => G.adj v u) allFin6
  have hdiff : countP (fun u => !(G.adj v u)) allFin6 =
               countP (fun u => (complement G).adj v u) allFin6 + 1 := by
    match v with
    | ⟨0, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨1, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨2, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨3, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨4, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨5, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
  unfold degIn
  omega

/-- Universal Theorem 2 (NO `decide`): Complement duality on 6-vertex graphs:
    exists v with deg_G(v) >= 4  <->  exists v with deg_{G_bar}(v) <= 1. -/
theorem duality_max_ge4_iff_min_le1 (G : SimpleGraph 6) :
    (exists v : Fin 6, degIn G allFin6 v >= 4) <->
    (exists v : Fin 6, degIn (complement G) allFin6 v <= 1) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have h := complement_degree_sum G v
    omega
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have h := complement_degree_sum G v
    omega

/-- Universal Theorem 3 (NO `decide`): Monotonicity under edge deletion.
    If H1 is a subgraph of H2 and H2 has a vertex of degree <= 1 in S, so does H1. -/
theorem admissible_subgraph_monotone {n : Nat} (H1 H2 : SimpleGraph n)
    (hsub : forall u v, H1.adj u v = true -> H2.adj u v = true)
    (S : List (Fin n))
    (h2 : exists v, v ∈ S ∧ degIn H2 S v <= 1) :
    exists v, v ∈ S ∧ degIn H1 S v <= 1 := by
  rcases h2 with ⟨v, hvS, hvdeg⟩
  refine ⟨v, hvS, ?_⟩
  have hle : degIn H1 S v <= degIn H2 S v :=
    countP_le_of_imp (fun u => H1.adj v u) (fun u => H2.adj v u) S (fun u hu => hsub v u hu)
  exact Nat.le_trans hle hvdeg

/-- Universal Theorem 4 (NO `decide`): Bridge-Gluing Partition Split.
    Any 6-subset S of A + B with |A| = 5 satisfies |S cap A| in {0,1} or |S cap B| in {1,2,3,4}. -/
theorem bridge_gluing_case_split (kA kB : Nat) (hsum : kA + kB = 6) (hA : kA <= 5) :
    kA = 0 ∨ kA = 1 ∨ kB = 1 ∨ kB = 2 ∨ kB = 3 ∨ kB = 4 := by
  omega

/-- Universal Theorem 5 (NO `decide`): On any 3-vertex triangle-free graph (vertices x, y, z),
    at least one non-bridge vertex among {y, z} has degree <= 1 in {x, y, z}. -/
theorem triangle_free_triple_nonbridge_deg_le1 (e_xy e_xz e_yz : Bool)
    (htf : !(e_xy && e_xz && e_yz) = true) :
    (if e_xy then 1 else 0) + (if e_yz then 1 else 0) <= 1 ∨
    (if e_xz then 1 else 0) + (if e_yz then 1 else 0) <= 1 := by
  cases e_xy <;> cases e_xz <;> cases e_yz <;> simp_all

/-- Erdos-Reid-Schelp-Staton (1996) split-graph bound F_0(n, 4) = 4*(n-5) + C(n-5, 2). -/
def erssF0 (n : Nat) : Nat :=
  4 * (n - 5) + (n - 5) * (n - 6) / 2

/-- Universal Theorem 6 (NO `decide`): Complement equivalence of ERSS split-graph bound.
    In doubled form (avoiding Nat division truncation), 2 * erssF0(n) + 2 * (n + 5) = n * (n - 1)
    for every n >= 6, matching the complement K_5 + (n - 5) leaves of 10 + (n - 5) = n + 5 edges. -/
theorem erss_split_complement_identity (n : Nat) (hn : 6 <= n) :
    (n - 5) * (n - 6) + 8 * (n - 5) + 2 * (n + 5) = n * (n - 1) := by
  have ⟨m, hm⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  subst hm
  have hsub5 : m + 6 - 5 = m + 1 := by omega
  have hsub6 : m + 6 - 6 = m := by omega
  have hsub1 : m + 6 - 1 = m + 5 := by omega
  rw [hsub5, hsub6, hsub1]
  have hL : (m + 1) * m = m * m + m := by
    rw [Nat.add_mul, Nat.one_mul]
  have hR : (m + 6) * (m + 5) = m * m + 11 * m + 30 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  omega

/-- Universal Theorem 7 (NO `decide`): Any admissible complement H_n with e >= n + 5 + gap
    edges strictly beats the complement-split baseline total - (n + 5) by at least `gap`. -/
theorem erss_strict_improvement_of_excess (total n e gap : Nat)
    (he_le : e <= total)
    (he_excess : n + 5 + gap <= e) :
    (total - e) + gap <= total - (n + 5) := by
  omega

/- ============================================================================
   SECTION 2: CONCRETE WITNESS VERIFICATION VIA `decide` (H_6 .. H_13)
   Shallow-depth 6-tuple enumerator (max recursion depth <= 13, zero set_option).
   ============================================================================ -/

def hasEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  let a := if u < v then u else v
  let b := if u < v then v else u
  edges.any (fun p => p.1 == a && p.2 == b)

def degInSub (edges : List (Nat × Nat)) (sub : List Nat) (v : Nat) : Nat :=
  sub.foldl (fun acc u => if u != v && hasEdge edges v u then acc + 1 else acc) 0

def subHasDegLe1 (edges : List (Nat × Nat)) (sub : List Nat) : Bool :=
  sub.any (fun v => degInSub edges sub v <= 1)

def chooseK : Nat -> List Nat -> List (List Nat)
  | 0, _ => [[]]
  | _, [] => []
  | k + 1, x :: xs => (chooseK k xs).map (fun rest => x :: rest) ++ chooseK (k + 1) xs

def isValidWitness (n : Nat) (edges : List (Nat × Nat)) : Bool :=
  (chooseK 6 (List.range n)).all (fun sub => subHasDegLe1 edges sub)

def edgesH6 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def edgesH7 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

def edgesH8 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

def edgesH9 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,8),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(6,7),(7,8)]

def edgesH10 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,7),(1,8),(1,9),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9)]

theorem witness_H6_valid : edgesH6.length = 11 ∧ isValidWitness 6 edgesH6 = true := by decide
theorem witness_H7_valid : edgesH7.length = 12 ∧ isValidWitness 7 edgesH7 = true := by decide
theorem witness_H8_valid : edgesH8.length = 13 ∧ isValidWitness 8 edgesH8 = true := by decide
theorem witness_H9_valid : edgesH9.length = 15 ∧ isValidWitness 9 edgesH9 = true := by decide
theorem witness_H10_valid : edgesH10.length = 17 ∧ isValidWitness 10 edgesH10 = true := by decide

/-- O(1) pattern-matched adjacency and shallow nested 6-tuple verifier for H_11, H_12, H_13. -/
def ltNat (u v : Nat) : Bool := decide (u < v)

def degInRel (rel : Nat -> Nat -> Bool) (sub : List Nat) (v : Nat) : Nat :=
  countP (fun u => rel v u) sub

def sumDegrees (n : Nat) (rel : Nat -> Nat -> Bool) : Nat :=
  (List.range n).foldl (fun acc v => acc + degInRel rel (List.range n) v) 0

def isSymmLoopless (n : Nat) (rel : Nat -> Nat -> Bool) : Bool :=
  let vs := List.range n
  (vs.all (fun v => !(rel v v))) &&
  (vs.all (fun u => vs.all (fun v => rel u v == rel v u)))

def all6SubsetsDegLe1 (n : Nat) (rel : Nat -> Nat -> Bool) : Bool :=
  let vs := List.range n
  (List.range (n - 5)).all (fun a =>
    vs.all (fun b =>
      if ltNat a b then
        vs.all (fun c =>
          if ltNat b c then
            vs.all (fun d =>
              if ltNat c d then
                vs.all (fun e =>
                  if ltNat d e then
                    vs.all (fun f =>
                      if ltNat e f then
                        let sub := [a, b, c, d, e, f]
                        sub.any (fun v => degInRel rel sub v <= 1)
                      else true)
                  else true)
              else true)
          else true)
      else true))

def adjH11 : Nat -> Nat -> Bool
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 => true
  | 1, 0 | 1, 7 | 1, 8 | 1, 9 => true
  | 2, 0 | 2, 3 | 2, 4 | 2, 5 => true
  | 3, 0 | 3, 2 | 3, 4 | 3, 5 => true
  | 4, 0 | 4, 2 | 4, 3 | 4, 5 => true
  | 5, 0 | 5, 2 | 5, 3 | 5, 4 => true
  | 6, 7 | 6, 8 | 6, 9 | 6, 10 => true
  | 7, 1 | 7, 6 => true
  | 8, 1 | 8, 6 => true
  | 9, 1 | 9, 6 => true
  | 10, 6 => true
  | _, _ => false

def adjH12 : Nat -> Nat -> Bool
  | 0, 1 | 0, 2 | 0, 3 => true
  | 1, 0 | 1, 8 | 1, 9 => true
  | 2, 0 | 2, 8 => true
  | 3, 0 | 3, 7 | 3, 8 => true
  | 4, 5 | 4, 6 | 4, 10 | 4, 11 => true
  | 5, 4 | 5, 6 | 5, 7 | 5, 10 | 5, 11 => true
  | 6, 4 | 6, 5 | 6, 10 | 6, 11 => true
  | 7, 3 | 7, 5 => true
  | 8, 1 | 8, 2 | 8, 3 => true
  | 9, 1 | 9, 10 => true
  | 10, 4 | 10, 5 | 10, 6 | 10, 9 | 10, 11 => true
  | 11, 4 | 11, 5 | 11, 6 | 11, 10 => true
  | _, _ => false

def adjH13 : Nat -> Nat -> Bool
  | 0, 1 | 0, 2 => true
  | 1, 0 | 1, 3 | 1, 4 => true
  | 2, 0 | 2, 3 | 2, 5 | 2, 8 | 2, 12 => true
  | 3, 1 | 3, 2 => true
  | 4, 1 | 4, 6 | 4, 7 | 4, 10 | 4, 11 => true
  | 5, 2 | 5, 9 => true
  | 6, 4 | 6, 7 | 6, 9 | 6, 10 | 6, 11 => true
  | 7, 4 | 7, 6 | 7, 10 | 7, 11 => true
  | 8, 2 | 8, 9 => true
  | 9, 5 | 9, 6 | 9, 8 | 9, 12 => true
  | 10, 4 | 10, 6 | 10, 7 | 10, 11 => true
  | 11, 4 | 11, 6 | 11, 7 | 11, 10 => true
  | 12, 2 | 12, 9 => true
  | _, _ => false

theorem witness_H11_valid :
    isSymmLoopless 11 adjH11 = true ∧
    sumDegrees 11 adjH11 = 36 ∧
    all6SubsetsDegLe1 11 adjH11 = true := by decide

theorem witness_H12_valid :
    isSymmLoopless 12 adjH12 = true ∧
    sumDegrees 12 adjH12 = 40 ∧
    all6SubsetsDegLe1 12 adjH12 = true := by decide

theorem witness_H13_valid :
    isSymmLoopless 13 adjH13 = true ∧
    sumDegrees 13 adjH13 = 44 ∧
    all6SubsetsDegLe1 13 adjH13 = true := by decide

theorem erss_gap_table_6_to_13 :
    [erssF0 6 - 4, erssF0 7 - 9, erssF0 8 - 15, erssF0 9 - 21,
     erssF0 10 - 28, erssF0 11 - 37, erssF0 12 - 46, erssF0 13 - 56] =
    [0, 0, 0, 1, 2, 2, 3, 4] :=
  rfl

#print axioms countP_le_of_imp
#print axioms countP_add_compl
#print axioms complement_degree_sum
#print axioms duality_max_ge4_iff_min_le1
#print axioms admissible_subgraph_monotone
#print axioms bridge_gluing_case_split
#print axioms triangle_free_triple_nonbridge_deg_le1
#print axioms erss_split_complement_identity
#print axioms erss_strict_improvement_of_excess
#print axioms witness_H6_valid
#print axioms witness_H7_valid
#print axioms witness_H8_valid
#print axioms witness_H9_valid
#print axioms witness_H10_valid
#print axioms witness_H11_valid
#print axioms witness_H12_valid
#print axioms witness_H13_valid
#print axioms erss_gap_table_6_to_13

end Erdos614K4
