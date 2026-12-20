/-
Erdős Problem #585 — Triple-System 4-Regular Subgraph Obstructions & Exact Deficit Theory
Package: DALGA-E585-121917-mulayimabi (IS-E585-ARAMA-01, faruki985310 / Gemini Carbon)
Pure-Init Lean 4 (zero external dependencies, zero axioms, zero decide tactics).

Formalizes:
1. Finite simple undirected graphs (`SimpleGraph`) and nonempty 4-regular subgraphs
   (`IsFourRegularSubgraph`).
2. Theorem 1 (`degA_ge4_has_K44_four_regular`): Universal 8-vertex `K_{4,4}` obstruction whenever
   any base vertex `b ∈ B` has `deg_A(b) ≥ 4`.
3. Theorem 2 (`kipI_degA_ge3_has_K43_2K2_four_regular`): Universal 7-vertex `K_{4,3} ∪ 2K_2`
   obstruction in Kip-I (`u1 ~ w` in `U`, `u2 ~ b` between `U` and `B`) whenever `deg_A(b) ≥ 3`.
4. Theorem 3 (`two_disjoint_AA_edges_four_regular`): Universal 7-vertex `K_{3,4} ∪ 2K_2`
   obstruction whenever `A` contains two disjoint edges (`a1 ~ a2, a3 ~ a4`).
5. Theorem 4 (`kipIC4_is_four_regular`): 11-vertex Kip-I 4-cycle obstruction explaining why
   `girth(B) ≥ 5` is needed even when `deg_A(b) ≤ 2`.
6. Theorems 5–10 (Exact Triple-System Deficit & Unpruned Cubic Cage Expansion Bounds, including
   full `U-B` apex edges `eUB`):
   - `triple_system_deficit_identity`: `4|A_H| + 2e(U_H) + 2e(B_H) + 2e(U_H,B_H) = 4|U_H| + 4|B_H| + 2e(A_H)`
   - `pure_triple_system_aH_and_deficit_ceiling`: `|A_H| ≤ 12 ∧ 4|B_H| ≤ 2e(B_H) + 36`
   - `used_one_UU_edge_deficit_le_30`: `e(U_H) ≥ 1 → |A_H| ≤ 10 ∧ 4|B_H| ≤ 2e(B_H) + 30`
   - `used_two_UU_edges_deficit_le_24`: `e(U_H) ≥ 2 → |A_H| ≤ 8 ∧ 4|B_H| ≤ 2e(B_H) + 24`
   - `single_AA_edge_deficit_le_42`: `e(A_H) = 1 → |A_H| ≤ 14 ∧ 4|B_H| ≤ 2e(B_H) + 42` (sharp `36 → 42` jump!)
   - `cubic_base_expansion_bound`: on any unpruned 3-regular base graph `B` (`2e(G[B_H]) + c_cut = 3|B_H|`),
     `|B_H| + c_cut + 2e(U_H,B_H) ≤ 36` (and `≤ 24` when `e(U_H) ≥ 2`).
-/

namespace Erdos585KipIObstructions

structure SimpleGraph (V : Type) where
  adj : V → V → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

def countWhere {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countWhere p xs

def degreeOn {V : Type} (univ : List V) (H : SimpleGraph V) (v : V) : Nat :=
  countWhere (fun w => H.adj v w) univ

structure IsFourRegularSubgraph {V : Type} (univ : List V) (G : SimpleGraph V)
    (S : V → Bool) (H : SimpleGraph V) : Prop where
  sub_edge : ∀ u v, H.adj u v = true → G.adj u v = true
  active_left : ∀ u v, H.adj u v = true → S u = true
  active_right : ∀ u v, H.adj u v = true → S v = true
  nonempty : ∃ v, S v = true
  reg4 : ∀ v, v ∈ univ → degreeOn univ H v = (if S v then 4 else 0)

/-! ### Part 1: Universal 8-Vertex `K_{4,4}` Obstruction for `deg_A(b) ≥ 4` -/

inductive Role8 where
  | u1 | u2 | u3 | b | a1 | a2 | a3 | a4
  deriving DecidableEq

def Role8.isLeft : Role8 → Bool
  | .u1 | .u2 | .u3 | .b => true
  | .a1 | .a2 | .a3 | .a4 => false

def univ8 : List Role8 := [.u1, .u2, .u3, .b, .a1, .a2, .a3, .a4]

def k44Adj (x y : Role8) : Bool :=
  !(Role8.isLeft x == Role8.isLeft y)

def k44Graph : SimpleGraph Role8 where
  adj := k44Adj
  symm x y := by cases x <;> cases y <;> rfl
  loopless x := by cases x <;> rfl

theorem k44_degree_four (v : Role8) : degreeOn univ8 k44Graph v = 4 := by
  cases v <;> rfl

theorem degA_ge4_has_K44_four_regular (G : SimpleGraph Role8)
    (hUA : ∀ u a, (u = .u1 ∨ u = .u2 ∨ u = .u3) →
      (a = .a1 ∨ a = .a2 ∨ a = .a3 ∨ a = .a4) → G.adj u a = true)
    (hbA : ∀ a, (a = .a1 ∨ a = .a2 ∨ a = .a3 ∨ a = .a4) → G.adj .b a = true) :
    IsFourRegularSubgraph univ8 G (fun _ => true) k44Graph := by
  refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨.u1, rfl⟩, fun v _ => k44_degree_four v⟩
  intro x y hxy
  have hLR : ∀ l r, (l = Role8.u1 ∨ l = .u2 ∨ l = .u3 ∨ l = .b) →
      (r = Role8.a1 ∨ r = .a2 ∨ r = .a3 ∨ r = .a4) → G.adj l r = true := by
    intro l r hl hr
    rcases hl with h1 | h2 | h3 | hb
    · subst h1; exact hUA .u1 r (Or.inl rfl) hr
    · subst h2; exact hUA .u2 r (Or.inr (Or.inl rfl)) hr
    · subst h3; exact hUA .u3 r (Or.inr (Or.inr rfl)) hr
    · subst hb; exact hbA r hr
  cases x <;> cases y <;> simp [k44Graph, k44Adj, Role8.isLeft] at hxy
  all_goals
    first
    | (apply hLR <;> (simp; done))
    | (rw [G.symm]; apply hLR <;> (simp; done))

/-! ### Part 2: Universal 7-Vertex Kip-I `deg_A(b) ≥ 3` Obstruction (`K_{4,3} ∪ 2K_2`) -/

inductive KipIRole7 where
  | u1 | u2 | w | b | a1 | a2 | a3
  deriving DecidableEq

def univKipI7 : List KipIRole7 := [.u1, .u2, .w, .b, .a1, .a2, .a3]

def kipIDeg3Adj (x y : KipIRole7) : Bool :=
  match x, y with
  | .u1, .a1 | .u1, .a2 | .u1, .a3 => true
  | .u2, .a1 | .u2, .a2 | .u2, .a3 => true
  | .w,  .a1 | .w,  .a2 | .w,  .a3 => true
  | .b,  .a1 | .b,  .a2 | .b,  .a3 => true
  | .a1, .u1 | .a2, .u1 | .a3, .u1 => true
  | .a1, .u2 | .a2, .u2 | .a3, .u2 => true
  | .a1, .w  | .a2, .w  | .a3, .w  => true
  | .a1, .b  | .a2, .b  | .a3, .b  => true
  | .u1, .w  | .w,  .u1 | .u2, .b  | .b, .u2 => true
  | _, _ => false

def kipIDeg3Graph : SimpleGraph KipIRole7 where
  adj := kipIDeg3Adj
  symm x y := by cases x <;> cases y <;> rfl
  loopless x := by cases x <;> rfl

theorem kipIDeg3_degree_four (v : KipIRole7) : degreeOn univKipI7 kipIDeg3Graph v = 4 := by
  cases v <;> rfl

theorem kipI_degA_ge3_has_K43_2K2_four_regular (G : SimpleGraph KipIRole7)
    (hUA : ∀ u a, (u = .u1 ∨ u = .u2 ∨ u = .w) →
      (a = .a1 ∨ a = .a2 ∨ a = .a3) → G.adj u a = true)
    (hbA : ∀ a, (a = .a1 ∨ a = .a2 ∨ a = .a3) → G.adj .b a = true)
    (hu1w : G.adj .u1 .w = true)
    (hu2b : G.adj .u2 .b = true) :
    IsFourRegularSubgraph univKipI7 G (fun _ => true) kipIDeg3Graph := by
  refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨.u1, rfl⟩, fun v _ => kipIDeg3_degree_four v⟩
  intro x y hxy
  cases x <;> cases y <;> simp [kipIDeg3Graph, kipIDeg3Adj] at hxy
  all_goals
    first
    | (apply hUA <;> (simp; done))
    | (rw [G.symm]; apply hUA <;> (simp; done))
    | (apply hbA; simp; done)
    | (rw [G.symm]; apply hbA; simp; done)
    | exact hu1w
    | (rw [G.symm]; exact hu1w)
    | exact hu2b
    | (rw [G.symm]; exact hu2b)

/-! ### Part 3: Universal 7-Vertex `K_{3,4} ∪ 2K_2` Obstruction for `|M(A)| ≥ 2` -/

inductive Role7 where
  | u1 | u2 | w | a1 | a2 | a3 | a4
  deriving DecidableEq

def univ7 : List Role7 := [.u1, .u2, .w, .a1, .a2, .a3, .a4]

def k34Plus2K2Adj (x y : Role7) : Bool :=
  match x, y with
  | .u1, .a1 | .u1, .a2 | .u1, .a3 | .u1, .a4 => true
  | .u2, .a1 | .u2, .a2 | .u2, .a3 | .u2, .a4 => true
  | .w,  .a1 | .w,  .a2 | .w,  .a3 | .w,  .a4 => true
  | .a1, .u1 | .a2, .u1 | .a3, .u1 | .a4, .u1 => true
  | .a1, .u2 | .a2, .u2 | .a3, .u2 | .a4, .u2 => true
  | .a1, .w  | .a2, .w  | .a3, .w  | .a4, .w  => true
  | .a1, .a2 | .a2, .a1 | .a3, .a4 | .a4, .a3 => true
  | _, _ => false

def k34Plus2K2Graph : SimpleGraph Role7 where
  adj := k34Plus2K2Adj
  symm x y := by cases x <;> cases y <;> rfl
  loopless x := by cases x <;> rfl

theorem k34Plus2K2_degree_four (v : Role7) : degreeOn univ7 k34Plus2K2Graph v = 4 := by
  cases v <;> rfl

theorem two_disjoint_AA_edges_four_regular (G : SimpleGraph Role7)
    (hUA : ∀ u a, (u = .u1 ∨ u = .u2 ∨ u = .w) →
      (a = .a1 ∨ a = .a2 ∨ a = .a3 ∨ a = .a4) → G.adj u a = true)
    (hM1 : G.adj .a1 .a2 = true)
    (hM2 : G.adj .a3 .a4 = true) :
    IsFourRegularSubgraph univ7 G (fun _ => true) k34Plus2K2Graph := by
  refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨.u1, rfl⟩, fun v _ => k34Plus2K2_degree_four v⟩
  intro x y hxy
  cases x <;> cases y <;> simp [k34Plus2K2Graph, k34Plus2K2Adj] at hxy
  all_goals
    first
    | (apply hUA <;> (simp; done))
    | (rw [G.symm]; apply hUA <;> (simp; done))
    | exact hM1
    | (rw [G.symm]; exact hM1)
    | exact hM2
    | (rw [G.symm]; exact hM2)

/-! ### Part 4: Kip-I 11-Vertex 4-Cycle Base Obstruction -/

inductive Role11 where
  | u1 | u2 | w | a1 | a2 | a3 | a4 | b1 | b2 | b3 | b4
  deriving DecidableEq

def univ11 : List Role11 := [.u1, .u2, .w, .a1, .a2, .a3, .a4, .b1, .b2, .b3, .b4]

def kipIC4Adj (x y : Role11) : Bool :=
  match x, y with
  | .u1, .w  | .w, .u1  | .u2, .w  | .w, .u2  => true
  | .u1, .a1 | .a1, .u1 | .u1, .a2 | .a2, .u1 | .u1, .a3 | .a3, .u1 => true
  | .u2, .a1 | .a1, .u2 | .u2, .a2 | .a2, .u2 | .u2, .a4 | .a4, .u2 => true
  | .w,  .a3 | .a3, .w  | .w,  .a4 | .a4, .w  => true
  | .a1, .b1 | .b1, .a1 | .a1, .b2 | .b2, .a1 => true
  | .a2, .b3 | .b3, .a2 | .a2, .b4 | .b4, .a2 => true
  | .a3, .b1 | .b1, .a3 | .a3, .b3 | .b3, .a3 => true
  | .a4, .b2 | .b2, .a4 | .a4, .b4 | .b4, .a4 => true
  | .b1, .b2 | .b2, .b1 | .b2, .b4 | .b4, .b2
  | .b4, .b3 | .b3, .b4 | .b3, .b1 | .b1, .b3 => true
  | _, _ => false

def kipIC4Graph : SimpleGraph Role11 where
  adj := kipIC4Adj
  symm x y := by cases x <;> cases y <;> rfl
  loopless x := by cases x <;> rfl

theorem kipIC4_is_four_regular :
    IsFourRegularSubgraph univ11 kipIC4Graph (fun _ => true) kipIC4Graph := by
  refine ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨.u1, rfl⟩, ?_⟩
  intro v _
  cases v <;> rfl

/-! ### Part 5: Universal Triple-System Degree-Deficit Identity & Sharp Capacity Ceilings -/

structure TripleSystem4RegSlice where
  uH : Nat
  aH : Nat
  bH : Nat
  eUU : Nat
  eAA : Nat
  eBB : Nat
  eUA : Nat
  eUB : Nat
  eAB : Nat
  h_u_max : uH ≤ 3
  h_simple_U : 2 * eUU ≤ uH * (uH - 1)
  h_nonempty : uH + aH + bH ≥ 1
  h_deg_U : 2 * eUU + eUA + eUB = 4 * uH
  h_deg_A : eUA + 2 * eAA + eAB = 4 * aH
  h_deg_B : eUB + eAB + 2 * eBB = 4 * bH
  h_triple_cap : eAB ≤ 3 * aH

theorem triple_system_deficit_identity (s : TripleSystem4RegSlice) :
    4 * s.aH + 2 * s.eUU + 2 * s.eBB + 2 * s.eUB = 4 * s.uH + 4 * s.bH + 2 * s.eAA := by
  have hU := s.h_deg_U; have hA := s.h_deg_A; have hB := s.h_deg_B; omega

theorem pure_triple_system_half_deficit (s : TripleSystem4RegSlice) (h_indepA : s.eAA = 0) :
    2 * s.aH + s.eUU + s.eBB + s.eUB = 2 * s.uH + 2 * s.bH := by
  have h := triple_system_deficit_identity s; omega

theorem hub_only_cannot_be_four_regular (uH eUU : Nat)
    (hu : uH ≤ 3) (hsimp : 2 * eUU ≤ uH * (uH - 1)) (hreg : 2 * eUU = 4 * uH) :
    uH = 0 := by
  match uH with
  | 0 => rfl
  | 1 => simp at hsimp; omega
  | 2 => simp at hsimp; omega
  | 3 => simp at hsimp; omega
  | n + 4 => omega

theorem b_free_forces_hub_and_base (s : TripleSystem4RegSlice)
    (h_indepA : s.eAA = 0)
    (h_B_free : s.bH ≥ 1 → 2 * s.eBB ≠ 4 * s.bH)
    (h_UA_cap : s.eUA ≤ s.uH * s.aH) :
    s.uH ≥ 1 ∧ s.bH ≥ 1 := by
  have hU := s.h_deg_U; have hA := s.h_deg_A; have hB := s.h_deg_B
  have hcap := s.h_triple_cap; have hne := s.h_nonempty
  by_cases hu : s.uH = 0
  · exfalso
    have hb1 : s.bH ≥ 1 := by omega
    exact h_B_free hb1 (by omega)
  · refine ⟨by omega, ?_⟩
    by_cases hb : s.bH = 0
    · exfalso
      have heUB0 : s.eUB = 0 := by omega
      have heAB0 : s.eAB = 0 := by omega
      by_cases ha : s.aH = 0
      · have hu0 : s.uH = 0 :=
          hub_only_cannot_be_four_regular s.uH s.eUU s.h_u_max s.h_simple_U (by omega)
        omega
      · have h3a : s.uH * s.aH ≤ 3 * s.aH := Nat.mul_le_mul_right s.aH s.h_u_max
        omega
    · omega

theorem pure_triple_system_aH_and_deficit_ceiling (s : TripleSystem4RegSlice)
    (h_indepA : s.eAA = 0) :
    s.aH ≤ 12 ∧ 4 * s.bH ≤ 2 * s.eBB + 36 := by
  have hU := s.h_deg_U; have hA := s.h_deg_A; have hB := s.h_deg_B
  have hcap := s.h_triple_cap; have humax := s.h_u_max; omega

theorem used_one_UU_edge_deficit_le_30 (s : TripleSystem4RegSlice)
    (h_indepA : s.eAA = 0) (he1 : s.eUU ≥ 1) :
    s.aH ≤ 10 ∧ 4 * s.bH ≤ 2 * s.eBB + 30 := by
  have hU := s.h_deg_U; have hA := s.h_deg_A; have hB := s.h_deg_B
  have hcap := s.h_triple_cap; have humax := s.h_u_max; omega

theorem used_two_UU_edges_deficit_le_24 (s : TripleSystem4RegSlice)
    (h_indepA : s.eAA = 0) (he2 : s.eUU ≥ 2) :
    s.aH ≤ 8 ∧ 4 * s.bH ≤ 2 * s.eBB + 24 := by
  have hU := s.h_deg_U; have hA := s.h_deg_A; have hB := s.h_deg_B
  have hcap := s.h_triple_cap; have humax := s.h_u_max; omega

theorem single_AA_edge_deficit_le_42 (s : TripleSystem4RegSlice)
    (h_oneA : s.eAA = 1) :
    s.aH ≤ 14 ∧ 4 * s.bH ≤ 2 * s.eBB + 42 := by
  have hU := s.h_deg_U; have hA := s.h_deg_A; have hB := s.h_deg_B
  have hcap := s.h_triple_cap; have humax := s.h_u_max; omega

theorem cubic_base_expansion_bound (s : TripleSystem4RegSlice) (eIndB c_cut : Nat)
    (h_indepA : s.eAA = 0)
    (h_subB : s.eBB ≤ eIndB)
    (h_cubic_cut : 2 * eIndB + c_cut = 3 * s.bH) :
    s.bH + c_cut + 2 * s.eUB ≤ 36 ∧ (s.eUU ≥ 2 → s.bH + c_cut + 2 * s.eUB ≤ 24) := by
  have hU := s.h_deg_U; have hA := s.h_deg_A; have hB := s.h_deg_B
  have hcap := s.h_triple_cap; have humax := s.h_u_max
  constructor <;> omega

end Erdos585KipIObstructions
